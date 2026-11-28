-- SPDX-License-Identifier: Apache-2.0
import SpecTools.GapsRun

/-! A signed owner decision and a separate Lean check against the approved baseline. -/

namespace SpecTools.OwnerApproval
open Lean Elab Command
open SpecTools.Audit SpecTools.Gaps

structure ContractSnapshot where
  declaration : Name
  baseline : Name
  expression : String
  dependencies : List (Name × String)
  deriving BEq, DecidableEq, FromJson, ToJson

structure Snapshot where
  subject : String
  revision : String
  prose : String
  coverage : String
  toolchain : String
  contracts : List ContractSnapshot
  deriving BEq, DecidableEq, FromJson, ToJson

structure Receipt where
  version : Nat
  owner : String
  decisionId : String
  origin : String
  synthetic : Bool
  accepted : Bool
  snapshot : Snapshot
  deriving FromJson, ToJson

structure Files where
  subject : String
  revision : String
  prose : System.FilePath
  coverage : System.FilePath

structure SignatureFiles where
  owner : String
  receipt : System.FilePath
  signature : System.FilePath
  allowedSigners : System.FilePath

def accepts (owner : String) (current : Snapshot) (receipt : Receipt) (authenticated : Bool) : Bool :=
  authenticated && decide (receipt.version = 1) && decide (receipt.owner = owner) &&
    !receipt.decisionId.trimAscii.isEmpty && !receipt.origin.trimAscii.isEmpty &&
    receipt.accepted && decide (receipt.snapshot = current)

theorem accepts_iff (owner : String) (current : Snapshot) (receipt : Receipt) (authenticated : Bool) :
    accepts owner current receipt authenticated = true ↔
      authenticated = true ∧ receipt.version = 1 ∧ receipt.owner = owner ∧
      receipt.decisionId.trimAscii.isEmpty = false ∧ receipt.origin.trimAscii.isEmpty = false ∧
      receipt.accepted = true ∧ receipt.snapshot = current := by
  simp [accepts, Bool.and_eq_true, and_assoc]

inductive DecisionStatus where
  | current | stale | rejected
  deriving DecidableEq

def decisionStatus (owner : String) (current : Snapshot) (receipt : Receipt) (authenticated : Bool) :
    DecisionStatus :=
  if accepts owner current receipt authenticated then .current
  else if receipt.snapshot.subject == current.subject && accepts owner receipt.snapshot receipt authenticated then .stale
  else .rejected

theorem current_iff_accepts (owner current receipt authenticated) :
    decisionStatus owner current receipt authenticated = .current ↔
    accepts owner current receipt authenticated = true := by
  unfold decisionStatus
  split <;> simp_all
  split <;> simp_all

theorem stale_iff_historical (owner current receipt authenticated) :
    decisionStatus owner current receipt authenticated = .stale ↔
    accepts owner current receipt authenticated = false ∧ receipt.snapshot.subject = current.subject ∧
    accepts owner receipt.snapshot receipt authenticated = true := by
  unfold decisionStatus
  split <;> simp_all

private def decodeDraft (coverage : String) : CommandElabM (List DraftRow) :=
  ofExcept (Json.parse coverage >>= fromJson?)

/-- Traverse the definitions on which the snapshot can reduce, visiting each constant once. -/
private def dependencies (env : Environment) (roots : Array Name) : List (Name × String) := Id.run do
  let mut pending := roots.toList
  let mut seen : NameSet := {}
  let mut result := []
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.drop 1
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | continue
    let value := match info with
      | .defnInfo definition => some definition.value
      | _ => none
    let expression := reprStr (info.levelParams, info.type, value)
    -- A quantified type can gain an inhabitant while its name and type stay identical.
    let (description, family) := match info with
      | .inductInfo i => (expression ++ reprStr (i.all, i.ctors), i.all ++ i.ctors)
      | _ => (expression, [])
    result := (name, description) :: result
    pending := info.type.getUsedConstants.toList ++
      (value.map (·.getUsedConstants.toList)).getD [] ++ family ++ pending
  return result.mergeSort (fun left right => left.1.toString ≤ right.1.toString)

/-- Read a review packet from a trusted baseline already elaborated by the current Lean process. -/
def capture (files : Files) (bindings : List ApprovedContract) : CommandElabM Snapshot := do
  if files.subject.trimAscii.isEmpty || files.revision.trimAscii.isEmpty then
    throwError "Owner review requires a subject and a revision."
  let coverage ← IO.FS.readFile files.coverage
  let draft ← decodeDraft coverage
  let issues := contractBindingIssues draft bindings
  unless issues.isEmpty && !bindings.isEmpty do
    throwError "Owner review needs complete contract bindings:\n{String.intercalate "\n" issues}"
  let env ← getEnv
  let contracts ← bindings.mapM fun binding => do
    let some (.defnInfo baseline) := env.find? binding.baseline
      | throwError "Missing owner-review baseline {binding.baseline}."
    let some fact ← factOf binding.baseline true
      | throwError "Cannot inspect owner-review baseline {binding.baseline}."
    unless fact.kind == .requirement && fact.unacceptedAxioms.isEmpty do
      throwError "Unsafe or conditional owner-review baseline {binding.baseline}."
    return ⟨binding.declaration, binding.baseline,
      reprStr (baseline.levelParams, baseline.type, baseline.value),
      dependencies env (baseline.type.getUsedConstants ++ baseline.value.getUsedConstants)⟩
  return ⟨files.subject, files.revision, ← IO.FS.readFile files.prose, coverage,
    Lean.versionString, contracts⟩

inductive Conformance where
  | verified | failed | unassessed
  deriving DecidableEq

def Conformance.label : Conformance → String
  | .verified => "verified" | .failed => "failed" | .unassessed => "unassessed"

def DecisionStatus.label : DecisionStatus → String
  | .current => "verified" | .stale => "stale" | .rejected => "invalid"

def acceptanceLabel (decision : DecisionStatus) (contracts : Conformance) : String :=
  if decision == .current && contracts != .verified then "partial" else decision.label

theorem acceptance_verified_iff (decision : DecisionStatus) (contracts : Conformance) :
    acceptanceLabel decision contracts = "verified" ↔ decision = .current ∧ contracts = .verified := by
  cases decision <;> cases contracts <;> decide

/-- The signature verifier consumes the exact JSON bytes that are decoded and compared below. -/
private def verify (current : Snapshot) (proof : SignatureFiles)
    (compareContracts : Option (CommandElabM Unit)) : CommandElabM Receipt := do
  let bytes ← IO.FS.readFile proof.receipt
  let receipt : Receipt ← ofExcept (Json.parse bytes >>= fromJson?)
  let ids := (← decodeDraft receipt.snapshot.coverage).map (·.source.id)
  let emit (decision : DecisionStatus) (signature snapshot : String) (contracts : Conformance) := do
    let report := Json.mkObj [("schema", "elenxis.owner.v1"), ("requirements", toJson ids),
      ("signatureAuthenticity", toJson signature), ("snapshotFreshness", toJson snapshot),
      ("contractConformance", toJson contracts.label), ("approvalDecision", toJson decision.label),
      ("ownerAcceptance", toJson (acceptanceLabel decision contracts)), ("owner", toJson proof.owner),
      ("receiptKey", toJson (toString (hash (proof.owner, bytes)))),
      ("decisionId", toJson receipt.decisionId), ("origin", toJson receipt.origin),
      ("subject", toJson current.subject), ("revision", toJson current.revision),
      ("signedRevision", toJson receipt.snapshot.revision), ("currentRevision", toJson current.revision),
      ("synthetic", toJson receipt.synthetic)]
    IO.println (← Evidence.contextualize report (← Evidence.readManifest)).compress
  let checked ← IO.Process.output { cmd := "ssh-keygen", args := #["-Y", "verify",
    "-f", proof.allowedSigners.toString, "-I", proof.owner, "-n", "elenxis-owner-approval-v1",
    "-s", proof.signature.toString] } (some bytes)
  unless checked.exitCode == 0 do
    emit .rejected "invalid" "unassessed" .unassessed
    throwError "Owner signature is absent, invalid, or unauthorized for {proof.owner}."
  match decisionStatus proof.owner current receipt true with
  | .current => pure ()
  | .stale =>
      emit .stale "verified" "stale" .unassessed
      throwError "The signed decision covers a different snapshot. Request a decision on the current packet."
  | .rejected =>
      emit .rejected "verified" (if current == receipt.snapshot then "current" else "stale") .unassessed
      throwError "Owner receipt does not accept the current requirements and baseline."
  match compareContracts with
  | none => emit .current "verified" "current" .unassessed
  | some compare =>
    try compare
    catch ex =>
      emit .current "verified" "current" (if ex.isInterrupt then .unassessed else .failed)
      throw ex
    emit .current "verified" "current" .verified
  return receipt

/-- Verify the signed decision alone; contract comparison is explicitly unassessed. -/
def checkOwner (current : Snapshot) (proof : SignatureFiles) : CommandElabM Receipt :=
  verify current proof none

/-- Successful owner approval and successful definition comparison yield distinct receipts. -/
def check (files : Files) (bindings : List ApprovedContract) (proof : SignatureFiles) :
    CommandElabM Unit := do
  let current ← capture files bindings
  let _ ← verify current proof (some (checkApprovedContracts bindings))
  IO.println (Json.mkObj [("contractMatch", "verified"), ("revision", toJson current.revision)]).compress

end SpecTools.OwnerApproval
