-- SPDX-License-Identifier: Apache-2.0
import SpecTools.Evidence

namespace SpecTools.RequirementView
open Lean

/-- The companion is a replay of the same review in the current environment. -/
structure Input where
  report : Json
  current : Option Json := none
  deriving FromJson

private def schema (r : Json) := r.getObjValAs? String "schema"
private def records (r : Json) (key : String) := r.getObjValAs? (List Json) key

private def discriminationEntries (report : Json) (field : String) : Except String (List Json) := do
  let .ok value := report.getObjVal? field | return [] -- Older journals omit optional fields.
  if field == "distinguished" && value == toJson "unknown" then return []
  let .ok entries := value.getArr? | throw s!"elenxis.discrimination.v1: expected an array in '{field}'"
  for entry in entries do
    unless (entry.getObjValAs? String "property").isOk do
      throw s!"elenxis.discrimination.v1: each '{field}' entry needs a string 'property'"
  return entries.toList

private def fieldIs (r : Json) (field value : String) := (r.getObjValAs? String field).toOption == some value
private def key (r : Json) := (r.getObjValAs? Evidence.Fingerprint "fingerprint").toOption

private def context (r : Json) : Option Evidence.Context := do
  let c ← (r.getObjValAs? Evidence.Context "specification").toOption
  guard (!c.project.trimAscii.isEmpty && !c.snapshot.trimAscii.isEmpty)
  return c

private def replayState (i : Input) : String := Id.run do
  let some replay := i.current | return "unknown"
  if (context i.report).isNone || (context replay).isNone then return "unknown"
  if (context i.report).map (·.project) != (context replay).map (·.project) then return "incompatible"
  if context i.report != context replay then return "stale"
  return Evidence.freshness (key i.report) (key replay)

def violatesExpectation (expected : Option Bool) (status : String) : Bool :=
  match expected, Evidence.Assessment.parse status with
  | some true, some (.checked .refuted) | some false, some (.checked .established) => true
  | _, _ => false

theorem violatesExpectation_iff (expected : Option Bool) (status : String) :
    violatesExpectation expected status = true ↔
      (expected = some true ∧ status = "refuted") ∨ (expected = some false ∧ status = "established") := by
  have parseCases : Evidence.Assessment.parse status = some (.checked .refuted) ↔ status = "refuted" := by
    unfold Evidence.Assessment.parse
    split <;> simp_all
  have parsePositive : Evidence.Assessment.parse status = some (.checked .established) ↔ status = "established" := by
    unfold Evidence.Assessment.parse
    split <;> simp_all
  rw [← parseCases, ← parsePositive]
  unfold violatesExpectation
  generalize Evidence.Assessment.parse status = a
  cases expected with
  | none => simp
  | some v =>
    cases v <;> split <;> simp_all

private def associations (r : Json) := (records r "associations").toOption.getD []

private def validated (link : Json) (id : String) (decl : Option String) : Bool :=
  fieldIs link "id" id && fieldIs link "status" "validated" &&
    decl.all (fieldIs link "declaration" ·)

private def bound (entry : Json) (id field : String) : Bool := Id.run do
  let .ok decl := entry.getObjValAs? String field | return false
  let .ok link := entry.getObjVal? "association" | return false
  return validated link id decl

private def rowBound (report row : Json) (id : String) : Bool := Id.run do
  let .ok declarations := records row "declarations" | return false
  let .ok names := declarations.mapM (·.getObjValAs? String "name") | return false
  let .ok domains := records row "applicability" | return false
  unless domains.all (fun d => (d.getObjValAs? String "subject").toOption.any names.contains) do return false
  return (associations report).any fun l => validated l id none &&
    (l.getObjValAs? (List String) "declarations").toOption == some names

theorem bound_requires_link (entry : Json) (id field : String)
    (reason : String) (missing : entry.getObjVal? "association" = .error reason) : bound entry id field = false := by
  unfold bound
  cases entry.getObjValAs? String field <;> simp [missing]

private def decision (id : String) (report item question : Json) := Json.mkObj [
  ("requirement", toJson id), ("specification", toJson (context report)),
  ("question", question), ("evidence", item)]

private def openQuestion (entry : Json) : Option Json := do
  let q ← (entry.getObjVal? "ownerQuestion").toOption
  let prompt := q.getStr?.toOption <|> (q.getObjValAs? String "question").toOption
  guard (prompt.any (!·.trimAscii.isEmpty))
  return q

private def findingDimension : Option Evidence.Assessment → Option String
  | some (.checked .refuted) => some "refutedObjectives"
  | some (.checked .conflicting) => some "conflicts"
  | some (.checked .established) | some .notApplicable => none
  | _ => some "obligations"

theorem refuted_dimension_iff (a : Option Evidence.Assessment) :
    findingDimension a = some "refutedObjectives" ↔ a = some (.checked .refuted) := by
  cases a with
  | none => decide
  | some value => cases value with
    | checked result => cases result <;> decide
    | _ => decide

private def classified (item : Json) (items : Array (String × Json)) :=
  match findingDimension ((item.getObjValAs? String "status").toOption.bind Evidence.Assessment.parse) with
  | some dimension => items.push (dimension, item)
  | none => items

private def singleView (id : String) (inputs : List Input) : Except String Json := do
  if id.trimAscii.isEmpty then throw "An evidence view needs a requirement ID"
  let mut names := #[]
  for i in inputs do
    if (← schema i.report) == "elenxis.audit.v1" && !["stale", "incompatible"].contains (replayState i) then
      for row in ← records i.report "rows" do
        if fieldIs row "id" id && rowBound i.report row id then
          for decl in ← records row "declarations" do
            names := names.push (← decl.getObjValAs? String "name")
  let dimensions := ["formal", "domain", "realizability", "consistency", "semanticGaps", "adversarial",
    "mutation", "discrimination", "obligations", "ownerApproval", "pendingOwner", "defects",
    "refutedObjectives", "conflicts", "staleEvidence", "incompatibleEvidence", "associationIssues",
    "pendingSemanticDecisions", "pendingApproval"]
  let mut hasApproval := false
  let mut rows := Json.mkObj (dimensions.map fun d => (d, Json.arr #[]))
  let mut sources := #[]
  for (i, index) in inputs.zipIdx do
    let r := i.report
    let s ← schema r
    if let some other := i.current then
      unless (← schema other) == s do throw "Replay schema differs from saved report"
    let mut items : Array (String × Json) := #[]
    match s with
    | "elenxis.audit.v1" =>
      for row in ← records r "rows" do
        if fieldIs row "id" id then
          unless rowBound r row id do
            items := items.push ("associationIssues", row)
            continue
          items := items.push ("formal", row)
          for d in ← records row "applicability" do
            items := items.push ("domain", d)
            items := classified d items
    | "elenxis.relation.v1" =>
      let ids ← r.getObjValAs? (List String) "requirements"
      if ids.contains id then
        let links := associations r
        let claim ← r.getObjVal? "claim"
        let members ← claim.getObjValAs? (List (String × Name)) "members"
        let valid := ids == members.map Prod.fst && members.all fun (member, decl) =>
          links.any (fun l => validated l member (some decl.toString))
        unless valid do
          items := items.push ("associationIssues", r)
        if valid then
          items := items.push (if ids.length > 1 then "consistency" else "realizability", r)
          items := classified r items
        let expected := (r.getObjValAs? Bool "expected").toOption
        if valid && violatesExpectation expected (← r.getObjValAs? String "status") then
          items := items.push ("defects", r)
    | "elenxis.gaps.v1" =>
      if (← r.getObjValAs? (List String) "rows").contains id then
        let findings := (← records r "findings").filter (fieldIs · "row" id)
        if !(associations r).any (validated · id none) then
          items := items.push ("associationIssues", r)
        else
          for finding in findings do
            if fieldIs finding "kind" "undecided" then
              items := items.push ("pendingSemanticDecisions", decision id r finding (← finding.getObjVal? "reason"))
          items := items.push ("semanticGaps", Json.mkObj [("findings", toJson findings),
            ("completedReadings", ← r.getObjVal? "completedReadings"), ("semanticCompleteness", "unassessed")])
    | "elenxis.mutation.v1" =>
      for c in ← records r "candidates" do
        if fieldIs c "requirement" id then
          unless bound c id "original" do
            items := items.push ("associationIssues", c)
            continue
          if let some q := openQuestion c then items := items.push ("pendingSemanticDecisions", decision id r c q)
          items := items.push ("mutation", c)
          let checks ← records c "checks"
          if checks.isEmpty then items := items.push ("obligations", c)
          for check in checks do
            unless fieldIs check "status" "established" do
              items := items.push ("obligations", Json.mkObj [("candidate", ← c.getObjVal? "id"), ("check", check)])
      for check in (← r.getObjValAs? (Option (List Json)) "missingScheduledChecks").getD [] do
        if fieldIs check "requirement" id then
          let links := (records r "scheduledAssociations").toOption.getD []
          let decl ← check.getObjValAs? String "original"
          items := items.push (if links.any (validated · id decl) then "obligations" else "associationIssues", check)
    | "elenxis.adversarial.v1" =>
      for c in ← records r "checkedClaims" do
        let decl ← c.getObjValAs? String "subject"
        if names.contains decl || (associations c).any (validated · id decl) then
          items := items.push ("adversarial", c)
    | "elenxis.discrimination.v1" =>
      let entries ← discriminationEntries r "distinguished"
      for c in entries do
        if fieldIs c "property" id then
          items := items.push (if bound c id "reference" then "discrimination" else "associationIssues", c)
      for c in ← discriminationEntries r "semanticQuestions" do
        if fieldIs c "property" id then
          if let some q := openQuestion c then
            items := items.push (if bound c id "reference" then "pendingSemanticDecisions" else "associationIssues",
              decision id r c q)
    | "elenxis.owner.v1" =>
      if (← r.getObjValAs? (List String) "requirements").contains id then
        let mut validity := "unassessed"
        let mut current := Json.null
        if let some replay := i.current then
          if let .ok receipt := r.getObjValAs? String "receiptKey" then
            if !receipt.isEmpty && fieldIs replay "receiptKey" receipt &&
                (replay.getObjValAs? (List String) "requirements").toOption.any (·.contains id) &&
                (context r).isSome && (context r).map (·.project) == (context replay).map (·.project) then
              current := replay
              let observed := (replay.getObjValAs? String "approvalDecision").toOption.getD
                ((replay.getObjValAs? String "ownerAcceptance").toOption.getD "unassessed")
              if ["verified", "invalid", "stale"].contains observed then
                validity := if observed == "verified" && context r != context replay then "stale" else observed
        let verifiedDecision := validity == "verified" && fieldIs current "signatureAuthenticity" "verified" &&
          fieldIs current "snapshotFreshness" "current"
        hasApproval := hasApproval || verifiedDecision
        let assessment := Json.mkObj [("historical", ← r.getObjVal? "ownerAcceptance"),
          ("currentValidity", toJson (if validity == "verified" &&
            !(verifiedDecision && fieldIs current "contractConformance" "verified") then "unassessed" else validity)),
          ("approvalDecision", toJson (if validity == "verified" && !verifiedDecision then "unassessed" else validity)),
          ("receipt", r),
          ("signatureAuthenticity", (current.getObjVal? "signatureAuthenticity").toOption.getD "unassessed"),
          ("snapshotFreshness", if validity == "stale" then "stale" else
            (current.getObjVal? "snapshotFreshness").toOption.getD "unassessed"),
          ("contractConformance", (current.getObjVal? "contractConformance").toOption.getD "unassessed")]
        items := items.push ("ownerApproval", assessment)
        unless verifiedDecision do
          items := items.push ("pendingOwner", assessment) |>.push ("pendingApproval", assessment)
    | _ => throw s!"Unsupported report schema {s}"
    if !items.isEmpty then
      sources := sources.push <| Json.mkObj [("source", toJson index), ("schema", toJson s),
        ("fingerprint", toJson (key r)), ("specification", toJson (context r)),
        ("freshness", toJson (replayState i))]
      let state := replayState i
      if ["stale", "incompatible"].contains state then
        let archive := if state == "stale" then "staleEvidence" else "incompatibleEvidence"
        items := items.filter (fun p => ["ownerApproval", "pendingOwner", "pendingApproval"].contains p.1) |>.push (archive, r)
    for (dimension, entry) in items do
      let prior ← rows.getObjValAs? (Array Json) dimension
      rows := rows.setObjVal! dimension <| .arr (prior.push <| Json.mkObj [("source", toJson index), ("evidence", entry)])
  if !hasApproval && !sources.isEmpty && (← rows.getObjValAs? (Array Json) "pendingApproval").isEmpty then
    rows := rows.setObjVal! "pendingApproval" (Json.arr #[Json.mkObj [("requirement", toJson id),
      ("status", "unassessed")]])
  return Json.mkObj [("schema", "elenxis.requirement.v1"), ("requirement", toJson id),
    ("dimensions", rows), ("sources", .arr sources)]

def view (id : String) (inputs : List Input) : Except String Json := do
  let mut groups : List (List Input) := []
  for i in inputs do
    if let some c := context i.report then
      if groups.any (fun g => (g.head?.bind fun j => context j.report) == some c) then
        groups := groups.map fun g =>
          if (g.head?.bind fun j => context j.report) == some c then g ++ [i] else g
        continue
    groups := groups ++ [[i]]
  let isolated ← groups.mapM fun g => do
    let ctx := g.head?.bind fun i => context i.report
    return (← singleView id g).setObjVal! "specification" (toJson ctx)
      |>.setObjVal! "provenance" (toJson (if ctx.isSome then "identified" else "unverifiable"))
  if let [one] := isolated then return one
  return (← singleView id []).setObjVal! "groups" (toJson isolated)
    |>.setObjVal! "provenance" (toJson (if inputs.isEmpty then "missing" else "isolated"))

end SpecTools.RequirementView
