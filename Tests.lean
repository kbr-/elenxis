-- SPDX-License-Identifier: Apache-2.0
import SpecTools

/-!
Tests of what meets the world: the live runner starting real processes. The pure core's properties
are theorems (`SpecTools.ModelProofs`).
-/

open SpecTools.Model

def ensure (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw <| IO.userError message

/-- On a shared machine, run each group and its nested process cases in the caller. -/
private def testTask (action : IO α) : IO (Task (Except IO.Error α)) := do
  if (← IO.getEnv "ELENXIS_SERIAL_TESTS") == some "1" then
    return Task.pure (← action.toBaseIO)
  IO.asTask action

open Lean in
def testSignedDecision : IO Unit := IO.FS.withTempDir fun dir => do
  let args := #["env", "lean", "examples/owners/salon-call/OwnerApproval.lean"]
  let snapshot ← IO.ofExcept <| Json.parse (← IO.Process.run { cmd := "lake", args })
  -- The same predicate changes meaning when its quantified type gains a constructor.
  let driver ← IO.FS.readFile "examples/owners/salon-call/OwnerApproval.lean"
  let variant := dir / "Domain.lean"
  let captureDomain (constructors : String) := do
    let source := driver.replace "def Reviewed.cutoff" ("inductive Ticket where\n" ++ constructors ++ "\ndef Reviewed.cutoff")
    IO.FS.writeFile variant (source.replace "noShows < Reviewed.cutoff" "noShows < Reviewed.cutoff ∧ Nonempty Ticket")
    IO.ofExcept <| Json.parse (← IO.Process.run { cmd := "lake", args := #["env", "lean", variant.toString] })
  let emptyDomain ← captureDomain ""
  let inhabitedDomain ← captureDomain "  | issued"
  ensure (emptyDomain != inhabitedDomain) "Owner snapshot missed a newly inhabitable contract domain"
  let key := (dir / "owner").toString
  let receipt := dir / "receipt.json"
  let _ ← IO.Process.run { cmd := "ssh-keygen", args := #["-q", "-t", "ed25519", "-N", "", "-f", key] }
  IO.FS.writeFile (dir / "allowed_signers") ("synthetic-owner " ++ (← IO.FS.readFile (key ++ ".pub")))
  for (packet, expected) in [(snapshot, "verified"),
      (snapshot.setObjVal! "prose" "Same revision, changed requirement.", "stale"),
      (snapshot.setObjVal! "subject" "Different subject", "rejected")] do
    let body := Json.mkObj [("version", 1), ("owner", "synthetic-owner"), ("decisionId", "test"),
      ("origin", "fixture"), ("synthetic", true), ("accepted", true), ("snapshot", packet)]
    IO.FS.writeFile receipt body.compress
    let _ ← IO.Process.run { cmd := "ssh-keygen", args := #["-Y", "sign", "-f", key,
      "-n", "elenxis-owner-approval-v1", receipt.toString] }
    let run ← IO.Process.output {
      cmd := "lake", args := args, env := #[("ELENXIS_OWNER_APPROVAL_DIR", some dir.toString)] }
    let output := run.stdout ++ run.stderr
    let receipts := (output.splitOn "\n").filterMap fun line =>
      (Json.parse line >>= (·.getObjValAs? String "ownerAcceptance")).toOption
    ensure ((run.exitCode == 0) == (expected == "verified")) output
    ensure (receipts == [if expected == "rejected" then "invalid" else expected]) output
    if expected == "verified" then
      let source ← IO.FS.readFile "examples/owners/salon-call/OwnerApproval.lean"
      for (before, after, contracts, success) in [
          ("noShows < 2", "noShows ≤ 2", "failed", false),
          ("check files bindings", "discard <| checkOwner (← capture files bindings)", "unassessed", true)] do
        let variant := dir / "OwnerCheck.lean"
        IO.FS.writeFile variant (source.replace before after)
        let checked ← IO.Process.output {
          cmd := "lake", args := #["env", "lean", variant.toString],
          env := #[("ELENXIS_OWNER_APPROVAL_DIR", some dir.toString)] }
        let log := checked.stdout ++ checked.stderr
        let reports := (log.splitOn "\n").filterMap fun line => (Json.parse line).toOption
        let [report] := reports.filter (fun r => (r.getObjValAs? String "schema").toOption == some "elenxis.owner.v1")
          | throw <| IO.userError log
        ensure ((checked.exitCode == 0) == success) log
        for (field, value) in [("signatureAuthenticity", "verified"), ("snapshotFreshness", "current"),
            ("contractConformance", contracts), ("ownerAcceptance", "partial")] do
          ensure ((report.getObjValAs? String field).toOption == some value) log
    IO.FS.removeFile (dir / "receipt.json.sig")

def scratch (name : String) : IO System.FilePath := do
  let dir := (← IO.FS.createTempDir) / name
  IO.FS.createDirAll dir
  return dir

/-- A process that exits is read back whole: status, output, the files it wrote. -/
def testFinishedProcess : IO Unit := do
  let dir ← scratch "finished"
  let inv : Invocation := {
    cmd := "sh"
    args := #["-c", "cat in.txt > out.txt; echo said; exit 3"]
    cwd := dir
    files := [("in.txt", "written first")] }
  match ← liveRunner inv ["out.txt", "absent.txt"] 10000 with
  | none => throw <| IO.userError "a quick process was reported as an overrun"
  | some ran =>
    ensure (ran.exitCode == 3) s!"exit status {ran.exitCode}, expected 3"
    ensure (ran.stdout == "said\n") s!"stdout {ran.stdout.quote}"
    ensure (ran.readBack == [("out.txt", "written first")])
      "the invocation's file was written before the run and the run's file read back, an absent one skipped"

/-- A process past its limit is killed and reported as an overrun, without waiting for it. -/
def testOverrun : IO Unit := do
  let dir ← scratch "overrun"
  let start ← IO.monoMsNow
  let result ← liveRunner { cmd := "sleep", args := #["30"], cwd := dir } [] 300
  let elapsed := (← IO.monoMsNow) - start
  ensure result.isNone "an overrun gives no result"
  ensure (elapsed < 5000) s!"the overrun was waited out for {elapsed} ms"

def testFullCodexPrompt : IO Unit := do
  let dir ← scratch "codex-stdin"
  let prompt := "".pushn 'x' 150912
  let question : Question := { prompt, schema := Lean.Json.null, timeoutMs := 10000 }
  let call := invocation ⟨.codex, "test-model", "test", none⟩ question dir
  ensure (call.args.back? == some "-" && !(call.args.contains prompt))
    "Codex receives the stdin marker with no prompt in argv"
  match ← liveRunner { call with cmd := "cat", args := #[] } [] 10000 with
  | some result =>
    ensure (result.exitCode == 0 && result.stdout == prompt)
      "the full prompt arrives unchanged and stdin closes"
  | none => throw <| IO.userError "child did not receive EOF on stdin"
  IO.FS.removeDirAll dir

open Lean in
def testDraftReview : IO Unit := IO.FS.withTempDir fun dir => do
  let capture := dir / "captured.json"
  let calls := dir / "calls"
  let reply := dir / "reply.json"
  let config := dir / "backend.json"
  let prose := dir / "requirements.txt"
  let inventory := dir / "inventory.json"
  let complete := dir / "complete.json"
  let invalid := dir / "invalid.json"
  let source (id clause : String) :=
    Json.mkObj [("id", toJson id), ("clause", toJson clause)]
  let row (source evidence : Json) := Json.mkObj [("source", source), ("evidence", evidence)]
  let strength := source "strength" "Zero strength uses the left image for both eyes."
  let mono := source "mono" "Mono uses identical eyes."
  let comfort := source "comfort" "Check optical fusion in the glasses."
  let contract (statement : String) :=
    Json.mkObj [("contract", Json.mkObj [("name", toJson "Geometry.mono"),
      ("statement", toJson statement)])]
  let external := Json.mkObj [("externalCheck", Json.mkObj [
    ("reason", toJson "Device optics"), ("acceptance", toJson "Wear the glasses and verify fusion.")])]
  let shared := contract "∀ left, render 0 left = (left, left)"
  IO.FS.writeFile inventory (toJson [strength, mono, comfort]).compress
  IO.FS.writeFile complete (toJson [row strength shared, row mono shared, row comfort external]).compress
  IO.FS.writeFile invalid (toJson [
    row (source "strength" "changed") (contract " "), row strength shared, row mono shared]).compress
  IO.FS.writeFile prose "Zero strength renders mono. Validate fusion on the device."
  let script := "printf 'invoked\\n' >> \"$1\" && cp \"$4\" \"$2\" && cat \"$3\""
  IO.FS.writeFile config (Json.mkObj [
    ("adapter", toJson "command"), ("command", toJson "sh"), ("model", toJson "local/review"),
    ("dataGoesTo", toJson "local"), ("args", toJson [
      "-c", script, "review-adapter", calls.toString, capture.toString, reply.toString])]).compress
  let run (draft : System.FilePath) := IO.Process.output {
    cmd := "lake", args := #["exe", "spec-tools", "draft-review", "configured", "default",
      prose.toString, inventory.toString, draft.toString],
    env := #[("SPEC_TOOLS_BACKEND", some config.toString)] }
  IO.FS.writeFile reply "{\"gaps\":[]}"
  let refused ← run invalid
  ensure (refused.exitCode == 1) (refused.stdout ++ refused.stderr)
  for diagnostic in ["Missing draft row: comfort", "Duplicate draft key: strength",
      "Unknown or changed source clause: strength", "Empty draft contract: strength"] do
    ensure ((refused.stderr.splitOn diagnostic).length > 1) refused.stderr
  ensure (!(← calls.pathExists)) "incomplete draft started the command adapter"
  let accepted ← run complete
  ensure (accepted.exitCode == 0 &&
    (accepted.stdout.splitOn "0 gaps, 0 proposals refused").length > 1)
      (accepted.stdout ++ accepted.stderr)
  ensure ((← IO.FS.readFile calls) == "invoked\n") "complete draft did not invoke the adapter once"
  let request ← IO.ofExcept (Json.parse (← IO.FS.readFile capture))
  let prompt ← IO.ofExcept (request.getObjValAs? String "prompt")
  ensure ((prompt.splitOn "render 0 left").length == 2 &&
    (prompt.splitOn "Geometry.mono, statement 0").length == 3 &&
    (prompt.splitOn "verify fusion").length > 1) "review request lost draft evidence"
  IO.FS.writeFile reply "{\"gaps\":[{\"kind\":\"too weak\",\"row\":\"strength, comfort\",\"why\":\"wrong key\"}]}"
  let badReply ← run complete
  ensure (badReply.exitCode == 1 && (badReply.stderr.splitOn "schema").length > 1)
    (badReply.stdout ++ badReply.stderr)
  IO.println "PASS: draft review CLI (refusal before spawn, file transport, invalid response)"

/-- Run the audit over a Lean file written for the case, in this project's environment. -/
def auditCase (dir : System.FilePath) (name body : String) : IO (UInt32 × String) := do
  let file := dir / s!"{name}.lean"
  IO.FS.writeFile file ("import SpecTools.Audit\nimport SpecTools.GapsRun\nopen SpecTools.Ledger\n" ++ body)
  let out ← IO.Process.output { cmd := "lake", args := #["env", "lean", file.toString] }
  return (out.exitCode, out.stdout ++ out.stderr)

def has (text needle : String) : Bool := (text.splitOn needle).length > 1

open Lean in
def testBenchmarkReview : IO Unit := IO.FS.withTempDir fun dir => do
  let bin := (← IO.currentDir) / ".lake/build/bin/spec-tools"
  let cases := dir / "cases.json"
  let key := dir / "key.json"
  let journal := dir / "journal.jsonl"
  let config := dir / "backend.json"
  let review := dir / "review.json"
  let fixture (id : String) (limit : Nat) := Json.mkObj [
    ("id", toJson id), ("family", "booking"), ("prose", toJson id),
    ("candidate", "Synthetic candidate"), ("rule", toJson (1 : Nat)),
    ("property", "cutoff"), ("referenceLimit", toJson (2 : Nat)), ("candidateLimit", toJson limit)]
  let keyRow (id kind : String) := Json.mkObj [("id", toJson id), ("key", Json.mkObj [
    ("version", toJson (1 : Nat)), ("plants", Json.arr (if kind.isEmpty then #[] else #[Json.mkObj [
      ("id", toJson (1 : Nat)), ("kind", toJson kind), ("property", "cutoff"),
      ("location", Json.mkObj [("rule", toJson (1 : Nat)), ("part", "main")])]]))])]
  IO.FS.writeFile cases (toJson [fixture "ALPHA" 4, fixture "BETA" 1, fixture "INTACT" 2]).compress
  IO.FS.writeFile key (toJson [
    keyRow "ALPHA" "too weak", keyRow "BETA" "extra", keyRow "INTACT" ""]).compress
  let script := "case \"$(cat request.json)\" in\n" ++
    "  *BETA*'Lean comparison'*) category=extra; observation=1 ;;\n" ++
    "  *BETA*) exit 42 ;;\n" ++
    "  *) category='too weak'; observation=2 ;;\n" ++
    "esac\n" ++
    "printf '{\"category\":\"%s\",\"rules\":[1],\"properties\":[\"cutoff\"],\"observations\":[%s],\"questions\":[],\"reason\":\"Synthetic control\"}\\n' \"$category\" \"$observation\""
  IO.FS.writeFile config (Json.mkObj [
    ("adapter", "command"), ("command", "sh"), ("model", "local/review"), ("dataGoesTo", "local"),
    ("args", toJson ["-c", script, "benchmark-review-control"])]).compress
  let run (args : Array String) := IO.Process.output {
    cmd := bin.toString
    args := args
    env := #[("SPEC_TOOLS_BACKEND", some config.toString), ("SPEC_TOOLS_HOST", none)] }
  let generated ← run #["benchmark", cases.toString, key.toString, journal.toString, "1000"]
  ensure (generated.exitCode == 1 && has generated.stdout "BETA: paired responses saved with failures")
    (generated.stdout ++ generated.stderr)
  let saved ← IO.FS.readFile journal
  let rows ← IO.ofExcept ((saved.splitOn "\n").filter (!·.isEmpty) |>.mapM Json.parse)
  let pairRows := rows.filter fun row => (row.getObjValAs? String "type").toOption == some "pair"
  let reviewPairs ← pairRows.mapM fun row => do
    let id ← IO.ofExcept (row.getObjValAs? String "id")
    let arms ← IO.ofExcept (row.getObjValAs? (List Json) "arms")
    let marks ← arms.mapM fun arm => do
      let label ← IO.ofExcept (arm.getObjValAs? String "arm")
      let response ← IO.ofExcept (arm.getObjVal? "response")
      let accepted := id == "ALPHA" || (id == "BETA" && label == "elenxis")
      return Json.mkObj [("arm", toJson label), ("response", response), ("accepted", toJson accepted)]
    return Json.mkObj [("id", toJson id), ("hasDefect", toJson (id != "INTACT")), ("arms", toJson marks)]
  let annotation := Json.mkObj [("version", toJson (1 : Nat)), ("reviewer", "Synthetic reviewer"),
    ("synthetic", toJson true), ("ownerMillis", toJson (37 : Nat)), ("pairs", toJson reviewPairs)]
  IO.FS.writeFile review annotation.compress
  let check := run #["benchmark-review", journal.toString, review.toString]
  let evaluated ← check
  ensure (evaluated.exitCode == 0) (evaluated.stdout ++ evaluated.stderr)
  let result ← IO.ofExcept (Json.parse evaluated.stdout)
  let scores ← IO.ofExcept (result.getObjValAs? (List Json) "arms")
  let ratio (a b : Nat) := Json.mkObj [("numerator", toJson a), ("denominator", toJson b)]
  for (arm, precision, expectedRecall) in [("baseline", ratio 1 2, ratio 1 2),
      ("elenxis", ratio 2 3, ratio 2 2)] do
    let some score := scores.find? (fun score => (score.getObjValAs? String "arm").toOption == some arm)
      | throw (IO.userError "missing arm metrics")
    ensure ((score.getObjVal? "precision").toOption == some precision &&
      (score.getObjVal? "recall").toOption == some expectedRecall) evaluated.stdout
  ensure ((result.getObjValAs? Nat "ownerMillis").toOption == some 37 &&
    (result.getObjValAs? String "humanCost").toOption == some "unknown") evaluated.stdout
  let some first := reviewPairs.head? | throw (IO.userError "benchmark wrote no pair")
  let firstArms ← IO.ofExcept (first.getObjValAs? (List Json) "arms")
  let changedArms := firstArms.map (·.setObjVal! "response" Json.null)
  let altered := first.setObjVal! "arms" (toJson changedArms)
  IO.FS.writeFile review (annotation.setObjVal! "pairs" (toJson (altered :: reviewPairs.drop 1))).compress
  let refused ← check
  ensure (refused.exitCode == 2 && has refused.stderr "Review response differs") refused.stderr
  IO.FS.writeFile review annotation.compress
  let some summary := rows.getLast? | throw (IO.userError "benchmark wrote no summary")
  let summaryArms ← IO.ofExcept (summary.getObjValAs? (List Json) "arms")
  let missing := summary.setObjVal! "arms" (toJson (summaryArms.map
    (·.setObjVal! "notAttempted" (toJson (1 : Nat)))))
  IO.FS.writeFile journal ("\n".intercalate ((rows.dropLast ++ [missing]).map Json.compress) ++ "\n")
  let partialResult ← check
  ensure (partialResult.exitCode == 0 && has partialResult.stdout "\"precision\":\"unknown\"" &&
    has partialResult.stdout "\"recall\":\"unknown\"") (partialResult.stdout ++ partialResult.stderr)
  let legacyArms ← summaryArms.mapM fun arm => do
    let kind ← IO.ofExcept (arm.getObjVal? "arm")
    return Json.mkObj [("arm", kind)]
  let legacy := summary.setObjVal! "arms" (toJson legacyArms)
  IO.FS.writeFile journal ("\n".intercalate ((rows.dropLast ++ [legacy]).map Json.compress) ++ "\n")
  let legacyResult ← check
  ensure (legacyResult.exitCode == 0 && has legacyResult.stdout "\"unattemptedPairs\":\"unknown\"" &&
    has legacyResult.stdout "\"recall\":\"unknown\"") (legacyResult.stdout ++ legacyResult.stderr)
  IO.println evaluated.stdout
  IO.println "PASS: benchmark review CLI (false alarm, failed call, stale review, partial and legacy journals)"

open Lean in
/-- Exercise the fixture refusal and resume through the compiled CLI and real child processes. -/
def testEffectProtocol : IO Unit := IO.FS.withTempDir fun dir => do
  let bin := (← IO.currentDir) / ".lake/build/bin/spec-tools"
  let config := dir / "backend.json"
  let calls := dir / "calls"
  let fail := dir / "fail"
  let receipt := dir / "receipt.json"
  let batch := dir / "batch"
  let script := "printf 'attempt\\n' >> \"$1\"; if test -e \"$2\"; then exit 42; fi; " ++
    "printf '%s\\n' '{\"findings\":[]}'"
  IO.FS.writeFile config (Json.mkObj [
    ("adapter", toJson "command"), ("command", toJson "sh"), ("model", toJson "local/effects"),
    ("dataGoesTo", toJson "local"), ("args", toJson [
      "-c", script, "effect-adapter", calls.toString, fail.toString])]).compress
  let run (args : Array String) (cwd : Option System.FilePath := none) :=
    IO.Process.output {
      cmd := bin.toString, args, cwd,
      env := #[("SPEC_TOOLS_BACKEND", some config.toString), ("SPEC_TOOLS_HOST", none)] }
  let generated ← run #["synthetic", "gvariants", "11", "1", "1", "1", batch.toString]
  ensure (generated.exitCode == 0) (generated.stdout ++ generated.stderr)
  let denied ← run #["fixture-check", "gaps", receipt.toString] (some (batch / "v0"))
  ensure (denied.exitCode == 2 && !(← receipt.pathExists) &&
    !(← (batch / "v0" / "check-events.jsonl").pathExists) && !(← calls.pathExists))
    "disallowed fixture check left effects"
  let execute := run #["synthetic", "run", batch.toString, "default", "default", "baseline"]
  let journal := batch / "results-baseline.jsonl"
  IO.FS.writeFile fail ""
  let failed ← execute
  let failedJournal ← IO.FS.readFile journal
  ensure (failed.exitCode == 1 && has failed.stdout "failed" && has failedJournal "\"error\"" &&
    (← IO.FS.readFile calls) == "attempt\n") (failed.stdout ++ failed.stderr ++ failedJournal)
  IO.FS.removeFile fail
  let repeated ← execute
  let repeatedJournal ← IO.FS.readFile journal
  ensure (repeated.exitCode == 0 && has repeated.stdout "retrying a recorded failure" &&
    repeatedJournal.startsWith failedJournal && has repeatedJournal "\"findings\": []" &&
    (← IO.FS.readFile calls) == "attempt\nattempt\n") (repeated.stdout ++ repeated.stderr ++ repeatedJournal)
  let reused ← execute
  ensure (reused.exitCode == 0 && has reused.stdout "0 runs left" &&
    (← IO.FS.readFile journal) == repeatedJournal && (← IO.FS.readFile calls) == "attempt\nattempt\n")
    (reused.stdout ++ reused.stderr)
  IO.FS.writeFile journal (repeatedJournal ++ "{\n")
  let corrupt ← execute
  ensure (corrupt.exitCode != 0 && has corrupt.stderr "Invalid saved result" &&
    (← IO.FS.readFile calls) == "attempt\nattempt\n") (corrupt.stdout ++ corrupt.stderr)
  let success := (repeatedJournal.splitOn "\n").filter (!·.trimAscii.isEmpty) |>.getLast!
  IO.FS.writeFile journal (repeatedJournal ++ success ++ "\n")
  let duplicate ← execute
  let actualCalls := (← IO.FS.readFile calls).splitOn "\n" |>.filter (!·.isEmpty)
  ensure (duplicate.exitCode != 0 && has duplicate.stderr "Duplicate success" &&
    actualCalls == ["attempt", "attempt"]) (duplicate.stdout ++ duplicate.stderr)
  IO.println s!"effect exits: denied {denied.exitCode}, failed {failed.exitCode}, retry {repeated.exitCode}, reuse {reused.exitCode}, corrupt {corrupt.exitCode}, duplicate {duplicate.exitCode}; adapter starts {actualCalls.length}"
  IO.println "PASS: effect protocol CLI (refusal, recorded failure, retry, reuse, corrupt journal)"

open Lean in
/-- A saved retry contributes both usage receipts and needs exactly one success per keyed arm. -/
def testPairedJournals : IO Unit := IO.FS.withTempDir fun dir => do
  let key := dir / "key.jsonl"
  let tools := dir / "results-tools.jsonl"
  let confirmed := dir / "results-confirmed.jsonl"
  let keyRow (variant : Nat) :=
    (Json.mkObj [("variant", toJson variant), ("plants", Json.arr #[])]).compress ++ "\n"
  let attempt (arm : String) (agentCalls toolCalls : Nat) (outcome : String × Json) :=
    (Json.mkObj [("variant", toJson (0 : Nat)), ("arm", toJson arm),
      ("usage", SpecTools.Usage.asJson { calls := agentCalls }),
      ("tools_usage", SpecTools.Usage.asJson { calls := toolCalls }), outcome]).compress ++ "\n"
  let success := ("findings", Json.arr #[])
  let failed := attempt "tools" 2 3 ("error", Json.str "exit 1")
  let completed := attempt "tools" 5 7 success
  let run := IO.Process.output {
    cmd := "lake", args := #["exe", "spec-tools", "synthetic", "compare", dir.toString] }
  IO.FS.writeFile key (keyRow 0)
  IO.FS.writeFile confirmed (attempt "confirmed" 11 13 success)
  IO.FS.writeFile tools (failed ++ completed)
  let accepted ← run
  ensure (accepted.exitCode == 0 && has accepted.stdout
    "1 paired variants, 1 controls, 0 lost hits, 0 confirmed control alarms, acceptance met")
    (accepted.stdout ++ accepted.stderr)
  for (calls, label) in [(7, "tools agent attempts"), (10, "tools checks across attempts"),
      (11, "confirmed agent attempts"), (13, "confirmed checks across attempts")] do
    ensure ((accepted.stdout.splitOn "\n").any fun line =>
      line.startsWith s!"usage: {calls} calls;" && has line label) accepted.stdout
  for (rows, error) in [("", "Missing successful result for v0 tools"),
      (failed, "Missing successful result for v0 tools"),
      (completed ++ completed, "Duplicate success for v0 tools")] do
    IO.FS.writeFile tools rows
    let refused ← run
    ensure (refused.exitCode == 2 && has refused.stderr error && !has refused.stdout "acceptance")
      (refused.stdout ++ refused.stderr)
  IO.FS.writeFile tools completed
  IO.FS.writeFile key (keyRow 1 ++ keyRow 0)
  let reordered ← run
  ensure (reordered.exitCode == 2 &&
    has reordered.stderr "The key needs variant IDs in order starting at zero" &&
    !has reordered.stdout "acceptance") (reordered.stdout ++ reordered.stderr)
  IO.println "PASS: paired journal CLI (retry usage, missing and duplicate results, key order)"

def testToolchain : IO Unit := do
  for fixture in ["FiniteScope", "AdversarialAdmission"] do
    let result ← IO.Process.output {
      cmd := "lake", args := #["env", "lean", s!"integration/{fixture}.lean"] }
    ensure (result.exitCode == 0) (result.stdout ++ result.stderr)
  let rejection ← IO.Process.output {
    cmd := "lake", args := #["env", "lean", "integration/RejectedClaim.lean"] }
  let messages := rejection.stdout ++ rejection.stderr
  ensure (rejection.exitCode != 0 && has messages "no cheapest-wrong-model refutation supplied" &&
    !has messages "A refused declaration must not elaborate its body") messages
  IO.println "PASS: Lean toolchain (scope extraction, admission, refusal before body elaboration)"

def testApprovedContracts : IO Unit := do
  let dir ← scratch "approved-contracts"
  let baseline := "def Approved.mono (n : Nat) : Prop := n = 0\n"
  let check := "#eval SpecTools.Audit.checkApprovedContracts [⟨`Spec.mono, `Approved.mono⟩]\n"
  let (okCode, ok) ← auditCase dir "Match" (baseline ++
    "def Spec.mono (value : Nat) : Prop := value = 0\n" ++ check)
  ensure (okCode == 0 && has ok "1 specification declarations match") ok
  let (changedCode, changed) ← auditCase dir "Changed" (baseline ++
    "def Spec.mono (value : Nat) : Prop := value = 1\n" ++ check)
  ensure (changedCode != 0 && has changed "differs from approved contract") changed
  let (missingCode, missing) ← auditCase dir "Missing" (baseline ++ check)
  ensure (missingCode != 0 && has missing "missing requirement definition") missing
  let (selfCode, self) ← auditCase dir "Self" (baseline ++
    "#eval SpecTools.Audit.checkApprovedContracts [⟨`Approved.mono, `Approved.mono⟩]\n")
  ensure (selfCode != 0 && has self "baseline must be a separate declaration") self
  let draft := "open SpecTools.Gaps\n" ++
    "def reviewed : List DraftRow := [⟨⟨\"c1\", \"first\"⟩, .contract `Spec.mono \"first\"⟩, " ++
    "⟨⟨\"c2\", \"second\"⟩, .contract `Spec.stereo \"second\"⟩]\n"
  let (completeCode, complete) ← auditCase dir "CompleteBinding" (draft ++ baseline ++
    "def Spec.mono (n : Nat) : Prop := n = 0\n" ++
    "def Approved.stereo (n : Nat) : Prop := n = 1\n" ++
    "def Spec.stereo (n : Nat) : Prop := n = 1\n" ++
    "#eval checkDraftContracts reviewed [⟨`Spec.mono, `Approved.mono⟩, " ++
    "⟨`Spec.stereo, `Approved.stereo⟩]\n")
  ensure (completeCode == 0 && has complete "2 specification declarations match") complete
  let (bindingCode, binding) ← auditCase dir "Binding" (draft ++
    "#eval checkDraftContracts reviewed [⟨`Spec.mono, `Approved.mono⟩, " ++
    "⟨`Spec.mono, `Approved.mono⟩, ⟨`Spec.extra, `Approved.extra⟩]\n")
  ensure (bindingCode != 0 && has binding "Missing final contract binding: Spec.stereo" &&
    has binding "Duplicate final contract binding: Spec.mono" &&
    has binding "Unreviewed final contract binding: Spec.extra") binding
  let theoremDraft := "open SpecTools.Gaps\n" ++
    "def reviewedTheorem : List DraftRow := [⟨⟨\"theorem\", \"one law\"⟩, " ++
    ".contract `Spec.law \"one law\"⟩]\n"
  let theoremBaseline := "def Approved.law : Prop := ∀ n : Nat, n = n\n"
  let theoremActual := "theorem Spec.law (n : Nat) : n = n := rfl\n"
  let theoremCheck := "#eval checkDraftContracts reviewedTheorem [⟨`Spec.law, `Approved.law⟩]\n"
  let (theoremCode, theoremOutput) ← auditCase dir "TheoremMatch"
    (theoremDraft ++ theoremBaseline ++ theoremActual ++ theoremCheck)
  ensure (theoremCode == 0 && has theoremOutput "1 specification declarations match") theoremOutput
  let (theoremChangedCode, theoremChanged) ← auditCase dir "TheoremChanged"
    (theoremDraft ++ "def Approved.law : Prop := ∀ n : Nat, n = 0\n" ++
      theoremActual ++ theoremCheck)
  ensure (theoremChangedCode != 0 && has theoremChanged "differs from approved contract") theoremChanged
  let (theoremParameterCode, theoremParameter) ← auditCase dir "TheoremParameter"
    (theoremDraft ++ "def Approved.law (n : Nat) : Prop := n = n\n" ++
      theoremActual ++ theoremCheck)
  ensure (theoremParameterCode != 0 && has theoremParameter "theorem baseline must be a nullary Prop")
    theoremParameter
  IO.FS.removeDirAll dir
  IO.println "PASS: approved contracts (definitions, theorem statements, changed and parameterized baselines)"

/-- The audit reads the environment: missing names, unclaimed theorems, axioms, hypotheses without
witnesses, and the digests that skip unchanged rows. -/
def testAudit : IO Unit := do
  let dir ← IO.FS.createTempDir
  let digest := dir / "digests.txt"
  let base := "theorem plain : 1 + 1 = 2 := rfl\n\
    theorem guarded (n : Nat) (h : 0 < n) : n ≠ 0 := by omega\n\
    theorem witness : ∃ n : Nat, ∃ _h : 0 < n, True := ⟨1, by decide, trivial⟩\n"
  let rows (clause : String) := s!"#eval SpecTools.Audit.run [
    \{ id := \"r1\", clause := \"{clause}\", theorems := [``plain] },
    \{ id := \"r2\", clause := \"guarded\", theorems := [``guarded],
      evidence := [⟨``guarded, ``witness, .inhabited⟩] }]
    `AuditCase (digestFile := some \"{digest}\")\n"
  -- The cases reading no digests run beside the three that share the digest file, in order.
  let missing ← testTask <| auditCase dir "missing" (base ++ "#eval SpecTools.Audit.run [
    { id := \"r1\", clause := \"c\", theorems := [`nonexistent, ``plain, ``guarded], witnesses := [``witness] }] `AuditCase\n")
  let unclaimedCase ← testTask <| auditCase dir "unclaimed" (base ++ "#eval SpecTools.Audit.run [
    { id := \"r1\", clause := \"c\", theorems := [``plain] }] `AuditCase\n")
  let axiomCase ← testTask <| auditCase dir "axiom" ("axiom myAxiom : 1 = 1\ntheorem leans : 1 = 1 := myAxiom\n\
    #eval SpecTools.Audit.run [{ id := \"r1\", clause := \"c\", theorems := [``leans] }] `AuditCase\n")
  let vacuous ← testTask <| auditCase dir "vacuous" ("theorem guarded (n : Nat) (h : 0 < n) : n ≠ 0 := by omega\n\
    #eval SpecTools.Audit.run [{ id := \"r1\", clause := \"c\", theorems := [``guarded] }] `AuditCase\n")
  let (code, out) ← auditCase dir "pass" (base ++ rows "one plus one")
  ensure (code == 0 && has out "proved: r1" && has out "proved: r2" &&
      has out "2 rows: 2 proved, 0 conditional, 0 unknown nonvacuity, 0 inconsistent premises, 0 not stated (2 judged)")
    s!"a complete ledger passes, both rows proved:\n{out}"
  let (code, out) ← auditCase dir "again" (base ++ rows "one plus one")
  ensure (code == 0 && has out "unchanged: r1" && has out "(0 judged)")
    s!"a second run with nothing changed judges no row:\n{out}"
  let (code, out) ← auditCase dir "changed" (base ++ rows "one and one")
  ensure (code == 0 && has out "unchanged: r2" && has out "proved: r1" && has out "(1 judged)")
    s!"a changed clause re-judges that row alone:\n{out}"
  let (code, out) ← IO.ofExcept missing.get
  ensure (code != 0 && has out "names nonexistent, which is no theorem")
    s!"a row naming no theorem fails the audit:\n{out}"
  let (code, out) ← IO.ofExcept unclaimedCase.get
  ensure (code != 0 && has out "no row claims theorem guarded")
    s!"a written theorem no row claims fails the audit:\n{out}"
  let (code, out) ← IO.ofExcept axiomCase.get
  ensure (code == 0 && has out "conditional: r1" && has out "axioms: [myAxiom]")
    s!"an axiom outside the accepted three makes the row conditional:\n{out}"
  let (code, out) ← IO.ofExcept vacuous.get
  ensure (code == 0 && has out "unknown nonvacuity: r1")
    s!"hypotheses without a witness are reported:\n{out}"
  let (code, out) ← auditCase dir "typed" (base ++
    "theorem impossible (h : False) : (1 : Nat) = 2 := False.elim h\n\
    theorem irrelevant : True := True.intro\n\
    theorem disjoint : ¬ (∃ _h : False, True) := fun ⟨h, _⟩ => h\n\
    axiom assumption : ∃ n : Nat, ∃ _h : 0 < n, True\n\
    theorem unchecked : ∃ n : Nat, ∃ _h : 0 < n, True := assumption\n\
    #eval SpecTools.Audit.run [
    { id := \"ordinary\", clause := \"plain\", theorems := [``plain] },
    { id := \"legacy\", clause := \"impossible\", theorems := [``impossible],
      witnesses := [``irrelevant] },
    { id := \"wrong-type\", clause := \"impossible\", theorems := [``impossible],
      evidence := [⟨``impossible, ``irrelevant, .inhabited⟩] },
    { id := \"negative\", clause := \"impossible\", theorems := [``impossible],
      evidence := [⟨``impossible, ``disjoint, .inconsistent⟩] },
    { id := \"dependent\", clause := \"guarded\", theorems := [``guarded],
      evidence := [⟨``guarded, ``witness, .inhabited⟩] },
    { id := \"no-binding\", clause := \"guarded\", theorems := [``guarded] },
    { id := \"untrusted\", clause := \"guarded\", theorems := [``guarded],
      evidence := [⟨``guarded, ``unchecked, .inhabited⟩] },
    { id := \"two-theorems\", clause := \"two domains\", theorems := [``guarded, ``impossible],
      evidence := [⟨``guarded, ``witness, .inhabited⟩] }] `AuditCase\n")
  ensure (code == 0 && has out "unknown nonvacuity: legacy:" &&
    has out "unknown nonvacuity: wrong-type:" && has out "inconsistent premises: negative:" &&
    has out "proved: dependent:" && has out "unknown nonvacuity: no-binding:" &&
    has out "unknown nonvacuity: untrusted:" && has out "unknown nonvacuity: two-theorems:")
    s!"the real Lean audit checks exact, row-local and trusted evidence:\n{out}"

def testRequirementAudits : IO Unit := IO.FS.withTempDir fun dir => do
  let cases : List (String × String × Bool × List String) := [
    ("Requirement", "def obligation (n : Nat) : Prop := n + 0 = n\n\
      #eval SpecTools.Audit.run [{ id := \"r\", clause := \"identity\", theorems := [``obligation] }] \
      `Requirement (requirements := true)\n", true, ["specified (unproved): r", "n + 0 = n"]),
    ("ProofOnly", "def obligation : Prop := True\n\
      #eval SpecTools.Audit.run [{ id := \"r\", clause := \"identity\", theorems := [``obligation] }] \
      `ProofOnly\n", false, ["which is no theorem"]),
    ("WrongType", "def notAProperty : Nat := 4\n\
      #eval SpecTools.Audit.run [{ id := \"r\", clause := \"identity\", theorems := [``notAProperty] }] \
      `WrongType (requirements := true)\n", false, ["not a proposition"]),
    ("MissingRequirement", "#eval SpecTools.Audit.run \
      [{ id := \"r\", clause := \"identity\", theorems := [`absent] }] \
      `MissingRequirement (requirements := true)\n", false, ["names absent"]),
    ("EmptyRequirements", "#eval SpecTools.Model.liveCallsForbidden.set true\n\
      #eval SpecTools.Gaps.run [] \"\" \
      { harness := .codex, model := \"must-not-run\", dataGoesTo := \"forbidden\" } (requirements := true)\n",
      false, ["specification ledger is empty"]),
    ("UntrustedRequirement", "axiom untrusted : Prop\ndef obligation : Prop := untrusted\n\
      #eval SpecTools.Audit.run [{ id := \"r\", clause := \"identity\", theorems := [``obligation] }] \
      `UntrustedRequirement (requirements := true)\n", false, ["conditional"]),
    ("OpaqueRequirement", "opaque obligation : Prop := True\n\
      #eval SpecTools.Audit.run [{ id := \"r\", clause := \"identity\", theorems := [``obligation] }] \
      `OpaqueRequirement (requirements := true)\n", false, ["safe requirement body"]),
    ("UnsafeRequirement", "unsafe def obligation : Prop := True\n\
      #eval SpecTools.Audit.run [{ id := \"r\", clause := \"identity\", theorems := [``obligation] }] \
      `UnsafeRequirement (requirements := true)\n", false, ["safe requirement body"]),
    ("MultipleInvalidRequirements", "def notAProperty : Nat := 4\n\
      #eval SpecTools.Audit.run [{ id := \"r\", clause := \"identity\", \
      theorems := [`absent, ``notAProperty] }] `MultipleInvalidRequirements (requirements := true)\n",
      false, ["names absent", "notAProperty is not a proposition"]),
    ("UnprovedWitness", "theorem guarded (h : False) : False := h\ndef witness : Prop := False\n\
      #eval SpecTools.Audit.run [{ id := \"r\", clause := \"identity\", \
      theorems := [``guarded], witnesses := [``witness] }] `UnprovedWitness (requirements := true)\n",
      false, ["witness witness is not proved"])]
  let running ← cases.mapM fun (name, body, passes, messages) => do
    let task ← testTask (auditCase dir name body)
    return (name, passes, messages, task)
  for (name, passes, messages, task) in running do
    let (code, output) ← IO.ofExcept task.get
    ensure ((code == 0) == passes && messages.all (has output)) s!"{name}: {output}"
  IO.println "PASS: requirement audit (unproved, proof-only, wrong type, missing, empty, untrusted, opaque, unsafe, all findings, witness)"

/-- Real process boundary: literal prompts survive the request file, and malformed/schema-breaking
responses and nonzero exits cannot become successful answers. No model or provider is contacted. -/
def testCommandAdapter : IO Unit := do
  let dir ← IO.FS.createTempDir
  let backend : Backend := { harness := .command "cat" [], model := "local/model", dataGoesTo := "local" }
  let schema := Lean.Json.mkObj [("type", "object")]
  for prompt in ["", "Zażółć\n\"quotes\" $(literal) \\ path"] do
    let question : Question := { prompt, schema, timeoutMs := 10000 }
    match ← ask liveRunner [backend] backend question dir with
    | .error failure => throw (IO.userError failure.describe)
    | .ok outcome =>
      ensure ((outcome.answer.getObjValAs? String "prompt").toOption == some prompt) "prompt changed in transport"
      ensure ((outcome.answer.getObjValAs? String "model").toOption == some "local/model") "configured model lost"
      ensure ((outcome.answer.getObjValAs? String "mode").toOption == some "question") "wrong adapter mode"
      ensure (outcome.answer.getObjVal? "effort").toOption.isNone "an effort sent though none was configured"
    let effortful := { backend with effort := some "medium" }
    match ← ask liveRunner [effortful] effortful question dir with
    | .error failure => throw (IO.userError failure.describe)
    | .ok outcome =>
      ensure ((outcome.answer.getObjValAs? String "effort").toOption == some "medium")
        "configured effort lost in transport"
    let invalid : Question := { question with schema := Lean.Json.mkObj [("type", "string")] }
    let rejected ← ask liveRunner [backend] backend invalid dir
    ensure rejected.toOption.isNone "schema-breaking process output accepted"
  for (executable, arguments) in [("printf", ["not json"]), ("false", [])] do
    let broken := { backend with harness := .command executable arguments }
    ensure (← ask liveRunner [broken] broken { prompt := "", schema, timeoutMs := 10000 } dir).toOption.isNone
      "failed adapter accepted"
  let config := dir / "backend.json"
  let selected ← IO.Process.output {
    cmd := "lake"
    args := #["env", "lean", "integration/BackendConfig.lean"]
    env := #[("SPEC_TOOLS_BACKEND", some config.toString)] }
  ensure (selected.exitCode == 0) s!"configured selection: {selected.stdout}{selected.stderr}"
  IO.FS.removeDirAll dir
  IO.println "PASS: configurable command adapter (transport, schema, malformed output, exit, configuration)"

open SpecTools.Usage in
/-- Usage from a command adapter's `usage.json` reaches the Gaps output, journal and trace. -/
def testUsage : IO Unit := do
  -- A command adapter with and without `usage.json`.
  let dir ← IO.FS.createTempDir
  let schema := Lean.Json.mkObj [("type", "object")]
  let script := "printf '{\"input\":7,\"output\":3,\"listPriceUsd\":0.5}' > usage.json; cat \"$1\""
  let reporting : Backend :=
    { harness := Harness.command "sh" ["-c", script, "adapter"], model := "local/model", dataGoesTo := "local" }
  let (r, used) ← askWithUsage liveRunner [reporting] reporting { prompt := "p", schema, timeoutMs := 10000 } dir
  ensure r.toOption.isSome "the reporting adapter's answer was refused"
  ensure (used.input == .of (some 7) && used.output == .of (some 3) && used.cacheWrite == .of none &&
    used.listPriceNano == .of (some 500000000)) s!"usage.json read wrong: {repr used}"
  let silent : Backend := { harness := .command "cat" [], model := "local/model", dataGoesTo := "local" }
  let dir2 ← IO.FS.createTempDir
  let (_, quiet) ← askWithUsage liveRunner [silent] silent { prompt := "p", schema, timeoutMs := 10000 } dir2
  ensure (quiet.input == .of none && quiet.output == .of none && quiet.calls == 1)
    s!"an adapter writing no usage.json reported counts: {repr quiet}"
  ensure (has (line quiet "x") "input unknown (1 unreported)") s!"an unknown count printed as known: {line quiet "x"}"
  -- `gaps` prints the usage line, records it where SPEC_TOOLS_USAGE says, and traces when asked.
  let gapsFile (name script : String) : IO System.FilePath := do
    let file := dir / s!"{name}.lean"
    IO.FS.writeFile file ("import SpecTools.GapsRun\n#eval SpecTools.Gaps.run [] \"prose\" " ++
      "{ harness := .command \"sh\" [\"-c\", \"" ++ script ++ "\", \"adapter\"], model := \"m\", " ++
      "dataGoesTo := \"local\" }\n")
    return file
  let answering := "touch " ++ (dir / "ran").toString ++ "; printf '{\\\"input\\\":7,\\\"output\\\":3}' > usage.json; printf '{\\\"gaps\\\":[]}'"
  let file ← gapsFile "GapsUsage" answering
  let usageRecord := dir / "usage.jsonl"
  let traceDir := dir / "trace"
  let out ← IO.Process.output {
    cmd := "lake"
    args := #["env", "lean", file.toString]
    env := #[("SPEC_TOOLS_USAGE", some usageRecord.toString), ("SPEC_TOOLS_TRACE", some traceDir.toString)] }
  let text := out.stdout ++ out.stderr
  ensure (out.exitCode == 0 && has text "usage: 1 calls; tokens input 7" && has text "output 3")
    s!"gaps printed no usage line: {text}"
  ensure ((← readRecorded usageRecord).input == .of (some 7)) "gaps recorded no usage in SPEC_TOOLS_USAGE"
  let unreportedFile ← gapsFile "GapsUnreportedUsage" "printf '{\\\"gaps\\\":[]}'"
  let unreportedRecord := dir / "unreported.jsonl"
  let unreported ← IO.Process.output {
    cmd := "lake"
    args := #["env", "lean", unreportedFile.toString]
    env := #[("SPEC_TOOLS_USAGE", some unreportedRecord.toString), ("SPEC_TOOLS_TRACE", none)] }
  ensure (unreported.exitCode == 0 && has unreported.stdout "input unknown (1 unreported)")
    s!"gaps did not report the unreported call: {unreported.stdout}{unreported.stderr}"
  let unreportedUsage ← readRecorded unreportedRecord
  ensure (unreportedUsage.calls == 1 && unreportedUsage.input == .of none &&
    unreportedUsage.output == .of none) s!"gaps recorded incorrect missing usage: {repr unreportedUsage}"
  let traces := (← traceDir.readDir).map (·.path)
  ensure (traces.size == 1) s!"one trace file expected, found {traces.size}"
  let traced ← IO.FS.readFile traces[0]!
  ensure (((traced.splitOn "\n").filter (· ≠ "")).length == 1 && has traced "\"prompt\"" &&
    has traced "\"usage\"" && has traced "\"answer\"") s!"the trace line lacks its parts: {traced}"
  -- A trace directory that can't be written fails before the adapter runs.
  IO.FS.removeFile (dir / "ran")
  let blocked ← IO.Process.output {
    cmd := "lake"
    args := #["env", "lean", file.toString]
    env := #[("SPEC_TOOLS_TRACE", some "/proc/spec-tools-trace")] }
  ensure (!(← (dir / "ran").pathExists)) "the adapter ran though the trace couldn't be written"
  ensure (has (blocked.stdout ++ blocked.stderr) "error") "an unwritable trace gave no error"
  -- Without SPEC_TOOLS_TRACE nothing is traced: the trace directory keeps its one file, one line.
  let plain ← IO.Process.output { cmd := "lake", args := #["env", "lean", file.toString] }
  ensure (plain.exitCode == 0 && (← (dir / "ran").pathExists)) "the untraced run didn't run"
  ensure ((← traceDir.readDir).size == 1 && (← IO.FS.readFile traces[0]!) == traced)
    "a trace written though none was asked for"
  let parallelFile := dir / "ParallelGaps.lean"
  IO.FS.writeFile parallelFile ("import SpecTools.GapsRun\n" ++
    "#eval SpecTools.Gaps.run [] (String.ofList (List.replicate 100003 'a')) " ++
    "{ harness := .command \"sh\" [\"-c\", \"printf '{\\\"gaps\\\":[]}'\"], model := \"m\", " ++
    "dataGoesTo := \"local\" }\n")
  let parallelTrace := dir / "parallel-trace"
  let parallel ← IO.Process.output {
    cmd := "lake", args := #["env", "lean", parallelFile.toString]
    env := #[("SPEC_TOOLS_TRACE", some parallelTrace.toString),
      ("SPEC_TOOLS_GAP_READINGS", some "8")] }
  ensure (parallel.exitCode == 0) s!"parallel gaps failed: {parallel.stdout}{parallel.stderr}"
  let #[traceFile] ← parallelTrace.readDir |
    throw (IO.userError "parallel readings did not share one process trace")
  let lines := ((← IO.FS.readFile traceFile.path).splitOn "\n").filter (!·.isEmpty)
  let records ← IO.ofExcept (lines.mapM Lean.Json.parse)
  let prompts ← IO.ofExcept (records.mapM (·.getObjValAs? String "prompt"))
  let expectedPrompt := String.ofList (List.replicate 100003 'a')
  ensure (prompts.length == 8 && prompts.all (fun prompt => has prompt expectedPrompt))
    "parallel gap traces lost or mixed records"
  IO.FS.removeDirAll dir
  IO.FS.removeDirAll dir2
  IO.println "PASS: usage (adapter file, unreported, gaps line, record, trace)"

open SpecTools.Prose SpecTools.Generated in
/-- The person-prose writer's loop with a scripted model: a kept document, a rewrite, a variant left
out, a failed call. Each extraction answer is taken from a queue, each writer call from another. -/
def testProse : IO Unit := do
  let rules : List Rule := [⟨0, "deliver", ["requests", "loans"], 15, none⟩,
    ⟨1, "pay", ["fines"], 3, some "staff"⟩]
  let shown := [(0, Presentation.exampleOnly), (1, Presentation.definedTerm)]
  let answer (r : Rule) := Lean.Json.mkObj [("kind", Lean.Json.str r.kind),
    ("measures", Lean.Json.arr (r.measures.reverse.map Lean.Json.str).toArray),
    ("bound", Lean.toJson r.bound), ("exempt", Lean.Json.str (r.flag.getD "none"))]
  let exact := (Lean.Json.mkObj [("rules", Lean.Json.arr (rules.map answer).toArray)]).compress
  let wrong := (Lean.Json.mkObj [("rules", Lean.Json.arr #[answer rules[0]!,
    answer { rules[1]! with flag := none }])]).compress
  let run (attempts : List (Option String × List String)) : IO (Writing × Nat × String) :=
    IO.FS.withTempDir fun dir => do
      let input := dir / "responses"
      let workspace := dir / "workspace"
      let calls := dir / "calls"
      for ((writer, readers), index) in attempts.zipIdx do
        let replies := input / s!"writing{index + 1}"
        IO.FS.createDirAll replies
        if let some reply := writer then
          IO.FS.writeFile (replies / "write") reply
        for (reply, reader) in readers.zipIdx do
          IO.FS.writeFile (replies / s!"extract{reader + 1}") reply
      let script := "stage=${PWD##*/}; parent=${PWD%/*}; " ++
        "printf '%s\\n' \"$stage\" >> \"$2\" && cat \"$1/${parent##*/}/$stage\""
      let backend : Backend :=
        ⟨.command "sh" ["-c", script, "prose-adapter", input.toString, calls.toString],
          "local/prose", "local", none⟩
      let result ← writeFaithful liveRunner [backend] backend rules shown workspace 10000
      let request ← IO.ofExcept (Lean.Json.parse
        (← IO.FS.readFile (workspace / "writing1" / "write" / "request.json")))
      let prompt ← IO.ofExcept (request.getObjValAs? String "prompt")
      let launched ← IO.FS.lines calls
      return (result, launched.size, prompt)
  let doc := some "{\"document\":\"Our desk rules.\"}"
  let (kept, calls, deliveredPrompt) ← run [(doc, [exact, exact])]
  ensure (kept.document == some "Our desk rules." && kept.writings == 1 && kept.discarded.isEmpty &&
    calls == 3 && kept.usage.calls == 3) s!"equal extractions didn't keep the document: {kept.discarded}"
  ensure ((deliveredPrompt.splitOn "worked example").length > 1 && (deliveredPrompt.splitOn "group name").length > 1)
    "the writer's prompt lacks the rules' presentations"
  let (rewritten, _, _) ← run [(doc, [wrong, exact]), (doc, [exact, exact])]
  ensure (rewritten.document.isSome && rewritten.writings == 2 && rewritten.discarded.length == 1 &&
    (rewritten.discarded[0]!.splitOn "exempt staff").length > 1)
    s!"one differing rule didn't rewrite the document: {rewritten.discarded}"
  let (leftOut, calls, _) ← run (List.replicate 3 (doc, [wrong, wrong]))
  ensure (leftOut.document.isNone && leftOut.writings == 3 && leftOut.discarded.length == 3 && calls == 9)
    s!"three failed writings didn't leave the variant out: {leftOut.discarded}"
  let (afterFailure, calls, _) ← run [(none, []), (doc, [exact, exact])]
  ensure (afterFailure.document.isSome && afterFailure.writings == 2 && calls == 4 &&
    (afterFailure.discarded[0]!.splitOn "writing 1").length > 1)
    s!"a failed writer call didn't count as a failed writing: {afterFailure.discarded}"
  IO.println "PASS: person prose adapter (kept, rewritten, left out, failed call)"

open Lean in
/-- Saved owner journals with a changed draft or reordered rounds fail before model dispatch. -/
def checkOwnerResumeRefusals (draft journal reordered : String) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let saved := dir / "saved"
    let output := dir / "output"
    let calls := dir / "calls"
    let config := dir / "backend.json"
    let draftFile := dir / "draft.md"
    let seed := 42
    let vocab := SpecTools.Generated.Vocab.salon
    let rules := SpecTools.Generated.ownerRules seed SpecTools.Owners.ruleCount vocab
    let flaws := SpecTools.Owners.imperfections seed rules vocab.flawKinds
    IO.FS.createDirAll saved
    IO.FS.writeFile (saved / "brief.txt")
      (SpecTools.Owners.writerPrompt vocab .prose rules flaws "")
    IO.FS.writeFile (saved / "writing.json") (Json.mkObj [
      ("seed", toJson seed), ("form", "prose"), ("vocab", toJson vocab.name),
      ("usage", SpecTools.Usage.asJson {})]).compress
    IO.FS.writeFile config (Json.mkObj [
      ("adapter", "command"), ("command", "sh"), ("model", "local/owner"),
      ("dataGoesTo", "local"), ("args", toJson [
        "-c", "touch \"$1\"; exit 7", "owner-adapter", calls.toString])]).compress
    for (text, steps, diagnostic) in [
        ("Different draft", journal, "the review journal belongs to a different initial draft"),
        (draft, reordered, "the review journal has an invalid completed round")] do
      IO.FS.writeFile draftFile text
      IO.FS.writeFile (saved / "steps.jsonl") steps
      let result ← IO.Process.output {
        cmd := "lake", args := #["exe", "spec-tools", "synthetic", "owners-write", output.toString,
          toString seed, "prose", "", "default", draftFile.toString, saved.toString, "vocab=salon"],
        env := #[("SPEC_TOOLS_BACKEND", some config.toString)] }
      ensure (result.exitCode != 0 && has result.stderr diagnostic) (result.stdout ++ result.stderr)
      ensure (!(← calls.pathExists) && !(← output.pathExists))
        "an invalid owner journal started the backend or created an output directory"

/-- The owners' loop through the command adapter: five review rounds each
followed by a revision, a round whose review finds nothing among them, then one more review and
the fidelity check; one clear rule read wrong, or a flaw read as stated, sends the text back; four
failed checks start again, and two failed starts leave no text. -/
def testOwners : IO Unit := do
  let v := SpecTools.Generated.Vocab.salon
  let rules : List SpecTools.Generated.Rule := [⟨0, "perm", ["no_shows"], 3, some "regular"⟩,
    ⟨1, "colour", ["complaints"], 5, none⟩]
  let flaws : List SpecTools.Owners.Imperfection := [⟨0, .loose⟩]
  let read (kind : String) (m : String) (bound : Nat) (mark exempt : String) :=
    Lean.Json.mkObj [("kind", Lean.Json.str kind), ("measures", Lean.Json.arr #[Lean.Json.str m]),
      ("bound", Lean.toJson bound), ("mark", Lean.Json.str mark), ("exempt", Lean.Json.str exempt)]
  let reads (rs : List Lean.Json) := (Lean.Json.mkObj [("rules", Lean.Json.arr rs.toArray)]).compress
  let exact := reads [read "perm" "no_shows" 4 "loose" "regular", read "colour" "complaints" 5 "stated" "none"]
  let ruleWrong := reads [read "perm" "no_shows" 4 "loose" "regular", read "colour" "complaints" 6 "stated" "none"]
  let flawStated := reads [read "perm" "no_shows" 3 "stated" "regular", read "colour" "complaints" 5 "stated" "none"]
  let doc := (Lean.Json.mkObj [("document", Lean.Json.str "We do hair.")]).compress
  let tells (n : Nat) := (Lean.Json.mkObj [("tells", Lean.toJson ((List.range n).map fun k =>
    s!"tell {k}")), ("could_be_real", Lean.toJson (n == 2))]).compress
  let run (readings : List String) (judges : List String := []) (rounds : Nat := 3)
      (startingText : Option String := none)
      (reviewPrefix : Option SpecTools.Owners.ReviewPrefix := none)
      : IO (SpecTools.Owners.Writing × Nat × List String) :=
    IO.FS.withTempDir fun dir => do
      let fixture := dir / "responses"
      let workspace := dir / "workspace"
      IO.FS.createDirAll fixture
      let write (name text : String) := IO.FS.writeFile (fixture / name) text
      write "document.json" doc
      write "review-empty.json" (tells 0)
      write "review-notes.json" (tells 2)
      let probability (score : Nat) (why : String) :=
        (Lean.Json.mkObj [("human_probability", Lean.toJson score),
          ("why", Lean.Json.arr #[Lean.Json.str why])]).compress
      write "development-default.json" (probability 92 "typos")
      write "score.json" (probability 92 "fragments")
      write "held-out.json" ((Lean.Json.mkObj [("verdict", "owner"),
        ("confidence", Lean.toJson (80 : Nat)), ("reasons", Lean.Json.arr #["typos"])]).compress)
      for (judge, index) in judges.zipIdx do
        write s!"development-{index}.json" (probability (judge.toNat?.getD 92) "typos")
      let checks := SpecTools.Owners.fidelityRounds + 1
      for (reading, index) in readings.zipIdx do
        let pair := index / 2
        let destination := fixture / s!"fidelity{pair / checks + 1}-{pair % checks + 1}"
        IO.FS.createDirAll destination
        IO.FS.writeFile (destination / s!"reading{index % 2 + 1}.json") reading
      let script := (← IO.currentDir) / "integration" / "OwnerAdapter.sh"
      let backend : Backend :=
        ⟨.command "sh" [script.toString, fixture.toString], "local/owner", "local", none⟩
      let result ← SpecTools.Owners.writeOwner liveRunner [backend] backend v .prose rules flaws
        "" workspace 10000 (judgeRounds := rounds) (startingText := startingText)
        (reviewPrefix := reviewPrefix)
      let count ← IO.FS.readFile (fixture / "review.count")
      let prompts ← (List.range (count.trimAscii.toString.toNat?.getD 0)).mapM fun index => do
        let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (fixture / s!"review-{index}.json")))
        IO.ofExcept (json.getObjValAs? String "prompt")
      return (result, (← IO.FS.lines (fixture / "calls")).size, prompts)
  let draft := "The supplied transcript has its own opening."
  let row (step text : String) := (Lean.Json.mkObj [("step", Lean.toJson step),
    ("text", Lean.toJson text), ("notes", Lean.Json.arr #[])]).compress
  let lastRevision := "The fourth completed review changed this line."
  let initial := row "start 1: supplied draft" draft
  let revisions := (List.range 4).map fun i =>
    row s!"start 1: revised after review {i + 1}" lastRevision
  let failureRow := row "start 1: review 5 failed" lastRevision
  let journal := "\n".intercalate (initial :: revisions ++ [failureRow])
  let reordered := "\n".intercalate (initial :: revisions.reverse ++ [failureRow])
  let refusalJob ← testTask (checkOwnerResumeRefusals draft journal reordered)
  let saved ← IO.ofExcept (SpecTools.Owners.decodeReviewPrefix draft journal { calls := 9 })
  let jobs ← [("kept", run [exact, exact]),
      ("judge revisions", run [exact, exact] ["70", "89"]),
      ("judge cap", run [exact, exact] ["50", "50", "50", "50"]),
      ("judge at bar", run [exact, exact] ["90"]),
      ("default rounds", run [exact, exact] ["50", "50"] SpecTools.Owners.judgeRounds),
      ("rule revision", run [ruleWrong, exact, exact, exact]),
      ("flaw revision", run [flawStated, exact, exact, exact]),
      ("exhausted", run (List.replicate 16 ruleWrong)),
      ("imported", run [exact, exact] [] 0 (some draft)),
      ("failed import", run (List.replicate 16 ruleWrong) [] 0 (some draft)),
      ("resumed", run [exact, exact] [] 0 (some draft) (some saved))].mapM fun (name, action) => do
    return (name, ← testTask action)
  let completed := jobs.map fun (name, job) => (name, job.get)
  let result (name : String) := do
    let some outcome := completed.lookup name | throw (IO.userError s!"Missing owner case: {name}")
    IO.ofExcept outcome
  let (kept, calls, rprompts) ← result "kept"
  ensure (kept.text == some "We do hair." && calls == 20 && kept.steps.length == 6 &&
    (kept.steps.filter (·.notes.isEmpty)).length == 2 && kept.faults == [[]] &&
    kept.lastTells.length == 2 && kept.lastVerdict == some true && kept.usage.calls == 20 &&
    kept.testSamples == [92, 92, 92] && kept.devJudge == some 92 &&
    kept.heldOut == some ("owner", 80) && kept.heldOutReasons == ["typos"] &&
    kept.testJudge == some 92 && kept.testJudgeWhy == ["fragments"] &&
    SpecTools.Owners.passesBar kept.testJudge &&
    SpecTools.Owners.passesJudge .prose kept.heldOut)
    s!"five rounds and a faithful reading didn't keep the text: {calls} calls, {kept.steps.length} steps"
  ensure (rprompts.length == 6 && rprompts.all fun p =>
      (p.splitOn "no shows").length == 1 && (p.splitOn "# What you want").length == 1)
    "a reviewer's prompt holds the rules"
  let (judgedBack, calls, _) ← result "judge revisions"
  let judgeRevisions := judgedBack.steps.filter fun s => (s.what.splitOn "revised after judge").length > 1
  ensure (judgedBack.text.isSome && judgeRevisions.length == 2 &&
    judgeRevisions.all (·.notes == ["typos"]) &&
    calls == 24) s!"two scores under the bar didn't bring two revisions against the judge's reasons: \
      {judgeRevisions.length} revisions, {calls} calls"
  let (judgeCapped, _, _) ← result "judge cap"
  let (judgeAtBar, _, _) ← result "judge at bar"
  ensure ((judgeAtBar.steps.filter fun s => (s.what.splitOn "revised after judge").length > 1).isEmpty)
    "a score at the bar brought a revision"
  ensure ((judgeCapped.steps.filter fun s => (s.what.splitOn "revised after judge").length > 1).length ==
    3) "the judge's revisions didn't stop at the rounds given"
  let (noRounds, calls, _) ← result "default rounds"
  ensure (SpecTools.Owners.judgeRounds == 0 && calls == 19 &&
    (noRounds.steps.filter fun s => (s.what.splitOn "revised after judge").length > 1).isEmpty)
    s!"the default revised against the development judge: {calls} calls"
  let (sentBack, calls, _) ← result "rule revision"
  ensure (sentBack.text.isSome && sentBack.faults.length == 2 && sentBack.steps.length == 7 &&
    calls == 23) s!"a clear rule read wrong didn't send the text back: {sentBack.faults}"
  let (flawBack, _, _) ← result "flaw revision"
  let firstFault := (flawBack.faults.headD []).headD ""
  ensure (flawBack.text.isSome && flawBack.faults.length == 2 &&
    (firstFault.splitOn "(stated)").length > 1)
    s!"a flaw read as stated didn't send the text back: {flawBack.faults}"
  let (failed, calls, _) ← result "exhausted"
  ensure (failed.text.isNone && failed.faults.length == 8 && calls == 46 &&
    (failed.steps.filter fun s => s.what.startsWith "start 2").length > 0)
    s!"four failed checks didn't start again, or two failed starts kept a text: {calls} calls"
  let (imported, calls, reviewerPrompts) ← result "imported"
  ensure (imported.text.isSome && calls == 18 && imported.steps.length == 6 &&
    (imported.steps.head?.map (·.text)) == some draft &&
    ((reviewerPrompts.headD "").splitOn draft).length == 2)
    "a supplied draft did not go straight into the five review rounds"
  let (importFailed, calls, _) ← result "failed import"
  ensure (importFailed.text.isNone && calls == 21 &&
    importFailed.faults.length == SpecTools.Owners.fidelityRounds + 1 &&
    !(importFailed.steps.any fun s => s.what.startsWith "start 2"))
    s!"a supplied draft that exhausted fidelity made {calls} calls; steps: {importFailed.steps.map (·.what)}"
  let (resumed, calls, prompts) ← result "resumed"
  ensure (resumed.text.isSome && calls == 10 && resumed.usage.calls == 19 &&
    resumed.steps.length == 6 && ((prompts.headD "").splitOn lastRevision).length == 2)
    "resuming a four-round prefix did not start at review five"
  IO.ofExcept refusalJob.get
  IO.println "PASS: owner adapter (review, fidelity, retry limits, supplied draft, resume)"

/-- A failing preparation supplies its diagnostic and never runs the checks that follow it. -/
def testPrepareReports : IO Unit := do
  let dir ← scratch "prepare-reports"
  let executable := dir / "check-fixture"
  let journal := dir / "attempts"
  let failure := dir / "failure"
  try
    IO.FS.writeFile executable "#!/bin/sh\n\
      test \"$1 $2 $3\" = 'check --target python' || exit 3\n\
      printf '%s\\n' \"$4\" >> attempts\n\
      printf 'report for %s\\n' \"$4\"\n\
      if test -f failure && test \"$4\" = \"$(cat failure)\"; then\n\
        printf 'diagnostic for %s\\n' \"$4\" >&2\n\
        exit 42\n\
      fi\n"
    let mode ← IO.Process.output { cmd := "chmod", args := #["+x", executable.toString] }
    ensure (mode.exitCode == 0) mode.stderr
    let modes : List (SpecTools.SyntheticRun.Arm × List String × Nat) :=
      [(.tools, ["audit", "tests", "gaps"], 1),
       (.confirmed, ["audit", "tests", "gaps", "clauses"], 3)]
    for (arm, expected, readings) in modes do
      let run := (SpecTools.SyntheticRun.prepareReports executable.toString dir
        arm.preparedChecks readings).run
      IO.FS.writeFile failure ""
      IO.FS.writeFile journal ""
      let valid ← run
      ensure (match valid with
        | .ok report => expected.all fun name =>
            ((arm.prompt "check" report).splitOn s!"report for {name}").length == 2
        | .error _ => false) s!"the {arm.name} prompt did not contain the successful reports"
      ensure ((← IO.FS.readFile journal) == "\n".intercalate expected ++ "\n")
        "wrong preparation order"
      for (name, index) in expected.zipIdx do
        IO.FS.writeFile failure name
        IO.FS.writeFile journal ""
        let failed ← run
        ensure (match failed with
          | .error e => e == s!"preparing {name}: exit 42\nreport for {name}\ndiagnostic for {name}\n"
          | .ok _ => false) s!"the failed {name} preparation did not preserve its output"
        ensure ((← IO.FS.readFile journal) == "\n".intercalate (expected.take (index + 1)) ++ "\n")
          s!"preparation continued past {name}"
    let absent ← (SpecTools.SyntheticRun.prepareReports (dir / "missing").toString dir).run
    ensure (match absent with
      | .error error => error.startsWith "preparing audit"
      | .ok _ => false) "a failed process start did not identify the attempted check"
  finally
    IO.FS.removeDirAll dir.parent.get!
  IO.println "PASS: tool preparation stops on a failed check"

/-- Run `act` as a task, printing its wall time when it ends, so a slow group is named. -/
def timed (name : String) (act : IO Unit) : IO (Task (Except IO.Error Unit)) := testTask do
  let start ← IO.monoMsNow
  act
  IO.println s!"time: {name} {(← IO.monoMsNow) - start} ms"

def main : IO Unit := do
  -- The groups own their directories and child-process environments, so they run at once.
  -- The live runner's prohibition below is
  -- the one global, set after all of them end.
  let semanticEvidence := do
    let run ← IO.Process.output {
      cmd := "lake", args := #["env", "lean", "examples/age-limit/Wrong.lean"],
      env := #[("SPEC_TOOLS_BACKEND", some "examples/backend.json"), ("SPEC_TOOLS_MECHANICAL_GAPS", some "1")] }
    ensure (run.exitCode == 0) (run.stdout ++ run.stderr)
    let records := (run.stdout.splitOn "\n").filterMap (fun line => (Lean.Json.parse line).toOption)
    let some audit := records.find? (fun r => (r.getObjValAs? String "schema").toOption == some "elenxis.audit.v1")
      | throw <| IO.userError run.stdout
    let row ← IO.ofExcept <| audit.getObjVal? "rows" >>= (·.getArrVal? 0)
    ensure ((row.getObjValAs? String "legacyVerdict").toOption == some "proved" &&
      (row.getObjValAs? String "semanticCorrespondence").toOption == some "unassessed") run.stdout
    let some gaps := records.find? (fun r => (r.getObjValAs? String "schema").toOption == some "elenxis.gaps.v1")
      | throw <| IO.userError run.stdout
    discard <| IO.ofExcept (gaps.getObjValAs? SpecTools.Evidence.Fingerprint "fingerprint")
    ensure ((gaps.getObjValAs? Nat "completedReadings").toOption == some 0 &&
      (gaps.getObjValAs? String "semanticCompleteness").toOption == some "unassessed" &&
      (gaps.getObjVal? "findings").toOption == some (.arr #[])) run.stdout
  let domainAudit := do
    let run ← IO.Process.output { cmd := "lake", args := #["env", "lean", "fixtures/DomainAudit.lean"] }
    ensure (run.exitCode == 0) (run.stdout ++ run.stderr)
    let some line := (run.stdout.splitOn "\n").find? (·.startsWith "{")
      | throw <| IO.userError run.stdout
    let report ← IO.ofExcept (Lean.Json.parse line)
    ensure ((report.getObjVal? "schema").toOption == some (.str "elenxis.audit.v1")) line
    let rows ← IO.ofExcept <| report.getObjVal? "rows" >>= Lean.Json.getArr?
    let some legacy := rows.find? (fun r => (r.getObjVal? "id").toOption == some (.str "legacy"))
      | throw <| IO.userError "missing legacy row in evidence report"
    ensure ((legacy.getObjVal? "ledgerStatus").toOption == some (.str "accepted")) line
    for dim in ["semanticCorrespondence", "adversarialValidation", "ownerApproval"] do
      ensure ((legacy.getObjVal? dim).toOption == some (.str "unassessed")) line
    for (id, subject, status) in [("global", "behavior", "established"),
        ("uniform", "behavior", "refuted"), ("wrong", "behavior", "unresolved"),
        ("missing", "impossible", "unresolved"), ("empty", "impossible", "refuted"),
        ("exclusion", "guarded", "established"), ("legacy", "impossible", "unassessed"),
        ("no-context-uniform", "noContextBehavior", "established"),
        ("no-context-exists", "noContextBehavior", "refuted"),
        ("nested-intent", "nested", "unsupported obligation DomainAudit.nestedObligation"),
        ("joint", "joint", "refuted"), ("subtype", "nested", "refuted")] do
      ensure (run.stdout.contains s!"applicability {id} DomainAudit.{subject}: {status}") run.stdout
      let some row := rows.find? (fun r => (r.getObjVal? "id").toOption == some (.str id))
        | throw <| IO.userError s!"missing {id}"
      let applicability ← IO.ofExcept <| row.getObjVal? "applicability" >>= (·.getArrVal? 0)
      let actual ← IO.ofExcept <| applicability.getObjVal? "status" >>= Lean.Json.getStr?
      ensure (actual == status || (actual == "unsupported" && status.startsWith "unsupported obligation")) line
    IO.FS.withTempDir fun dir => do
      let cache := dir / "digest"
      IO.FS.writeFile cache "spec-tools premise evidence v1\nlegacy 1\n"
      ensure (← SpecTools.Audit.readDigests cache).isEmpty "accepted an old premise-only digest"
  let mutationReview := do
    let run ← IO.Process.output { cmd := "lake", args := #["env", "lean", "fixtures/MutationReview.lean"] }
    ensure (run.exitCode == 0 && run.stdout.contains "elenxis.mutation.v1") (run.stdout ++ run.stderr)
  let relationReview := do
    let run ← IO.Process.output { cmd := "lake", args := #["env", "lean", "fixtures/RelationReview.lean"] }
    ensure (run.exitCode == 0 && run.stdout.contains "elenxis.relation.v1") (run.stdout ++ run.stderr)
    let some line := (run.stdout.splitOn "\n").find? (·.startsWith "{")
      | throw <| IO.userError "Missing relation report"
    let report ← IO.ofExcept (Lean.Json.parse line)
    IO.FS.withTempDir fun dir => do
      let path := dir / "reports.json"
      IO.FS.writeFile path (Lean.toJson [Lean.Json.mkObj [("report", report)]]).compress
      let result ← IO.Process.output { cmd := ".lake/build/bin/spec-tools", args := #["evidence-view", "B", path.toString] }
      ensure (result.exitCode == 0) result.stderr
      let view ← IO.ofExcept (Lean.Json.parse result.stdout)
      let dimensions ← IO.ofExcept (view.getObjVal? "dimensions")
      let found ← IO.ofExcept (dimensions.getObjValAs? (List Lean.Json) "consistency")
      let issues ← IO.ofExcept (dimensions.getObjValAs? (List Lean.Json) "associationIssues")
      ensure (found.isEmpty && issues.length == 1) result.stdout
  let groups ← [("signed decisions", testSignedDecision), ("mutation review", mutationReview),
      ("semantic evidence", semanticEvidence), ("domain audit", domainAudit), ("relation review", relationReview),
      ("command adapter", testCommandAdapter), ("usage", testUsage), ("prose", testProse),
      ("owners", testOwners), ("tool preparation", testPrepareReports),
      ("paired journals", testPairedJournals), ("effect protocol", testEffectProtocol),
      ("benchmark review", testBenchmarkReview),
      ("requirement audits", testRequirementAudits), ("finished process", testFinishedProcess),
      ("overrun", testOverrun), ("full codex prompt", testFullCodexPrompt),
      ("draft review", testDraftReview), ("approved contracts", testApprovedContracts),
      ("audit", testAudit), ("Lean toolchain", testToolchain)].mapM fun (name, action) => timed name action
  let outcomes := groups.map (·.get)
  for outcome in outcomes do IO.ofExcept outcome
  IO.println "PASS: audit (pass, unchanged, changed, missing, unclaimed, axiom, vacuous)"
  liveCallsForbidden.set true
  let blocked ← (liveRunner { cmd := "true", args := #[], cwd := "." } [] 1000).toBaseIO
  ensure (match blocked with | .error _ => true | .ok _ => false)
    "a live call while forbidden is refused"
  IO.println "PASS: live runner (exit, output, files, overrun, forbidden)"
