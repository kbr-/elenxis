# Reference

## Release proof inventory

`lake build ProofInventory` checks the named release obligations against the ledger's transitive
axiom policy. Their accepted foundations are `propext`, `Classical.choice` and `Quot.sound`. The
inventory checks imported product declarations and lists compiler-dependent ones separately. The
kernel release obligations and the ledger's `proved` status exclude compiler certificates. The
default `lake build` includes this inventory. Process and toolchain checks run through the separate
`lake test` driver.

## The ledger

A ledger is a `List SpecTools.Ledger.Row`, written in Lean beside the specification:

```lean
import SpecTools.Audit
import SpecTools.GapsRun

def ledger : List SpecTools.Ledger.Row := [
  { id := "prerelease", source := "DESIGN.md, Tiers",
    clause := "a base whose version carries a pre-release suffix ... admits no space",
    theorems := [``prerelease_admits_none],
    evidence := [⟨``prerelease_admits_none, ``wit_prerelease, .inhabited⟩] } ]

#eval SpecTools.Audit.run ledger `Root
```

A row names the theorems stating its clause and evidence about their premise domains. An `evidence`
binding names the subject theorem, the evidence theorem and its kind. For a statement
`∀ n : Nat, n < 18 → P n`, an `.inhabited` certificate proves `∃ n : Nat, ∃ _h : n < 18, True`. An
`.inconsistent` certificate proves the negation of that domain. Each certificate needs an accepted
axiom inventory. Legacy `witnesses` entries still claim declarations for the audit's coverage check.
Upgrade them by binding a certificate of the exact domain to each relevant theorem.

A row's `status` is `covered` (the default), `uncovered REASON`, `provisional DECISION` or
`accepted DECISION`. A ledger kept as a Markdown table instead is read by `SpecTools.LedgerTable`;
its header row is `| id | clause | source | theorems | witnesses | externalChecks | status |`. The
optional `externalChecks` field names checks for language integrations. The reader also accepts the
historical `tests` column. An adapter reads names from both Lean fields and checks each distinct
name once. The audit's verdict depends on the Lean declarations and evidence.

## The audit's verdicts

`SpecTools.Audit.run ledger Root` judges every row from its theorems' statements, axioms and
hypotheses, and prints one verdict per row:

- **proved**: every named theorem exists and rests only on `propext`, `Classical.choice` and
  `Quot.sound`. Each theorem with propositional premises has checked inhabitation evidence in that
  row;
- **unknown nonvacuity**: a theorem's premises lack a checked inhabitation certificate;
- **inconsistent premises**: a checked certificate refutes the premise domain of a theorem;
- **conditional**: a theorem rests on another axiom;
- **not stated**: the row names no theorem;
- **specified (unproved)**: in requirements mode, the row's declarations are proposition
  definitions, well formed and not proved.

It fails, rather than reports, on what makes the report itself wrong: a repeated identifier, a named
theorem that is no theorem, a theorem under `Root` no row claims, a source module it doesn't import.
With a digest file, rows whose clause, declarations and evidence results are unchanged are not
judged again. An older digest format triggers a fresh audit.

### Reading evidence by scope

`#eval SpecTools.Audit.run ledger Root (emitEvidence := true)` prints one compact JSON object
alongside the human-readable diagnostics. Select the object with schema `elenxis.audit.v1`. Its rows
include cached entries. Read `issues` and the process exit status for audit failures. Each
declaration carries its formal status, statement and axiom dependencies. Each applicability
observation describes the scoped proposition and the certificates checked for it. A missing
declaration has unknown trust. A ledger annotation of `accepted` records the row author's words.
Owner approval requires a verified signature on the current snapshot.

To see why the legacy verdict and applicability are separate, run
`lake env lean fixtures/DomainAudit.lean`. The fixture's `Fiber false` has one value and
`Fiber true` is empty. These rows ask different questions about the same theorem:

| Row | Applicability question | Evidence |
| --- | --- | --- |
| `global` | Is there any pair of a Boolean and a value in its fiber? | Established by the pair `(false, ())`. |
| `uniform` | Does each Boolean have a value in its fiber? | Refuted by the empty fiber at `true`. |
| `wrong` | Does each Boolean have a value in its fiber? | Unresolved when the only certificate supplied proves existence of one pair. |

The fixture also includes `impossible (x : Empty) : False`. In its `empty` row a separate
certificate refutes the existence of an input. In its `missing` row the same existence question
remains unresolved because the row supplies no certificate. See the [declarations and ledger
rows](../fixtures/DomainAudit.lean).

The ordinary audit marks semantic correspondence, adversarial validation and owner approval
unassessed. Their evidence comes from the corresponding checks:

- `Gaps.runConfigured` with `emitEvidence := true` emits `elenxis.gaps.v1` with the rows, completed
  model readings, mechanical findings, model findings and refused proposals. Zero findings leaves
  semantic completeness open.
- `Adversarial.audit` with `emitEvidence := true` emits `elenxis.adversarial.v1`. Each checked model
  has a named law, certificate and outcome. One model can satisfy a supporting law and violate its
  parent law.
- `OwnerApproval.check` emits an owner report with signature authenticity, snapshot freshness and
  contract conformance. A successful comparison also emits a `contractMatch` record. A valid acceptance signed for the
  same owner and subject but a different snapshot emits `ownerAcceptance: stale` and fails the
  check. Ask for review of the current packet even if its revision label stayed the same.

### Comparing mutations and interpretations

Use `SpecTools.Mutation.review` on a list of candidate records. Its JSON result identifies the
source file, requirement, revision, origin, original declaration, variant and certificates. Replay
the source with `lake env lean` at the same revision. The supplied origin and revision are author
annotations. A checked result applies to the declarations elaborated in that run.

For predicates over a common observation type, request a directional witness, equivalence,
implication, refinement, strict weakening or strengthening, incompatibility, inequivalence or
incomparability. A strict result requires the implication in one direction and a distinguishing
observation in the other. Incompatibility allows empty predicates. A difference on one input leaves
the owner's preference open.

For a behavioral model, request satisfaction or refutation of a named law applied to that model. The
quantifiers in the law determine the scope. Named variants can express boundary, invariant, ordering
and quantifier edits. Built-in operators remove either conjunct, reverse an implication, drop its
precondition or replace a predicate with a constant. Generated variants exist only during the
review.

Each check is established, inconclusive (missing or rejected certificate), or invalid (malformed
terms or an inapplicable mutation). A candidate with no scheduled checks has `attempted: false`.
Human-readable scenarios, suggestions and assumptions are author annotations. For a runnable
campaign including an empty-output sorting model, see the [mutation
fixture](../fixtures/MutationReview.lean). The [salon
comparison](../examples/owners/salon-call/Interpretations.lean) uses the same checker for two
readings of a requirement.

Pass an independent list of scheduled checks as `review entries (some schedule)` to find omitted
attempts. Each schedule item pins the requirement, revision, candidate ID, declarations or mutation
operator, and challenge. Read `missingScheduledChecks` together with the per-attempt status. An
empty list accounts for the supplied schedule only. A null value means no schedule was supplied.

| Report observation | Who acts and how |
| --- | --- |
| Missing scheduled check or unattempted candidate | The reviewer restores the omitted attempt and reruns the source. |
| Invalid or inconclusive check | The proof author inspects the diagnostic, corrects the artifact or supplies a certificate for the displayed obligation. |
| Established claim with axiom dependencies | The reviewer inspects the listed assumptions against the project's trust policy. |
| Unknown applicability | The specification author checks the quantifier scope and supplies inhabitation or emptiness evidence for the stated domain. |
| Conflicting outcomes or a model that exhibits suspected unwanted behavior | The reviewer supplies an `ownerQuestion` with both clauses and outcomes, a scenario and a concrete decision. A settling clause can be cited when available. |
| Missing or stale owner acceptance | The owner reviews the current snapshot. The formal contract comparison is a separate check. |

The salon dialogue leaves the cutoff open. A separate [synthetic owner
decision](../examples/owners/salon-call/owner-requirements.md) settles it at two missed
appointments for its own revision. The signed example binds that text and its reviewed contract.

## Specifying before implementing

For a specification written before its implementation, opt into requirement declarations:

```lean
def obligation (n : Nat) : Prop := n + 0 = n

def requirements : List SpecTools.Ledger.Row := [
  { id := "identity", clause := "adding zero preserves the input",
    theorems := [``obligation] } ]

#eval SpecTools.Audit.run requirements `Spec (requirements := true)
#eval SpecTools.Gaps.runConfigured requirements prose (requirements := true)
```

This mode reads parameterized proposition definitions and labels them **specified (unproved)**. The
`theorems` field supplies the declaration names in either mode. Requirement declarations cannot
receive a proved verdict. Witness declarations must remain proved theorems. Empty ledgers, missing
declarations, non-propositions, unsafe or unavailable bodies and unaccepted axioms fail requirement
admission; the report lists invalid declarations across each row. Expose a definition's body with
the module's appropriate public interface or `import all` when the module system hides it. The gaps
model reads the requirement bodies and judges their coverage; admitting a declaration does not
establish its adequacy or truth. The default mode continues to require theorem declarations.

## Gaps

`#eval SpecTools.Gaps.runConfigured ledger prose` prints the four gaps between the prose and the
statements, each naming its row: `uncovered` (a clause no statement establishes), `too weak` (a
statement weaker than its clause), `undecided` (a case the prose leaves open that the statements
decide), `extra` (a statement the prose neither asks for nor implies). Lean reports a checked
contradiction in a theorem's premises and prints missing nonvacuity evidence separately. The model
proposes issues and sees checked premise evidence apart from the clause statements. A proposal
naming an unknown row or kind is printed as refused, and an answer that breaks the schema is
rejected.

## Adversarial admission

`adversarial_claim ENTRY in theorem ...` (`SpecTools.Adversarial`) admits a theorem only with a
witness inhabiting the existential closure of its binders and, for each attack, a mutant
implementation with a proof that the same law fails for it. A law that a do-nothing or constant
implementation also satisfies has no such proof, so its theorem is never admitted; the check runs
before the theorem's own proof is elaborated. Set `specTools.adversarial.root` in the audit module
to require this of every source theorem under that root.

## Legacy Python integration

`SpecTools.Tests.run rows adapter module testFile` reports a test a row names that the test file
doesn't define, and a guard of the implementation whose removal no test notices. The Python adapter
(`adapters/python_guards.py`) replaces each disjunct of a refusing `if` (and each term of a sum
inside one) by `False` (or `0`) in a copy and runs the named tests with pytest.

An executable fixture can supply the optional `replay` action to `Tests.run`. The loans fixture
sends the same initial state and operation sequence to its Lean and Python implementations. Replay
compares acceptance and the resulting state at each step, reports the first difference, and fails on
an incomplete or invalid response. Run the check from the Elenxis project directory:

```sh
SPEC_TOOLS_TESTS=1 lake env lean fixtures/loans/Loans.lean
```

## Review before writing the specification

Use `spec-tools draft-check INVENTORY DRAFT` to check the complete source inventory locally. Both
files are JSON arrays. Each inventory object has an `id` and `clause`. Each draft object has a
`source` with the same fields and an `evidence` object. Use
`{"contract":{"name":"Geometry.keep","statement":"∀ eye, keep eye = eye"}}` for a planned Lean
declaration, or
`{"externalCheck":{"reason":"physical optics","acceptance":"verify fusion in the glasses"}}` for
external evidence.

Run `spec-tools draft-review HARNESS MODEL PROSE INVENTORY DRAFT` for semantic review. An incomplete
draft fails before the model call. The complete draft and prose go to one call, and findings or
malformed proposals cause a nonzero exit. This review checks the written draft statements without
elaborating them as Lean definitions.

After writing the specification, `SpecTools.Gaps.checkDraftContracts` checks that the supplied
bindings cover the approved draft's contract names exactly. It then calls
`SpecTools.Audit.checkApprovedContracts` to compare actual definitions with separately elaborated
baselines by type and proposition body. For an actual theorem, its elaborated proposition is
compared with the body of a separate safe, nullary `Prop` baseline. The caller supplies baselines
from the approved draft; proof axioms remain a separate ledger check.

`SpecTools.OwnerApproval` adds an owner decision bound to the subject, revision, prose, coverage and
elaborated baseline. `capture` makes the packet from a trusted Lean environment. The project's
OpenSSH allowed-signers file authorizes the expected owner for the `elenxis-owner-approval-v1`
namespace. The owner signs the receipt carrying the snapshot. The verifier compares exact values and
reports owner acceptance independently of definition matching. The snapshot includes the types and
bodies of reachable definitions and the constructor lists and types of reachable inductive families.
An older signed packet that omitted this information will compare as stale. Generate the current
packet for owner review and a new signature. The calling project controls the signer policy and trusts its Lean
environment, including opaque bodies and imported artifacts. The [salon approval
example](../examples/owners/salon-call/#a-signed-synthetic-decision) uses an explicitly synthetic
identity.

## Clauses

`spec-tools clauses HARNESS MODEL PROSE` has a model extract a prose file's clauses twice, blind to
each other, and prints the differences as rows to add.

## The model interface

`SpecTools.Model`, `SpecTools.BackendConfig` and `SpecTools.Schema`: a question goes to a configured
backend ([backends.md](backends.md)), and the answer is checked against a JSON schema subset
(`type`, `properties`, `required`, `additionalProperties`, `items`, `enum`; any other keyword is
refused). The effects sit in a `Runner`, so tests script it and reach no model.

## Usage and trace

Every call returns what it used (`SpecTools.Usage`): input, cache-write, cache-read and output
tokens, turns, wall time and the harness's API time, and the list price where the harness reports
one. Each count is known or unknown, never a 0 standing for a count no report gave, and a total over
calls keeps how many lacked each count. The counts come from Claude Code's JSON report, from Codex's
`--json` events (the last turn's `usage`) and from a command adapter's `usage.json`. The list price
is the harness's (Claude Code's `total_cost_usd`); a subscription's user doesn't pay it, so it is
printed as a list price. Every command that asks a model (`gaps`, `clauses`, `draft-review`, `ask`)
ends with a line such as

```text
usage: 1 calls; tokens input 2, cache write 2223, cache read 649, output 4; 5196 ms; claude-code claude-opus-5-5, effort medium; list price $0.0180018 (not billed under a subscription)
```

`synthetic run` saves each run's usage (its agent's and its tools') in its results file and prints
totals per arm; `synthetic gapsrun` prints the batch's total. Two variables, set outside any
specification, record more:

- `SPEC_TOOLS_USAGE=FILE`: each call appends its usage to FILE, one JSON line;
- `SPEC_TOOLS_TRACE=DIR`: each call appends one JSON line to `DIR/calls-PID.jsonl` with its tool,
  backend, prompt, schema, raw answer or failure, and usage. Unset, nothing is written, since a
  prompt carries the target's text; a directory that can't be written fails before the call.

An explicit `SPEC_TOOLS_BACKEND` configuration selects the adapter, model and effort. When no file
is selected, a nonempty `CODEX_THREAD_ID` selects the calling Codex account with GPT-6.2 Sol at
medium effort. Use `configured default` where a command takes both a harness and a model.
`owners-suite` and `owners-fidelity` use this selection for their model calls.

`SPEC_TOOLS_HOST=HOST` runs the harness over SSH while Lean runs on the calling machine. Codex
transfers its schema and structured answer through an isolated directory under `/tmp`. Agent runs
also transfer the variant's working files. Set `CODEX_HOME` to the existing Codex auth directory on
the model host when that login lives outside the default directory. Pass these variables through the
launcher as part of the command's environment. Claude calls retain their existing transport.

For a remote Codex `synthetic run` with the `ledger` arm, set `SPEC_TOOLS_CHECK_HOST` to the SSH
name of the machine holding the original variant and `SPEC_TOOLS_CHECK_LAUNCHER` to the absolute
path of that machine's protected launcher. The model host must be able to connect to this host over
SSH. In this legacy mode the agent can request `audit`, `integration`, `gaps` or `clauses` through
the Elenxis MCP server with empty arguments. Each request runs on the original variant, whose lock
serializes requests from independent connections. The result's `check_events` records attempts and
terminal statuses. An agent can skip a check or submit findings after a failed check.

## The synthetic evaluation

`spec-tools score-observations KEY FINDINGS` reads two JSON objects with `"version": 1`. The
protected key holds a `plants` array. Each plant has a unique natural-number `id`, a unique nonempty
`property` identifier, a `location` of the form `{"rule": 2, "part": "exception"}`, and a `kind`
name (`uncovered`, `too weak`, `undecided` or `extra`). Findings go in a `findings` array. Each
finding has an `evidenceId` and may supply a `location`, `property` and `kind`. Reuse an evidence ID
for repeated records from the same source observation. Conflicting scoring fields under that ID
exclude the observation.

The report lists exact observed key locations as `located` and plant IDs matched by location,
property and kind as `classified`. It returns `unknown` for `distinguished` and `humanReviewed` at
this entry point. Both input files must use version 1.

Use `#score_journal` in Lean to check directional witnesses and include independent human decisions:

```lean
import SpecTools.ScoreEvidence

#score_journal "key.json" "findings.json" with "review.json"
```

Put the domain definitions and evidence theorems in the same Lean environment and run the file with
`lake env lean`. For each property with a formal criterion, add an entry to the protected key's
`formalBindings` array with `property`, `reference` and `candidate` declaration names, and a
`direction` of `admitsExtra` or `rejectsRequired`. A finding can supply a `formal` object containing
`observation` and `theoremName`. Lean checks that the theorem proves `BoundDistinction` for the
key's exact binding and the named observation. The report lists the accepted direction, theorem and
observation. Unsupported or absent evidence leaves the distinction unknown.

`SpecTools.Discrimination` compares two Lean contracts on a common observation type. `Observation`
can carry an input, an outcome and a list of effects. `searchObservations` returns a typed `TooWeak`
or `TooStrong` witness when it finds a discrepancy. With no witness, the theorem guarantees
agreement on the supplied observations. A proof that the enumeration covers the type extends
agreement to the whole type. Bounded reports state the domain and leave the answer outside it
unknown.

The optional independent review file contains `{"version": 1, "decisions": [...]}`. Each decision
has an `evidenceId`, a `reviewer` supplied by the independent reviewer, and an `accepted` or
`rejected` `judgment`. The command joins these decisions by evidence ID and reports one judgment
with the agreeing reviewers for that ID. Conflicts and unattributed decisions leave its human result
unknown. The caller supplies the independent source.

The output is a versioned JSON object. Its `findings` preserve the original evidence references,
explanations and proposed reviews. A saved object can be read again as the findings input, with the
same key, Lean environment and independent review file to recheck all observations.

`spec-tools synthetic generate SEEDS NS DIR` creates a Lean project under `DIR/sSEED-nN` for every
seed and rule count. Run it from the Elenxis checkout so the generated Lake project can refer to the
local library. `requirements.md` states the rules. `Spec.lean` defines the refusal condition,
`Implementation.lean` implements the decision, `ProofObligations.lean` proves their agreement and
`Ledger.lean` audits the clauses. Run `lake -d DIR/sSEED-nN build` to compile and audit the project.
For a nonempty fixture, `Counterexamples.lean` checks a request distinguished by raising a rule's
refusal bound. From the generated directory, use `spec-tools check proofs`, `check contracts` or
`check counterexamples` to build the corresponding module. Fixture MCP advertises the same three
checks and accepts no tool arguments.

### Batches and planted variants

- `spec-tools synthetic gplants SEED N DIR` writes one Lean project for each applicable plant shape
  and a project with an omitted theorem. `spec-tools synthetic control DIR ...` compiles and audits
  the supplied projects.
- `spec-tools synthetic gvariants SEED N COUNT EMPTY DIR [blind [hard]]` writes a batch of COUNT
  variants of N rules, the first EMPTY with no plant; `blind` gives each three *shared blind spots*:
  a prose clause the Lean artifacts leave out (a dropped exception, an exception written for a twin
  rule, or a sum that uses only its first measure). The key names each plant's ledger row and each
  rule's *presentation*, the way a person's prose states it: plain, spread (the limit and its
  exception in different sections), defined term (a group or quantity defined elsewhere), example
  only (a worked case), two wordings, or folded (two rules in one sentence), drawn from all six, or
  from spread, defined term and example only with `hard`.
- `spec-tools synthetic prose DIR [MODEL]` rewrites each variant's requirements as a library's
  manager would write them to staff, with the configured backend. The original Lean fixture prose
  stays as `requirements.template.md`. A document is kept only when two extractions of its rules,
  each blind to the other and to the rule list, give the rule list back exactly; otherwise it is
  written again, up to three times, and a variant failing all three gets `LEFT_OUT`, which `run`
  skips. Each variant's prompt, discards and usage go to its `prose.json`.
- `spec-tools synthetic run DIR AGENT-MODEL TOOL-MODEL [ARM]` gives each variant to an agent: the
  `baseline` arm with the files alone, the `ledger` arm offered the tools, the `workflow` arm with a
  clause-by-clause prompt, and the `tools` arm with the audit, counterexamples and gaps reports
  supplied before it starts. The `confirmed` arm adds clauses and reads gaps three times. A failed
  preparatory check prevents that variant's agent invocation. The default run includes `ledger` and
  `baseline`. For exact generated prose and supported Lean conditions, the mechanical gaps check can
  witness differing scopes or confirm the same condition. Its witness search materializes the
  product of the bounded value sets for the fields involved. A numeric field contributes the larger
  cutoff plus one values, and a flag-only field contributes two. Resume a batch with the same
  command after it stops. The journal reuses each saved success by variant and arm, preserves
  earlier failures, and attempts failed variants again. A failed attempt makes the command exit
  nonzero. A corrupt or duplicate record stops scheduling. Run one writer per journal and use a
  fresh directory when changing the fixtures or model settings. An interruption after a process
  starts may require another call if its success never reached the journal.
- `spec-tools synthetic compare DIR ...` compares the saved `tools` and `confirmed` journals on each
  directory's key. Use the same frozen fixtures for both runs and keep key variant IDs in order
  starting at zero. A missing successful result, a lost baseline hit, or a confirmed finding on an
  intact control fails the comparison. Scoring uses successful attempts. The usage report includes
  every attempt, including failed attempts and any checks the agent invoked.
- `spec-tools synthetic gapsrun SEED N DIR MODEL` runs `gaps` alone on each variant, scored by the
  row it names. On a Lean variant it compiles the ledger and checks the saved requirements against
  the imported declarations.
- A finding names the ledger row of the rule it concerns, and a plant is found by a finding naming
  its rule's row, whatever it quotes; results saved without rows are scored by their quotes. `run`
  and `gapsrun` print the planted, found and false alarms per presentation when the key has them.
- `spec-tools synthetic rescore DIR` scores a batch's saved findings again. The historical
  `legacy_row_match` metric localizes findings using rule identifiers and a quote fallback. Its
  counts measure agreement with the saved key at that level.
- `generate`, `gplants`, `gvariants` and the owners' commands take `vocab=NAME` for the domain's
  words: `library` (the default), `salon`, `tailor` or `bakery`.

### Optional cross-language target

Append `--target python` to `synthetic generate`, `gplants`, `gvariants` or `owners-variants` to
export the cross-language layout with `Loans.lean`, `loans.py` and its property tests. Saved legacy
variants have `loans.md` as their requirements, and their `tools` and `confirmed` arms include
external integration reports. In a configured historical variant,
`spec-tools check --target python integration` runs its adapter. Starting fixture MCP with
`--target python` advertises the legacy tools, including `integration`.

The historical `synthetic each FIXTURE DIR` and `synthetic SEED COUNT EMPTY FIXTURE DIR` commands
edit the original cross-language fixture and also require `--target python`.

Use the saved fixture and key or the producer revision when replaying a historical run. Typed
premise evidence changes the generated Lean source and the audit seen by the agent. Use
`ca6aa2d227ae1758dc324b9b70f872f34db7ba65` for the generator immediately before that change.
Rescoring saved journals needs their original key and findings only.

The owners' tests (`SpecTools.Owners`) have a small business owner, non-technical and imperfect,
describe the program they want. The owner gets two rules of each kind wrong: a limit given loosely,
a limit given twice with two numbers, an exception the business has but the owner forgets, and a
number given without saying whether that number itself is refused.

- `spec-tools synthetic owners-write DIR SEED prose|conversation` writes the owner's text as a
  message to a developer or a first call. The optional positional arguments are `NOTES-FILE`,
  `MODEL` and `DRAFT-FILE`. Add `vocab=NAME` to select a domain. The text goes through five rounds
  of a reviewer who sees only the persona and the text and lists what gives away that no such person
  wrote it, then through two blind readings, which must give each rule as the owner was told to
  state it, its flaw included. Every step's text and reader's list go to `steps.jsonl`, the kept
  text to `text.md`. An optional `DRAFT-FILE` supplies the first text for one start of the same
  review and fidelity process. Pass an empty string for `NOTES-FILE` to use the draft without notes.
  A final optional `REVIEW-DIR` resumes an incomplete review from its saved consecutive rounds.
  Supply the same draft, seed, form and vocabulary and use a fresh destination.
- `spec-tools synthetic owners-interview DIR SEED TURNS [MODEL]` collects a first call one turn at a
  time. The developer receives the conversation so far, and the owner also receives the private
  booking brief. The journal records completed turns and usage. Repeat the command with the same
  brief and backend to continue an interrupted call. A completed `draft.md` can be supplied to
  `owners-write` for review and fidelity checks.
- `spec-tools synthetic owners-variants DIR SEED COUNT EMPTY vocab=NAME` writes COUNT Lean projects
  with the owner's text as their requirements, the first EMPTY without plants, the others three
  shared blind spots on rules with no flaw; the key names the blind spots and the flaws by row, so a
  finding on a flaw's row counts as an imperfection found and no false alarm.
- `spec-tools synthetic owners-table DIR [COUNT [codex-input]]` prints the five rows from the saved
  results: `gaps` alone on the variants with blind spots, `gaps` on those without, and the baseline,
  ledger and tools arms. With a positive `COUNT`, require a successful score from each variant in
  every arm and ignore earlier failed attempts for variants that succeeded on retry. Use
  `codex-input` when the agent and all checks used Codex. Codex's reported input already includes
  cached input.

The hand-written loans fixture is in `fixtures/loans`.

## Lean demonstrations

Build with `lake build` and run these from the repository root. For a Lean-only run, leave
`SPEC_TOOLS_BACKEND` unset.

| Example | Command | Checked evidence |
| --- | --- | --- |
| Age limit | `lake env lean examples/age-limit/Wrong.lean` and `lake env lean examples/age-limit/Fixed.lean` | The original rule approves a 16-year-old. The corrected rule refuses them and approves an 18-year-old. The audit checks the premise witnesses. |
| Sorting | `lake env lean examples/sorting/Countermodels.lean` | The weak postcondition admits an empty output, and the length cap rejects a valid sorted permutation. The score journal checks both directions. |
| Refund | `lake env lean examples/refund/Refund.lean` | The audit distinguishes an ordinary proved bound from a theorem with checked inconsistent premises. |
| Refund effects | `lake env lean examples/refund/Countermodels.lean` | The return value stays within the limit, but the observed credits exceed the payment. |
| Salon booking | `lake env lean examples/owners/salon-call/Interpretations.lean` | Two readings of the synthetic conversation decide the same booking differently. The owner chooses the rule. |

## Paired synthetic benchmark

`spec-tools benchmark CASES KEY OUT TIMEOUT-MS` compares a baseline with an Elenxis-assisted
reading. Both arms use the configured backend, the same requirements and candidate text, and the
same time allowance. The assisted arm receives a comparison of the Lean predicates for the booking
cutoff. The cases file can use the [salon
fixture](../examples/owners/salon-call/benchmark-cases.json). Supply the evaluation key separately
as a JSON array of objects with `id` and a versioned `key` in the `score-observations` format. The
key stays with the scorer.

From an active Codex session, use this command when the Lean build lives on another host.

```bash
bash adapters/benchmark-with-caller-codex.sh BUILD-HOST BUILD-DIR COMPUTE CASES KEY TIMEOUT-MS > JOURNAL
```

`BUILD-DIR` and `COMPUTE` are paths on that host, relative to its home directory or absolute. The
launcher passes the originating host and session profile through the protected runner, so the Codex
process runs on the original host with its existing login. It transfers the synthetic cases and
scoring key to the build host. The key stays outside the adapter's working directory.

The resulting JSON Lines file reports each pair's answers, checked witnesses, model usage and local
timing. The summary separates row location, category and formal evidence. It also records intact
controls, abstentions and owner questions, and groups diagnoses by paraphrase family.

After a run, `spec-tools benchmark-review JOURNAL REVIEW` prints a separate report without making
model calls. The reviewer supplies JSON with `version: 1`, a nonempty `reviewer` and a Boolean
`synthetic`. Its `pairs` list covers each saved case once, with the case `id`, an independent
`hasDefect` judgment and two `arms` entries. Each entry names the `arm` (`baseline` or `elenxis`),
copies its exact `response` from the journal and gives `accepted` as a Boolean. Mark an accepted
diagnosis only when it correctly describes a defect. The importer checks the annotation's
attribution and correspondence to the journal. The provenance of the judgment comes from the
reviewer supplying it.

The report gives exact counts for accepted diagnoses over reported diagnoses (precision) and over
cases with defects (recall). A failed or abstaining arm misses a defect in the recall denominator. A
zero denominator or a run with unattempted pairs gives `unknown`. Version 1 journals predating the
missing-pair count give unknown precision and recall and an unknown `unattemptedPairs`. Optional
`reviewMillis`, `ownerMillis` and `humanCost` (with `currency` and `minorUnits`) report supplied
observations.

## Relation evidence

`SpecTools.RelationAudit.review` accepts an admissibility predicate, a nonempty list of (requirement
ID, relation declaration) pairs, a scope and optional positive and negative theorem names. Every
member constrains the same input and the same output, whose type can depend on the input. Supply the
exact group whose compatibility matters.

| Scope | Obligation |
| --- | --- |
| `inhabited` | Some admissible input has a shared output. |
| `total` | Every admissible input has a shared output. This existential in Prop supplies no executable implementation. |
| `uniqueOutputs` | Each admissible input has at most one shared output. Request explicitly when required. |
| `missingAt x` | The named input is admissible and admits no shared output. |
| `admitsAt x y` | The named input is admissible and the named output satisfies every member there. |

A positive certificate establishes exactly the requested scope. A negative certificate proves its
negation. Both polarities are inspected under the audit's axiom policy. The result records each
certificate and reports established, refuted, unresolved or conflicting evidence. Totality can hold
vacuously when the admissible domain is empty. The [regression
example](../fixtures/RelationReview.lean) checks compatible pairs and a jointly impossible triple.

Mutation campaigns can toggle an outer order comparison or equality, negate a predicate, exchange an
outer universal and existential quantifier, or shift the right operand of a natural-number order
comparison by one. Lowering zero yields zero. Changing order requires the target order instance on
the operand type. A generated candidate still needs a checked certificate for each claimed
difference. A distinguishing input gives the owner a concrete semantic question.

### Replay and requirement views

Structured audit, gaps, relation, mutation, adversarial and discrimination reports carry a fingerprint of
their review inputs, Lean version, reachable declarations and the Elenxis declarations reachable
from the producer. The gaps fingerprint includes the question, schema, backend, timeout, reading
count, review mode and ledger. Matching inputs do not predict what a model will answer.
Changes outside the Lean environment, including provider updates behind a model name, need separate
provenance. Relation, mutation and
adversarial callers can supply `requirementsFile` to include the contents of an external prose
document. An audit binds the quoted row clauses. Discrimination binds the supplied key, findings and
review decisions. Keep the original inputs for replay. These structural hashes detect edits in
trusted local artifacts. They provide no cryptographic authentication. Signed owner decisions use
their separate signature and snapshot checks.

Run `lake exe spec-tools evidence-view ID manifest.json` on a JSON array. Each entry has a `report`
containing a saved JSON report and an optional `current` containing the corresponding report
regenerated from current inputs. Use a trusted replay of the same check. A report without a replay
or a verifiable specification identity has unknown freshness. Older fingerprints lacking a producer
build also have unknown freshness within the same snapshot.

Set `set_option specTools.evidenceManifest "specification.json"` in each review driver to supply
the same complete manifest, even when auditing different subsets. For example:

```json
{"project":"loans","requirements":[{"id":"minors","clause":"Refuse minors.","declarations":["Loans.refuses"]}]}
```

Use a distinct project key for each project. The snapshot covers the ordered manifest, its
declaration closure and Lean version. Changing the manifest order changes the snapshot. Reports
without a common snapshot appear in separate groups. Within a group, arrays refer to source indices
in that group. Stale results appear under `staleEvidence`. A saved owner verification is historical.
Only a trusted current verifier report for the same receipt and project supplies current validity.
The view itself runs neither the verifier nor the proof checker.

The output groups formal declarations, domain checks, relation and group claims, gaps, adversarial
and mutation findings, discrimination, obligations and owner decisions by requirement ID. Each item
cites its source index. Adversarial claims join by a subject theorem named in an audit row. Use one
project manifest throughout a review. Relation audits accept an optional ledger and expected truth
value. Inspect the association status for missing, mismatched, ambiguous or stale links. A refuted
claim remains visible even when its expected polarity is unspecified. The defects dimension requires
an explicit expectation, evidence against it and validated associations. Ledger membership alone
does not establish correspondence to the prose. An empty dimension
means no associated evidence was supplied. A stale finding remains available for inspection.
Semantic completeness and owner agreement require independent review.

Check `associationIssues` for missing, ambiguous, mismatched, stale or author-supplied links.
Standalone reviews retain their mathematical certificates in the source report. A mutation names
the original predicate, a discrimination names its reference, and a collective relation requires
validated links for every member. Older reports without these links may need a replay.

`pendingSemanticDecisions` carries questions from mutation and discrimination reviews and undecided
gap findings, with their source evidence and specification context. A signed receipt does not
answer those questions. `pendingApproval` tracks owner decisions separately.

An owner report exposes `signatureAuthenticity`, `snapshotFreshness` and `contractConformance`.
A valid current decision with an unchecked or failed contract comparison has `ownerAcceptance`
of `partial`. Only a completed comparison can produce `verified`. If verification stops before
emitting a report, current validity remains unassessed. Replay the verifier to assess it.

## Running

```bash
lake build
lake env lean path/to/Spec.lean
lake test
```

On a shared machine, run `ELENXIS_SERIAL_TESTS=1 LEAN_NUM_THREADS=1 lake test` to execute
the test groups and their nested cases sequentially.

`lake build` builds the library and `spec-tools`; `lake env lean` checks a specification and runs
its `#eval` lines (the audit, and `gaps` when the specification asks for it); `lake test` runs the
tests, which call no model. `spec-tools` with no arguments lists its commands. The toolchain is
`leanprover/lean4:v4.36.0`, with no dependencies.

## What is proved

Each pure core has its `*Proofs` module: the ledger's verdicts, the table reader, the clause
comparison, the gaps the ledger decides, the tests' findings, the model interface's invocations, the
generator and the scorer. The effectful layers (running Lean's environment queries, a model, pytest)
are tested.
