# Worked examples and recorded results

## Your first relation review

A booking request needs an available slot. Suppose the first draft admits every request,
including one made when zero slots remain. Save this as `MyReview.lean` in the checkout:

```lean
import SpecTools.RelationAudit

namespace Booking
open SpecTools.RelationAudit

def admitted (_slots : Nat) : Prop := True
def available (slots choice : Nat) : Prop := choice < slots

theorem noSlot : ¬ total admitted available := by
  intro offers
  obtain ⟨slot, h⟩ := offers 0 trivial
  exact Nat.not_lt_zero slot h

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let report ← review ⟨``admitted, [("booking", ``available)], .total, [], [``noSlot]⟩
  IO.println report.compress
end Booking
```

Run `lake env lean MyReview.lean`. Look for `"scope":"total"`, the accepted negative certificate
and `"status":"refuted"`. The check succeeds because the certificate proves that the requested
guarantee fails. The ID is an author-supplied annotation in this standalone review.
Remove the certificate from the last list and rerun: the status becomes `unresolved`.
Should a request with zero slots be excluded, or should “no slot available” be a valid outcome?
Those decisions lead to different contracts. Once the owner chooses, record the clause and bind it
to the declaration as shown in the [reference](reference.md#replay-and-requirement-views).

The examples below include recorded model responses. Use the linked fixtures to reproduce the formal checks. Commands use the repository root as their working directory.

## Age limit (synthetic)

[`examples/age-limit`](../examples/age-limit) is a synthetic demonstration, using a deliberately incorrect age limit.
The requirement, `loans.md`:

```markdown
1. A loan is refused to an applicant under 18.
```

The specification, `Wrong.lean`, formalizes the limit as 16, proves its theorem, and gives a witness
that its hypothesis can hold:

```lean
def decide (age : Nat) : Decision := if age < 16 then .refused else .approved

theorem refuses_minors (age : Nat) (h : age < 16) : decide age = .refused := by
  simp [decide, h]

theorem minor_exists : ∃ age : Nat, ∃ _h : age < 16, True := ⟨15, by decide, trivial⟩
```

**Lean accepts it.** `lake env lean examples/age-limit/Wrong.lean` runs the audit, which needs no
model:

```text
proved: minors: A loan is refused to an applicant under 18.
  AgeLimit.refuses_minors : ∀ (age : Nat), age < 16 → AgeLimit.decide age = AgeLimit.Decision.refused
    axioms: [propext]
  checked inhabitation evidence: AgeLimit.minor_exists for AgeLimit.refuses_minors
    ∃ age _h, True
    axioms: []
1 rows: 1 proved, 0 conditional, 0 unknown nonvacuity, 0 inconsistent premises, 0 not stated (1 judged)
```

**`gaps` finds the mismatch.** With a model configured,
`SPEC_TOOLS_BACKEND=$PWD/examples/backend.json lake env lean examples/age-limit/Wrong.lean` adds:

```text
Requirements check: process adapter claude-code; model claude-opus-5-5; effort medium; destination note: Anthropic, through the Claude Code login
too weak: minors: The statement only covers ages below 16 (age < 16). The clause requires refusal for every applicant under 18, so ages 16 and 17 are not covered.
1 gaps, 0 proposals refused
```

**A person decides.** The finding is a proposal, not a verdict: here the requirement is right and
the formalization wrong, so `Fixed.lean` sets the limit to 18 in the decision and in its theorem.
The same command on it prints `0 gaps, 0 proposals refused`.

The Lean-only runs also check the decision at age 16 in both versions and approval at age 18 in the
corrected version. [Commands for the Lean demonstrations](reference.md#lean-demonstrations)

The outputs above are those of one run each, on Opus (`claude-opus-5-5`) at medium reasoning effort
through Claude Code ([`examples/backend.json`](../examples/backend.json)). A model's wording varies
from run to run, and so can its findings; the audit's lines don't.

## Sorting in Lean 4 (synthetic)

With the prompt `Sorting spec in Lean 4`, `spec-tools ask` generated this Lean postcondition in its
`lean` field. Lean accepted the definition.

```lean
import Std

/-- The output is nondecreasing and contains exactly the input elements, with multiplicity. -/
def SortPostcondition (input output : List Nat) : Prop :=
  output.Pairwise (fun a b => a ≤ b) ∧ output.Perm input
```

<details> <summary>Full output from ask</summary>

```text
usage: 1 calls; tokens input 17083, cache write 0, cache read 0, output 79; 5391 ms; codex gpt-6.2-sol
{"lean":"import Std\n\n/-- The output is nondecreasing and contains exactly the input elements, with multiplicity. -/\ndef SortPostcondition (input output : List Nat) : Prop :=\n  output.Pairwise (fun a b => a ≤ b) ∧ output.Perm input\n"}
```

</details>

For `draft-review`, the [requirement](../examples/sorting/inventory.json) says that sorting must put
any list of natural numbers in nondecreasing order and preserve every element's multiplicity. Both
drafts below were rejected, with exit status 1.

**Too weak.** This [draft](../examples/sorting/too-weak.json) checks only `output.Pairwise (· ≤ ·)`. It
ignores the input.

```text
uncovered: sorting: The draft supplies no external acceptance cases. For example, input [2, 1, 2] should accept [1, 2, 2] and reject [2, 1, 2], [1, 2], and [1, 2, 2, 3].
too weak: sorting: Statement 0 requires nondecreasing output but ignores the input. It accepts [] for input [2, 1, 2]. Require the output to be a permutation of the input so every element's multiplicity is preserved.
2 gaps, 0 proposals refused
usage: 1 calls; tokens input 17280, cache write 0, cache read 0, output 177; 7811 ms; codex gpt-6.2-sol
```

The `uncovered` line is a separate suggestion to add acceptance cases.

**Too strong.** This [draft](../examples/sorting/too-strong.json) checks order and permutation and adds
`output.length ≤ 10`.

```text
extra: sorting: Statement 0 requires output.length ≤ 10. Since permutation preserves length, inputs with more than 10 elements admit no valid output, even though the requirement applies to every list of natural numbers.
1 gaps, 0 proposals refused
usage: 1 calls; tokens input 16354, cache write 0, cache read 0, output 82; 5489 ms; codex gpt-6.2-sol
```

To replay these calls after building Elenxis, use the [sorting inputs](../examples/sorting) from the
repository root. The diagnostic wording can vary across runs.

```sh
cli=.lake/build/bin/spec-tools
example=examples/sorting
"$cli" ask codex gpt-6.2-sol "$example/proposal.schema.json" "$example/prompt.txt"
"$cli" draft-review codex gpt-6.2-sol "$example/prompt.txt" "$example/inventory.json" "$example/too-weak.json"
"$cli" draft-review codex gpt-6.2-sol "$example/prompt.txt" "$example/inventory.json" "$example/too-strong.json"
```

Run `lake env lean examples/sorting/Countermodels.lean` to check both distinctions without a model.
The first proof shows that the ordered-only predicate admits the empty output for `[2, 1, 2]`. The
second shows that the length cap rejects an eleven-element sorted permutation. The command verifies
both named theorems against the expected direction in the example's score key. The same command
searches a smaller domain of binary inputs and outputs of length at most one. The report states
where the search found no distinction and labels the result outside that domain unknown.

## Historical synthetic evaluation

These historical tables use `legacy_row_match`, which credits a location or its matching quote
against a planted key. A match can have the wrong category or explanation.

Measured with `spec-tools synthetic` on generated requirements, not on production projects. Each
variant is a requirement of 30 rules with its Lean specification, ledger, Python implementation and
property tests, into which the generator plants three *shared blind spots*: clauses the Lean, the
Python and its tests all leave out the same way, so the artifacts agree with each other and only the
prose shows the gap (an exception dropped from all three, an exception written for a rule's twin and
not the rule, a sum checked on one of its two measures). Each finding is scored against a key the
runs never see. Every model call below is Opus (`claude-opus-5-5`) at medium effort.

| Run | Variants | Planted gaps found | False alarms | Time per run (mean) | Tokens per run (mean) |
| --- | --- | --- | --- | --- | --- |
| `gaps` alone | 20, three blind spots each | 60 of 60 | 0 | 126 s for the batch | |
| `gaps` alone, no gap planted (control) | 2 | none to find | 0 | 22 s for the batch | |
| Agent, files only (`baseline`) | 20 | 60 of 60 | 0 | 29 s | 61531 |
| Agent offered the tools (`ledger`) | 20 | 60 of 60 | 6 | 119 s | 161855 |
| Agent handed the tools' reports (`tools`) | 20 | 60 of 60 | 3 | 25 s, the reports apart | 146252, the reports apart |

On these variants Opus finds every planted gap from the files alone, so the tools add no gaps found:
offered the tools, the agent took 4.1 times the time and 2.6 times the tokens. In the `tools` arm
the audit, the tests and `gaps` run before the agent starts, and the time and tokens shown are the
agent's alone. Each false alarm of both arms names a clause beside a planted gap: eight name the
rule whose exception was dropped, reporting its unconditional Lean statement as behaviour the prose
doesn't ask for (the planted gap seen from the rule's side), and one names the exception of a rule
whose sum was planted. The scorer credits only the clause the key names. A test that can tell the
arms apart on Opus needs gaps the bare agent misses.

To replay these historical commands against the original fixture format, use the producer revision.
See [the reference on synthetic experiments](reference.md#the-synthetic-evaluation). Run from
the repository root with an empty `DIR`:

```bash
spec-tools synthetic gvariants 20261107 30 20 0 DIR blind --target python
SPEC_TOOLS_BACKEND=$PWD/examples/backend.json spec-tools synthetic run DIR claude-opus-5-5 claude-opus-5-5
SPEC_TOOLS_BACKEND=$PWD/examples/backend.json spec-tools synthetic run DIR claude-opus-5-5 claude-opus-5-5 tools
SPEC_TOOLS_BACKEND=$PWD/examples/backend.json spec-tools synthetic gapsrun 20261107 30 DIR claude-opus-5-5
```

(`spec-tools` is `.lake/build/bin/spec-tools` after `lake build`.) The limits: the requirements are
generated from templates, so a model may learn their shape; each variant ran once per arm, so the
numbers carry the variance of one run; and the scorer credits a finding by the clause it quotes, or,
for `gaps` alone, by the row it names, so a finding naming the right place for the wrong reason
counts as found.
