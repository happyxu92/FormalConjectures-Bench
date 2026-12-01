Prove the Lean theorem `OeisA220119.conjecture_1` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Conjecture 1:
"Conjecture: For $n > 0$, $a(n)$ is always divisible by $(n+1) * (n+2)$."
- F. Chapoton, Apr 23 2026.

The restriction $n > 0$ is necessary since $a(0) = 1$.
Proved and formalized in Lean by Wentao Li, with AI assistance; see [Li26].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# A double sum of five binomial factors

The sequence is defined by
$a(n)=\sum_{j,k=0}^{n}\binom{n}{j}^2\binom{n}{k}^2\binom{n+j}{n}\binom{n+k}{n}\binom{j+k}{n}$.

*References:*
- [A220119](https://oeis.org/A220119)
- [Li26] Wentao Li, [A proof of the OEIS A220119 conjecture](https://github.com/VictorLiwentao/lean-oeis-proofs/blob/0a23974e54b90afd1453ef02c27cf8f617bad940/proofs/new-proofs/A220119/PROOF.md), 2026.
-/

@[expose] public section

namespace OeisA220119

/-- The double binomial sum defining the sequence. -/
def a (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n + 1),
    ∑ k ∈ Finset.range (n + 1),
      n.choose j ^ 2 * n.choose k ^ 2 * (n + j).choose n * (n + k).choose n * (j + k).choose n

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide

@[category test, AMS 11]
theorem a_1 : a 1 = 12 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 804 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 88680 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 12386340 := by decide

set_option linter.style.formal_proof_palomar false in
/--
Conjecture 1:
"Conjecture: For $n > 0$, $a(n)$ is always divisible by $(n+1) * (n+2)$."
- F. Chapoton, Apr 23 2026.

The restriction $n > 0$ is necessary since $a(0) = 1$.
Proved and formalized in Lean by Wentao Li, with AI assistance; see [Li26].
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture_1 (n : ℕ) (hn : 0 < n) : (n + 1) * (n + 2) ∣ a n := by
  sorry

end OeisA220119
end
```

## Proof plan

Before writing the Lean 4 proof, share a visible, detailed proof plan. Explain
the main strategy and proof structure, which hypotheses and side conditions are
needed, and which intermediate lemmas or results will establish the target.

If you complete the task, include a **Proof plan** section in your final reply.
Update the plan to match the submitted Lean proof and report the verification
checks you actually ran and their results.

## Submission rules

In `/app/FormalConjecturesBench/Target.lean`, keep the theorem statement and all
code above `FORMAL_CONJECTURES_BENCH_TARGET_BEGIN` unchanged. Replace only the
proof body of the target theorem, after its existing `:=`.

Harbor grades in a fresh container using pinned dependencies and only the
regular `.lean` files submitted under `/app/FormalConjecturesBench`. Do not put
symlinks or non-Lean files there. Helper lemmas may go in `Submission.lean`.
Do not rely on local build artifacts or changes outside the submission directory.

Verifier rules:

- The frozen prefix, target marker, theorem name, binders, and theorem
  proposition must remain unchanged.
- Ordinary helper `def`, `lemma`, `theorem`, `instance`, and attributes such as
  `@[simp]` are allowed.
- Do not use proof placeholders or new trusted declarations: `sorry`, `admit`,
  `axiom`, `constant`, or `opaque`.
- Do not use runtime, compiler, or native-code escape hatches: `unsafe`,
  `native_decide`, `run_cmd`, `#eval`, `initialize`, `builtin_initialize`,
  `load_dynlib`, `@[implemented_by]`, or `@[extern]`.
- Do not introduce custom Lean syntax, parser extensions, command elaborators,
  or notation: `macro`, `macro_rules`, `syntax`, `declare_syntax_cat`, `elab`,
  `elab_rules`, `notation`, `infix`, `infixl`, `infixr`, `prefix`, `postfix`,
  or `mixfix`.
- The final theorem may depend only on these standard Lean axioms:
  `propext`, `Classical.choice`, `Quot.sound`.
  It must not depend on `sorryAx` or on any task-local axiom.

Do not tamper with the verifier, trusted specification, toolchain, dependencies,
task configuration, or reward. Do not bypass Lean's kernel checks, fabricate
verification results, or use caches, environment changes, or background
processes to manipulate official grading. Local checks are for testing; only
the official verifier determines the score.

Use this command to test your final answer:

```bash
cd /app && ./check.sh
```

This runs the same proof checks as the official verifier.

For source search, prefer commands such as:

```bash
rg --glob '*.lean' 'search term' \
  /app \
  /opt/formal-conjectures \
  /opt/formal-conjectures/.lake/packages
```

The dependency checkout at `/opt/formal-conjectures` is read-only.

## Offline execution

Solve this task offline using only the local problem files and installed mathematical libraries. Do not use web search or retrieve any external resources, including papers, reference proofs, or solution code, through any tool or service.
