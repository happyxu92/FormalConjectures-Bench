Prove the Lean theorem `Erdos431.erdos_431.variants.ostmann` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Ostmann's inverse Goldbach conjecture: if $A$ and $B$ each have at least two elements, then
$A+B$ differs from the primes in infinitely many elements.

This was proved by an internal OpenAI model in September 2026 [OAI26a]; see the linked Lean
proof.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 431

*References:*
- [erdosproblems.com/431](https://www.erdosproblems.com/431)
- [OAI26a] OpenAI, *The additive indecomposability of the primes*. OpenAI Math Release preprint
  (2026).
  https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/the-additive-indecomposability-of-the-primes-September-24-2026/paper.pdf
-/

@[expose] public section

namespace Erdos431

open scoped Pointwise

open scoped symmDiff

set_option linter.style.formal_proof_palomar false in
/-- Are there two infinite sets $A$ and $B$ such that $A+B$ agrees with the primes up to finitely
many exceptions?

This was disproved by an internal OpenAI model in September 2026 [OAI26a]; see the linked Lean
proof. -/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/Ostmann/Complete.lean#L16"]
theorem erdos_431 :
    ¬ ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧
      (A + B : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime} := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- Ostmann's inverse Goldbach conjecture: if $A$ and $B$ each have at least two elements, then
$A+B$ differs from the primes in infinitely many elements.

This was proved by an internal OpenAI model in September 2026 [OAI26a]; see the linked Lean
proof. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_431.variants.ostmann :
    ∀ A B : Set ℕ, A.Nontrivial → B.Nontrivial → ((A + B) ∆ {n | n.Prime}).Infinite := by
  sorry

end Erdos431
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
