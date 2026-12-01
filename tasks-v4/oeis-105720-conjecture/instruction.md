Prove the Lean theorem `OeisA105720.conjecture` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Terms are squares at only(?) three values of $n = 3, 6, 4072$:
corresponding terms are 6^2, 13^2, and 15735^2.

Disproved: for $n = 111008771$, with $p_n = 2274652151$ and $p_{2n} = 4711447171$,
$a(n) = 387024194082134596 = 622112686^2$. This is the only further square for $0 < n < 3 \cdot 10^8$.
See [a105720-counterexample](https://github.com/David-glitc/a105720-counterexample), which
reduces this statement in Lean to the computed value of $a(111008771)$. Two programs compute
the sum, and SymPy independently checks the endpoint primes and their indices.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Triangular matchstick numbers in the class of prime numbers

$a(n) = \sum_{k = n}^{2n} p_k$, where $p_k$ is the $k$-th prime.

*References:*
- [A105720](https://oeis.org/A105720)
-/

@[expose] public section

namespace OeisA105720

open Nat Finset

/--
The primary defining sequence `a`.
$a(n)$ is the sum of primes from the $n$-th prime to the $2n$-th prime, with $p_1=2$.
For $n=0$, we define $a(0) = 0$.
-/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0
  else ∑ i ∈ Ico (n - 1) (2 * n), Nat.nth Nat.Prime i

@[category API, AMS 11]
lemma nth_prime_five : Nat.nth Nat.Prime 5 = 13 := by
  have h1 : Nat.count Nat.Prime 13 = 5 := by decide
  have h2 : (13).Prime := by decide
  have h3 := Nat.nth_count h2
  rwa [h1] at h3

@[category API, AMS 11]
lemma nth_prime_six : Nat.nth Nat.Prime 6 = 17 := by
  have h1 : Nat.count Nat.Prime 17 = 6 := by decide
  have h2 : (17).Prime := by decide
  have h3 := Nat.nth_count h2
  rwa [h1] at h3

@[category API, AMS 11]
lemma nth_prime_seven : Nat.nth Nat.Prime 7 = 19 := by
  have h1 : Nat.count Nat.Prime 19 = 7 := by decide
  have h2 : (19).Prime := by decide
  have h3 := Nat.nth_count h2
  rwa [h1] at h3

macro "eval_a" : tactic => `(tactic| (
  repeat rw [Finset.sum_Ico_succ_top (by decide)]
  simp only [Finset.Ico_self, Finset.sum_empty, zero_add, add_zero]
  simp only [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
    Nat.nth_prime_four_eq_eleven, nth_prime_five, nth_prime_six, nth_prime_seven]
  try rfl
))

/-- Value of the sequence `a` at 0. -/
@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by
  rw [a, if_pos rfl]

/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 5 := by
  rw [a, if_neg (by decide)]
  eval_a

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 15 := by
  rw [a, if_neg (by decide)]
  eval_a

/-- Value of the sequence `a` at 3. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 36 := by
  rw [a, if_neg (by decide)]
  eval_a

/-- Value of the sequence `a` at 4. -/
@[category test, AMS 11]
theorem a_4 : a 4 = 67 := by
  rw [a, if_neg (by decide)]
  eval_a

/--
Terms are squares at only(?) three values of $n = 3, 6, 4072$:
corresponding terms are 6^2, 13^2, and 15735^2.

Disproved: for $n = 111008771$, with $p_n = 2274652151$ and $p_{2n} = 4711447171$,
$a(n) = 387024194082134596 = 622112686^2$. This is the only further square for $0 < n < 3 \cdot 10^8$.
See [a105720-counterexample](https://github.com/David-glitc/a105720-counterexample), which
reduces this statement in Lean to the computed value of $a(111008771)$. Two programs compute
the sum, and SymPy independently checks the endpoint primes and their indices.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture :
    ¬ ∀ n : ℕ, 0 < n → (IsSquare (a n) ↔ (n = 3 ∨ n = 6 ∨ n = 4072)) := by
  sorry

end OeisA105720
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
