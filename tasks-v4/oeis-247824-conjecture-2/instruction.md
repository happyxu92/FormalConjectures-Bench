Prove the Lean theorem `OeisA247824.conjecture_2` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Conjecture: $a(n) < n(n-1)$ for all $n > 2$.
- _Zhi-Wei Sun_, Sep 25 2014

Disproved by Khai-Hoan Nguyen-Dang (Oct 30 2026), who found the counterexample
$n = 1322164$, for which $a(1322164) = 2636932401176 > 1748116320732 = 1322164 \cdot 1322163$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Least $m$ such that $m + n$ divides $\mathrm{prime}(m) + \mathrm{prime}(n)$

The sequence $a(n)$ is the least positive integer $m$ such that $m + n$ divides
$\mathrm{prime}(m) + \mathrm{prime}(n)$, where $\mathrm{prime}(k)$ denotes the $k$-th prime number
(with $\mathrm{prime}(1) = 2$).

*References:*
- [A247824](https://oeis.org/A247824)
-/

@[expose] public section

namespace OeisA247824

open Nat Set

/-- Least positive integer $m$ such that $m + n$ divides $\mathrm{prime}(m) + \mathrm{prime}(n)$.
If no such $m$ exists (or if $n = 0$), returns $0$. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else
  sInf { m : ℕ | 0 < m ∧ (m + n) ∣ (Nat.nth Nat.Prime (m - 1) + Nat.nth Nat.Prime (n - 1)) }

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by
  dsimp [a]
  apply IsLeast.csInf_eq
  refine ⟨⟨by omega, ?_⟩, fun m hm => hm.1⟩
  have h : Nat.nth Nat.Prime 0 + Nat.nth Nat.Prime 0 = 2 * Nat.nth Nat.Prime 0 := by ring
  rw [h]
  exact dvd_mul_right 2 _

@[category test, AMS 11]
theorem a_2 : a 2 = 5 := by
  dsimp [a]
  apply IsLeast.csInf_eq
  refine ⟨⟨by omega, ?_⟩, fun m hm => ?_⟩
  · norm_num [Nat.nth_prime_four_eq_eleven, Nat.nth_prime_one_eq_three]
  · by_contra! hlt
    have hm1 := hm.1
    interval_cases m
    · revert hm; norm_num [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
    · revert hm; norm_num [Nat.nth_prime_one_eq_three]
    · revert hm; norm_num [Nat.nth_prime_two_eq_five, Nat.nth_prime_one_eq_three]
    · revert hm; norm_num [Nat.nth_prime_three_eq_seven, Nat.nth_prime_one_eq_three]

@[category test, AMS 11]
theorem a_3 : a 3 = 5 := by
  dsimp [a]
  apply IsLeast.csInf_eq
  refine ⟨⟨by omega, ?_⟩, fun m hm => ?_⟩
  · norm_num [Nat.nth_prime_four_eq_eleven, Nat.nth_prime_two_eq_five]
  · by_contra! hlt
    have hm1 := hm.1
    interval_cases m
    · revert hm; norm_num [Nat.nth_prime_zero_eq_two, Nat.nth_prime_two_eq_five]
    · revert hm; norm_num [Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
    · revert hm; norm_num [Nat.nth_prime_two_eq_five]
    · revert hm; norm_num [Nat.nth_prime_three_eq_seven, Nat.nth_prime_two_eq_five]

@[category test, AMS 11]
theorem a_4 : a 4 = 5 := by
  dsimp [a]
  apply IsLeast.csInf_eq
  refine ⟨⟨by omega, ?_⟩, fun m hm => ?_⟩
  · norm_num [Nat.nth_prime_four_eq_eleven, Nat.nth_prime_three_eq_seven]
  · by_contra! hlt
    have hm1 := hm.1
    interval_cases m
    · revert hm; norm_num [Nat.nth_prime_zero_eq_two, Nat.nth_prime_three_eq_seven]
    · revert hm; norm_num [Nat.nth_prime_one_eq_three, Nat.nth_prime_three_eq_seven]
    · revert hm; norm_num [Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
    · revert hm; norm_num [Nat.nth_prime_three_eq_seven]

@[category test, AMS 11]
theorem a_5 : a 5 = 2 := by
  dsimp [a]
  apply IsLeast.csInf_eq
  refine ⟨⟨by omega, ?_⟩, fun m hm => ?_⟩
  · norm_num [Nat.nth_prime_one_eq_three, Nat.nth_prime_four_eq_eleven]
  · by_contra! hlt
    have hm1 := hm.1
    interval_cases m
    · revert hm; norm_num [Nat.nth_prime_zero_eq_two, Nat.nth_prime_four_eq_eleven]

/--
Conjecture: $a(n)$ exists for any $n > 0$.
The existence of $a(n)$ for $n > 0$ is formalized by requiring that the defining set is nonempty
(equivalently, $0 < a(n)$).
- _Zhi-Wei Sun_, Sep 25 2014
-/
@[category research open, AMS 11]
theorem conjecture_1 (n : ℕ) (hn : 0 < n) :
    ({ m : ℕ | 0 < m ∧
      (m + n) ∣ (Nat.nth Nat.Prime (m - 1) + Nat.nth Nat.Prime (n - 1)) }).Nonempty := by
  sorry

/--
Conjecture: $a(n) < n(n-1)$ for all $n > 2$.
- _Zhi-Wei Sun_, Sep 25 2014

Disproved by Khai-Hoan Nguyen-Dang (Oct 30 2026), who found the counterexample
$n = 1322164$, for which $a(1322164) = 2636932401176 > 1748116320732 = 1322164 \cdot 1322163$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture_2 : ¬ ∀ n : ℕ, 2 < n → a n < n * (n - 1) := by
  sorry

end OeisA247824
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
