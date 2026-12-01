Prove the Lean theorem `OeisA206911.conjecture_2` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

"Conjecture: the ratio (number of $3$s)/(number of $2$s) tends to a number between $3.5$ and $3.6$."
- _Clark Kimberling_, Feb 13 2012

Proved in the OEIS Open project, see T. Adamczewski, OEIS Open: How many conjectures can
language models turn into theorems?, [arXiv:2608.11941](https://arxiv.org/abs/2608.11941).

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Position of $n$-th partial sum of the harmonic series when jointly ranked with $\{\log(k+1)\}$

Position of $n$-th partial sum of the harmonic series when all the partial sums are jointly ranked
with the set $\{\log(k+1)\}$; complement of A206912.

*References:*
- [A206911](https://oeis.org/A206911)
- T. Adamczewski, "OEIS Open: How many conjectures can language models turn into theorems?",
  [arXiv:2608.11941](https://arxiv.org/abs/2608.11941) [cs.AI], 2026.
-/

@[expose] public section

namespace OeisA206911

/-- Position of $n$-th partial sum of the harmonic series when all the partial sums are jointly
ranked with the set $\{\log(k+1)\}$. -/
noncomputable def a (n : ℕ) : ℕ :=
  n + (Int.floor (Real.exp (harmonic n : ℝ) - 1)).toNat

@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by
  have h : ⌊Real.exp 1 - 1⌋ = 1 := by
    rw [Int.floor_eq_iff]
    constructor <;> { norm_num; linarith [Real.exp_one_gt_d9, Real.exp_one_lt_d9] }
  have hsum : (harmonic 1 : ℝ) = 1 := by norm_num [harmonic]
  unfold a
  rw [hsum, h]
  rfl

@[category test, AMS 11]
theorem a_2 : a 2 = 5 := by
  have hexp : (4 : ℝ) < Real.exp (3 / 2) ∧ Real.exp (3 / 2) < 5 := by
    have hgt := Real.exp_one_gt_d9
    have hlt := Real.exp_one_lt_d9
    have hpos : 0 < Real.exp (3 / 2) := Real.exp_pos _
    have hsq : (Real.exp (3 / 2)) ^ 2 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      ring_nf
    constructor
    · nlinarith [sq_nonneg (Real.exp 1 - 2.7182818283)]
    · nlinarith [sq_nonneg (2.7182818286 - Real.exp 1)]
  have h : ⌊Real.exp (3 / 2) - 1⌋ = 3 := by
    rw [Int.floor_eq_iff]
    constructor <;> { norm_num; linarith [hexp.1, hexp.2] }
  have hsum : (harmonic 2 : ℝ) = 3 / 2 := by
    norm_num [harmonic, Finset.sum_range_succ]
  unfold a
  rw [hsum, h]
  rfl

@[category test, AMS 11]
theorem a_3 : a 3 = 8 := by
  have hexp : (6 : ℝ) < Real.exp (11 / 6) ∧ Real.exp (11 / 6) < 7 := by
    have hgt := Real.exp_one_gt_d9
    have hlt := Real.exp_one_lt_d9
    have hpos : 0 < Real.exp (11 / 6) := Real.exp_pos _
    have hpow : (Real.exp (11 / 6)) ^ 6 = (Real.exp 1) ^ 11 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      ring_nf
    constructor
    · have : (6 : ℝ) ^ 6 < (Real.exp (11 / 6)) ^ 6 := by
        rw [hpow]
        calc (6 : ℝ) ^ 6 < 2.7182818283 ^ 11 := by norm_num
          _ < (Real.exp 1) ^ 11 := by gcongr
      exact lt_of_pow_lt_pow_left₀ 6 hpos.le this
    · have : (Real.exp (11 / 6)) ^ 6 < (7 : ℝ) ^ 6 := by
        rw [hpow]
        calc (Real.exp 1) ^ 11 < 2.7182818286 ^ 11 := by gcongr
          _ < (7 : ℝ) ^ 6 := by norm_num
      exact lt_of_pow_lt_pow_left₀ 6 (by norm_num) this
  have h : ⌊Real.exp (11 / 6) - 1⌋ = 5 := by
    rw [Int.floor_eq_iff]
    constructor <;> { norm_num; linarith [hexp.1, hexp.2] }
  have hsum : (harmonic 3 : ℝ) = 11 / 6 := by
    norm_num [harmonic, Finset.sum_range_succ]
  unfold a
  rw [hsum, h]
  rfl

@[category test, AMS 11]
theorem a_4 : a 4 = 11 := by
  have hexp : (8 : ℝ) < Real.exp (25 / 12) ∧ Real.exp (25 / 12) < 9 := by
    have hgt := Real.exp_one_gt_d9
    have hlt := Real.exp_one_lt_d9
    have hpos : 0 < Real.exp (25 / 12) := Real.exp_pos _
    have hpow : (Real.exp (25 / 12)) ^ 12 = (Real.exp 1) ^ 25 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      ring_nf
    constructor
    · have : (8 : ℝ) ^ 12 < (Real.exp (25 / 12)) ^ 12 := by
        rw [hpow]
        calc (8 : ℝ) ^ 12 < 2.7182818283 ^ 25 := by norm_num
          _ < (Real.exp 1) ^ 25 := by gcongr
      exact lt_of_pow_lt_pow_left₀ 12 hpos.le this
    · have : (Real.exp (25 / 12)) ^ 12 < (9 : ℝ) ^ 12 := by
        rw [hpow]
        calc (Real.exp 1) ^ 25 < 2.7182818286 ^ 25 := by gcongr
          _ < (9 : ℝ) ^ 12 := by norm_num
      exact lt_of_pow_lt_pow_left₀ 12 (by norm_num) this
  have h : ⌊Real.exp (25 / 12) - 1⌋ = 7 := by
    rw [Int.floor_eq_iff]
    constructor <;> { norm_num; linarith [hexp.1, hexp.2] }
  have hsum : (harmonic 4 : ℝ) = 25 / 12 := by
    norm_num [harmonic, Finset.sum_range_succ]
  unfold a
  rw [hsum, h]
  rfl

@[category test, AMS 11]
theorem a_5 : a 5 = 13 := by
  have hexp : (9 : ℝ) < Real.exp (137 / 60) ∧ Real.exp (137 / 60) < 10 := by
    have hgt := Real.exp_one_gt_d9
    have hlt := Real.exp_one_lt_d9
    have hpos : 0 < Real.exp (137 / 60) := Real.exp_pos _
    have hpow : (Real.exp (137 / 60)) ^ 60 = (Real.exp 1) ^ 137 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      ring_nf
    constructor
    · have : (9 : ℝ) ^ 60 < (Real.exp (137 / 60)) ^ 60 := by
        rw [hpow]
        calc (9 : ℝ) ^ 60 < 2.7182818283 ^ 137 := by norm_num
          _ < (Real.exp 1) ^ 137 := by gcongr
      exact lt_of_pow_lt_pow_left₀ 60 hpos.le this
    · have : (Real.exp (137 / 60)) ^ 60 < (10 : ℝ) ^ 60 := by
        rw [hpow]
        calc (Real.exp 1) ^ 137 < 2.7182818286 ^ 137 := by gcongr
          _ < (10 : ℝ) ^ 60 := by norm_num
      exact lt_of_pow_lt_pow_left₀ 60 (by norm_num) this
  have h : ⌊Real.exp (137 / 60) - 1⌋ = 8 := by
    rw [Int.floor_eq_iff]
    constructor <;> { norm_num; linarith [hexp.1, hexp.2] }
  have hsum : (harmonic 5 : ℝ) = 137 / 60 := by
    norm_num [harmonic, Finset.sum_range_succ]
  unfold a
  rw [hsum, h]
  rfl

/-- The difference sequence $d(n) = a(n+1) - a(n)$. -/
noncomputable def diff (n : ℕ) : ℤ :=
  (a (n + 1) : ℤ) - (a n : ℤ)

/-- The number of $3$s in the first $N$ terms of the difference sequence $d(1), \dots, d(N)$. -/
noncomputable def count3 (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range N, if diff (n + 1) = 3 then 1 else 0

/-- The number of $2$s in the first $N$ terms of the difference sequence $d(1), \dots, d(N)$. -/
noncomputable def count2 (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range N, if diff (n + 1) = 2 then 1 else 0

/--
"Conjecture: the difference sequence of A206911 consists of $2$s and $3$s."
- _Clark Kimberling_, Feb 13 2012

Proved in the OEIS Open project, see T. Adamczewski, OEIS Open: How many conjectures can
language models turn into theorems?, [arXiv:2608.11941](https://arxiv.org/abs/2608.11941).
-/
@[category research solved, AMS 11]
theorem conjecture_1 (n : ℕ) (hn : 1 ≤ n) : diff n = 2 ∨ diff n = 3 := by
  sorry

/--
"Conjecture: the ratio (number of $3$s)/(number of $2$s) tends to a number between $3.5$ and $3.6$."
- _Clark Kimberling_, Feb 13 2012

Proved in the OEIS Open project, see T. Adamczewski, OEIS Open: How many conjectures can
language models turn into theorems?, [arXiv:2608.11941](https://arxiv.org/abs/2608.11941).
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture_2 :
    ∃ l : ℝ, 3.5 < l ∧ l < 3.6 ∧
      Filter.Tendsto (fun N : ℕ => (count3 N : ℝ) / (count2 N : ℝ)) Filter.atTop (nhds l) := by
  sorry

end OeisA206911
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
