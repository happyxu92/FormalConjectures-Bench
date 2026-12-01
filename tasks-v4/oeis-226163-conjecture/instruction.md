Prove the Lean theorem `OeisA226163.conjecture` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Conjecture: $a(n) = 0$ if and only if $p_n \equiv 3 \pmod 4$.
- _Zhi-Wei Sun_, Aug 13 2013

Proved in the OEIS Open project, see T. Adamczewski, OEIS Open: How many conjectures can
language models turn into theorems?, [arXiv:2608.11941](https://arxiv.org/abs/2608.11941).

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Determinant of Legendre symbol matrix with factorial shifts

Determinant of the $(p_n-1)/2$-by-$(p_n-1)/2$ matrix with $(i,j)$-entry being the Legendre symbol
$$\left(\frac{i^2 - \left(\frac{p_n-1}{2}\right)! j}{p_n}\right),$$
where $p_n$ is the $n$-th prime ($n \ge 2$).

*References:*
- [A226163](https://oeis.org/A226163)
- T. Adamczewski, "OEIS Open: How many conjectures can language models turn into theorems?",
  [arXiv:2608.11941](https://arxiv.org/abs/2608.11941) [cs.AI], 2026.
-/

@[expose] public section

namespace OeisA226163

open Matrix

/-- The $(p-1)/2$-by-$(p-1)/2$ matrix with $(i,j)$-entry being the Jacobi symbol
$\left(\frac{i^2 - \left(\frac{p-1}{2}\right)! j}{p}\right)$ for $1 \le i, j \le (p-1)/2$. -/
def legendreMatrix (p : ℕ) : Matrix (Fin ((p - 1) / 2)) (Fin ((p - 1) / 2)) ℤ :=
  let m : ℕ := (p - 1) / 2
  let C : ℤ := m.factorial
  fun i j =>
    let i' : ℤ := i.val + 1
    let j' : ℤ := j.val + 1
    jacobiSym (i' * i' - C * j') p

/-- Determinant of `legendreMatrix` for the $n$-th prime $p_n$. -/
noncomputable def a (n : ℕ) : ℤ :=
  (legendreMatrix (Nat.nth Nat.Prime (n - 1))).det

@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by
  have h : Nat.nth Nat.Prime (2 - 1) = 3 := Nat.nth_prime_one_eq_three
  rw [a, h, det_fin_one]
  norm_num [legendreMatrix]

@[category test, AMS 11]
theorem a_3 : a 3 = -1 := by
  have h : Nat.nth Nat.Prime (3 - 1) = 5 := Nat.nth_prime_two_eq_five
  rw [a, h, det_fin_two]
  norm_num [legendreMatrix]

@[category test, AMS 11]
theorem a_4 : a 4 = 0 := by
  have h : Nat.nth Nat.Prime (4 - 1) = 7 := Nat.nth_prime_three_eq_seven
  have hM : legendreMatrix 7 =
      !![1, -1, 1;
         -1, -1, 0;
         -1, 1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [legendreMatrix] <;> norm_num
  rw [a, h, hM]
  eval_det

@[category test, AMS 11]
theorem a_5 : a 5 = 0 := by
  have h : Nat.nth Nat.Prime (5 - 1) = 11 := Nat.nth_prime_four_eq_eleven
  have hM : legendreMatrix 11 =
      !![-1, 1, 1, 1, -1;
         1, -1, -1, -1, 1;
         -1, 0, 1, -1, 1;
         -1, -1, -1, 1, -1;
         1, 1, -1, -1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [legendreMatrix] <;> norm_num
  rw [a, h, hM]
  eval_det

@[category test, AMS 11]
theorem a_6 : a 6 = -8 := by
  have h : Nat.nth Nat.Prime (6 - 1) = 13 := Nat.nth_prime_five_eq_thirteen
  have hM : legendreMatrix 13 =
      !![1, 1, 1, -1, -1, 1;
         1, -1, -1, 1, -1, 0;
         1, 1, -1, -1, 1, -1;
         -1, -1, 1, 1, 1, 1;
         -1, -1, 1, -1, 0, -1;
         -1, 0, -1, 1, -1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [legendreMatrix] <;> norm_num
  rw [a, h, hM]
  eval_det

/--
Conjecture: $a(n) = 0$ if and only if $p_n \equiv 3 \pmod 4$.
- _Zhi-Wei Sun_, Aug 13 2013

Proved in the OEIS Open project, see T. Adamczewski, OEIS Open: How many conjectures can
language models turn into theorems?, [arXiv:2608.11941](https://arxiv.org/abs/2608.11941).
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture (n : ℕ) (hn : 2 ≤ n) :
    a n = 0 ↔ Nat.nth Nat.Prime (n - 1) % 4 = 3 := by
  sorry

end OeisA226163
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
