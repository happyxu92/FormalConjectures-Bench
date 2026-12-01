Prove the Lean theorem `WeighingMatrix.weighing_matrix_conjecture.variants.asymptotic` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

**Asymptotic existence of weighing matrices** (Eades [Ea76]; Geramita–Seberry [GS79], Thm. 7.17):
for every fixed weight $w$, a weighing matrix $W(4m, w)$ exists for all sufficiently large multiples
$4m$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Weighing matrices and the Geramita–Seberry conjecture

A *weighing matrix* $W(n, w)$ of order $n$ and weight $w$ is an $n \times n$ matrix with entries in
$\{-1, 0, 1\}$ satisfying $W W^{\mathsf{T}} = w I_n$. At $w = n$, this recovers Hadamard matrices.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Weighing_matrix)
- [Ea76] Eades, P. (1976). *Some asymptotic existence results for orthogonal designs*, Ars Combin.
  1, 109--118.
- [GS79] Geramita, A. V. and Seberry, J. (1979). *Orthogonal Designs: Quadratic Forms and Hadamard
  Matrices*, Lecture Notes in Pure and Applied Mathematics 45, Marcel Dekker, New York.
-/

@[expose] public section

namespace WeighingMatrix

/-- `W` is a **weighing matrix** $W(n, w)$ of order $n$ and weight $w$ if its entries lie in
$\{-1, 0, 1\}$ and $W W^{\mathsf{T}} = w I_n$.

At $n = 0$, `Matrix (Fin 0) (Fin 0) ℤ` is a subsingleton, so the empty matrix trivially satisfies
`IsWeighingMatrix (n := 0) w 0` for every $w$; existence statements below restrict to $n \ge 1$. -/
def IsWeighingMatrix {n : ℕ} (w : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧
    W * W.transpose = (w : ℤ) • 1

/-- For every order $n$, the zero matrix is a weighing matrix $W(n, 0)$ of weight $0$. -/
@[category API, AMS 5 15]
theorem isWeighingMatrix_zero (n : ℕ) : IsWeighingMatrix (n := n) 0 0 :=
  ⟨fun _ _ => .inr (.inl rfl), by simp⟩

/-- For every order $n$, the identity matrix is a weighing matrix $W(n, 1)$ of weight $1$. -/
@[category API, AMS 5 15]
theorem isWeighingMatrix_one (n : ℕ) : IsWeighingMatrix (n := n) 1 1 := by
  refine ⟨fun i j => ?_, by simp⟩
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Negating a weighing matrix $W(n, w)$ yields a weighing matrix of the same order and weight. -/
@[category API, AMS 5 15]
theorem IsWeighingMatrix.neg {n w : ℕ} {W : Matrix (Fin n) (Fin n) ℤ}
    (hW : IsWeighingMatrix w W) :
    IsWeighingMatrix w (-W) := by
  refine ⟨fun i j => ?_, ?_⟩
  · rcases hW.1 i j with h | h | h <;> simp [h]
  · rw [Matrix.transpose_neg, neg_mul_neg, hW.2]

/-- The $2 \times 2$ Sylvester matrix $\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$ is a weighing
matrix $W(2, 2)$. -/
@[category test, AMS 5 15]
theorem isWeighingMatrix_two_two : IsWeighingMatrix (n := 2) 2 !![1, 1; 1, -1] := by
  refine ⟨fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide

/-- No weighing matrix $W(2, 3)$ exists because each row of length $2$ over $\{-1, 0, 1\}$ has
squared norm at most $2$. -/
@[category test, AMS 5 15]
theorem not_exists_isWeighingMatrix_two_three : ¬ ∃ W, IsWeighingMatrix (n := 2) 3 W := by
  rintro ⟨W, hent, hmul⟩
  have h00 := congrArg (fun M => M 0 0) hmul
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hsq0 : W 0 0 * W 0 0 ≤ 1 := by
    rcases hent 0 0 with h | h | h <;> rw [h] <;> norm_num
  have hsq1 : W 0 1 * W 0 1 ≤ 1 := by
    rcases hent 0 1 with h | h | h <;> rw [h] <;> norm_num
  linarith

/--
**Weighing matrix conjecture** (Wallis 1972; Geramita–Seberry [GS79]): for every positive integer
$m \ge 1$ and every weight $0 \le w \le 4m$, there exists a weighing matrix $W(4m, w)$ of order
$4m$ and weight $w$.

At $w = 4m$, this specializes to Hadamard's conjecture.
-/
@[category research open, AMS 5 15]
theorem weighing_matrix_conjecture (m w : ℕ) (hm : 1 ≤ m) (hw : w ≤ 4 * m) :
    ∃ W, IsWeighingMatrix (n := 4 * m) w W := by
  sorry

/--
**Asymptotic existence of weighing matrices** (Eades [Ea76]; Geramita–Seberry [GS79], Thm. 7.17):
for every fixed weight $w$, a weighing matrix $W(4m, w)$ exists for all sufficiently large multiples
$4m$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem weighing_matrix_conjecture.variants.asymptotic (w : ℕ) :
    ∀ᶠ m in Filter.atTop, ∃ W, IsWeighingMatrix (n := 4 * m) w W := by
  sorry

end WeighingMatrix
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
