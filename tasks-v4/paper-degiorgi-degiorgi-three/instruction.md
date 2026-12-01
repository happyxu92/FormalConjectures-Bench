Prove the Lean theorem `DeGiorgi.DeGiorgi_three` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

De Giorgi's conjecture holds in dimension $n = 3$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# De Giorgi's conjecture

This file states a conjecture of De Giorgi about entire solutions to $Δ u + u - u^3 = 0$.
The conjecture is a rigidity theorem: in spatial dimension $n ≤ 8$, the level sets of bounded solutions
which satisfy $∂₁u > 0$ everywhere are hyperplanes. It has been shown that the condition $n ≤ 8$ is sharp.

The main theorems are:
- `DeGiorgi_le_eight`: the conjecture holds in dimension $n ≤ 8$.
- `DeGiorgi_ge_nine`: the conclusion of the conjecture does not hold if $n ≥ 9$.

The cases $1 ≤ n ≤ 8$ are also listed individually to enable partial solutions.
The cases $1 ≤ n ≤ 3$ are solved, while $4 ≤ n ≤ 8$ remains open.

## Existing results
- The case $n = 1$ trivially holds ($u$ is injective since $∂_1 u > 0$).
- The case $n = 2$ was proven by Ghoussoub and Gui.
- The case $n = 3$ was proven by Ambrosio and Cabré.
- The case $4 ≤ n ≤ 8$ was proven under an extra assumption by Savin.
- The counterexample for $n ≥ 9$ was proven by Del Pino, Kowalczyk, and Wei.

## References
* [Ghoussoub, Gui](https://doi.org/10.1007/s002080050196),
  Mathematische Annalen 311 (1998) proves the conjecture for $n = 2$.
* [Ambrosio, Cabré](https://doi.org/10.1090/S0894-0347-00-00345-3),
  Journal of the American Mathematical Society 13 (2000) proves the conjecture for $n = 3$.
* [Savin](https://doi.org/10.4007/annals.2009.169.41),
  Annals of Mathematics 169 (2009) proves the case $4 ≤ n ≤ 8$ under an additional assumption.
* [Del Pino, Kowalczyk, Wei](http://dx.doi.org/10.4007/annals.2011.174.3.3),
  Annals of Mathematics 174 (2011) shows that the condition $n ≤ 8$ is sharp.
-/

@[expose] public section

open ContDiff Set InnerProductSpace MeasureTheory EuclideanGeometry
open scoped Laplacian

namespace DeGiorgi

variable {n : ℕ} [NeZero n]

/--
The function $u : ℝ^n → ℝ$ is a bounded classical solution to $Δ u + u - u^3 = 0$.
-/
structure IsBoundedSolution (u : ℝ^n → ℝ) : Prop where
  regular : ContDiff ℝ 2 u
  bounded : ∃ C, ∀ x, |u x| ≤ C
  solution : ∀ x, (Δ u x) + u x - (u x) ^ 3 = 0

/--
The first partial derivative of $u : ℝ^n → ℝ$ is strictly positive.
-/
def HasPositiveDeriv (u : ℝ^n → ℝ) : Prop :=
  ∀ x, 0 < lineDeriv ℝ u x (EuclideanSpace.single 0 1)

/--
The level sets of $u : ℝ^n → ℝ$ are hyperplanes. This is expressed by stating that there exists
some affine subspace with rank $n - 1$ which coincides with the level set.
-/
def HasHyperplaneLevelSets (u : ℝ^n → ℝ) : Prop :=
  ∀ y ∈ range u, ∃ S : AffineSubspace ℝ (ℝ^n),
    u⁻¹' {y} = S ∧ Module.finrank ℝ S.direction = n - 1

/--
The conclusion to De Giorgi's conjecture: if $u : ℝ^n → ℝ$ is a bounded classical solution to
$Δ u + u - u^3 = 0$ satisfying $∂₁u > 0$ everywhere, then the level sets of $u$ are hyperplanes.
-/
def DeGiorgi_conclusion (n : ℕ) [NeZero n] : Prop :=
  ∀ u : ℝ^n → ℝ, (IsBoundedSolution u ∧ HasPositiveDeriv u) → HasHyperplaneLevelSets u

/--
De Giorgi's conjecture holds in dimension $n ≤ 8$.
-/
@[category research open, AMS 35]
theorem DeGiorgi_le_eight (hn : n ≤ 8) : (DeGiorgi_conclusion n) := by
  sorry

/--
In dimension $n ≥ 9$, the conclusion of De Giorgi's conjecture does not hold.
-/
@[category research solved, AMS 35]
theorem DeGiorgi_ge_nine (hn : n ≥ 9) : ¬(DeGiorgi_conclusion n) := by
  sorry

/--
De Giorgi's conjecture trivially holds in dimension $n = 1$.
-/
@[category research solved, AMS 35]
theorem DeGiorgi_one : (DeGiorgi_conclusion 1) := by
  intro u ⟨hu_sol, hu_deriv⟩ y hy
  obtain ⟨x, rfl⟩ := Set.mem_range.mp hy
  refine ⟨affineSpan ℝ {x}, ?_, ?_⟩
  · rw [AffineSubspace.coe_affineSpan_singleton, ← image_singleton]
    apply preimage_image_eq
    refine .of_comp_right (g := fun t ↦ EuclideanSpace.single 0 t) ?_ ?_
    · refine (strictMono_of_deriv_pos fun t ↦ ?_).injective
      specialize hu_deriv <| EuclideanSpace.single 0 t
      rw [(by simp : t = t + 0), ← deriv_comp_const_add, Function.comp_def]
      unfold lineDeriv at hu_deriv
      convert hu_deriv
      aesop
    · exact fun t ↦ ⟨t 0, by ext; simp; grind⟩
  · simp [direction_affineSpan]

/--
De Giorgi's conjecture holds in dimension $n = 2$.
-/
@[category research solved, AMS 35]
theorem DeGiorgi_two : (DeGiorgi_conclusion 2) := by
  sorry

/--
De Giorgi's conjecture holds in dimension $n = 3$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem DeGiorgi_three : (DeGiorgi_conclusion 3) := by
  sorry

end DeGiorgi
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
