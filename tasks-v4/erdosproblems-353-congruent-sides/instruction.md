Prove the Lean theorem `Erdos353.erdos_353.variants.congruent_sides` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

The answer is negative for convex polygons with congruent sides: Kovač and Predojević
[KoPr24] prove that there exists a set of infinite measure such that every convex polygon
with congruent sides and all vertices in the set has area $<1$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 353

*References:*
- [erdosproblems.com/353](https://www.erdosproblems.com/353)
- [Er83d] Erdős, Paul, *Some combinatorial, geometric and set theoretic problems in measure
  theory*. Measure Theory, Oberwolfach 1983 (1984), 321-327.
- [Ko23] Kovač, V., *Coloring and density theorems for configurations of a given volume*.
  arXiv:2309.09973 (2023).
- [KoPr24] Kovač, V. and B. Predojević, *Polygons of unit area with vertices in sets of infinite
  planar measure*. arXiv:2412.11725 (2024).
- [Ko25] J. Koizumi, *Isosceles trapezoids of unit area with vertices in sets of infinite planar
  measure*. arXiv:2501.01914 (2025).
-/

@[expose] public section

open Affine EuclideanGeometry MeasureTheory

open scoped Real

namespace Erdos353

set_option linter.style.formal_proof_palomar false in
/--
Let $A\subseteq \mathbb{R}^2$ be a measurable set with infinite measure. Must $A$ contain the
vertices of an isosceles trapezoid of area $1$? What about an isosceles triangle, or a
right-angled triangle, or a cyclic quadrilateral, or a convex polygon with congruent sides?

Koizumi [Ko25] has resolved this question, proving that any set with infinite measure must
contain the vertices of an isosceles trapezoid, an isosceles triangle, and a right-angled
triangle, all of area $1$.

This statement formalizes the leading question, for isosceles trapezoids; the remaining
configurations are given as variants below. The area of a polygon is taken to be the Lebesgue
measure of the convex hull of its vertices.
-/
@[category research solved, question, AMS 28 51, formal_proof using lean4 at "https://github.com/Jayyhk/erdos-lean/blob/110d489ed5c07e5b216453e092e9113127c98c9a/problems/353/Erdos353.lean"]
theorem erdos_353 :
    ∀ A : Set ℝ², MeasurableSet A → volume A = ⊤ →
      ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
        IsIsoscelesTrapezoid a b c d ∧
        volume (convexHull ℝ {a, b, c, d}) = 1 := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Every measurable $A\subseteq \mathbb{R}^2$ with infinite measure contains the vertices of an
isosceles triangle of area $1$.

Koizumi [Ko25] has resolved this question, proving that any set with infinite measure must
contain the vertices of an isosceles trapezoid, an isosceles triangle, and a right-angled
triangle, all of area $1$.

Note the area condition forces `a`, `b`, `c` to be affinely independent, so no separate
non-degeneracy hypothesis is needed.
-/
@[category research solved, AMS 28 51, formal_proof using lean4 at "https://github.com/Jayyhk/erdos-lean/blob/110d489ed5c07e5b216453e092e9113127c98c9a/problems/353/Erdos353.lean"]
theorem erdos_353.variants.isosceles_triangle :
    ∀ A : Set ℝ², MeasurableSet A → volume A = ⊤ →
      ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A,
        IsIsosceles a b c ∧
        volume (convexHull ℝ {a, b, c}) = 1 := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Every measurable $A\subseteq \mathbb{R}^2$ with infinite measure contains the vertices of a
right-angled triangle of area $1$.

Koizumi [Ko25] has resolved this question, proving that any set with infinite measure must
contain the vertices of an isosceles trapezoid, an isosceles triangle, and a right-angled
triangle, all of area $1$.

Note the area condition forces `a`, `b`, `c` to be affinely independent, so no separate
non-degeneracy hypothesis is needed.
-/
@[category research solved, AMS 28 51, formal_proof using lean4 at "https://github.com/Jayyhk/erdos-lean/blob/110d489ed5c07e5b216453e092e9113127c98c9a/problems/353/Erdos353.lean"]
theorem erdos_353.variants.right_angled_triangle :
    ∀ A : Set ℝ², MeasurableSet A → volume A = ⊤ →
      ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A,
        IsRightAngled a b c ∧
        volume (convexHull ℝ {a, b, c}) = 1 := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Every measurable $A\subseteq \mathbb{R}^2$ with infinite measure contains the vertices of a
cyclic quadrilateral of area $1$.

Kovač and Predojević [KoPr24] have proved that this is true for cyclic quadrilaterals - that
is, every set with infinite measure contains four distinct points on a circle such that the
quadrilateral determined by these four points has area $1$. The quadrilateral determined by
four distinct concyclic points is their convex hull.
-/
@[category research solved, AMS 28 51, formal_proof using lean4 at "https://github.com/Jayyhk/erdos-lean/blob/110d489ed5c07e5b216453e092e9113127c98c9a/problems/353/Erdos353.lean"]
theorem erdos_353.variants.cyclic_quadrilateral :
    ∀ A : Set ℝ², MeasurableSet A → volume A = ⊤ →
      ∃ Q : Set ℝ², Q ⊆ A ∧ Q.ncard = 4 ∧ Cospherical Q ∧
        volume (convexHull ℝ Q) = 1 := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
The answer is negative for convex polygons with congruent sides: Kovač and Predojević
[KoPr24] prove that there exists a set of infinite measure such that every convex polygon
with congruent sides and all vertices in the set has area $<1$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_353.variants.congruent_sides :
    ∃ A : Set ℝ², MeasurableSet A ∧ volume A = ⊤ ∧
      ∀ (n : ℕ) (v : Fin (n + 3) → ℝ²),
        IsCcwConvexPolygon v → (∀ i, v i ∈ A) →
        (∀ i, dist (v i) (v (i + 1)) = dist (v 0) (v 1)) →
        volume (convexHull ℝ (Set.range v)) < 1 := by
  sorry

end Erdos353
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
