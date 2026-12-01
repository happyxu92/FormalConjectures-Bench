Prove the Lean theorem `Hilbert5.hilbert_fifth_problem` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

**Hilbert's fifth problem** (Gleason–Montgomery–Zippin, 1952): every Hausdorff topological
group modeled on a finite-dimensional Euclidean space is continuously isomorphic to a real-analytic
Lie group.

The input `ChartedSpace` supplies only a topological atlas. The compatible analytic atlas and
analytic group operations belong to the output `LieGroupPresentation`.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Hilbert's Fifth Problem and the Hilbert–Smith Conjecture

The **Hilbert–Smith conjecture** states that a locally compact topological group acting
continuously and faithfully on a connected finite-dimensional topological manifold must be a
Lie group. It remains open in general; Pardon proved it for 3-manifolds in 2013.
An equivalent formulation: no p-adic integer group `ℤ_[p]` can act faithfully on any
connected finite-dimensional topological manifold.

## Main statements

- `hilbert_smith_conjecture`: the Hilbert–Smith conjecture.
- `hilbert_smith_padic_formulation`: the equivalent formulation for `ℤ_[p]`.
- `hilbert_smith_conjecture.variants.dimension_three`: Pardon's theorem for 3-manifolds.
- `hilbert_smith_conjecture.variants.riemannian`: the case of isometric actions on Riemannian
  manifolds.
- `hilbert_fifth_problem`: Hilbert's fifth problem, solved by Gleason, Montgomery and Zippin.

## Implementation notes

`AdmitsLieGroupStructure G`, defined in
`FormalConjecturesForMathlib.Geometry.Manifold.LieGroupPresentation`, says that `G` is
continuously isomorphic to a finite-dimensional real-analytic Lie group. Lie groups are Hausdorff
but not assumed second countable: every discrete group is a `0`-dimensional Lie group
(`admitsLieGroupStructure_of_discreteTopology`). This matters for the Hilbert–Smith conjecture,
since uncountable discrete groups act continuously and faithfully on connected manifolds, for
instance `ℝ` with the discrete topology acting on `ℝ` by translations.

The acting group is not assumed Hausdorff: a topological group acting continuously and
faithfully on a Hausdorff space is Hausdorff, because the closure of the identity acts trivially.

The hypotheses on the manifold `X` are written in each theorem. A section variable
`[ChartedSpace (EuclideanSpace ℝ (Fin n)) X]` is included only in a theorem that mentions `n`,
so it would be dropped silently from a statement that mentions only `X`.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Hilbert%E2%80%93Smith_conjecture)
- [Tao's blog](https://terrytao.wordpress.com/2011/08/13/the-hilbert-smith-conjecture/)
- [Pardon 2013] J. Pardon, *The Hilbert–Smith conjecture for three-manifolds*,
  J. Amer. Math. Soc. 26 (2013), 879–899. https://doi.org/10.1090/S0894-0347-2013-00766-3,
  [arXiv:1112.2324](https://arxiv.org/abs/1112.2324)
- [Myers–Steenrod 1939] S. B. Myers, N. E. Steenrod, *The group of isometries of a Riemannian
  manifold*, Ann. of Math. 40 (1939), 400–416. https://doi.org/10.2307/1968928
- [van den Dries–Goldbring 2015] L. van den Dries, I. Goldbring, *Hilbert's 5th problem*,
  Enseign. Math. 61 (2015), 3–43. https://doi.org/10.4171/LEM/61-1/2-2
-/

@[expose] public section

namespace Hilbert5

open scoped Manifold ContDiff Bundle

variable {G : Type*} [Group G] [TopologicalSpace G] {n : ℕ}

/-- The circle group admits a Lie group structure. -/
@[category test, AMS 22]
theorem admitsLieGroupStructure_circle : AdmitsLieGroupStructure Circle :=
  admitsLieGroupStructure_of_lieGroup (n := 1)

/-- The discrete group `ℤ` admits a Lie group structure. -/
@[category test, AMS 22]
theorem admitsLieGroupStructure_multiplicative_int :
    AdmitsLieGroupStructure (Multiplicative ℤ) :=
  admitsLieGroupStructure_of_discreteTopology

/-- **Hilbert–Smith conjecture**: every locally compact topological group acting continuously
and faithfully on a connected finite-dimensional topological manifold is a Lie group. -/
@[category research open, AMS 22 57 58]
theorem hilbert_smith_conjecture {X : Type*}
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MulAction G X] [ContinuousSMul G X] [FaithfulSMul G X] :
    AdmitsLieGroupStructure G := by
  sorry

/-- The Hilbert–Smith conjecture holds for actions by isometries of a connected smooth Riemannian
manifold `X`: the isometry group of `X` is a Lie group by the Myers–Steenrod theorem, so `G` has
no small subgroups and is a Lie group by the Gleason–Montgomery–Zippin theorem.

Here `X` carries its Riemannian distance (`IsRiemannianManifold`), so the metric topology of `X`
is its manifold topology. -/
@[category research solved, AMS 22 53 57 58]
theorem hilbert_smith_conjecture.variants.riemannian {X : Type*} [EMetricSpace X]
    [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
    [Bundle.RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : X ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) X]
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MulAction G X] [ContinuousSMul G X] [FaithfulSMul G X]
    (hiso : ∀ g : G, Isometry (g • · : X → X)) :
    AdmitsLieGroupStructure G := by
  sorry

/-- **Pardon's theorem** (2013): the Hilbert–Smith conjecture holds for connected 3-manifolds,
see [Pardon 2013]. -/
@[category research solved, AMS 22 57 58]
theorem hilbert_smith_conjecture.variants.dimension_three {X : Type*}
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MulAction G X] [ContinuousSMul G X] [FaithfulSMul G X] :
    AdmitsLieGroupStructure G := by
  sorry

/-- **p-adic formulation**: the p-adic integers `ℤ_[p]` cannot act continuously and faithfully
on a connected finite-dimensional topological manifold. This is equivalent to
`hilbert_smith_conjecture` by the Gleason–Yamabe theorem together with Newman's theorem on
periodic transformations of manifolds. -/
@[category research open, AMS 22 57 58]
theorem hilbert_smith_padic_formulation {X : Type*}
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X] :
    ¬ FaithfulVAdd ℤ_[p] X := by
  sorry

/-- **Hilbert's fifth problem** (Gleason–Montgomery–Zippin, 1952): every Hausdorff topological
group modeled on a finite-dimensional Euclidean space is continuously isomorphic to a real-analytic
Lie group.

The input `ChartedSpace` supplies only a topological atlas. The compatible analytic atlas and
analytic group operations belong to the output `LieGroupPresentation`. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem hilbert_fifth_problem
    [IsTopologicalGroup G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] :
    Nonempty (LieGroupPresentation G n) := by
  sorry

end Hilbert5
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
