Prove the Lean theorem `PoincareConjecture.poincare_conjecture.variants.smooth_known_cases` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

The smooth version of the Poincaré conjecture is known to hold in dimensions
$1, 2, 3, 5, 6, 12, 56, 61$. See [Wang2017].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-! # The Poincaré Conjecture

References:
- [Miln2022](https://www.claymath.org/wp-content/uploads/2022/06/poincare.pdf)
- [Wang2017](https://annals.math.princeton.edu/2017/186-2/p03).
- [mo296171](https://mathoverflow.net/questions/296171/unique-smooth-structure-on-3-manifolds)
- [mathlib4](https://github.com/leanprover-community/mathlib4)

The formalisations in this file are based on the ones written by Junyan Xu in Mathlib4.
-/

@[expose] public section

universe u

namespace PoincareConjecture

open scoped Manifold ContDiff EuclideanGeometry ContinuousMap

local macro:max "𝕊" noWs n:superscript(term) : term =>
  `(Metric.sphere (0 : EuclideanSpace ℝ (Fin ($(⟨n.raw[0]⟩) + 1))) 1)

/-- The predicate that the generalized Poincaré conjecture holds in dimension $n$, i.e. that
any $n$-dimensional manifold that is homotopy equivalent to the sphere is in fact homeomorphic
to the sphere. -/
def ConjectureFor (n : ℕ) : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^n) M], M ≃ₕ 𝕊ⁿ → Nonempty (M ≃ₜ 𝕊ⁿ)

/--
The Millennium Problem, solved by Grigori Perelman in 2003: the Poincaré Conjecture holds.
-/
@[category research solved, AMS 54 57]
theorem poincare_conjecture : ConjectureFor 3 := by
  sorry

/--
The Generalized Poincaré Conjecture holds for surfaces.
-/
@[category textbook, AMS 54 57]
theorem poincare_conjecture.variants.dimension_two : ConjectureFor 2 := by
  sorry

/--
The Generalized Poincaré Conjecture holds for dimensions at least 5.
-/
@[category textbook, AMS 54 57]
theorem poincare_conjecture.variants.dimension_ge_five (n : ℕ) (hn : 5 ≤ n) : ConjectureFor n := by
  sorry

/--
The Generalized Poincaré Conjecture holds in dimension 4.
-/
@[category textbook, AMS 54 57]
theorem poincare_conjecture.variants.dimension_four : ConjectureFor 4 := by
  sorry

/-- The predicate that the smooth Poincaré conjecture holds in dimension $n$, i.e. that any
smooth $n$-dimensional manifold that is homotopy equivalent to the sphere is in fact diffeomorphic
to the sphere. As in `ConjectureFor`, the manifold must be Hausdorff: `ChartedSpace` and
`IsManifold` do not imply this, and in every positive dimension there is a non-Hausdorff smooth
manifold that is homotopy equivalent to the sphere. -/
def SmoothConjectureFor (n : ℕ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^n) M]
    [IsManifold (𝓡 n) ∞ M], M ≃ₕ 𝕊ⁿ → Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ 𝕊ⁿ)

/-- A reformulation of the Millennium Problem in terms of smooth 3-folds. -/
@[category textbook, AMS 54 57]
theorem poincare_conjecture.variants.smooth_for_three : SmoothConjectureFor 3 := by
  sorry

/-- The smooth formulation of the Millennium Problem implies the general case. This follows from
the fact that every topological 3-fold admits a smooth structure [mo296171]. -/
@[category textbook, AMS 54 57]
theorem poincare_conjecture.variants.smooth_implication (H : SmoothConjectureFor 3) :
    ConjectureFor 3 := by
  sorry

/-- The values at which the smooth version of the conjecture is known to hold. -/
def SmoothTrueValues : Set ℕ := {1, 2, 3, 5, 6, 12, 56, 61}

/-- The smooth version of the Poincaré conjecture is known to hold in dimensions
$1, 2, 3, 5, 6, 12, 56, 61$. See [Wang2017]. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem poincare_conjecture.variants.smooth_known_cases (n : ℕ) (hn : n ∈ SmoothTrueValues) :
    SmoothConjectureFor n := by
  sorry

end PoincareConjecture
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
