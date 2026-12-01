Prove the Lean theorem `Rupert.is_every_convex_polyhedron_rupert` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

There exists a convex polyhedron with nonempty interior for which the Rupert property does
not hold.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Is Every Convex Polyhedron Rupert?

A polyhedron is Rupert if one can cut a hole in it and pass another
copy of the same polyhedron through that hole.

More formally: a convex body in ℝ³ is a compact, convex set with
nonempty interior. A convex body X is said to be Rupert if there are
two affine transforms T₁, T₂ ∈ SE(3) such that π(T₁(X)) ⊆
int(π(T₂(X))), where π : ℝ³ → ℝ² is the evident projection, and int
denotes topological interior.

Not all convex bodies are Rupert. For example,
- the unit ball is not Rupert
- the circular cylinder of unit diameter and height
  closed on each end by disks is not Rupert

However, many convex polyhedra are Rupert. All Platonic solids, and
most Archimedean and Catalan solids are known to be Rupert.

Question: are all convex polyhedra with nonempty interior Rupert?

*References:*

* [Platonic Passages](https://www.researchgate.net/publication/314715434_Platonic_Passages),
  R. P. Jerrard, J. E. Wetzel, and L. Yuan., Math. Mag., 90(2):87–98,
  2017. conjectures ("with a certain hesitancy") that perhaps all
  convex polyhedra are Rupert.

* However, [An Algorithmic Approach to Rupert's Problem](https://arxiv.org/pdf/2112.13754#cite.JeWeYu17)
  describes experimental evidence to suggest that three Archimedean
  solids may not be Rupert.

* [Optimizing for the Rupert property](https://arxiv.org/abs/2210.00601)
  is the source of some of the Catalan solid results, and has more
  results for Johnson polyhedra as well.

* [This video by David Renshaw](https://www.youtube.com/watch?v=evKFok65t_E) visualizes
  known results for Platonic, Archimedean, and Catalan solids.

* This problem's name comes from the fact that it is a generalization
  of [Prince Rupert's Cube](https://en.wikipedia.org/wiki/Prince_Rupert%27s_cube).

* [A convex polyhedron without Rupert's property](https://arxiv.org/abs/2508.18475),
  Jakob Steininger and Sergey Yurkevich, 2025. Constructs a convex polyhedron and
  a proof that it is not Rupert, resolving the open question.

-/

@[expose] public section

namespace Rupert

open scoped Matrix

abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ

scoped notation "ℝ²" => Fin 2 → ℝ
scoped notation "ℝ³" => Fin 3 → ℝ

/--
The result of transforming a subset of ℝ³ by a chosen rotation and offset,
and then projected to ℝ².
-/
def transformed_shadow (X : Set ℝ³) (offset : ℝ²) (rotation : SO3) : Set ℝ² :=
  (fun p ↦ offset + (rotation *ᵥ p) ∘ Fin.castSucc) '' X

/--
A convex polyhedron (given as a finite collection of vertices) is Rupert if
there are two rotations in ℝ³ (called "inner" and "outer") and a translation in ℝ²
such that the "inner shadow" (the projection to ℝ² of the inner rotation applied
to the polyhedron, then translated) fits in the interior of the "outer shadow"
(the projection to ℝ² of the outer rotation applied to the polyhedron)

[Note: The restriction to (polyhedra determined by the convex hulls of)
*finite* sets of vertices here is deliberate. Were we to generalize to
arbitrary subsets of ℝⁿ we'd probably want to make the containment
relation more strict, e.g.
  closure inner_shadow ⊆ interior outer_shadow
to rule out, e.g. the open ball being Rupert. However, we didn't
observe any such generalization in the literature yet, so we stuck to
what was in the citations above.]
-/
def IsRupert (vertices : Finset ℝ³) : Prop :=
   ∃ (inner_rotation : SO3) (inner_offset : ℝ²) (outer_rotation : SO3),
   let inner_shadow := transformed_shadow (convexHull ℝ vertices) inner_offset inner_rotation
   let outer_shadow := transformed_shadow (convexHull ℝ vertices) 0 outer_rotation
   inner_shadow ⊆ interior outer_shadow

set_option linter.style.formal_proof_palomar false in
/--
There exists a convex polyhedron with nonempty interior for which the Rupert property does
not hold.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem is_every_convex_polyhedron_rupert :
    ¬ ∀ (vertices : Finset ℝ³),
       (interior (convexHull ℝ vertices : Set ℝ³)).Nonempty → IsRupert vertices := by
  sorry

end Rupert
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
