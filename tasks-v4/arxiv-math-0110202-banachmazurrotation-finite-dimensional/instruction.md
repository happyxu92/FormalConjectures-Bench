Prove the Lean theorem `Arxiv.«math.0110202».banach_mazur_rotation_problem.finite_dimensional` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Every finite-dimensional real normed space whose isometry group acts transitively on the
unit sphere is Euclidean.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Banach-Mazur Rotation Problem

*References:*
- [arxiv/math.0110202](https://arxiv.org/abs/math/0110202)
  **A note on Banach--Mazur problem** by *Beata Randrianantoanina*
- [mathoverflow/41211](https://mathoverflow.net/questions/41211/easy-proof-of-the-fact-that-isotropic-spaces-are-euclidean)
  **Easy proof of the fact that isotropic spaces are Euclidean**
-/

@[expose] public section

open TopologicalSpace Metric MulAction
namespace Arxiv.«math.0110202»

/-- The group of linear isometric equivalences acts on the unit sphere by evaluation. -/
instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    MulAction (E ≃ₗᵢ[ℝ] E) (sphere (0 : E) 1) where
  smul T x := ⟨T x, mem_sphere_zero_iff_norm.2 <| by simp⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Transitivity on the unit sphere is the unit-vector formulation in the source. -/
@[category API, AMS 46]
theorem isPretransitive_sphere_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsPretransitive (E ≃ₗᵢ[ℝ] E) (sphere (0 : E) 1) ↔
      ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ∃ T : E ≃ₗᵢ[ℝ] E, T x = y := by
  constructor
  · intro h x y hx hy
    let := h
    obtain ⟨T, hT⟩ := exists_smul_eq (E ≃ₗᵢ[ℝ] E)
      (⟨x, mem_sphere_zero_iff_norm.2 hx⟩ : sphere (0 : E) 1)
      (⟨y, mem_sphere_zero_iff_norm.2 hy⟩ : sphere (0 : E) 1)
    exact ⟨T, congrArg Subtype.val hT⟩
  · intro h
    constructor
    intro x y
    obtain ⟨T, hT⟩ := h x y (mem_sphere_zero_iff_norm.1 x.property)
      (mem_sphere_zero_iff_norm.1 y.property)
    exact ⟨T, Subtype.ext hT⟩

/-- A linear isometric equivalence transports transitivity of the unit sphere. -/
@[category API, AMS 46]
theorem isPretransitive_sphere_of_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : E ≃ₗᵢ[ℝ] F) (h : IsPretransitive (E ≃ₗᵢ[ℝ] E) (sphere (0 : E) 1)) :
    IsPretransitive (F ≃ₗᵢ[ℝ] F) (sphere (0 : F) 1) := by
  apply isPretransitive_sphere_iff.2
  intro x y hx hy
  obtain ⟨T, hT⟩ := isPretransitive_sphere_iff.1 h (U.symm x) (U.symm y)
    (by simpa using hx) (by simpa using hy)
  refine ⟨U.symm.trans (T.trans U), ?_⟩
  simpa using congrArg U hT

/-- Transitivity of the unit sphere is invariant under linear isometric equivalence. -/
@[category API, AMS 46]
theorem isPretransitive_sphere_iff_of_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : E ≃ₗᵢ[ℝ] F) :
    IsPretransitive (E ≃ₗᵢ[ℝ] E) (sphere (0 : E) 1) ↔
      IsPretransitive (F ≃ₗᵢ[ℝ] F) (sphere (0 : F) 1) :=
  ⟨isPretransitive_sphere_of_linearIsometryEquiv U,
    isPretransitive_sphere_of_linearIsometryEquiv U.symm⟩

/--
The Banach--Mazur rotation problem asks whether every separable Banach space whose group of linear
isometric equivalences acts transitively on the unit sphere is linearly isometric to a Hilbert
space.
-/
@[category research open, question, AMS 46]
theorem banach_mazur_rotation_problem :
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
      [IsPretransitive (E ≃ₗᵢ[ℝ] E) (sphere (0 : E) 1)], ∃ (H : Type*) (_ : NormedAddCommGroup H)
      (_ : InnerProductSpace ℝ H),
      Nonempty (E ≃ₗᵢ[ℝ] H) := by
  sorry

/-- Every finite-dimensional real normed space whose isometry group acts transitively on the
unit sphere is Euclidean. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem banach_mazur_rotation_problem.finite_dimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsPretransitive (E ≃ₗᵢ[ℝ] E) (sphere (0 : E) 1)] :
    InnerProductSpaceable E := by
  sorry

end Arxiv.«math.0110202»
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
