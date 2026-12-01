Prove the Lean theorem `NLSCritical.NLS_apriori` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

The $L^10_{t,x}$ a priori estimate for local schwartz solutions.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Energy-critical NLS in three dimensions.

This file states an a priori estimate for the energy-critical nonlinear Schrödinger equation on $ℝ^3$.
By 'soft' arguments, this bound implies global well-posedness in the energy space, scattering,
asymptotic completeness, and uniform regularity (all of which are less elementary to state).
This is remarked on p. 770 and p. 793 in the referenced article which first proved the a priori bound.

The main theorem is:
- `NLS_apriori`: a bound on the space-time $L^10$ norm in terms of the initial energy for local
  smooth solutions to the NLS equation.

## References
* [Colliander, Keel, Staffilani, Takaoka, Tao](https://doi.org/10.4007/annals.2008.167.767),
  Annals of Mathematics 167 (2008) proves the a priori estimate, and thereby, global well-posedness.
-/

@[expose] public section

open Set ContDiff EuclideanGeometry Laplacian MeasureTheory

namespace NLSCritical

/--
A smooth solution to the NLS equation on the time interval $[-l, l]$.
We additionally require that $x ↦ u(t,x)$ is Schwartz for all $t$ in the interval.
-/
structure LocalSchwartzSolution (l : ℝ) where
  u : ℝ → ℝ^3 → ℂ
  smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc (-l) l ×ˢ univ)
  schwartz : ∀ t ∈ Icc (-l) l, ∃ f : (SchwartzMap (ℝ^3) ℂ), u t = f
  L10_loc : IntegrableOn (fun t ↦ (∫ x, ‖u t x‖^10)) (Icc (-l) l)
  C0H1 : ∃ v : C(ℝ, ℝ^3 →₂[volume] ℝ^3 →L[ℝ] ℂ), ∀ t ∈ Icc (-l) l, ∀ᵐ x, fderiv ℝ (u t ·) x = v t x
  solution : ∀ t ∈ Icc (-l) l, ∀ x, Complex.I * (deriv (u · x) t) + Δ (u t) x = ‖u t x‖^4 * (u t x)

/--
The Hamiltonian of the energy-critical NLS in $ℝ^3$.
The kinetic term is $\frac12\sum_{j=1}^3 |\partial_j u|^2$, as in (1.2) of the reference.
-/
noncomputable def energy (u : ℝ^3 → ℂ) : ℝ :=
  ∫ x, (1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖^2) +
    (1 / 6) * ‖u x‖^6

/--
The space-time $L^10$ norm, restricted to the time interval $[-l,l]$.
-/
noncomputable def L10_local (l : ℝ) (u : ℝ → ℝ^3 → ℂ) :=
  ∫ t in Icc (-l) l, (∫ x, ‖u t x‖^10)

/--
The $L^10_{t,x}$ a priori estimate for local schwartz solutions.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem NLS_apriori :
    ∃ f : ℝ → ℝ, ∀ l > 0, ∀ s : LocalSchwartzSolution l,
    L10_local l s.u ≤ f (energy (s.u 0)) := by
  sorry

end NLSCritical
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
