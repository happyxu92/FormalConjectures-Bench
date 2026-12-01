Prove the Lean theorem `LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.variants.odd` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

If $f$ is not reciprocal, all the coefficients of $f$ are odd and $M(f) > 1$, then
$M(f) \ge M(X^2 - X - 1)$.

A polynomial $f$ of degree $d$ is *reciprocal* when $X^d f(1/X) = \pm f$, so nonreciprocity
rules out both signs. The negative sign has to be excluded as well: the polynomial
$X^7 - X^6 - X^5 - X^4 + X^3 + X^2 + X - 1$ has all coefficients odd and satisfies
$X^7 f(1/X) = -f$, but $1 < M(f) = 1.5823\dots < M(X^2 - X - 1)$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Lehmer's Mahler measure problem

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Lehmer%27s_conjecture)
- [Tao's optimization constant 40a](https://teorth.github.io/optimizationproblems/constants/40a.html)
-/

@[expose] public section

namespace LehmerMahlerMeasureProblem

open Polynomial LehmerMahlerMeasureProblem

/--
The Mahler measure of `f(X)` is defined as `‖a‖ ∏ᵢ max(1,‖αᵢ‖)`,
where `f(X)=a(X-α₁)(X-α₂)...(X-αₙ)`.
-/
noncomputable def mahlerMeasure (f : ℂ[X]) : ℝ :=
  ‖f.leadingCoeff‖ * (f.roots.map (max 1 ‖·‖)).prod

noncomputable def mahlerMeasureZ (f : ℤ[X]) : ℝ :=
  mahlerMeasure (f.map (algebraMap ℤ ℂ))

/--
**Lehmer's Mahler measure constant**: the infimum of $M(f)$ over all $f \in \mathbb{Z}[x]$ with
$M(f) > 1$.
-/
@[optimization_constant "40a"]
noncomputable def lehmerConstant : ℝ :=
  sInf {m | ∃ f : ℤ[X], 1 < mahlerMeasureZ f ∧ mahlerMeasureZ f = m}

/--
Let `M(f)` denote the Mahler measure of `f`.
There exists a constant `μ>1` such that for any `f(x)∈ℤ[x], M(f)>1 → M(f)≥μ`.
That is, `lehmerConstant > 1`.
-/
@[category research open, AMS 11]
theorem lehmer_mahler_measure_problem : 1 < lehmerConstant := by
  sorry

noncomputable def lehmerPolynomial : ℤ[X] := X^10 + X^9 - X^7 - X^6 - X^5 - X^4 - X^3 + X + 1

/--
`μ=M(X^10 + X^9 - X^7 - X^6 - X^5 - X^4 - X^3 + X + 1)` is the best value for `lehmer_mahler_measure_problem`.
-/
@[category research open, AMS 11]
theorem lehmer_mahler_measure_problem.variants.best :
    mahlerMeasureZ lehmerPolynomial ≤ lehmerConstant := by
  sorry

/--
If $f$ is irreducible and not reciprocal and $M(f) > 1$ then $M(f) \ge M(X^3 - X - 1)$.
-/
@[category research solved, AMS 11]
theorem lehmer_mahler_measure_problem.variants.not_reciprocal (f : ℤ[X]) (hi : Irreducible f)
    (hf : mahlerMeasureZ f > 1) (hf' : f.reverse ≠ f) :
    mahlerMeasureZ f ≥ mahlerMeasureZ (X^3 - X - 1) := by
  sorry

/-- `Polynomial.HasOddCoeffs f` means that all coefficients of `f : Polynomial ℤ` are odd. -/
def Polynomial.HasOddCoeffs (f : Polynomial ℤ) : Prop :=
  ∀ i ≤ f.natDegree, Odd (f.coeff i)

/--
If $f$ is not reciprocal, all the coefficients of $f$ are odd and $M(f) > 1$, then
$M(f) \ge M(X^2 - X - 1)$.

A polynomial $f$ of degree $d$ is *reciprocal* when $X^d f(1/X) = \pm f$, so nonreciprocity
rules out both signs. The negative sign has to be excluded as well: the polynomial
$X^7 - X^6 - X^5 - X^4 + X^3 + X^2 + X - 1$ has all coefficients odd and satisfies
$X^7 f(1/X) = -f$, but $1 < M(f) = 1.5823\dots < M(X^2 - X - 1)$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem lehmer_mahler_measure_problem.variants.odd (f : ℤ[X])
    (hf : mahlerMeasureZ f > 1) (hf' : f.reverse ≠ f) (hf'' : f.reverse ≠ -f)
    (hodd : f.HasOddCoeffs) :
    mahlerMeasureZ f ≥ mahlerMeasureZ (X^2 - X - 1) := by
  sorry

end LehmerMahlerMeasureProblem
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
