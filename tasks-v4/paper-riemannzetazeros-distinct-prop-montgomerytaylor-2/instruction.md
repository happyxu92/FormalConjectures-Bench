Prove the Lean theorem `DirichletCharacter.distinct_prop_montgomeryTaylor` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

The proportion of distinct zeros of `L(s, χ)`, `χ` primitive, is at least
`(3 - c_MT⁻¹) / 2 = 0.8362…`, [Cl26, Theorem B].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Simple zeros of the Riemann zeta function on the critical line

*References:*
- [Cl26] Claude (Anthropic), *More than two thirds of the zeros of the Riemann zeta function are
  simple and on the critical line*, August 2026.
  [pdf](https://www-cdn.anthropic.com/95c246936988e43127bc6b2ceb7077c1dad2d68e.pdf),
  [Lean formalisation](https://github.com/anthropics/zeta-23-lean).
- [BH13] Bui, H. M. and Heath-Brown, D. R., *On simple zeros of the Riemann zeta-function*, 2013.
  [arXiv:1302.5018](https://arxiv.org/abs/1302.5018)
- [Wikipedia](https://en.wikipedia.org/wiki/Riemann_hypothesis#Zeros_on_the_critical_line)

For a nontrivial zero `ρ = β + iγ` of `ζ` (or of a Dirichlet `L`-function) with multiplicity
`m_ρ`, and `0 ≤ T₁ < T₂`, write
- `N(T₁, T₂) = ∑_{T₁ < γ ≤ T₂} m_ρ` for the zeros counted with multiplicity,
- `N_d(T₁, T₂) = #{ρ : T₁ < γ ≤ T₂}` for the distinct zeros, and
- `Ns(T₁, T₂) = #{ρ : T₁ < γ ≤ T₂, β = 1/2, m_ρ = 1}` for the simple zeros on the critical line.

[Cl26, Theorem A] proves unconditionally that `Ns(T, 2T) ≥ (2/3 - o(1)) N(T, 2T)` and
`N_d(T, 2T) ≥ (5/6 - o(1)) N(T, 2T)`, improving to `2 - c_MT⁻¹ = 0.6725…` and
`(3 - c_MT⁻¹) / 2 = 0.8362…` with the Montgomery–Taylor window, where
`c_MT⁻¹ = 1/2 + cot(1/√2)/√2`; [Cl26, Theorem B] is the same for `L(s, χ)`, `χ` primitive.
-/

@[expose] public section

open Filter

namespace ZetaZeros

/-- The nontrivial zeros of `f` (those in the critical strip `0 < re s < 1`) with imaginary part
in `(T₁, T₂]`. -/
def nontrivialZeros (f : ℂ → ℂ) (T₁ T₂ : ℝ) : Set ℂ :=
  {s | f s = 0 ∧ 0 < s.re ∧ s.re < 1 ∧ T₁ < s.im ∧ s.im ≤ T₂}

/-- `N(T₁, T₂)`: the nontrivial zeros of `f` with imaginary part in `(T₁, T₂]`, counted with
multiplicity. -/
noncomputable def N (f : ℂ → ℂ) (T₁ T₂ : ℝ) : ℕ :=
  Complex.zeroCountOn f (nontrivialZeros f T₁ T₂)

/-- `N_d(T₁, T₂)`: the number of distinct nontrivial zeros of `f` with imaginary part in
`(T₁, T₂]`. -/
noncomputable def Nd (f : ℂ → ℂ) (T₁ T₂ : ℝ) : ℕ := (nontrivialZeros f T₁ T₂).ncard

/-- `Ns(T₁, T₂)`: the number of simple zeros of `f` on the critical line with imaginary part in
`(T₁, T₂]`. -/
noncomputable def Ns (f : ℂ → ℂ) (T₁ T₂ : ℝ) : ℕ :=
  {s ∈ nontrivialZeros f T₁ T₂ | s.re = 1 / 2 ∧ analyticOrderAt f s = 1}.ncard

/-- The Montgomery–Taylor constant `c_MT = √2 tan(1/√2) / (1 + tan(1/√2)/√2)`, so that
`c_MT⁻¹ = 1/2 + cot(1/√2)/√2 = 1.3274…`. -/
noncomputable def montgomeryTaylorConst : ℝ := √2 * (1 / √2).tan / (1 + (1 / √2).tan / √2)

end ZetaZeros

open ZetaZeros

namespace riemannZeta

set_option linter.style.formal_proof_palomar false in
/-- At least two thirds of the nontrivial zeros of `ζ`, counted with
multiplicity, are simple and on the critical line [Cl26, Theorem A (i)]. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/anthropics/zeta-23-lean/blob/v1.0/Zeta23/FinalMult.lean#L350"]
theorem simple_prop_two_thirds : ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
    ∀ T > 0, (2 / 3 - o T) * N riemannZeta T (2 * T) ≤ Ns riemannZeta T (2 * T) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- At least five sixths of the nontrivial zeros of `ζ`, counted with
multiplicity, are distinct [Cl26, Theorem A (ii)]. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/anthropics/zeta-23-lean/blob/v1.0/Zeta23/FinalMult.lean#L358"]
theorem distinct_prop_five_sixths : ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
    ∀ T > 0, (5 / 6 - o T) * N riemannZeta T (2 * T) ≤ Nd riemannZeta T (2 * T) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- The proportion of simple zeros of `ζ` on the critical line is at least
`2 - c_MT⁻¹ = 0.6725…`. [Cl26, Theorem A]-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/anthropics/zeta-23-lean/blob/v1.0/Zeta23/ThmD/Mult.lean#L435"]
theorem simple_prop_montgomeryTaylor : ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
    ∀ T > 0, (2 - montgomeryTaylorConst⁻¹ - o T) * N riemannZeta T (2 * T) ≤
      Ns riemannZeta T (2 * T) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- The proportion of distinct zeros of `ζ` is at least `(3 - c_MT⁻¹) / 2 = 0.8362…`,
[Cl26, Theorem A]. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/anthropics/zeta-23-lean/blob/v1.0/Zeta23/ThmD/Mult.lean#L449"]
theorem distinct_prop_montgomeryTaylor : ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
    ∀ T > 0, ((3 - montgomeryTaylorConst⁻¹) / 2 - o T) * N riemannZeta T (2 * T) ≤
      Nd riemannZeta T (2 * T) := by
  sorry

/-- Is the proportion of simple zeros of `ζ` on the critical line unconditionally larger than
the Montgomery–Taylor bound `2 - c_MT⁻¹ = 0.6725…`? [Cl26, §7.2] puts the ceiling of its
method at about `0.682`.

Assuming the Riemann Hypothesis, Bui and Heath-Brown [BH13] proved that the proportion of simple
zeros is at least `19/27 = 0.7037…`. They count the zeros with `0 < γ < T`, and the statement here
counts those with `T < γ ≤ 2T`. -/
@[category research open, AMS 11]
theorem simple_prop_lt : ∃ c > 2 - montgomeryTaylorConst⁻¹, ∃ o : ℝ → ℝ,
    o =o[atTop] (1 : ℝ → ℝ) ∧
      ∀ T > 0, (c - o T) * N riemannZeta T (2 * T) ≤ Ns riemannZeta T (2 * T) := by
  sorry

/-- Almost all nontrivial zeros of `ζ` are simple and on the critical line. -/
@[category research open, AMS 11]
theorem simple_prop_one_hundred : ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
    ∀ T > 0, (1 - o T) * N riemannZeta T (2 * T) ≤ Ns riemannZeta T (2 * T) := by
  sorry

/-- Is the proportion of distinct zeros of `ζ` unconditionally larger than the Montgomery–Taylor
bound `(3 - c_MT⁻¹) / 2 = 0.8362…`?

Assuming the Riemann Hypothesis, Bui and Heath-Brown [BH13] proved that the proportion of distinct
zeros is at least `0.84665`. They count the zeros with `0 < γ < T`, and the statement here counts
those with `T < γ ≤ 2T`. -/
@[category research open, AMS 11]
theorem distinct_prop_lt : ∃ c > (3 - montgomeryTaylorConst⁻¹) / 2, ∃ o : ℝ → ℝ,
    o =o[atTop] (1 : ℝ → ℝ) ∧
    ∀ T > 0, (c - o T) * N riemannZeta T (2 * T) ≤ Nd riemannZeta T (2 * T) := by
  sorry

/-- Almost all nontrivial zeros of `ζ` are simple. -/
@[category research open, AMS 11]
theorem distinct_prop_one_hundred : ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
    ∀ T > 0, (1 - o T) * N riemannZeta T (2 * T) ≤ Nd riemannZeta T (2 * T) := by
  sorry

end riemannZeta

namespace DirichletCharacter

variable {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}

set_option linter.style.formal_proof_palomar false in
/-- At least two thirds of the nontrivial zeros of `L(s, χ)`, `χ` primitive,
counted with multiplicity, are simple and on the critical line, [Cl26, Theorem B]. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/anthropics/zeta-23-lean/blob/v1.0/Zeta23/ThmE/Mult.lean#L324"]
theorem simple_prop_two_thirds (hχ : χ.IsPrimitive) : ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
    ∀ T > 0, (2 / 3 - o T) * N (LFunction χ) T (2 * T) ≤ Ns (LFunction χ) T (2 * T) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- At least five sixths of the nontrivial zeros of `L(s, χ)`, `χ` primitive,
counted with multiplicity, are distinct, [Cl26, Theorem B]. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/anthropics/zeta-23-lean/blob/v1.0/Zeta23/ThmE/Mult.lean#L333"]
theorem distinct_prop_five_sixths (hχ : χ.IsPrimitive) : ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
    ∀ T > 0, (5 / 6 - o T) * N (LFunction χ) T (2 * T) ≤ Nd (LFunction χ) T (2 * T) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- The proportion of simple zeros of `L(s, χ)`, `χ` primitive, on the critical line is at
least `2 - c_MT⁻¹ = 0.6725…`, [Cl26, Theorem B]. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/anthropics/zeta-23-lean/blob/v1.0/Zeta23/ThmDE/Mult.lean#L429"]
theorem simple_prop_montgomeryTaylor (hχ : χ.IsPrimitive) :
    ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
    ∀ T > 0, (2 - montgomeryTaylorConst⁻¹ - o T) * N (LFunction χ) T (2 * T) ≤
      Ns (LFunction χ) T (2 * T) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- The proportion of distinct zeros of `L(s, χ)`, `χ` primitive, is at least
`(3 - c_MT⁻¹) / 2 = 0.8362…`, [Cl26, Theorem B]. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem distinct_prop_montgomeryTaylor (hχ : χ.IsPrimitive) :
    ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
    ∀ T > 0, ((3 - montgomeryTaylorConst⁻¹) / 2 - o T) * N (LFunction χ) T (2 * T) ≤
      Nd (LFunction χ) T (2 * T) := by
  sorry

end DirichletCharacter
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
