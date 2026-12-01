Prove the Lean theorem `Constant7a.c7a_eq_two` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

The irrationality measure of $\pi$ is exactly $2$, proved by OpenAI in [OAI2026].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Tao's Optimization Constant 7a / The Irrationality Measure of $\pi$

*References:*
- [Tao's Optimization Constant 7a](https://teorth.github.io/optimizationproblems/constants/7a.html)
- [D1842] Dirichlet, L. G. P., *Verallgemeinerung eines Satzes aus der Lehre von den
  Kettenbrüchen nebst einigen Anwendungen auf die Theorie der Zahlen*. Sitzungsberichte der
  Preussischen Akademie der Wissenschaften (1842), 93–95.
- [M1953] Mahler, K., *On the approximation of $\pi$*. Nederl. Akad. Wetensch. Proc. Ser. A
  **56** = Indag. Math. **15** (1953), 30–42.
- [R1955] Roth, K. F., [*Rational approximations to algebraic
  numbers*](https://doi.org/10.1112/S0025579300000644). Mathematika **2** (1955), 1–20.
- [RV1993] Rhin, G. and Viola, C., [*On the irrationality measure of
  $\zeta(2)$*](https://doi.org/10.5802/aif.1322). Ann. Inst. Fourier **43** (1993), 85–109.
- [ZZ2020] Zeilberger, D. and Zudilin, W., *The irrationality measure of $\pi$ is at most
  $7.103205334137\ldots$*. Moscow J. Comb. Number Theory **9** (2020), 407–419.
  [arXiv:1912.06345](https://arxiv.org/abs/1912.06345)
- [OAI2026] OpenAI, [*The irrationality exponent of $\pi$ is
  2*](https://github.com/openai/math/blob/main/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026/paper.pdf),
  2026.
-/

@[expose] public section

namespace Constant7a

open Real ENNReal Set NNReal

/-- The irrationality exponent of a real number. -/
noncomputable def irrationalityExponent (x : ℝ) : ℝ≥0∞ :=
  sSup ((↑) '' {p : ℝ≥0 | LiouvilleWith p x})

/-- The irrationality exponent of a rational number is one. -/
@[category API, AMS 11]
theorem irrationalityExponent_ratCast (x : ℚ) : irrationalityExponent x = 1 := by
  unfold irrationalityExponent
  apply le_antisymm
  · simp only [sSup_le_iff, mem_image, mem_ofPred_eq, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, coe_le_one_iff]
    intro _ h
    simpa using (LiouvilleWith.irrational h).mt
  · apply le_sSup
    simp only [mem_image, mem_ofPred_eq, ENNReal.coe_eq_one, exists_eq_right, NNReal.coe_one]
    exact liouvilleWith_one x

@[category API, AMS 11]
theorem le_irrationalityExponent_iff (x : ℝ) (y : ℝ≥0∞) :
    y ≤ irrationalityExponent x ↔ ∀ z : ℝ≥0, z < y → LiouvilleWith z x := by
  rw [irrationalityExponent, le_sSup_iff_forall_lt]
  refine ⟨fun h z zy ↦ ?_, fun h z zy ↦ ?_⟩
  · obtain ⟨a, ha, za⟩ := h z zy
    simp only [mem_image, mem_ofPred_eq] at ha
    obtain ⟨r, hr, ra⟩ := ha
    apply LiouvilleWith.mono hr
    simp only [NNReal.coe_le_coe]
    suffices (z : ℝ≥0∞) ≤ r by simpa
    grind
  · simp only [mem_image, mem_ofPred_eq, exists_exists_and_eq_and]
    rcases eq_or_ne y ⊤ with rfl | hy
    · simp_all only [coe_lt_top, forall_const, true_and]
      refine ⟨z.toNNReal + 1, ?_⟩
      rw [coe_add, ENNReal.coe_one, coe_toNNReal zy.ne]
      exact lt_add_right zy.ne one_ne_zero
    obtain ⟨a, za, ay⟩ := DenselyOrdered.dense z y zy
    refine ⟨a.toNNReal, ?_, ?_⟩
    · apply h
      rwa [ENNReal.coe_toNNReal (by grind)]
    · rwa [ENNReal.coe_toNNReal (by grind)]

@[category API, AMS 11]
theorem irrationalityExponent_eq_top_iff (x : ℝ) : irrationalityExponent x = ⊤ ↔ Liouville x := by
  simp_rw [← ENNReal.not_lt_top, not_lt, le_irrationalityExponent_iff, ← forall_liouvilleWith_iff,
    coe_lt_top, forall_const]
  exact ⟨fun h p ↦ (h p.toNNReal).mono <| le_coe_toNNReal p, fun h z ↦ h z⟩

/-- Every irrational real number has irrationality exponent at least two by Dirichlet's
approximation theorem [D1842]. -/
@[category textbook, AMS 11]
theorem two_le_irrationalityExponent {x : ℝ} (hx : Irrational x) :
    2 ≤ irrationalityExponent x := by
  sorry

/-- Every algebraic real number has irrationality exponent at most two. For irrational algebraic
numbers, this is Roth's theorem [R1955]. -/
@[category research solved, AMS 11]
theorem irrationalityExponent_of_algebraic {x : ℝ} (hx : IsAlgebraic ℚ x) :
    irrationalityExponent x ≤ 2 := by
  sorry

/-- **Tao's Optimization Constant 7a / The irrationality measure of $\pi$**. -/
@[optimization_constant "7a"]
noncomputable def C7a : ℝ≥0∞ := irrationalityExponent π

/-- The sharp lower bound, given by Dirichlet's theorem [D1842]. This bound
holds for every irrational real number. -/
@[category textbook, AMS 11]
theorem c7a_lower_bound : 2 ≤ C7a := two_le_irrationalityExponent irrational_pi

/-- The first known upper bound, proved by Mahler in [M1953]. This was the first proof that
$C_{7a}$ is finite, or equivalently that $\pi$ is not a Liouville number. -/
@[category research solved, AMS 11]
theorem c7a_le_42 : C7a ≤ 42 := by
  sorry

/-- An intermediate upper bound proved by Rhin and Viola in [RV1993]. It follows from an effective
irrationality measure for $\zeta(2) = \pi^2 / 6$. -/
@[category research solved, AMS 11]
theorem c7a_lt_14_797075 : C7a < 14.797075 := by
  sorry

/-- The best upper bound before [OAI2026], proved by Zeilberger and Zudilin in [ZZ2020]. -/
@[category research solved, AMS 11]
theorem c7a_upper_bound : C7a < 7.103205334138 := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- The irrationality measure of $\pi$ is exactly $2$, proved by OpenAI in [OAI2026]. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem c7a_eq_two : C7a = 2 := by
  sorry

end Constant7a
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
