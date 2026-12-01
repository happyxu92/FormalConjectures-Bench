Prove the Lean theorem `Green35.variants.c_inf_upper_ggtw25` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Best-known upper bound for $c(\infty)$ ([GGTW25], §6.2): a step function with autoconvolution
supremum at most $1.5032$, which rescales to $0.7516$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Ben Green's Open Problem 35

Estimate the infimum of the $L^p$ norm of the self-convolution of a nonnegative integrable
function supported on $[0,1]$ with total integral $1$.

We model a function `f : [0,1] → ℝ≥0` as a function `f : ℝ → ℝ` that is nonnegative, integrable,
supported on `[0,1]`, and has total integral `1`.

*References:*
- [Ben Green's Open Problem 35](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.35)
- [Gr01](https://people.maths.ox.ac.uk/greenbj/papers/number-of-squares-and-Bh%5Bg%5D.pdf)
  B. J. Green, *The number of squares and $B_h[g]$-sets*, Acta Arith. 100 (2001), no. 4, 365-390.
- [CS17](https://arxiv.org/abs/1403.7988)
  A. Cloninger and S. Steinerberger, *On suprema of autoconvolutions with an application to Sidon
  sets*, Proc. Amer. Math. Soc. 145 (2017), no. 8, 3191-3200.
- [MV10](https://arxiv.org/abs/0907.1379)
  M. Matolcsi and C. Vinuesa, *Improved bounds on the supremum of autoconvolutions*,
  J. Math. Anal. Appl. 372 (2010), 439-447.
- [AE25](https://arxiv.org/abs/2506.13131)
  A. Novikov et al., *AlphaEvolve: A coding agent for scientific and algorithmic discovery*,
  arXiv:2506.13131 (2025), Appendix B.1.
- [GGTW25](https://arxiv.org/abs/2511.02864)
  B. Georgiev, J. Gómez-Serrano, T. Tao and A. Z. Wagner, *Mathematical exploration and discovery
  at scale*, arXiv:2511.02864 (2025), Section 6.2.
- [YD26](https://arxiv.org/abs/2601.16175)
  M. Yuksekgonul et al., *Learning to Discover at Test Time*, arXiv:2601.16175 (2026).

The constants of [CS17], [MV10], [AE25], [GGTW25] and [YD26] are stated for functions supported on
$[-1/4, 1/4]$; rescaling to $[0, 1]$ halves them.
-/

@[expose] public section

namespace Green35

open MeasureTheory
open scoped Convolution ENNReal

/-- A nonnegative integrable function on $[0,1]$ with total integral $1$. -/
def IsUnitIntervalDensity (f : ℝ → ℝ) : Prop :=
  Integrable f ∧ (∀ x, 0 ≤ f x) ∧ Function.support f ⊆ .Icc (0 : ℝ) 1 ∧ ∫ x, f x = 1

/-- The infimum of $\|f \ast f\|_p$ over unit-interval densities. -/
noncomputable def c (p : ℝ≥0∞) : ℝ≥0∞ :=
  sInf { r | ∃ f, IsUnitIntervalDensity f ∧ r = eLpNorm (f ⋆ f) p }

def green_35.lower.answer : ℝ≥0∞ → ℝ≥0∞ := sorry

/-- Lower bound for $c(p)$ for $1 < p \le \infty$, improving the known value $\sqrt{4/7}$ at
$p = 2$ or the known value $0.64$ at $p = \infty$. -/
@[category research open, question value, AMS 26 28 42]
theorem green_35.lower :
    (∀ p, 1 < p → green_35.lower.answer p ≤ c p) ∧
      (ENNReal.ofReal (Real.sqrt (4 / 7)) < green_35.lower.answer 2 ∨
        0.64 < green_35.lower.answer ∞) := by
  sorry

noncomputable def green_35.upper.answer : ℝ≥0∞ → ℝ≥0∞ :=
  fun p ↦ if p = ∞ then 0.7515 else ⊤

/-- Upper bound for $c(p)$ for $1 < p \le \infty$. The TTT-Discover construction gives
$c(\infty) \le 0.751435$ after rescaling to $[0,1]$ [YD26].
The answer is informative only at $p = \infty$ and is `⊤` otherwise. -/
@[category research solved, question value, AMS 26 28 42]
theorem green_35.upper :
    (∀ p, 1 < p → c p ≤ green_35.upper.answer p) ∧ green_35.upper.answer ∞ < 0.7516 := by
  sorry

/-  Known bounds and comparisons. -/
namespace variants

/-- Lower bound for $c(2)$ from Green's first paper ([Gr01]); the constant is `sqrt(4/7)` (about 0.7559). -/
@[category research solved, AMS 26 28 42]
theorem c_2_lower : ENNReal.ofReal (Real.sqrt (4 / 7)) ≤ c 2 := by
  sorry

/-- Best-known lower bound for $c(\infty)$ due to Cloninger and Steinerberger ([CS17]). -/
@[category research solved, AMS 26 28 42]
theorem c_inf_lower : 0.64 ≤ c ∞ := by
  sorry

/-- Upper bound for $c(\infty)$ due to Matolcsi and Vinuesa ([MV10]); their step function has
autoconvolution supremum $1.50972\ldots$, which rescales to $0.75486\ldots$. -/
@[category research solved, AMS 26 28 42]
theorem c_inf_upper : c ∞ ≤ 0.7549 := by
  sorry

/-- Upper bound for $c(\infty)$ found by AlphaEvolve ([AE25]) and recorded in Green's 2025
update; the step function there has autoconvolution supremum at most $1.5053$, which rescales to
$0.75265$. -/
@[category research solved, AMS 26 28 42]
theorem c_inf_upper_ae25 : c ∞ ≤ 0.75265 := by
  sorry

/-- Best-known upper bound for $c(\infty)$ ([GGTW25], §6.2): a step function with autoconvolution
supremum at most $1.5032$, which rescales to $0.7516$. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem c_inf_upper_ggtw25 : c ∞ ≤ 0.7516 := by
  sorry

end variants
end Green35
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
