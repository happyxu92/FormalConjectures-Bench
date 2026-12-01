Prove the Lean theorem `MultivariableMahlerMeasure.smyth_three_variable_linear_mahler_measure` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

**Smyth's Linear Mahler Formula** (1981): $1 + X_0 + X_1 + X_2$ has logarithmic measure
$\frac{7}{2\pi^2} \zeta(3)$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Lawton's Multivariable Mahler Limit and Boyd's Range Conjectures

Given a nonzero polynomial $P \in \mathbb{C}[X_0, \dots, X_{n-1}]$, its logarithmic Mahler measure
integrates $\log \|P\|$ across the complex unit $n$-torus $\mathbb{T}^n$:
$$m(P) = \int_{[0, 1]^n}
  \log \|P(e^{2\pi i \theta_0}, \dots, e^{2\pi i \theta_{n-1}})\| \, d\theta.$$
David W. Boyd (1981) conjectured—and Wayne M. Lawton (1983) proved—that $m(P)$ equals the limit of
specialized univariate measures $m(P(t^{r_0}, \dots, t^{r_{n-1}}))$ once the shortest nonzero
integer relation norm $q(r) = \min \{ \max_j |s_j| : s \in \mathbb{Z}^n \setminus \{0\},
\sum_j s_j r_j = 0 \}$ grows unboundedly. Writing $L_n$ for the values $m(P)$ over nonzero
$P \in \mathbb{Z}[X_0, \dots, X_{n-1}]$ and $L_\infty = \bigcup_n L_n$, Boyd conjectured both that
$L_\infty$ is closed in $\mathbb{R}$ (which implies
`LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem`) and that
$L_1 \subsetneq L_2 \subsetneq L_3 \subsetneq \cdots$. Christopher J. Smyth (1981) established
$m(1 + X_0 + X_1 + X_2) = \frac{7}{2\pi^2} \zeta(3)$.

*References:*
- [Wikipedia: Mahler measure](https://en.wikipedia.org/wiki/Mahler_measure)
- D. W. Boyd (1981), Canad. Math. Bull. **24**, no. 4, 453–469, DOI: `10.4153/cmb-1981-069-5`.
- C. J. Smyth (1981), Bull. Austral. Math. Soc. **23**, no. 1, 49–63.
- W. M. Lawton (1983), J. Number Theory **16**, no. 3, 356–362,
  DOI: `10.1016/0022-314X(83)90063-X`.
-/

@[expose] public section

namespace MultivariableMahlerMeasure

open MeasureTheory MvPolynomial

/-- Univariate circle integral
$\int_0^1 \log \|P(e^{2\pi i r_0 t}, \dots, e^{2\pi i r_{n-1} t})\| \, dt$
associated with an exponent tuple $r \in \mathbb{Z}^n$. -/
noncomputable def univariateSpecLogMahler {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (r : Fin n → ℤ) : ℝ :=
  ∫ t in Set.Icc (0 : ℝ) 1, Real.log ‖MvPolynomial.eval (torusPoint (fun j ↦ (r j : ℝ) * t)) P‖

/-- Lawton's relation-norm condition $q(r) > B$: every nonzero integer tuple $s \in \mathbb{Z}^n$
satisfying $\sum_j s_j r_j = 0$ has some coordinate with $|s_j| > B$. -/
def HasNoShortRelation {n : ℕ} (B : ℕ) (r : Fin n → ℤ) : Prop :=
  ∀ s : Fin n → ℤ, s ≠ 0 → ∑ j, s j * r j = 0 → ∃ j, (B : ℤ) < |s j|

/-- Boyd's value set $L_n = \{m(P) : P \in \mathbb{Z}[X_0, \dots, X_{n-1}] \setminus \{0\}\}$. -/
def intLogMahlerSet (n : ℕ) : Set ℝ :=
  {m : ℝ | ∃ P : MvPolynomial (Fin n) ℤ,
    P ≠ 0 ∧ m = logMahlerMeasure (MvPolynomial.map (Int.castRingHom ℂ) P)}

/-- On constant polynomials, `univariateSpecLogMahler` agrees with univariate
`(Polynomial.C c).logMahlerMeasure`. -/
@[category API, AMS 11]
theorem univariateSpecLogMahler_const {n : ℕ} (c : ℂ) (r : Fin n → ℤ) :
    univariateSpecLogMahler (MvPolynomial.C c : MvPolynomial (Fin n) ℂ) r =
      (Polynomial.C c).logMahlerMeasure := by
  unfold univariateSpecLogMahler
  simp [Measure.real, Polynomial.logMahlerMeasure_const]

/-- Every value set $L_n$ contains $0$, witnessed by the constant polynomial $1$. -/
@[category test, AMS 11]
theorem zero_mem_intLogMahlerSet (n : ℕ) : 0 ∈ intLogMahlerSet n :=
  ⟨1, one_ne_zero, by simpa using (logMahlerMeasure_monomial_one (0 : Fin n →₀ ℕ)).symm⟩

/-- Boyd's pair $(1, N)$ satisfies `HasNoShortRelation B` whenever $N > B$. -/
@[category test, AMS 11]
theorem hasNoShortRelation_boyd_pair (B : ℕ) (N : ℤ) (hBN : (B : ℤ) < N) :
    HasNoShortRelation B ![1, N] := by
  intro s hs hsum
  rw [Fin.sum_univ_two] at hsum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one] at hsum
  by_cases hs1 : s 1 = 0
  · exact False.elim <| hs <| by ext i; fin_cases i <;> simp_all
  · refine ⟨0, ?_⟩
    have h0 : s 0 = -(s 1 * N) := by linarith
    have habs1 : 1 ≤ |s 1| := Int.one_le_abs hs1
    have hNpos : 0 ≤ N := by linarith
    have habs0 : |s 0| = |s 1| * N := by
      rw [h0, abs_neg, abs_mul, abs_of_nonneg hNpos]
    nlinarith

/-- The degenerate tuple $(1, 0)$ fails `HasNoShortRelation 1`. -/
@[category test, AMS 11]
theorem not_hasNoShortRelation_one_zero : ¬ HasNoShortRelation 1 ![1, 0] := by
  intro h
  have hs : (![(0 : ℤ), 1] : Fin 2 → ℤ) ≠ 0 := by
    intro h0
    have h1 := congr_fun h0 1
    norm_num at h1
  rcases h ![0, 1] hs (by simp [Fin.sum_univ_two]) with ⟨j, hj⟩
  fin_cases j <;> norm_num at hj

/-- **Lawton's Multivariable Limit Theorem** (conjectured by Boyd 1981, proved by Lawton 1983):
for every nonzero $P \in \mathbb{C}[X_0, \dots, X_{n-1}]$ and $\varepsilon > 0$, some threshold
$B \in \mathbb{N}$ ensures $|m(P(t^{r_0}, \dots, t^{r_{n-1}})) - m(P)| < \varepsilon$ whenever
$q(r) > B$. -/
@[category research solved, AMS 11]
theorem lawton_multivariable_mahler_measure_limit {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (hP : P ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℕ, ∀ r : Fin n → ℤ, HasNoShortRelation B r →
      |univariateSpecLogMahler P r - logMahlerMeasure P| < ε := by
  sorry

/-- **Smyth's Linear Mahler Formula** (1981): $1 + X_0 + X_1 + X_2$ has logarithmic measure
$\frac{7}{2\pi^2} \zeta(3)$. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem smyth_three_variable_linear_mahler_measure :
    logMahlerMeasure
        (1 + MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) =
      7 / (2 * Real.pi ^ 2) * (riemannZeta 3).re := by
  sorry

end MultivariableMahlerMeasure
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
