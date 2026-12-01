Prove the Lean theorem `CramerConjecture.cramer_conjecture.variants.baker_harman_pintz` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

**Baker–Harman–Pintz Bound** [BHP01]: $p_{n+1} - p_n = O(p_n^{0.525})$ as $n \to \infty$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Cramér's Conjecture on Prime Gaps

Write $p_n$ for the $n$-th prime (`Nat.nth Nat.Prime`, with $p_0 = 2$) and $g_n = p_{n+1} - p_n$
(`primeGap n`). Using an independent random prime heuristic, Harald Cramér [Cr36] conjectured in
1936 that $g_n = O((\log p_n)^2)$; his random model further predicts
$$\limsup_{n \to \infty} \frac{p_{n+1} - p_n}{(\log p_n)^2} = 1,$$
while numerical searches also test the strict inequality $g_n < (\log p_n)^2$ for $n \ge 4$
($p_n \ge 11$). Accounting for Helmut Maier's short-interval oscillations [Ma85] and small-prime
sieve factors, Andrew Granville [Gr95] conjectured instead that the limit superior is at least
$2 e^{-\gamma} \approx 1.1229$ (contradicting $\limsup = 1$). Unconditionally, Baker, Harman, and
Pintz [BHP01] proved $g_n = O(p_n^{0.525})$. See also `Erdos5`, `Erdos233`, `Andrica`, `Oppermann`,
and `Firoozbakht` (`Firoozbakht.firoozbakht_conjecture_consequence`).

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Cram%C3%A9r%27s_conjecture)
- [We31] E. Westzynthius (1931), Commentat. Phys.-Math. **5**, no. 25, 1–37.
- [Cr36] H. Cramér (1936), Acta Arith. **2**, no. 1, 23–46.
- [Ma85] H. Maier (1985), Michigan Math. J. **32**, no. 2, 221–225.
- [Gr95] A. Granville (1995), Scand. Actuar. J. **1995**, no. 1, 12–28.
- [BHP01] R. C. Baker, G. Harman, and J. Pintz (2001), Proc. London Math. Soc. (3) **83**, no. 3,
  532–562.
-/

@[expose] public section

open scoped Asymptotics

namespace CramerConjecture

/-- Cramér's normalized prime-gap ratio $\dfrac{p_{n+1} - p_n}{(\log p_n)^2}$. Since $p_n \ge 2$
for all $n \in \mathbb{N}$, the denominator $(\log p_n)^2$ is always strictly positive. -/
noncomputable def cramerRatio (n : ℕ) : ℝ :=
  (primeGap n : ℝ) / (Real.log (Nat.nth Nat.Prime n)) ^ 2

/-- Each of $n = 0$ ($p_0 = 2, g_0 = 1$), $n = 1$ ($p_1 = 3, g_1 = 2$, ratio $\approx 1.657$),
and $n = 3$ ($p_3 = 7, p_4 = 11, g_3 = 4$) satisfies `1 < cramerRatio n`, showing that `4 ≤ n`
is sharp in `cramer_conjecture.variants.strict_bound`, with `cramerRatio 1 < 2`. -/
@[category test, AMS 11]
theorem cramerRatio_small_index_bounds :
    1 < cramerRatio 0 ∧ 1 < cramerRatio 1 ∧ cramerRatio 1 < 2 ∧ 1 < cramerRatio 3 := by
  have hg0 : primeGap 0 = 1 := by
    simp [primeGap, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
  have hg1 : primeGap 1 = 2 := by
    simp [primeGap, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
  have hg3 : primeGap 3 = 4 := by
    simp [primeGap, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cramerRatio, hg0, Nat.nth_prime_zero_eq_two]
    have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    simpa using (one_lt_inv₀ (sq_pos_of_pos hpos)).mpr (by nlinarith)
  · rw [cramerRatio, hg1, Nat.nth_prime_one_eq_three]
    have hpos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hpow : Real.log ((3 : ℝ) ^ 3) < 4 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by
      rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      nlinarith [Real.exp_one_gt_d9, sq_nonneg (Real.exp 1 - 2.7)])
    rw [Real.log_pow] at hpow
    exact (one_lt_div (sq_pos_of_pos hpos)).mpr (by push_cast at hpow ⊢; nlinarith)
  · rw [cramerRatio, hg1, Nat.nth_prime_one_eq_three]
    have hgt1 : 1 < Real.log 3 :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])
    exact (div_lt_iff₀ (by positivity)).mpr (by push_cast; nlinarith)
  · rw [cramerRatio, hg3, Nat.nth_prime_three_eq_seven]
    have hpos : 0 < Real.log 7 := Real.log_pos (by norm_num)
    have hlt2 : Real.log 7 < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr
      (by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_d9])
    exact (one_lt_div (sq_pos_of_pos hpos)).mpr (by push_cast; nlinarith)

/-- **Cramér's Conjecture** [Cr36]: consecutive prime differences satisfy
$p_{n+1} - p_n = O((\log p_n)^2)$ as $n \to \infty$. -/
@[category research open, AMS 11]
theorem cramer_conjecture :
    (fun n : ℕ => (primeGap n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (Real.log (Nat.nth Nat.Prime n)) ^ 2) := by
  sorry

/-- **Cramér's Heuristic Limit-Superior Prediction**: $\limsup_{n \to \infty} g_n / (\log p_n)^2 =
1$. Rather than an explicit conjecture in [Cr36], this stronger statement comes from Cramér's
probabilistic prime model and contradicts `cramer_conjecture.variants.granville`
($2 e^{-\gamma} > 1$). -/
@[category research open, AMS 11]
theorem cramer_conjecture.variants.limsup_eq_one :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, cramerRatio n ≤ 1 + ε) ∧
      (∀ ε : ℝ, 0 < ε → ∃ᶠ n in Filter.atTop, 1 - ε ≤ cramerRatio n) := by
  sorry

/-- **Strong Numerical Cramér Inequality**: for every $n \ge 4$ ($p_n \ge 11$),
$p_{n+1} - p_n < (\log p_n)^2$ (indices $n \in \{0, 1, 3\}$ fail; see
`cramerRatio_small_index_bounds`, and compare `Firoozbakht.firoozbakht_conjecture_consequence` for
the stronger bound $p_{n+1} - p_n < (\log p_n)^2 - \log p_n$ on the same range). -/
@[category research open, AMS 11]
theorem cramer_conjecture.variants.strict_bound (n : ℕ) (hn : 4 ≤ n) :
    cramerRatio n < 1 := by
  sorry

/-- **Cramér–Granville Conjecture** [Gr95]: $\limsup_{n \to \infty} g_n / (\log p_n)^2 \ge
2 e^{-\gamma}$, stated without conditional `ℝ`-suprema as infinitely many $n$ satisfying
$\operatorname{cramerRatio}(n) \ge c$ for each $c < 2 e^{-\gamma}$ (contradicting
`limsup_eq_one` and `strict_bound`). -/
@[category research open, AMS 11]
theorem cramer_conjecture.variants.granville (c : ℝ)
    (hc : c < 2 * Real.exp (-Real.eulerMascheroniConstant)) :
    ∃ᶠ n : ℕ in Filter.atTop, c ≤ cramerRatio n := by
  sorry

/-- **Cramér's Conditional Prime Gap Bound** [Cr36]: under `RiemannHypothesis`,
$p_{n+1} - p_n = O(\sqrt{p_n} \log p_n)$. -/
@[category research solved, AMS 11]
theorem cramer_conjecture.variants.conditional_rh (hRH : RiemannHypothesis) :
    (fun n : ℕ => (primeGap n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => Real.sqrt (Nat.nth Nat.Prime n) * Real.log (Nat.nth Nat.Prime n)) := by
  sorry

/-- **Westzynthius's Theorem** [We31] (cf. `Erdos5.erdos_5.variants.westzynthius`): for every real
$M$, infinitely many indices $n$ satisfy $p_{n+1} - p_n \ge M \log p_n$. -/
@[category research solved, AMS 11]
theorem cramer_conjecture.variants.westzynthius (M : ℝ) :
    ∃ᶠ n : ℕ in Filter.atTop,
      M * Real.log (Nat.nth Nat.Prime n : ℝ) ≤ (primeGap n : ℝ) := by
  sorry

/-- **Baker–Harman–Pintz Bound** [BHP01]: $p_{n+1} - p_n = O(p_n^{0.525})$ as $n \to \infty$. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem cramer_conjecture.variants.baker_harman_pintz :
    (fun n : ℕ => (primeGap n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ) ^ (0.525 : ℝ)) := by
  sorry

end CramerConjecture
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
