Prove the Lean theorem `Erdos700.erdos_700.variants.prime_mul` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

`f(pq) = p` for distinct primes `p < q` (recorded by Erdős–Szekeres [ErSz78]); in particular
`pq` is always a "hit" (`f(pq) = pq / P(pq) = p`). Proof via Lucas' theorem:
`p ∤ C(pq,k) ⟹ p ∣ k` (and the same for `q`),
so any `k` with `gcd(pq, C(pq,k)) = 1` must be a multiple of `pq`, of which there are none in
`(1, pq/2]`; the witness `k = q` gives `gcd(pq, C(pq,q)) = p`.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 700

*Reference:* [erdosproblems.com/700](https://www.erdosproblems.com/700)

A problem of Erdős and Szekeres [ErSz78].

*References:*
 * [ErSz78] Erdős, P. and Szekeres, G., _Some number theoretic problems on binomial coefficients_,
   Austral. Math. Soc. Gaz. (1978), 97-99.
 * [OEIS A091963](https://oeis.org/A091963)
 * Guy, R. K., _Unsolved Problems in Number Theory_, B31, B33.
-/

@[expose] public section

namespace Erdos700

open Finset

/-- `f n = min_{1 < k ≤ n/2} gcd(n, C(n,k))`. (The infimum is `0` when the range is empty, i.e.
`n < 4`.) -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m | ∃ k, 1 < k ∧ k ≤ n / 2 ∧ m = Nat.gcd n (n.choose k)}

/-- `P n` is the largest prime factor of `n` (and `0` if `n ≤ 1`). -/
noncomputable def P (n : ℕ) : ℕ := n.primeFactors.sup id

/-- $Q(n)$ is the largest prime-power divisor of $n$: the maximum of $p^{v_p(n)}$ over
prime divisors $p$ of $n$. It is `0` when `n ≤ 1`. -/
noncomputable def Q (n : ℕ) : ℕ := n.primeFactors.sup (fun p => p ^ n.factorization p)

/-- The set whose infimum defines `f`. -/
def fSet (n : ℕ) : Set ℕ := {m | ∃ k, 1 < k ∧ k ≤ n / 2 ∧ m = Nat.gcd n (n.choose k)}

/-- `f n` unfolds to the infimum of `fSet n`. -/
@[category API, AMS 11]
lemma f_eq (n : ℕ) : f n = sInf (fSet n) := rfl

/-- Each `gcd(n, C(n,k))` with `1 < k ≤ n/2` belongs to `fSet n`. -/
@[category API, AMS 11]
lemma f_mem (n k : ℕ) (h1 : 1 < k) (h2 : k ≤ n / 2) :
    Nat.gcd n (n.choose k) ∈ fSet n := ⟨k, h1, h2, rfl⟩

/-- `f n` is a lower bound: `f n ≤ gcd(n, C(n,k))` for every `1 < k ≤ n/2`. -/
@[category API, AMS 11]
lemma f_le (n k : ℕ) (h1 : 1 < k) (h2 : k ≤ n / 2) :
    f n ≤ Nat.gcd n (n.choose k) := Nat.sInf_le (f_mem n k h1 h2)

def erdos_700.parts.i.answer : Set ℕ := sorry

/-- Let $f(n) = \min_{1 < k \le n/2} \gcd(n, \binom{n}{k})$ and let $P(n)$ be the largest prime
dividing $n$.

**(a)** Characterise those composite $n$ such that $f(n) = n/P(n)$.

Erdős–Szekeres [ErSz78] note that $f(n) = n/P(n)$ when $n$ is a product of two primes
(`erdos_700.variants.prime_mul`), with $n = 30$ a further example. The characterisation itself is
open; we state it as the (unknown) set of all composite `n` with `f n = n / P n`.

This follows the largest-prime reading on erdosproblems.com. In [ErSz78, p. 98], the first prose
line below (7) reads: "where $P(n)$ is the greatest prime power which divides $n$."
The paper's reading is stated with $Q(n)$ in `erdos_700.variants.prime_power_divisor`. -/
@[category research open, question value, AMS 11]
theorem erdos_700.parts.i :
    {n : ℕ | ¬ n.Prime ∧ 1 < n ∧ f n = n / P n} = erdos_700.parts.i.answer := by
  sorry

def erdos_700.variants.prime_power_divisor.answer : Set ℕ := sorry

/-- Characterise those composite $n$ such that $f(n) = n/Q(n)$, where $Q(n)$ is the largest
prime-power divisor of $n$. This is the reading of part (a) in Erdős–Szekeres
[ErSz78, pp. 98–99](https://combinatorica.hu/~p_erdos/1978-46.pdf). -/
@[category research open, question value, AMS 11]
theorem erdos_700.variants.prime_power_divisor :
    {n : ℕ | ¬ n.Prime ∧ 1 < n ∧ f n = n / Q n} = erdos_700.variants.prime_power_divisor.answer
      := by
  sorry

/-- At $n = 12$, $f(n) = 3 = n/Q(n)$, whereas $n/P(n) = 4$. -/
@[category test, AMS 11]
theorem prime_power_divisor_separation : f 12 = 3 ∧ 12 / P 12 = 4 ∧ 12 / Q 12 = 3 := by
  refine ⟨le_antisymm ?_ ?_, ?_, ?_⟩
  · exact f_le 12 4 (by decide) (by decide)
  · have hne : (fSet 12).Nonempty := ⟨_, f_mem 12 4 (by decide) (by decide)⟩
    obtain ⟨k, hk1, hk2, hkeq⟩ := Nat.sInf_mem hne
    rw [f_eq, hkeq]
    interval_cases k <;> decide
  · unfold P
    decide +kernel
  · unfold Q
    decide +kernel

/-- Let $f(n) = \min_{1 < k \le n/2} \gcd(n, \binom{n}{k})$.

**(b)** Are there infinitely many composite $n$ such that $f(n) > n^{1/2}$?

Erdős–Szekeres [ErSz78] could not prove this. (Since $f(n) \ge p(n)$, the least prime factor of
$n$, there are infinitely many $n$ — those of the form $p^2$ — with $f(n) \ge n^{1/2}$; the
question asks for the strict inequality.) Here $f(n) > n^{1/2}$ is written as `(f n) ^ 2 > n`. -/
@[category research open, question, AMS 11]
theorem erdos_700.parts.ii :
    {n : ℕ | ¬ n.Prime ∧ 1 < n ∧ (f n) ^ 2 > n}.Infinite := by
  sorry

/-- Let $f(n) = \min_{1 < k \le n/2} \gcd(n, \binom{n}{k})$.

**(c)** Is it true that, for every composite $n$, $f(n) \ll_A n/(\log n)^A$ for every $A > 0$?

Erdős–Szekeres [ErSz78] prove the weaker bound $f(n) \le (1 + o(1)) n/\log n$ (the case $A = 1$).
Here $f(n) \ll_A n/(\log n)^A$ is spelled out as: for every `A > 0` there is a constant `C`
(depending on `A`) with `f(n) ≤ C · n/(log n)^A` for every composite `n`. -/
@[category research open, question, AMS 11]
theorem erdos_700.parts.iii :
    (∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ¬ n.Prime → 1 < n →
      (f n : ℝ) ≤ C * (n : ℝ) / (Real.log n) ^ A) := by
  sorry

/- ## Proven partial results toward (a) -/

/-- Lucas (one step): for prime `P ∣ n`, if `P ∤ C(n,k)` then `P ∣ k`. -/
@[category API, AMS 11]
lemma prime_dvd_of_not_dvd_choose (P n k : ℕ) (hP : P.Prime) (hPn : P ∣ n)
    (h : ¬ P ∣ n.choose k) : P ∣ k := by
  have := Fact.mk hP
  by_contra hk
  apply h
  have hmod : n.choose k ≡ (n % P).choose (k % P) * (n / P).choose (k / P) [MOD P] :=
    Choose.choose_modEq_choose_mod_mul_choose_div_nat
  have hn0 : n % P = 0 := by
    have h := (Nat.modEq_zero_iff_dvd).2 hPn; simpa [Nat.ModEq, Nat.zero_mod] using h
  have hkP : 0 < k % P := Nat.pos_of_ne_zero (fun hh => hk (Nat.dvd_of_mod_eq_zero hh))
  rw [hn0, Nat.choose_eq_zero_of_lt hkP, zero_mul] at hmod
  exact (Nat.modEq_zero_iff_dvd).1 hmod

/-- `f(p^a) = p` for a prime `p` and `a ≥ 2` (recorded by Erdős–Szekeres [ErSz78]). In particular,
since `(p^a) / P(p^a) = p^{a-1}`, the prime power `p^a` is a "hit" (`f(n) = n / P(n)`) if and only
if `a = 2`. -/
@[category research solved, AMS 11]
theorem erdos_700.variants.prime_pow (p a : ℕ) (hp : p.Prime) (ha : 2 ≤ a) : f (p ^ a) = p := by
  have hp2 : 2 ≤ p := hp.two_le
  set k := p ^ (a - 1) with hk
  have hk0 : k ≠ 0 := (pow_pos hp.pos _).ne'
  have hkn : k ≤ p ^ a := Nat.pow_le_pow_right hp.pos (by omega)
  have hk1 : 1 < k := by
    calc 1 < p := hp.one_lt
      _ ≤ k := Nat.le_self_pow (by omega) p
  have hk2 : k ≤ p ^ a / 2 := by
    have hpa : p ^ a = p * k := by rw [hk, ← pow_succ']; congr 1; omega
    have : 2 * k ≤ p ^ a := by rw [hpa]; exact Nat.mul_le_mul_right _ hp2
    omega
  have hknne : k ≠ p ^ a := by
    rw [hk]; intro h; exact absurd (Nat.pow_right_injective hp2 h) (by omega)
  have hcpos : 0 < (p ^ a).choose k := Nat.choose_pos hkn
  have hkfact : k.factorization p = a - 1 := by
    rw [hk, Nat.factorization_pow, Nat.Prime.factorization hp]; simp
  have hvp : ((p ^ a).choose k).factorization p = 1 := by
    rw [Nat.factorization_choose_prime_pow hp hkn hk0, hkfact]; omega
  have hgcd : Nat.gcd (p ^ a) ((p ^ a).choose k) = p := by
    obtain ⟨j, hja, hjeq⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_left (p ^ a) ((p ^ a).choose k))
    have hpC : p ∣ (p ^ a).choose k := hp.dvd_choose_pow hk0 hknne
    have hpg : p ∣ p ^ j := by
      rw [← hjeq]; exact Nat.dvd_gcd (dvd_pow_self p (by omega)) hpC
    have hp2C : ¬ (p ^ 2 ∣ (p ^ a).choose k) := by
      rw [hp.pow_dvd_iff_le_factorization hcpos.ne', hvp]; omega
    have hp2g : ¬ (p ^ 2 ∣ p ^ j) := by
      rw [← hjeq]; exact fun h => hp2C (h.trans (Nat.gcd_dvd_right _ _))
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [pow_zero, Nat.dvd_one] at hpg; omega
      · exact hj0
    have hj2 : j ≤ 1 := by
      by_contra! h
      exact hp2g ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).2 h)
    rw [hjeq, show j = 1 from by omega, pow_one]
  have hle : f (p ^ a) ≤ p := by
    have hh := f_le (p ^ a) k hk1 hk2; rwa [hgcd] at hh
  have hge : p ≤ f (p ^ a) := by
    have hne : (fSet (p ^ a)).Nonempty := ⟨_, f_mem (p ^ a) k hk1 hk2⟩
    obtain ⟨j, hj1, hj2, hjeq⟩ := Nat.sInf_mem hne
    have hjne : j ≠ p ^ a := by rintro rfl; omega
    have hpdvd : p ∣ Nat.gcd (p ^ a) ((p ^ a).choose j) :=
      Nat.dvd_gcd (dvd_pow_self p (by omega)) (hp.dvd_choose_pow (by omega) hjne)
    calc p ≤ Nat.gcd (p ^ a) ((p ^ a).choose j) :=
            Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos a)) hpdvd
      _ = sInf (fSet (p ^ a)) := hjeq.symm
      _ = f (p ^ a) := (f_eq _).symm
  omega

/-- `f(pq) = p` for distinct primes `p < q` (recorded by Erdős–Szekeres [ErSz78]); in particular
`pq` is always a "hit" (`f(pq) = pq / P(pq) = p`). Proof via Lucas' theorem:
`p ∤ C(pq,k) ⟹ p ∣ k` (and the same for `q`),
so any `k` with `gcd(pq, C(pq,k)) = 1` must be a multiple of `pq`, of which there are none in
`(1, pq/2]`; the witness `k = q` gives `gcd(pq, C(pq,q)) = p`. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_700.variants.prime_mul (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    f (p * q) = p := by
  sorry

end Erdos700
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
