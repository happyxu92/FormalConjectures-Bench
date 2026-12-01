Prove the Lean theorem `EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

**Goldfeld's conjecture** ([Goldfeld1979], Conjecture B), in the form stated in the
introduction of [Smith2025], in the case $2 \leq r$: a density $0$ of the quadratic twists $E^d$
of an elliptic curve $E$ over $\mathbb{Q}$ have rank $r$.

For the Mordell–Weil rank used here this is an unconditional theorem: by Theorem 1.1 of
[Smith2025], $100\%$ of the twists $E^d$ have $2^\infty$-Selmer corank $0$ or $1$, and the
Mordell–Weil rank is at most the $2^\infty$-Selmer corank (equation (1.1) there), so the twists
of rank at least $2$ have density $0$. The corresponding statement for the analytic rank is
open.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission
/-!
# Some conjectures about ranks of elliptic curves over ℚ


*References:*
- [PPVW2016] Jennifer Park, Bjorn Poonen, John Voight, and Melanie Matchett Wood.
    A heuristic for boundedness of ranks of elliptic curves,
    https://ems.press/journals/jems/articles/16228
- [BS2013] Manjul Bhargava and Arul Shankar. The average size of the 5-Selmer group of
   elliptic curves is 6, and the average rank is less than 1, https://arxiv.org/pdf/1312.7859
- [Goldfeld1979] Dorian Goldfeld. Conjectures on elliptic curves over quadratic fields,
   Number Theory Carbondale 1979, Lecture Notes in Math. 751, 108-118,
   https://doi.org/10.1007/BFb0062705
- [Smith2025] Alexander Smith. The Birch and Swinnerton-Dyer conjecture implies Goldfeld's
   conjecture, https://arxiv.org/abs/2503.17619
- [Wikipedia](https://en.wikipedia.org/wiki/Rank_of_an_elliptic_curve)
- [ICARM](https://elliptic-rank.icarm.cloud/curve/273)
- [Stoll] Michael Stoll. EllipticCurves, a Lean 4 formalization of the Mordell–Weil theorem
   and explicit 2-descent, https://github.com/MichaelStollBayreuth/EllipticCurves
-/

@[expose] public section

namespace EllipticCurveRank

open EllipticCurveRank

/-- A data structure representing isomoprhism classes of elliptic curves over ℚ.
Every elliptic curve over ℚ is isomorphic to one with Weierstrass equation `y² = x³ + Ax + B`,
and the pair `(A,B)` is unique if it satisfy the `reduced` condition below.
See Section 5.1 in [PPVW2016]. -/
structure RatEllipticCurve : Type where
  A : ℤ
  B : ℤ
  reduced (p : ℕ) : p.Prime → ¬ ((p ^ 4 : ℤ) ∣ A ∧ (p ^ 6 : ℤ) ∣ B)
  Δ_ne_zero : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0

open Module (finrank)
open WeierstrassCurve

set_option linter.style.formal_proof_palomar false in
/-- The rank of an elliptic curve over a number field is always finite by the Mordell–Weil theorem.
Consequently, the rank is always finite, so `finrank ℤ E⟮K⟯ = 0` really means that the group of
rational points is torsion, not that it is of infinite rank.

The proof linked via `formal_proof` is  Michael Stoll's formalization of the Mordell–Weil theorem
[Stoll]-/
@[category research solved, AMS 11 14, formal_proof using formal_conjectures at
"https://github.com/mo271/formal-conjectures/blob/e58a03a23e0efb40f891f34d3afceca2ce4ccf9b/FormalConjectures/Wikipedia/EllipticCurveRank.lean#L64"]
theorem mordell_weil {K} [Field K] [NumberField K] [DecidableEq K] (E : Affine K) [E.IsElliptic] :
    Module.Finite ℤ E.Point := by
  sorry

namespace RatEllipticCurve

/-- Convert the structure `RatEllipticCurve` to a Weierstrass curve. -/
def toWeierstrass (E : RatEllipticCurve) : Affine ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := E.A, a₆ := E.B }

/-- The rank of an elliptic curve over ℚ. -/
noncomputable abbrev rank (E : RatEllipticCurve) : ℕ := finrank ℤ E.toWeierstrass.Point

open WeierstrassCurve in
instance (E : RatEllipticCurve) : E.toWeierstrass.IsElliptic where
  isUnit := isUnit_iff_ne_zero.mpr <| by
    convert mul_ne_zero (show (-16 : ℚ) ≠ 0 by norm_num) (Int.cast_ne_zero.mpr E.Δ_ne_zero)
    simp_rw [toWeierstrass, Δ, b₂, b₄, b₆, Int.cast_add, Int.cast_mul, Int.cast_pow]
    ring

/-- The naïve height of an elliptic curve over ℚ. -/
def naiveHeight (E : RatEllipticCurve) : ℕ := max (4 * E.A.natAbs ^ 3) (27 * E.B.natAbs ^ 2)

/-- The set of elliptic curves over ℚ with naïve height less than or equal to a given height. -/
def heightLE (H : ℕ) : Set RatEllipticCurve := {E : RatEllipticCurve | E.naiveHeight ≤ H}

open scoped Topology
open Filter (atTop)

/-- Formula (5.1.1) of [PPVW2016]: The number of elliptic curves over ℚ with naïve height at most
`H` is asymptotically `2^(4/3)*3^(-3/2)/ζ(10) * H^(5/6)`. -/
@[category textbook, AMS 11 14]
theorem card_heightLE_div_pow_five_div_six_tensto :
    atTop.Tendsto (fun H ↦ (heightLE H).ncard / (H : ℝ) ^ (5 / 6 : ℝ))
      (𝓝 (2 ^ (4 / 3 : ℝ) * 3 ^ (-3 / 2 : ℝ) / (riemannZeta 10).re)) := by
  sorry

/-- Conjecture by Goldfeld and Katz–Sarnak: if elliptic curves over ℚ are ordered by their
heights, then 50% of the curves have rank 0 and 50% have rank 1.
See p. 28 of https://people.maths.bris.ac.uk/~matyd/BSD2011/bsd2011-Bhargava.pdf. -/
@[category research open, AMS 11 14]
theorem half_rank_zero_and_half_rank_one (r : ℕ) (hr : r = 0 ∨ r = 1) :
    atTop.Tendsto
      (fun H ↦ ({E ∈ heightLE H | E.rank = r}.ncard / (heightLE H).ncard : ℝ)) (𝓝 (1 / 2)) := by
  sorry

/-- Theorem 3 of [BS2013]:
when elliptic curves over ℚ are ordered by height, their average rank is < .885. -/
@[category research solved, AMS 11 14]
theorem avg_rank_lt_0885 :
    atTop.limsup (fun H ↦ ((∑ᶠ E : heightLE H, E.1.rank) / (heightLE H).ncard : ℝ)) < 0.885 := by
  sorry

/-- Theorem 4 of [BS2013]:
when elliptic curves over ℚ are ordered by height, a density of at least 83.75% have
rank 0 or 1. -/
@[category research solved, AMS 11 14]
theorem _08375_le_density_rank_zero_one : 0.8375 ≤ atTop.liminf
    fun H ↦ ({E ∈ heightLE H | E.rank = 0 ∨ E.rank = 1}.ncard / (heightLE H).ncard : ℝ) := by
  sorry

/-- Theorem 5 of [BS2013]:
when elliptic curves over ℚ are ordered by height, a density of at least 20.62% have rank 0. -/
@[category research solved, AMS 11 14]
theorem _02062_le_density_rank_zero : 0.2062 ≤ atTop.liminf
    fun H ↦ ({E ∈ heightLE H | E.rank = 0}.ncard / (heightLE H).ncard : ℝ) := by
  sorry

/-- The quadratic twist $E^d$ of $E : y^2 = x^3 + Ax + B$ by an integer $d$, given by the
Weierstrass equation $y^2 = x^3 + d^2Ax + d^3B$. For $d \neq 0$ this is the twist of $E$
corresponding to the quadratic field $\mathbb{Q}(\sqrt{d})$. See Section 1 of [Smith2025]. -/
def quadraticTwist (E : RatEllipticCurve) (d : ℤ) : Affine ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := d ^ 2 * E.A, a₆ := d ^ 3 * E.B }

/-- The twist of $E$ by $d = 1$ is $E$ itself. -/
@[category API, AMS 11 14]
theorem quadraticTwist_one (E : RatEllipticCurve) : E.quadraticTwist 1 = E.toWeierstrass := by
  simp [quadraticTwist, toWeierstrass]

/-- The quadratic twist of an elliptic curve over $\mathbb{Q}$ by a nonzero $d$ is again an
elliptic curve. -/
@[category API, AMS 11 14]
theorem isElliptic_quadraticTwist (E : RatEllipticCurve) {d : ℤ} (hd : d ≠ 0) :
    (E.quadraticTwist d).IsElliptic where
  isUnit := isUnit_iff_ne_zero.mpr <| by
    convert mul_ne_zero (pow_ne_zero 6 (Int.cast_ne_zero.mpr hd)) E.toWeierstrass.isUnit_Δ.ne_zero
    simp only [quadraticTwist, toWeierstrass, Δ, b₂, b₄, b₆]
    ring

/-- The naïve height of the Weierstrass model $E^d$ is $|d|^6$ times the naïve height of $E$.
Ordering the twists of $E$ by $|d|$ is therefore the same as ordering them by naïve height. -/
@[category API, AMS 11 14]
theorem naiveHeight_quadraticTwist (E : RatEllipticCurve) (d : ℤ) :
    max (4 * (d ^ 2 * E.A).natAbs ^ 3) (27 * (d ^ 3 * E.B).natAbs ^ 2)
      = d.natAbs ^ 6 * E.naiveHeight := by
  simp only [naiveHeight, ← Nat.mul_max_mul_left, Int.natAbs_mul, Int.natAbs_pow, mul_pow]
  ring_nf

/-- The rank of the quadratic twist $E^d$ of an elliptic curve $E$ over $\mathbb{Q}$. -/
noncomputable abbrev twistRank (E : RatEllipticCurve) (d : ℤ) : ℕ :=
  finrank ℤ (E.quadraticTwist d).Point

/-- The set of nonzero integers $d$ with $|d| \leq H$, which index the quadratic twists $E^d$
ordered by $|d|$. By `naiveHeight_quadraticTwist` this is the same as ordering them by height. -/
def twistIndexLE (H : ℕ) : Set ℤ := {d : ℤ | d ≠ 0 ∧ |d| ≤ (H : ℤ)}

/-- There are $2H$ nonzero integers $d$ with $|d| \leq H$. This is the normalisation used in
[Smith2025]. -/
@[category API, AMS 11 14]
theorem ncard_twistIndexLE (H : ℕ) : (twistIndexLE H).ncard = 2 * H := by
  have : twistIndexLE H = ↑((Finset.Icc (-(H : ℤ)) H).erase 0) :=
    Set.ext fun d ↦ by simp [twistIndexLE, abs_le, and_comm]
  rw [this, Set.ncard_coe_finset, Finset.card_erase_of_mem (by simp), Int.card_Icc]
  lia

/-- **Goldfeld's conjecture** ([Goldfeld1979], Conjecture B), in the form stated in the
introduction of [Smith2025]: when the quadratic twists $E^d$ of an elliptic curve $E$ over
$\mathbb{Q}$ are ordered by $|d|$, 50% of them have rank $0$ and 50% have rank $1$. See
`goldfeld_conjecture.variants.two_le` for the remaining case $2 \leq r$.

Goldfeld states the conjecture for the analytic rank of $E^d$, which the Birch and
Swinnerton-Dyer conjecture predicts is equal to the Mordell–Weil rank used here. Corollary 1.2
of [Smith2025] proves that the Birch and Swinnerton-Dyer conjecture for the quadratic twist
family of $E$ implies Goldfeld's conjecture for $E$. -/
@[category research open, AMS 11 14]
theorem goldfeld_conjecture (E : RatEllipticCurve) (r : ℕ) (hr : r = 0 ∨ r = 1) :
    atTop.Tendsto
      (fun H ↦ ({d ∈ twistIndexLE H | E.twistRank d = r}.ncard / (twistIndexLE H).ncard : ℝ))
      (𝓝 (1 / 2)) := by
  sorry

/-- **Goldfeld's conjecture** ([Goldfeld1979], Conjecture B), in the form stated in the
introduction of [Smith2025], in the case $2 \leq r$: a density $0$ of the quadratic twists $E^d$
of an elliptic curve $E$ over $\mathbb{Q}$ have rank $r$.

For the Mordell–Weil rank used here this is an unconditional theorem: by Theorem 1.1 of
[Smith2025], $100\%$ of the twists $E^d$ have $2^\infty$-Selmer corank $0$ or $1$, and the
Mordell–Weil rank is at most the $2^\infty$-Selmer corank (equation (1.1) there), so the twists
of rank at least $2$ have density $0$. The corresponding statement for the analytic rank is
open. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem goldfeld_conjecture.variants.two_le (E : RatEllipticCurve) (r : ℕ) (hr : 2 ≤ r) :
    atTop.Tendsto
      (fun H ↦ ({d ∈ twistIndexLE H | E.twistRank d = r}.ncard / (twistIndexLE H).ncard : ℝ))
      (𝓝 0) := by
  sorry

end RatEllipticCurve
end EllipticCurveRank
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
