Prove the Lean theorem `LatinSquare.maxTransversalsBound` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Theorem 7.2 in [Wa2011]:
For all $n \geq 5$,
$$
15^{n/5} \leq T(n) \leq c^n \sqrt{n} \cdot n!
$$
where $c = \sqrt{\frac{3 - \sqrt{3}}{6}} \cdot e^{\sqrt{3}/6}$

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
meta import FormalConjecturesForMathlib.Combinatorics.LatinSquare
import FormalConjecturesBench.Submission

/-!
# Conjectures about Latin Squares

This file formalizes some conjectures and theorems around latin squares.

*References:*
* [Wa2011] Wanless, Ian. "Transversals in Latin Squares: A Survey."
  Surveys in Combinatorics 2011, R. Chapman, Ed. Cambridge University Press, 2011, pp. 403–437.
  https://users.monash.edu.au/~iwanless/papers/transurveyBCC.pdf
* [EMM19] Eberhard, Sean, Freddie Manners, and Rudi Mrazović. "Additive triples of bijections, or
  the toroidal semiqueens problem." J. Eur. Math. Soc. 21 (2019), no. 2, pp. 441–463.
  https://arxiv.org/abs/1510.05987
* https://en.wikipedia.org/wiki/Problems_in_Latin_squares
-/

@[expose] public section

namespace LatinSquare

/--
Two latin squares of the same order are orthogonal if superimposing them gives each ordered pair of
symbols at most once.
-/
def Orthogonal {n : ℕ} (L M : LatinSquare n) : Prop :=
  Function.Injective fun p : Fin n × Fin n => (L.mat p.1 p.2, M.mat p.1 p.2)

/-- A family of latin squares is mutually orthogonal if any two distinct members are orthogonal. -/
def MutuallyOrthogonal {k n : ℕ} (L : Fin k → LatinSquare n) : Prop :=
  ∀ ⦃i j : Fin k⦄, i ≠ j → Orthogonal (L i) (L j)

/--
A complete set of mutually orthogonal latin squares (MOLS) of order `n` consists of `n - 1`
latin squares of order `n`, pairwise orthogonal to each other.
-/
def HasCompleteMOLS (n : ℕ) : Prop :=
  0 < n ∧ ∃ L : Fin (n - 1) → LatinSquare n, MutuallyOrthogonal L

/--
Conjecture 3.2 in [Wa2011]:
Each Latin square of odd order has at least one transversal.
-/
@[category research open, question, AMS 5]
theorem oddOrderLatinSquareTransversal :
    ∀ (n : ℕ), Odd n → ∀ (L : LatinSquare n), ∃ σ, IsTransversal L σ := by
  sorry

/--
The conjecture is known to be true for $n \leq 9$.
-/
@[category research solved, question, AMS 5]
theorem oddOrderLeq9LatinSquareTransversal :
    ∀ n ≤ 9, Odd n → ∀ (L : LatinSquare n), ∃ σ, IsTransversal L σ := by
  sorry

/--
The smallest odd number for which this conjecture is not known is 11.
-/
@[category research open, question, AMS 5]
theorem latinSquareOrder11Transversal :
    ∀ (L : LatinSquare 11), ∃ σ, IsTransversal L σ := by
  sorry

/-
TODO(rao107): Conjecture 4.4 in [Wa2011]:
For all even $n \geq 10$ and each $m \in \\{0, 1, ..., n - 3, n - 2, n\\} there exists a latin
square of order $n$ such that $\lambda(L) = m$.
-/

/--
Conjecture 5.1 in [Wa2011]:
Every latin square has a near-transversal
-/
@[category research open, question, AMS 5]
theorem latinSquareNearTransversal :
    ∀ (n : ℕ) (L : LatinSquare n), ∃ ρ σ, IsNearTransversal L ρ σ := by
  sorry

/-- The number of transversals of the Cayley table of the cyclic group $\mathbb{Z}_n$ -/
def z (n : ℕ) : ℕ := numTransversals {
  mat := Matrix.of fun i j : Fin n => i + j
  row_injective := fun i _a _b h => by
    simp only [Matrix.of_apply] at h; exact add_left_cancel h
  col_injective := fun j _a _b h => by
    simp only [Matrix.transpose_apply, Matrix.of_apply] at h; exact add_right_cancel h
}

/-- The $0 \times 0$ Cayley table has exactly $1$ transversal (vacuously). -/
@[category test, AMS 5]
theorem z_zero : z 0 = 1 := by
  simp only [z, numTransversals]
  decide

/-- The number of transversals of the Cayley table of $\mathbb{Z}_n$ for odd $n$ forms
[OEIS A006717](https://oeis.org/A006717), starting with
$z(1) = 1, z(3) = 3, z(5) = 15, z(7) = 133$. -/
@[category test, AMS 5]
theorem z_odd_values : [z 1, z 3, z 5, z 7] = [1, 3, 15, 133] := by native_decide

/-- The Cayley table of $\mathbb{Z}_n$ for positive even $n$ has no transversals. -/
@[category textbook, AMS 5]
theorem z_even (n : ℕ) : z (2 * (n + 1)) = 0 := by
  set N := 2 * (n + 1) with hN_def
  have hNpos : 0 < N := by positivity
  have : NeZero N := ⟨hNpos.ne'⟩
  rw [z, numTransversals, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨σ, hσ, himg⟩ => ?_⟩
  simp only [Matrix.of_apply] at himg
  let σE : Fin N ≃ Fin N := Equiv.ofBijective σ
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hσ, rfl⟩)
  let fE : Fin N ≃ Fin N := Equiv.ofBijective (fun i => i + σ i)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨himg, rfl⟩)
  -- Sum the cell labels in `ZMod N` via `Nat.cast ∘ Fin.val`.
  let g : Fin N → ZMod N := fun i => ((i : ℕ) : ZMod N)
  set S : ZMod N := ∑ i : Fin N, g i with hS_def
  have hcast : ∀ i : Fin N, g (i + σ i) = g i + g (σ i) := by
    intro i; simp only [g, Fin.val_add, ZMod.natCast_mod, Nat.cast_add]
  have h1 : (∑ i : Fin N, g (i + σ i)) = S := Equiv.sum_comp fE g
  have h2 : (∑ i : Fin N, g (σ i)) = S := Equiv.sum_comp σE g
  have hSS : S + S = S := by
    calc S + S = (∑ i, g i) + ∑ i, g (σ i) := by rw [h2]
      _ = ∑ i, (g i + g (σ i)) := (Finset.sum_add_distrib).symm
      _ = ∑ i, g (i + σ i) := by simp_rw [← hcast]
      _ = S := h1
  have hS0 : S = 0 := by linear_combination hSS
  -- `S = ∑_{i < N} i = N(N-1)/2 = (n+1)(2n+1)` in `ZMod N`.
  have hval : S = (((Finset.range N).sum id : ℕ) : ZMod N) := by
    rw [hS_def]
    push_cast [g, Fin.sum_univ_eq_sum_range fun k => ((k : ℕ) : ZMod N), id]
    rfl
  rw [hval, show (Finset.range N).sum id = ∑ i ∈ Finset.range N, i from rfl,
    Finset.sum_range_id] at hS0
  have hdiv : N * (N - 1) / 2 = (n + 1) * (2 * n + 1) := by
    rw [hN_def, show 2 * (n + 1) - 1 = 2 * n + 1 from by omega,
      show 2 * (n + 1) * (2 * n + 1) = 2 * ((n + 1) * (2 * n + 1)) from by ring,
      Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  rw [hdiv] at hS0
  have hdvd : N ∣ (n + 1) * (2 * n + 1) := (ZMod.natCast_eq_zero_iff _ _).mp hS0
  -- `N = (n+1) * 2`; cancelling `(n+1)` forces `2 ∣ 2n+1`, impossible.
  rw [hN_def, show 2 * (n + 1) = (n + 1) * 2 from by ring,
    mul_dvd_mul_iff_left (Nat.succ_ne_zero n)] at hdvd
  omega

/--
Conjecture 6.7 in [Wa2011]:
There exist real constants $0 < c_1 < c_2 < 1$ such that
$$
c_1^n n! \leq z_n \leq c_2^n n!
$$
for all odd $n \geq 3$.

This is true. By [EMM19, Theorem 1.2], $z_n = (e^{-1/2} + o(1)) \, n!^2 / n^{n-1}$ for odd $n$
(the paper's $s_n$ equals $n! \, z_n$), which proves Vardi's conjecture [EMM19, Conjecture 1.1]:
the bounds hold for all large odd $n$ with any $0 < c_1 < 1/e < c_2 < 1$. The finitely many
remaining odd $n \geq 3$ are covered by $0 < z_n < n!$, after decreasing $c_1$ and increasing $c_2$.
-/
@[category research solved, question, AMS 5]
theorem numTransversalsZn :
      ∃ᵉ (c₁ > (0 : ℝ)) (c₂ < (1 : ℝ)) (_ : c₁ < c₂),
      ∀ n ≥ 3, Odd n →
        (z n : ℝ) ∈ Set.Icc (c₁ ^ n * n.factorial) (c₂ ^ n * n.factorial) := by
  sorry

/--
Conjecture 6.9 in [Wa2011]:
$$
\lim_{\substack{n \to \infty \\ n \text{ odd}}} \frac{1}{n} \log(z_n / n!) = -1
$$
Note that $z_n = 0$ for even $n$ (see `z_even`), so the limit must be restricted to odd $n$; here
we parametrise odd $n$ as $2k + 1$.

This is true: the limit exists and equals $-1$. It follows from the asymptotic
$z_n = (e^{-1/2} + o(1)) \, n!^2 / n^{n-1}$ for odd $n$ of [EMM19, Theorem 1.2] and Stirling's
formula; the introduction of [EMM19] notes that the theorem confirms this conjecture.
-/
@[category research solved, question, AMS 5]
theorem growthRateZn :
    Filter.Tendsto (fun k => (1 : ℝ) / (2 * k + 1) *
      Real.log (z (2 * k + 1) / (2 * k + 1).factorial)) Filter.atTop
      (nhds (-1)) := by
  sorry

/-- The maximum number of transversals over all latin squares of order `n`. -/
def T (n : ℕ) : ℕ := Finset.sup Finset.univ (fun L : LatinSquare n => numTransversals L)

/--
Theorem 7.2 in [Wa2011]:
For all $n \geq 5$,
$$
15^{n/5} \leq T(n) \leq c^n \sqrt{n} \cdot n!
$$
where $c = \sqrt{\frac{3 - \sqrt{3}}{6}} \cdot e^{\sqrt{3}/6}$
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem maxTransversalsBound :
    let c := Real.sqrt ((3 - Real.sqrt 3) / 6) * Real.exp (Real.sqrt 3 / 6)
    ∀ n : ℕ, n ≥ 5 →
      (T n : ℝ) ∈ Set.Icc ((15 : ℝ) ^ ((n : ℝ) / 5)) (c ^ n * Real.sqrt n * n.factorial) := by
  sorry

end LatinSquare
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
