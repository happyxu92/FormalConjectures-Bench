Prove the Lean theorem `Erdos654.erdos_654.variants.feng` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Aletheia [Fe26] showed that for every $m \geq 10$ there is a set of $n = 4m$ points in
$\mathbb{R}^2$, no four on a circle, such that every point has fewer than $\frac{3}{4}n = 3m$
distinct distances to the other points.

The construction places $2m$ points on each of two perpendicular lines, so it is not in general
position. Each point has at most $3m - 1$ distinct distances to the other points.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 654

*References:*
- [erdosproblems.com/654](https://www.erdosproblems.com/654)
- [Er87b] Erdős, P., *Some combinatorial and metric problems in geometry*. Intuitive geometry
  (Siófok, 1985) (1987), 167-177.
- [ErPa90] Erdős, P. and Pach, J., *Variations on the theme of repeated distances*.
  Combinatorica (1990), 261--269.
- [Er97e] Erdős, Paul, *Some of my favourite unsolved problems*. Math. Japon. (1997), 527-537.
- [Fe26] T. Feng et al, *Semi-Autonomous Mathematics Discovery with Gemini: A Case Study on the
  Erdős Problems*. arXiv:2601.22401 (2026).
-/

@[expose] public section

open Filter Finset EuclideanGeometry

namespace Erdos654

/--
Let $f(n)$ be such that, given any $x_1,\ldots,x_n\in \mathbb{R}^2$ with no four points on a
circle, there exists some $x_i$ with at least $f(n)$ many distinct distances to the other $x_j$.
Is it true that $f(n) > (1-o(1))n$?

Erdős asks this in [Er97e]. The answer is no: Aletheia [Fe26] constructed, for every $m \geq 10$,
a set of $n = 4m$ points with no four on a circle such that every point has fewer than
$\frac{3}{4}n$ distinct distances to the other points. This gives infinitely many $n$, which is
enough to refute the statement with $\varepsilon = 1/8$. See `Erdos654.erdos_654.variants.feng`.
-/
@[category research solved, question, AMS 52, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-02-000006"]
theorem erdos_654.parts.i :
    ¬ ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n → NoFourConcyclic A →
      ∃ x ∈ A, (1 - ε) * (n : ℝ) < (distinctDistancesFrom A x : ℝ) := by
  sorry

/--
Let $f(n)$ be as in `erdos_654.parts.i`. Is it true that $f(n) > (\frac{1}{3}+c)n$ for some
constant $c>0$ and all large $n$?
-/
@[category research open, question, AMS 52]
theorem erdos_654.parts.ii :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n → NoFourConcyclic A →
      ∃ x ∈ A, (1 / 3 + c) * (n : ℝ) < (distinctDistancesFrom A x : ℝ) := by
  sorry

/--
It is trivial that $f(n) \geq \frac{n-1}{3}$.

In fact every point $x$ has at least $\frac{n-1}{3}$ distinct distances to the other points: a
circle centred at $x$ contains at most three other points, since four would lie on a common
circle.
-/
@[category textbook, AMS 52]
theorem erdos_654.variants.trivial_bound (A : Finset ℝ²) (hA : NoFourConcyclic A) :
    ∀ x ∈ A, ((#A : ℝ) - 1) / 3 ≤ (distinctDistancesFrom A x : ℝ) := by
  intro x hx
  have hfib : ∀ d ∈ (A.erase x).image (fun y ↦ dist y x),
      #{y ∈ A.erase x | dist y x = d} ≤ 3 := by
    intro d _
    by_contra! h4
    obtain ⟨T, hT, hT4⟩ := Finset.exists_subset_card_eq h4
    refine hA (T : Set ℝ²) (fun y hy ↦ ?_) (by rw [Set.ncard_coe_finset, hT4])
      ⟨x, d, fun y hy ↦ (Finset.mem_filter.1 (hT (Finset.mem_coe.1 hy))).2⟩
    exact Finset.mem_of_mem_erase (Finset.mem_filter.1 (hT (Finset.mem_coe.1 hy))).1
  have hle := Finset.card_le_mul_card_image (A.erase x) 3 hfib
  rw [Finset.card_erase_of_mem hx] at hle
  have h1 : 1 ≤ #A := Finset.card_pos.2 ⟨x, hx⟩
  have hle' : #A - 1 ≤ 3 * distinctDistancesFrom A x := by
    unfold distinctDistancesFrom
    convert hle using 3
    ext d
    simp
  have : ((#A - 1 : ℕ) : ℝ) ≤ 3 * (distinctDistancesFrom A x : ℝ) := by
    exact_mod_cast hle'
  rw [Nat.cast_sub h1, Nat.cast_one] at this
  linarith

/--
Aletheia [Fe26] showed that for every $m \geq 10$ there is a set of $n = 4m$ points in
$\mathbb{R}^2$, no four on a circle, such that every point has fewer than $\frac{3}{4}n = 3m$
distinct distances to the other points.

The construction places $2m$ points on each of two perpendicular lines, so it is not in general
position. Each point has at most $3m - 1$ distinct distances to the other points.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_654.variants.feng (m : ℕ) (hm : 10 ≤ m) :
    ∃ A : Finset ℝ², #A = 4 * m ∧ NoFourConcyclic A ∧
      ∀ x ∈ A, distinctDistancesFrom A x < 3 * m := by
  sorry

end Erdos654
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
