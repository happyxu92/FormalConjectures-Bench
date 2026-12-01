Prove the Lean theorem `Erdos1086.erdos_1086.variants.raz_sharir` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

The upper bound of Erdős and Purdy [ErPu71] has been improved a number of times. The best known
bound is $g(n) \ll n^{20/9}$ by Raz and Sharir [RaSh17].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 1086

*References:*
- [erdosproblems.com/1086](https://www.erdosproblems.com/1086)
- [ErPu71] Erdős, P. and Purdy, G., *Some extremal problems in geometry*. J. Combinatorial Theory
  Ser. A 10 (1971), 246-252.
- [RaSh17] Raz, O. E. and Sharir, M., *The number of unit-area triangles in the plane: theme and
  variations*. Combinatorica 37 (2017), 1221-1240.
  [arXiv:1501.00379](https://arxiv.org/abs/1501.00379)
-/

@[expose] public section

open Filter Asymptotics
open scoped EuclideanGeometry

namespace Erdos1086

open scoped Classical in
/-- The number of triangles with vertices in `P` and area `a`: the `3`-element subsets of `P`
whose vertices `p, q, r` satisfy `|triangle_area p q r| = a`. -/
noncomputable def triangleAreaCount (P : Finset ℝ²) (a : ℝ) : ℕ :=
  ((P.powersetCard 3).filter fun T =>
    ∃ p q r : ℝ², T = {p, q, r} ∧ |EuclideanGeometry.triangle_area p q r| = a).card

/-- $g(n)$: the maximum, over all sets of $n$ points in the plane and all areas $a > 0$, of the
number of triangles of area $a$ with vertices in the set. Only positive areas count, since every
collinear triple has area $0$. The set of values is nonempty and bounded by $\binom{n}{3}$, so
`sSup` is a true maximum. -/
noncomputable def g (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ (P : Finset ℝ²) (a : ℝ), P.card = n ∧ 0 < a ∧ triangleAreaCount P a = m}

/-- A set of `n` points has at most $\binom{n}{3}$ triangles of any given area. -/
@[category API, AMS 52]
theorem triangleAreaCount_le (P : Finset ℝ²) (a : ℝ) :
    triangleAreaCount P a ≤ P.card.choose 3 := by
  classical
  unfold triangleAreaCount
  exact (Finset.card_filter_le _ _).trans (Finset.card_powersetCard 3 P).le

/-- A set of points has at most `g n` triangles of any given positive area. -/
@[category API, AMS 52]
theorem triangleAreaCount_le_g (P : Finset ℝ²) {a : ℝ} (ha : 0 < a) :
    triangleAreaCount P a ≤ g P.card := by
  refine le_csSup ⟨P.card.choose 3, ?_⟩ ⟨P, a, rfl, ha, rfl⟩
  rintro m ⟨Q, b, hQ, -, rfl⟩
  exact hQ ▸ triangleAreaCount_le Q b

def erdos_1086.answer : ℕ → ℝ := sorry

/--
Let $g(n)$ be minimal such that any set of $n$ points in $\mathbb{R}^2$ contains the vertices of
at most $g(n)$ many triangles with the same area. Estimate $g(n)$.

Only triangles of positive area are counted.
-/
@[category research open, question value, AMS 52]
theorem erdos_1086 : (fun n : ℕ ↦ (g n : ℝ)) =Θ[atTop] erdos_1086.answer := by
  sorry

/--
Erdős and Purdy [ErPu71] proved
$$n^2\log\log n \ll g(n) \ll n^{5/2}.$$

This is the lower bound.
-/
@[category research solved, AMS 52]
theorem erdos_1086.variants.erdos_purdy_lower :
    (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.log (Real.log n)) =O[atTop] fun n : ℕ ↦ (g n : ℝ) := by
  sorry

/--
The upper bound of Erdős and Purdy [ErPu71] has been improved a number of times. The best known
bound is $g(n) \ll n^{20/9}$ by Raz and Sharir [RaSh17].
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_1086.variants.raz_sharir :
    (fun n : ℕ ↦ (g n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (20 / 9 : ℝ) := by
  sorry

end Erdos1086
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
