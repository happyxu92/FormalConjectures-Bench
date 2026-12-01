Prove the Lean theorem `Erdos5.erdos_5.variants.merikoski_bounded_gaps` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Merikoski [Me20] showed that $S$ has bounded gaps.

This is [Me20, Corollary 3]: there is a (ineffective) constant $C\geq 0$ such that
$S\cap[T,T+C]\neq\emptyset$ for all $T\geq 0$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 5

*References:*
- [erdosproblems.com/5](https://www.erdosproblems.com/5)
- [BFM16] Banks, William D. and Freiberg, Tristan and Maynard, James, *On limit points of the
  sequence of normalized prime gaps*. Proc. Lond. Math. Soc. (3) (2016), 515-539.
- [Er55] Erdős, Paul, *Some remarks on number theory*. Riveon Lematematika (1955), 45-48.
- [Er65b] Erdős, Paul, *Some recent advances and current problems in number theory*. Lectures on
  Modern Mathematics, Vol. III (1965), 196-244.
- [Er85c] Erdős, P., *On some of my problems in number theory I would most like to see solved*.
  Number theory (Ootacamund, 1984) (1985), 74-84.
- [Er97c] Erdős, Paul, *Some of my favorite problems and results*. The mathematics of Paul Erdős,
  I (1997), 47-67.
- [GPY09] Goldston, Daniel A. and Pintz, János and Yıldırım, Cem Y., *Primes in tuples. I*.
  Ann. of Math. (2) (2009), 819-862.
- [HiMa88] Hildebrand, Adolf and Maier, Helmut, *Gaps between prime numbers*. Proc. Amer. Math.
  Soc. (1988), 1-9.
- [Me20] Merikoski, Jori, *Limit points of normalized prime gaps*. J. Lond. Math. Soc. (2) (2020),
  99-124.
- [Pi16] Pintz, János, *Polignac numbers, conjectures of Erdős on gaps between primes, arithmetic
  progressions in primes, and the bounded gap conjecture*. From arithmetic to zeta-functions
  (2016), 367-384.
- [Ri56] Ricci, Giovanni, *Recherches sur l'allure de la suite $\{p_{n+1}-p_n/\log p_n\}$*.
  Colloque sur la Théorie des Nombres, Bruxelles, 1955 (1956), 93-106.
- [We31] Westzynthius, E., *Über die Verteilung der Zahlen, die zu den n ersten Primzahlen
  teilerfremd sind*. Commentat. Phys. Math. (1931), 1-37.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace Erdos5

/--
The normalised prime gap $\frac{p_{n+1}-p_n}{\log n}$, where $p_n$ denotes the $n$-th prime.
-/
noncomputable def normalizedGap (n : ℕ) : ℝ := primeGap n / log n

/--
The set $S$ of limit points of $\frac{p_{n+1}-p_n}{\log n}$.

Only the *finite* limit points are collected here; that $\infty$ is also a limit point is
Westzynthius' theorem, recorded separately as `erdos_5.variants.westzynthius`.

Erdős' question, as well as [HiMa88] and [Pi16], normalises the prime gaps by $\log n$, whereas
[GPY09], [BFM16] and [Me20] normalise by $\log p_n$. Since $\log p_n/\log n \to 1$ the two
normalisations have the same limit points, so all the results below are stated for the
normalisation used here.
-/
def limitPointSet : Set ℝ := {x : ℝ | MapClusterPt x atTop normalizedGap}

/--
Let $C\geq 0$. Is there an infinite sequence of $n_i$ such that
$$\lim_{i\to \infty}\frac{p_{n_i+1}-p_{n_i}}{\log n_i}=C?$$

We formalise "an infinite sequence of $n_i$" as a strictly monotone sequence of indices
`n : ℕ → ℕ`. Note that the numerator is the gap between the two *consecutive* primes
$p_{n_i}$ and $p_{n_i+1}$, which is `primeGap (n i)`, and not the gap between the primes
indexed by two consecutive members of the sequence.
-/
@[category research open, question, AMS 11]
theorem erdos_5 : ∀ C : ℝ, 0 ≤ C →
    ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 C) := by
  sorry

/--
Let $S$ be the set of limit points of $(p_{n+1}-p_n)/\log n$. This problem asks whether
$S=[0,\infty]$.

Since $\infty\in S$ is known (see `erdos_5.variants.westzynthius`), the open content is the
equality of the finite part of $S$ with $[0,\infty)$.
-/
@[category research open, question, AMS 11]
theorem erdos_5.variants.limit_point_set : limitPointSet = Ici 0 := by
  sorry

/--
$\infty\in S$ by Westzynthius' result [We31] on large prime gaps.
-/
@[category research solved, AMS 11]
theorem erdos_5.variants.westzynthius :
    ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => normalizedGap (n i)) atTop atTop := by
  sorry

/--
$0\in S$ by the work of Goldston, Pintz, and Yildirim [GPY09] on small prime gaps.
-/
@[category research solved, AMS 11]
theorem erdos_5.variants.goldston_pintz_yildirim : (0 : ℝ) ∈ limitPointSet := by
  sorry

/--
Erdős [Er55] and Ricci [Ri56] independently showed that $S$ has positive Lebesgue measure.
-/
@[category research solved, AMS 11]
theorem erdos_5.variants.erdos_ricci : 0 < volume limitPointSet := by
  sorry

/--
Hildebrand and Maier [HiMa88] showed that $S$ contains arbitrarily large (finite) numbers.
-/
@[category research solved, AMS 11]
theorem erdos_5.variants.hildebrand_maier : ∀ C : ℝ, ∃ x ∈ limitPointSet, C < x := by
  sorry

/--
[HiMa88] in fact prove the stronger statement that there is a constant $c>0$ with
$\lambda([0,T]\cap S)\geq cT$ for all sufficiently large $T$.
-/
@[category research solved, AMS 11]
theorem erdos_5.variants.hildebrand_maier_measure : ∃ c > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
    ENNReal.ofReal (c * T) ≤ volume (limitPointSet ∩ Icc 0 T) := by
  sorry

/--
Pintz [Pi16] showed that there exists some small constant $c>0$ such that $[0,c]\subset S$.
-/
@[category research solved, AMS 11]
theorem erdos_5.variants.pintz : ∃ c > (0 : ℝ), Icc 0 c ⊆ limitPointSet := by
  sorry

/--
Banks, Freiberg, and Maynard [BFM16] showed that at least $12.5\%$ of $[0,\infty)$ belongs
to $S$.

This is [BFM16, Theorem 1.1]: for any nine nonnegative reals
$\beta_1\leq\beta_2\leq\cdots\leq\beta_9$, at least one of the differences $\beta_j-\beta_i$
with $i<j$ belongs to $S$.
-/
@[category research solved, AMS 11]
theorem erdos_5.variants.banks_freiberg_maynard (β : Fin 9 → ℝ) (hβ : ∀ i, 0 ≤ β i)
    (hβmono : Monotone β) : ∃ i j, i < j ∧ β j - β i ∈ limitPointSet := by
  sorry

/--
The $12.5\%$ claim itself, as deduced in [BFM16, Corollary 1.2]:
$\lambda([0,T]\cap S)\geq (1-o(1))T/8$ as $T\to\infty$.

Note that the constant $1/8$ is only attained asymptotically and ineffectively; the bound
[BFM16] obtain for *all* $T>0$ is the weaker $\lambda([0,T]\cap S)>T/22$.
-/
@[category research solved, AMS 11]
theorem erdos_5.variants.banks_freiberg_maynard_measure : ∀ ε > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
    ENNReal.ofReal ((1 - ε) * T / 8) ≤ volume (limitPointSet ∩ Icc 0 T) := by
  sorry

/--
Merikoski [Me20] showed that at least $1/3$ of $[0,\infty)$ belongs to $S$.

This is [Me20, Theorem 1]: for any reals $\beta_1\leq\beta_2\leq\beta_3\leq\beta_4$, at least
one of the differences $\beta_j-\beta_i$ with $i<j$ belongs to $S$. Note that, in contrast with
`erdos_5.variants.banks_freiberg_maynard`, the $\beta_i$ are not required to be nonnegative.
-/
@[category research solved, AMS 11]
theorem erdos_5.variants.merikoski (β : Fin 4 → ℝ) (hβmono : Monotone β) :
    ∃ i j, i < j ∧ β j - β i ∈ limitPointSet := by
  sorry

/--
The $1/3$ claim itself [Me20, Corollary 2]: $\lambda([0,T]\cap S)\geq T/3$ for all $T>0$.

Unlike the $1/8$ of [BFM16], this bound holds uniformly in $T$ with no error term.
-/
@[category research solved, AMS 11]
theorem erdos_5.variants.merikoski_measure : ∀ T > (0 : ℝ),
    ENNReal.ofReal (T / 3) ≤ volume (limitPointSet ∩ Icc 0 T) := by
  sorry

/--
Merikoski [Me20] showed that $S$ has bounded gaps.

This is [Me20, Corollary 3]: there is a (ineffective) constant $C\geq 0$ such that
$S\cap[T,T+C]\neq\emptyset$ for all $T\geq 0$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_5.variants.merikoski_bounded_gaps :
    ∃ C ≥ (0 : ℝ), ∀ T ≥ (0 : ℝ), (limitPointSet ∩ Icc T (T + C)).Nonempty := by
  sorry

end Erdos5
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
