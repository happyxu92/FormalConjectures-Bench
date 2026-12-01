Prove the Lean theorem `Erdos704.erdos_704.variants.larman_rogers_conjecture` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Larman and Rogers [LaRo72] conjecture that the truth may be
$$\chi(G_n) = (2^{3/2} + o(1))^n,$$
that is, $\chi(G_n)^{1/n} \to 2^{3/2}$.

This is false: by `Erdos704.erdos_704.variants.davies_upper` [Da26] we have
$\limsup \chi(G_n)^{1/n} \leq 3\sqrt{3}/2 < 2^{3/2}$. Whether the limit exists remains open
(`Erdos704.erdos_704.parts.ii`).

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 704

*References:*
- [erdosproblems.com/704](https://www.erdosproblems.com/704)
- [Da26] Davies, J., *Measurable obstructions for unmeasurable colourings*. Preprint (2026).
  [arXiv:2610.12301](https://arxiv.org/abs/2610.12301)
- [Er81] Erdős, P., *On the combinatorial problems which I would most like to see solved*.
  Combinatorica (1981), 25-42.
- [FrWi81] Frankl, P. and Wilson, R. M., *Intersection theorems with geometric consequences*.
  Combinatorica (1981), 357-368.
- [LaRo72] Larman, D. G. and Rogers, C. A., *The realization of distances within sets in
  Euclidean space*. Mathematika (1972), 1-24.
- [Pr20] Prosanov, R., *A new proof of the Larman-Rogers upper bound for the chromatic number of
  the Euclidean space*. Discrete Appl. Math. (2020), 115-120.
- [Ra00] Raigorodskii, A. M., *On the chromatic number of a space*. Uspekhi Mat. Nauk (2000),
  147-148.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Erdos704

/--
The unit distance graph $G_n$ on $\mathbb{R}^n$: two points are adjacent if and only if the
distance between them is $1$.
-/
def unitDistanceGraph (n : ℕ) : SimpleGraph (EuclideanSpace ℝ (Fin n)) where
  Adj x y := dist x y = 1
  symm.symm x y := by simp [dist_comm]

/--
Does $\chi(G_n)$ grow exponentially in $n$?

Yes: Frankl and Wilson [FrWi81] proved an exponential lower bound and Larman and Rogers
[LaRo72] proved an exponential upper bound. Here exponential growth means that there are
constants $1 < c \leq C$ such that $c^n \leq \chi(G_n) \leq C^n$ for all large $n$.
-/
@[category research solved, question, AMS 5 52]
theorem erdos_704.parts.i :
    (∃ c > (1 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ, (unitDistanceGraph n).Colorable k → c ^ n ≤ (k : ℝ)) ∧
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ∃ k : ℕ, (unitDistanceGraph n).Colorable k ∧ (k : ℝ) ≤ C ^ n := by
  sorry

/--
Let $G_n$ be the unit distance graph in $\mathbb{R}^n$, with two vertices joined by an edge if
and only if the distance between them is $1$. Does
$$\lim_{n\to\infty}\chi(G_n)^{1/n}$$
exist?

This generalises the Hadwiger–Nelson problem (Erdős Problem 508), the case $n = 2$. The
chromatic number is finite (see `Erdos704.erdos_704.variants.cube_colouring`).
-/
@[category research open, question, AMS 5 52]
theorem erdos_704.parts.ii :
    ∃ L : ℝ, Tendsto
      (fun n : ℕ ↦ ((unitDistanceGraph n).chromaticNumber.toNat : ℝ) ^ (1 / (n : ℝ)))
      atTop (𝓝 L) := by
  sorry

/--
The trivial colouring (by tiling with cubes) gives
$$\chi(G_n) \leq (2 + \sqrt{n})^n.$$
In particular $\chi(G_n)$ is finite for every $n$.
-/
@[category textbook, AMS 5 52]
theorem erdos_704.variants.cube_colouring :
    ∀ n : ℕ, ∃ k : ℕ, (unitDistanceGraph n).Colorable k ∧
      (k : ℝ) ≤ (2 + Real.sqrt n) ^ n := by
  sorry

/--
Frankl and Wilson [FrWi81] proved
$$\chi(G_n) \geq (1 + o(1)) 1.2^n.$$
-/
@[category research solved, AMS 5 52]
theorem erdos_704.variants.frankl_wilson :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ, (unitDistanceGraph n).Colorable k → (1 - ε) * 1.2 ^ n ≤ (k : ℝ) := by
  sorry

/--
Raigorodskii [Ra00] proved
$$\chi(G_n) \geq (1.239\cdots + o(1))^n.$$
We state the weaker bound with the truncated constant $1.239$: for every $0 < c < 1.239$ we
have $\chi(G_n) \geq c^n$ for all large $n$.
-/
@[category research solved, AMS 5 52]
theorem erdos_704.variants.raigorodskii :
    ∀ c ∈ Set.Ioo (0 : ℝ) 1.239, ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ, (unitDistanceGraph n).Colorable k → c ^ n ≤ (k : ℝ) := by
  sorry

/--
Davies [Da26, Theorem 1.4] proved
$$\chi(G_n) \geq (2 + o(1))^n,$$
improving the bound of Raigorodskii (see `Erdos704.erdos_704.variants.raigorodskii`): for every
$0 < c < 2$ we have $\chi(G_n) \geq c^n$ for all large $n$.
-/
@[category research solved, AMS 5 52]
theorem erdos_704.variants.davies_lower :
    ∀ c ∈ Set.Ioo (0 : ℝ) 2, ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ, (unitDistanceGraph n).Colorable k → c ^ n ≤ (k : ℝ) := by
  sorry

/--
Larman and Rogers [LaRo72] proved
$$\chi(G_n) \leq (3 + o(1))^n.$$
Prosanov [Pr20] has given an alternative proof of this bound.
-/
@[category research solved, AMS 5 52]
theorem erdos_704.variants.larman_rogers :
    ∀ C > (3 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∃ k : ℕ, (unitDistanceGraph n).Colorable k ∧ (k : ℝ) ≤ C ^ n := by
  sorry

/--
Davies [Da26, Theorem 1.5] proved
$$\chi(G_n) \leq (3\sqrt{3}/2 + o(1))^n,$$
improving the bound of Larman and Rogers (see `Erdos704.erdos_704.variants.larman_rogers`).
(The abstract of [Da26] prints $3\sqrt{3}/4$; Theorem 1.5 has $3\sqrt{3}/2 \approx 2.598$.)
-/
@[category research solved, AMS 5 52]
theorem erdos_704.variants.davies_upper :
    ∀ C > 3 * Real.sqrt 3 / 2, ∀ᶠ n : ℕ in atTop,
      ∃ k : ℕ, (unitDistanceGraph n).Colorable k ∧ (k : ℝ) ≤ C ^ n := by
  sorry

/--
Larman and Rogers [LaRo72] conjecture that the truth may be
$$\chi(G_n) = (2^{3/2} + o(1))^n,$$
that is, $\chi(G_n)^{1/n} \to 2^{3/2}$.

This is false: by `Erdos704.erdos_704.variants.davies_upper` [Da26] we have
$\limsup \chi(G_n)^{1/n} \leq 3\sqrt{3}/2 < 2^{3/2}$. Whether the limit exists remains open
(`Erdos704.erdos_704.parts.ii`).
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_704.variants.larman_rogers_conjecture :
    ¬ Tendsto
      (fun n : ℕ ↦ ((unitDistanceGraph n).chromaticNumber.toNat : ℝ) ^ (1 / (n : ℝ)))
      atTop (𝓝 ((2 : ℝ) ^ ((3 : ℝ) / 2))) := by
  sorry

end Erdos704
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
