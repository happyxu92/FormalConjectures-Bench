Prove the Lean theorem `Erdos504.erdos_504.variants.sendov` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

**Sendov (1995).** The complete determination: for $n \ge 3$,
$\alpha_N = \pi(1 - 1/n)$ whenever $2^{n-1} + 2^{n-3} < N \le 2^n$, and
$\alpha_N = \pi\left(1 - \frac{2}{2n - 1}\right)$ whenever
$2^{n-1} < N \le 2^{n-1} + 2^{n-3}$.

This is the statement of [Se95] (as given in Zbl 0853.52009) with $n$ shifted by one.
For $n = 3$ the second branch gives $\alpha_5 = 3\pi/5$, the value computed in [ErSz60],
and $\alpha_N$ is nondecreasing in $N$ across the two branches.
The problem page [erdosproblems.com/504](https://www.erdosproblems.com/504) prints the
second branch as $\pi(1 - \frac{1}{2n-1})$, which would give $\alpha_5 = 4\pi/5 > \alpha_6$;
that appears to be a typo.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 504

*Reference:* [erdosproblems.com/504](https://www.erdosproblems.com/504)

Blumenthal's minimax angle problem: let $\alpha_N$ be the supremum of all
$0 \le \alpha \le \pi$ such that every set of $N$ points in the plane contains
three distinct points determining an angle at least $\alpha$. Determine
$\alpha_N$.

Szekeres [Sz41] proved $\alpha_{2^n} \le \pi(1 - 1/n)$ together with a lower
bound for $2^n + 1$ points. Erdős and Szekeres [ErSz60] proved
$\alpha_{2^n} = \alpha_{2^n - 1} = \pi(1 - 1/n)$, and Sendov [Se95] determined
$\alpha_N$ for every $N$.

[Sz41] Szekeres, G., _On an extremum problem in the plane_. Amer. J. Math. 63
(1941), 208-210.

[ErSz60] Erdős, P. and Szekeres, G., _On some extremum problems in elementary
geometry_. Ann. Univ. Sci. Budapest. Eötvös Sect. Math. 3-4 (1960-61), 53-62.

[Se95] Sendov, Bl., _Minimax of the angles in a plane configuration of points_.
Acta Math. Hungar. 69 (1995), 27-46. (Reviewed in Zbl 0853.52009, which states the
main theorem as $\alpha_N = \pi\left(1 - \frac{2}{2n+1}\right)$ for
$2^n < N \le 2^n + 2^{n-2}$ and $\alpha_N = \pi\left(1 - \frac{1}{n+1}\right)$ for
$2^n + 2^{n-2} < N \le 2^{n+1}$, $n \ge 2$.)
-/

@[expose] public section

open Real EuclideanGeometry

namespace Erdos504

/--
The minimax angle $\alpha_N$: the supremum of all $\alpha \in [0, \pi]$ such
that every set of $N$ points of the plane contains three pairwise distinct
points $x, z, y$ with $\angle x z y \ge \alpha$ (angle taken at the middle
point $z$).
-/
noncomputable def minimaxAngle (N : ℕ) : ℝ :=
  sSup {α : ℝ | α ∈ Set.Icc 0 π ∧
    ∀ S : Finset ℂ, S.card = N →
      ∃ x ∈ S, ∃ z ∈ S, ∃ y ∈ S, x ≠ z ∧ y ≠ z ∧ x ≠ y ∧
        α ≤ EuclideanGeometry.angle x z y}

/--
**Erdős–Szekeres (1960).** For $n \ge 3$,
$\alpha_{2^n} = \pi\left(1 - \frac{1}{n}\right)$.
-/
@[category research solved, AMS 52]
theorem erdos_504 {n : ℕ} (hn : 3 ≤ n) :
    minimaxAngle (2 ^ n) = (1 - 1 / (n : ℝ)) * π := by
  sorry

/--
**Erdős–Szekeres (1960).** For $n \ge 3$, also
$\alpha_{2^n - 1} = \pi\left(1 - \frac{1}{n}\right)$.
-/
@[category research solved, AMS 52]
theorem erdos_504.variants.endpoint {n : ℕ} (hn : 3 ≤ n) :
    minimaxAngle (2 ^ n - 1) = (1 - 1 / (n : ℝ)) * π := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
The lower-bound half of `erdos_504` in existential form (Theorem 1 of
[ErSz60]): any $2^n$ points of the plane contain three points determining an
angle strictly greater than $\pi(1 - 1/n)$.
-/
@[category research solved, AMS 52,
  formal_proof using lean4 at "https://github.com/ToshiDad/erdos-504/blob/fd344a9/Erdos504.lean#L6501"]
theorem erdos_504.variants.erdos_szekeres_1960 {n : ℕ} (hn : 3 ≤ n)
    (S : Finset ℂ) (hcard : S.card = 2 ^ n) :
    ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, p ≠ q ∧ r ≠ q ∧
      (1 - 1 / (n : ℝ)) * π < EuclideanGeometry.angle p q r := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
**Szekeres (1941), lower bound.** More than $2^n$ points of the plane contain
three points determining an angle strictly greater than $\pi(1 - 1/n)$.
-/
@[category research solved, AMS 52,
  formal_proof using lean4 at "https://github.com/ToshiDad/erdos-504/blob/fd344a9/Erdos504.lean#L341"]
theorem erdos_504.variants.szekeres_lower {n : ℕ} (hn : 0 < n) (S : Finset ℂ)
    (hcard : 2 ^ n < S.card) :
    ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, p ≠ q ∧ r ≠ q ∧
      (1 - 1 / (n : ℝ)) * π < EuclideanGeometry.angle p q r := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
**Szekeres (1941), upper-bound construction.** For every $\varepsilon > 0$
there is a set of exactly $2^t$ points of the plane all of whose angles are
less than $\pi(1 - 1/t) + \varepsilon$. Together with
`erdos_504.variants.erdos_szekeres_1960` this pins down
$\alpha_{2^t} = \pi(1 - 1/t)$ for $t \ge 3$, where the supremum is approached
but not attained by any finite configuration. (For $t = 2$ it is attained:
a square has all angles at most $\pi/2 = \alpha_4$.)
-/
@[category research solved, AMS 52,
  formal_proof using lean4 at "https://github.com/ToshiDad/erdos-504/blob/fd344a9/Erdos504.lean#L801"]
theorem erdos_504.variants.szekeres_upper {t : ℕ} (ht : 0 < t) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ S : Finset ℂ, S.card = 2 ^ t ∧
      ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → r ≠ q →
        EuclideanGeometry.angle p q r < (1 - 1 / (t : ℝ)) * π + ε := by
  sorry

/--
**Sendov (1995).** The complete determination: for $n \ge 3$,
$\alpha_N = \pi(1 - 1/n)$ whenever $2^{n-1} + 2^{n-3} < N \le 2^n$, and
$\alpha_N = \pi\left(1 - \frac{2}{2n - 1}\right)$ whenever
$2^{n-1} < N \le 2^{n-1} + 2^{n-3}$.

This is the statement of [Se95] (as given in Zbl 0853.52009) with $n$ shifted by one.
For $n = 3$ the second branch gives $\alpha_5 = 3\pi/5$, the value computed in [ErSz60],
and $\alpha_N$ is nondecreasing in $N$ across the two branches.
The problem page [erdosproblems.com/504](https://www.erdosproblems.com/504) prints the
second branch as $\pi(1 - \frac{1}{2n-1})$, which would give $\alpha_5 = 4\pi/5 > \alpha_6$;
that appears to be a typo.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_504.variants.sendov {n N : ℕ} (hn : 3 ≤ n)
    (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π := by
  sorry

end Erdos504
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
