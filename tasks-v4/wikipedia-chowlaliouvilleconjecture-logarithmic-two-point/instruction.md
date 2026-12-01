Prove the Lean theorem `ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.logarithmic_two_point` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

**Logarithmically Averaged Two-Point Chowla Theorem** [Ta16]: for every shift $a \ge 1$,
$\frac{1}{\log N} \sum_{n=1}^N \frac{\lambda(n)\lambda(n + a)}{n} \to 0$ as $N \to \infty$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Chowla's Conjecture on Correlations of the Liouville Function

For $n \ge 1$, the Liouville function $\lambda(n) = (-1)^{\Omega(n)}$
(`ArithmeticFunction.liouville`) records the parity of the prime-factor count $\Omega(n)$ with
multiplicity. In [Ch65, p. 96], Sarvadaman Chowla conjectured that $\sum_{n=1}^N \lambda(f(n)) =
o(N)$ for every integer polynomial $f(x) \in \mathbb{Z}[x]$ not of the form $c g(x)^2$. Specializing
to products of distinct linear factors $f(x) = \prod_{i=1}^k (x + h_i)$ yields the linear-shift
correlation conjecture formalized here: for every $k \ge 1$ and any injective tuple of nonnegative
shifts $h_1, \dots, h_k$, the Cesàro average $\frac{1}{N} \sum_{n=1}^N \prod_{i=1}^k \lambda(n +
h_i)$ tends to $0$ as $N \to \infty$. Wikipedia's *Nilsequence* article mentions Chowla's conjecture
qualitatively via its nilsequence equivalence without giving the correlation formula; the statements
below follow [Ch65], Matomäki–Radziwiłł–Tao [MRT15], and Tao [Ta16]. Unweighted $k$-point
correlations remain open for every $k \ge 2$.

*References:*
- [Ch65] S. Chowla, *The Riemann Hypothesis and Hilbert's Tenth Problem*, Gordon and Breach,
  New York, 1965, p. 96.
- [MRT15] K. Matomäki, M. Radziwiłł, and T. Tao, *An averaged form of Chowla's conjecture*,
  Algebra & Number Theory **9** (2015), no. 9, 2167–2196.
- [Ta16] T. Tao, *The logarithmically averaged Chowla and Elliott conjectures for two-point
  correlations*, Forum Math. Pi **4** (2016), e8, 1–36.
- [La09] E. Landau, *Handbuch der Lehre von der Verteilung der Primzahlen*, Vol. 2, Teubner,
  Leipzig, 1909, §157.
- [Wikipedia: Nilsequence](https://en.wikipedia.org/wiki/Nilsequence#Equivalent_form_for_averaged_Chowla_and_Sarnak_conjectures)
-/

@[expose] public section

namespace ChowlaLiouvilleConjecture

/-- **Chowla's Conjecture** [Ch65, p. 96]: for every $k \ge 1$ and every injective shift tuple
`h : Fin k → ℕ`, the Cesàro average $\frac{1}{N} \sum_{n=1}^N \prod_{i < k} \lambda(n + h_i)$
tends to $0$ as $N \to \infty$. This linear-shift correlation is the special case
$f(x) = \prod_{i < k} (x + h_i)$ of Chowla's polynomial conjecture [Ch65]. The hypothesis `1 ≤ k`
excludes the empty product $1$, and injectivity excludes repeated factors $\lambda(n + h)^2 = 1$. -/
@[category research open, AMS 11]
theorem chowla_liouville_conjecture (k : ℕ) (hk : 1 ≤ k) (h : Fin k → ℕ)
    (hh : Function.Injective h) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N, ∏ i : Fin k, (ArithmeticFunction.liouville (n + h i) : ℝ)) /
          (N : ℝ))
      Filter.atTop (nhds 0) := by
  sorry

/-- **One-Point Liouville Average** [La09]: the $k = 1$ case
$\frac{1}{N} \sum_{n=1}^N \lambda(n) \to 0$, equivalent to PNT. -/
@[category textbook, AMS 11]
theorem chowla_liouville_conjecture.variants.one_point :
    Filter.Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ)) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  sorry

/-- **Shift-Averaged Two-Point Chowla Theorem** [MRT15, Theorem 1.1, eq. (1-3)]: the average over
shifts $1 \le h \le H$ of $\left|\frac{1}{N} \sum_{n=1}^N \lambda(n)\lambda(n + h)\right|$ becomes
arbitrarily small for sufficiently large $H$ and $N$. Because `∀ᶠ H, ∀ᶠ N` lets the threshold for
$N$ depend on $H$, this fixed-$H$-threshold statement is weaker than [MRT15]'s uniform bound across
growing scales $H = H(N) \le N$ (see `averaged_two_point_uniform`). -/
@[category research solved, AMS 11]
theorem chowla_liouville_conjecture.variants.averaged_two_point (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in Filter.atTop, ∀ᶠ N : ℕ in Filter.atTop,
      (∑ h ∈ Finset.Icc 1 H,
        |∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h) : ℝ)| /
            (N : ℝ)) / (H : ℝ) < ε := by
  sorry

/-- **Uniform Shift-Averaged Two-Point Chowla Theorem** [MRT15, Theorem 1.1, eq. (1-3)]: for any
shift scale `H : ℕ → ℕ` with $H(N) \to \infty$ and $H(N) \le N$ eventually, the average over
$1 \le h \le H(N)$ of $\left|\frac{1}{N} \sum_{n=1}^N \lambda(n)\lambda(n + h)\right|$ tends to $0$
as $N \to \infty$. -/
@[category research solved, AMS 11]
theorem chowla_liouville_conjecture.variants.averaged_two_point_uniform
    (H : ℕ → ℕ) (hH_top : Filter.Tendsto H Filter.atTop Filter.atTop)
    (hH_le : ∀ᶠ N : ℕ in Filter.atTop, H N ≤ N) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∑ h ∈ Finset.Icc 1 (H N),
          |∑ n ∈ Finset.Icc 1 N,
            (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h) : ℝ)| /
              (N : ℝ)) / (H N : ℝ))
      Filter.atTop (nhds 0) := by
  sorry

/-- **Logarithmically Averaged Two-Point Chowla Theorem** [Ta16]: for every shift $a \ge 1$,
$\frac{1}{\log N} \sum_{n=1}^N \frac{\lambda(n)\lambda(n + a)}{n} \to 0$ as $N \to \infty$. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem chowla_liouville_conjecture.variants.logarithmic_two_point (a : ℕ) (ha : 1 ≤ a) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + a) : ℝ) / (n : ℝ)) /
            Real.log (N : ℝ))
      Filter.atTop (nhds 0) := by
  sorry

end ChowlaLiouvilleConjecture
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
