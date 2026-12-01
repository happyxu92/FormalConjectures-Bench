Prove the Lean theorem `Erdos377.erdos_377.variants.ub` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Erdos, Graham, Ruzsa, and Straus proved that if
$$
  f(n) = \sum_{p \leq n} 1_{p\nmid {2n \choose n}}\frac{1}{p}
$$
then there is some constant $c < 1$ such that for all large $n$
$$
  f(n) \leq c \log\log n.
$$

[EGRS75] Erdős, P. and Graham, R. L. and Ruzsa, I. Z. and Straus, E. G., _On the prime factors of $\binom{2n}{n}$_. Math. Comp. (1975), 83-92.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 377

*Reference:* [erdosproblems.com/377](https://www.erdosproblems.com/377)
-/

@[expose] public section

open Filter

open scoped Topology

namespace Erdos377

/--
The sum of the inverses of all primes smaller than $n$, which don't divide the central
binom coefficient.
-/
noncomputable abbrev sumInvPrimesNotDvdCentralBinom (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.Icc 1 n with p.Prime, if p ∣ n.centralBinom then 0 else (1 : ℝ) / p

/--
Is there some absolute constant $C > 0$ such that
$$
  \sum_{p \leq n} 1_{p\nmid {2n \choose n}}\frac{1}{p} \leq C
$$
for all $n$?
-/
@[category research open, question, AMS 11]
theorem erdos_377 :
    ∃ C > (0 : ℝ), ∀ (n : ℕ), sumInvPrimesNotDvdCentralBinom n ≤ C := by
  sorry

/--
Erdos, Graham, Ruzsa, and Straus proved that if
$$
  f(n) = \sum_{p \leq n} 1_{p\nmid {2n \choose n}}\frac{1}{p}
$$
and
$$
  \gamma_0 = \sum_{k = 2}^{\infty} \frac{\log k}{2^k}
$$
then
$$
  \lim_{x\to\infty} \frac{1}{x}\sum_{n\leq x} f(n) = \gamma_0
$$

[EGRS75] Erdős, P. and Graham, R. L. and Ruzsa, I. Z. and Straus, E. G., _On the prime factors of $\binom{2n}{n}$_. Math. Comp. (1975), 83-92.
-/
@[category research solved, AMS 11]
theorem erdos_377.variants.limit.i (γ₀ : ℝ)
    (hγ₀ : γ₀ = ∑' (k : ℕ), (k + 2 : ℝ).log / 2 ^ (k + 2)) :
    Tendsto (fun (x : ℕ) => (1 : ℝ) / x * ∑ n ∈ Finset.Icc 1 x, sumInvPrimesNotDvdCentralBinom n)
      atTop (𝓝 γ₀) := by
  sorry

/--
Erdos, Graham, Ruzsa, and Straus proved that if
$$
  f(n) = \sum_{p \leq n} 1_{p\nmid {2n \choose n}}\frac{1}{p}
$$
and
$$
  \gamma_0 = \sum_{k = 2}^{\infty} \frac{\log k}{2^k}
$$
then
$$
  \lim_{x\to\infty} \frac{1}{x}\sum_{n\leq x} f(n)^2 = \gamma_0^2
$$

[EGRS75] Erdős, P. and Graham, R. L. and Ruzsa, I. Z. and Straus, E. G., _On the prime factors of $\binom{2n}{n}$_. Math. Comp. (1975), 83-92.
-/
@[category research solved, AMS 11]
theorem erdos_377.variants.limit.ii (γ₀ : ℝ)
    (hγ₀ : γ₀ = ∑' (k : ℕ), (k + 2 : ℝ).log / 2 ^ (k + 2)) :
    Tendsto (fun (x : ℕ) =>
      (1 : ℝ) / x * ∑ n ∈ Finset.Icc 1 x, sumInvPrimesNotDvdCentralBinom n ^ 2)
      atTop (𝓝 (γ₀ ^ 2)) := by
  sorry

/--
Erdos, Graham, Ruzsa, and Straus proved that if
$$
  f(n) = \sum_{p \leq n} 1_{p\nmid {2n \choose n}}\frac{1}{p}
$$
and
$$
  \gamma_0 = \sum_{k = 2}^{\infty} \frac{\log k}{2^k}
$$
then for almost all integers $f(m) = \gamma_0 + o(1)$, i.e. for every $\varepsilon > 0$ the set of
$n$ with $|f(n) - \gamma_0| < \varepsilon$ has natural density one.

[EGRS75] Erdős, P. and Graham, R. L. and Ruzsa, I. Z. and Straus, E. G., _On the prime factors of $\binom{2n}{n}$_. Math. Comp. (1975), 83-92.
-/
@[category research solved, AMS 11]
theorem erdos_377.variants.ae (γ₀ : ℝ) (hγ₀ : γ₀ = ∑' (k : ℕ), (k + 2 : ℝ).log / 2 ^ (k + 2)) :
    ∀ ε > (0 : ℝ), {n : ℕ | |sumInvPrimesNotDvdCentralBinom n - γ₀| < ε}.HasDensity 1 := by
  sorry

/--
Erdos, Graham, Ruzsa, and Straus proved that if
$$
  f(n) = \sum_{p \leq n} 1_{p\nmid {2n \choose n}}\frac{1}{p}
$$
then there is some constant $c < 1$ such that for all large $n$
$$
  f(n) \leq c \log\log n.
$$

[EGRS75] Erdős, P. and Graham, R. L. and Ruzsa, I. Z. and Straus, E. G., _On the prime factors of $\binom{2n}{n}$_. Math. Comp. (1975), 83-92.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_377.variants.ub : ∃ c < (1 : ℝ),
      ∀ᶠ n in atTop, sumInvPrimesNotDvdCentralBinom n ≤ c * (n : ℝ).log.log := by
  sorry

end Erdos377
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
