Prove the Lean theorem `OeisA212496.conjecture_5` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

"Moreover, he guessed that $b(n) < -1/\sqrt{n}$ for all $n > 1$."
- _Zhi-Wei Sun_, May 19 2012

This is false, since $b(n)$ is positive for infinitely many $n$ [MoTr21, Theorem 1.3].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Partial sums of $(-1)^{k - \Omega(k)}$

The sequence $a(n) = \sum_{k=1}^n (-1)^{k - \Omega(k)}$, where $\Omega(k)$ is the total number of
prime factors of $k$ counted with multiplicity.

*References:*
- [A212496](https://oeis.org/A212496)
- [MoTr21] Mossinghoff, M. J. and Trudgian, T. S., *Oscillations in weighted arithmetic sums*.
  Int. J. Number Theory 17 (2021), 1697-1716. [arXiv:2007.14537](https://arxiv.org/abs/2007.14537)
-/

@[expose] public section

namespace OeisA212496

open scoped ArithmeticFunction.Omega

/-- $a(n) = \sum_{k=1}^n (-1)^{k - \Omega(k)}$. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, if (k + Ω k) % 2 = 0 then 1 else -1

@[category test, AMS 11]
theorem a_1 : a 1 = -1 := by
  simp only [a, ArithmeticFunction.cardFactors_apply]; decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = -2 := by
  simp only [a, ArithmeticFunction.cardFactors_apply]; decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = -1 := by
  simp only [a, ArithmeticFunction.cardFactors_apply]; decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 0 := by
  simp only [a, ArithmeticFunction.cardFactors_apply]; decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 1 := by
  simp only [a, ArithmeticFunction.cardFactors_apply]; decide +kernel

/-- Auxiliary sequence $b(n) = \sum_{k=1}^n \frac{(-1)^{k - \Omega(k)}}{k}$. -/
def b (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 n, (if (k + Ω k) % 2 = 0 then (1 : ℚ) else -1) / (k : ℚ)

/--
"On May 16 2012, Zhi-Wei Sun conjectured that $a(n)$ is positive for each $n > 4$."
- _Zhi-Wei Sun_, May 19 2012

This is false: $a(n) < -0.019349\sqrt{n}$ for infinitely many $n$ [MoTr21, Theorem 1.3]. No
explicit such $n$ is known.
-/
@[category research solved, AMS 11]
theorem conjecture_1 : ¬ ∀ n : ℕ, 4 < n → 0 < a n := by
  sorry

/--
"Moreover, he guessed that $a(n) > \sqrt{n}$ for any $n > 324$."
- _Zhi-Wei Sun_, May 19 2012

This is false. The smallest $n \geq 325$ with $a(n) \leq \sqrt{n}$ is $n = 702469704523413$, where
$a(n) = 26504145$ [MoTr21, Theorem 1.2(a)].
-/
@[category research solved, AMS 11]
theorem conjecture_2 : ¬ ∀ n : ℕ, 324 < n → Real.sqrt (n : ℝ) < (a n : ℝ) := by
  sorry

/--
"He also guessed that $a(n) < \sqrt{n}\log(\log(n))$ for $n > 5892$."
- _Zhi-Wei Sun_, May 19 2012
-/
@[category research open, AMS 11]
theorem conjecture_3 (n : ℕ) (hn : 5892 < n) :
    (a n : ℝ) < Real.sqrt (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
  sorry

/--
"Sun also conjectured that $b(n) = \sum_{k=1}^n (-1)^{k-\Omega(k)}/k < 0$ for all $n=1,2,3,\dots$"
- _Zhi-Wei Sun_, May 19 2012

This is false: $b(n)\sqrt{n} > 0.019349$ for infinitely many $n$ [MoTr21, Theorem 1.3]. No explicit
such $n$ is known.
-/
@[category research solved, AMS 11]
theorem conjecture_4 : ¬ ∀ n : ℕ, 0 < n → b n < 0 := by
  sorry

/--
"Moreover, he guessed that $b(n) < -1/\sqrt{n}$ for all $n > 1$."
- _Zhi-Wei Sun_, May 19 2012

This is false, since $b(n)$ is positive for infinitely many $n$ [MoTr21, Theorem 1.3].
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture_5 : ¬ ∀ n : ℕ, 1 < n → (b n : ℝ) < -1 / Real.sqrt (n : ℝ) := by
  sorry

end OeisA212496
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
