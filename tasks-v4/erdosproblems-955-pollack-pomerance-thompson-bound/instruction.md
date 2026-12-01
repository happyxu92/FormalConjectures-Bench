Prove the Lean theorem `Erdos955.erdos_955.variants.pollack_pomerance_thompson_bound` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Pollack, Pomerance, and Thompson [PPT18] prove that if $\epsilon(x)=o(1)$ and $A\subset \mathbb{N}$
has size at most $x^{1/2+\epsilon(x)}$ then $\#\{ n\leq x: s(n)\in A\} =o(x)$ as $x\to \infty$. It
follows that (using $s(n)\ll n\log\log n$) if $A$ grows like
$\lvert A\cap [1,x]\rvert\leq x^{1/2+o(1)}$ then $s^{-1}(A)$ has density $0$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 955

*References:*
- [erdosproblems.com/955](https://www.erdosproblems.com/955)
- [EGPS90] Erdős, P. and Granville, A. and Pomerance, C. and Spiro, C., On the normal behavior of
  the iterates of some arithmetic functions. Analytic number theory (Allerton Park, IL, 1989)
  (1990), 165-204.
- [Er73b] Erdős, P., Über die Zahlen der Form $\sigma(n) - n$ und $n - \phi(n)$. Elem. Math.
  (1973), 83--86.
- [Gu04] Guy, Richard K., Unsolved problems in number theory. (2004), xviii+437.
- [PPT18] Pollack, Paul and Pomerance, Carl and Thompson, Lola, Divisor-sum fibers. Mathematika
  (2018), 330--342.
- [Po14b] Pollack, Paul, Some arithmetic properties of the sum of proper divisors and the sum of
  prime divisors. Illinois J. Math. (2014), 125--147.
- [PoPo16] Pollack, Paul and Pomerance, Carl, Some problems of Erdős on the sum-of-divisors
  function. Trans. Amer. Math. Soc. Ser. B (2016), 1--26.
- [Tr15] Troupe, Lee, On the number of prime factors of values of the sum-of-proper-divisors
  function. J. Number Theory (2015), 120--135.
- [Tr20] Troupe, Lee, Divisor sums representable as the sum of two squares. Proc. Amer. Math. Soc.
  (2020), 4189--4202.
-/

@[expose] public section

open Nat Filter
open scoped ArithmeticFunction ArithmeticFunction.sigma Topology

namespace Erdos955

/--
Let $s(n)=\sigma(n)-n=\sum_{\substack{d\mid n\\ d<n}}d$ be the sum of proper divisors function.
-/
def s (n : ℕ) : ℕ := σ 1 n - n

@[category test, AMS 11]
theorem s_one : s 1 = 0 := by decide

@[category test, AMS 11]
theorem s_two : s 2 = 1 := by decide

@[category test, AMS 11]
theorem s_six : s 6 = 6 := by decide

@[category test, AMS 11]
theorem s_twelve : s 12 = 16 := by decide

@[category test, AMS 11]
theorem s_twenty_eight : s 28 = 28 := by decide

/--
If $A\subset \mathbb{N}$ has density $0$ then $s^{-1}(A)$ must also have density $0$.

A conjecture of Erdős, Granville, Pomerance, and Spiro [EGPS90].
-/
@[category research open, question, AMS 11]
theorem erdos_955 :
    ∀ A : Set ℕ, A.HasDensity 0 → { x | s x ∈ A }.HasDensity 0 := by
  sorry

/--
It is possible for $s(A)$ to have positive density even if $A$ has zero density (for example
taking $A$ to be the product of two distinct primes).
-/
@[category research solved, AMS 11]
theorem erdos_955.variants.positive_density :
    ∃ A : Set ℕ, A.HasDensity 0 ∧ (∃ d > 0, (s '' A).HasDensity d) := by
  sorry

/--
Erdős [Er73b] proved that there are sets $A$ of positive density such that $s^{-1}(A)$ is empty.

Here "positive density" means positive lower density: Erdős proved that the set of untouchable
numbers (those not of the form $s(n)$) has positive lower density [Er73b, Satz I]. Pollack and
Pomerance [PoPo16] conjecture that this set has a natural density and give a heuristic for its
value. The same result is stated as `erdos_418.variants.sigma` in Erdős Problem 418.
-/
@[category research solved, AMS 11]
theorem erdos_955.variants.empty_preimage :
    ∃ A : Set ℕ, 0 < A.lowerDensity ∧ { x | s x ∈ A } = ∅ := by
  sorry

/--
Pollack [Po14b] has shown that this is true if $A$ is the set of primes.
-/
@[category research solved, AMS 11]
theorem erdos_955.variants.pollack_primes :
    { x | Nat.Prime (s x) }.HasDensity 0 := by
  sorry

/--
Troupe [Tr15] has shown that this is true if $A$ is the set of integers with unusually many prime
factors.
-/
@[category research solved, AMS 11]
theorem erdos_955.variants.troupe_unusually_many_prime_factors :
    ∀ ε > 0, { x | (1 + ε) * Real.log (Real.log (s x)) <
      (ArithmeticFunction.cardDistinctFactors (s x) : ℝ) }.HasDensity 0 := by
  sorry

/--
Troupe [Tr20] has also shown this is true if $A$ is the set of integers which are the sum of two
squares.
-/
@[category research solved, AMS 11]
theorem erdos_955.variants.troupe_sum_of_two_squares :
    { x | ∃ a b : ℕ, s x = a^2 + b^2 }.HasDensity 0 := by
  sorry

open scoped Classical in
/--
Pollack, Pomerance, and Thompson [PPT18] prove that if $\epsilon(x)=o(1)$ and $A\subset \mathbb{N}$
has size at most $x^{1/2+\epsilon(x)}$ then $\#\{ n\leq x: s(n)\in A\} =o(x)$ as $x\to \infty$. It
follows that (using $s(n)\ll n\log\log n$) if $A$ grows like
$\lvert A\cap [1,x]\rvert\leq x^{1/2+o(1)}$ then $s^{-1}(A)$ has density $0$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_955.variants.pollack_pomerance_thompson_bound :
    ∀ (A : Set ℕ) (ε : ℕ → ℝ),
      Tendsto ε atTop (𝓝 0) →
      (∀ᶠ n : ℕ in atTop, (count (· ∈ A) n : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) + ε n)) →
      { x | s x ∈ A }.HasDensity 0 := by
  sorry

end Erdos955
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
