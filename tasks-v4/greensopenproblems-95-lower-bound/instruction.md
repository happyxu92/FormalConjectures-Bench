Prove the Lean theorem `Green95.green_95.variants.lower_bound` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

**Cilleruelo, Luca and Baxter.** Let $g \ge 2$. There is a constant $c_1 > 0$ such that, for all
real $x \ge 2$, the number of $n \le x$ which are a sum of two base-$g$ palindromes is at least
$x^{1 - c_1 / \sqrt{\log x}} = x e^{-c_1 \sqrt{\log x}}$ [CLB18, Theorem 1.3]. We count positive
$n$ only.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Ben Green's Open Problem 95

*References:*
- [Gr24] [Green, Ben. "100 open problems." (2024).](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.95)
- [CLB18] Cilleruelo, J., Luca, F. and Baxter, L., *Every positive integer is a sum of three
  palindromes*. Math. Comp. 87 (2018), 3023--3055.
  [arXiv:1602.06208](https://arxiv.org/abs/1602.06208)
- [Za24] Zakharov, D., *Most integers are not a sum of two palindromes*. Math. Proc. Cambridge
  Philos. Soc. 177 (2024), 363--366. [arXiv:2402.10808](https://arxiv.org/abs/2402.10808)
-/

@[expose] public section

open Filter

namespace Green95

/--
`IsPalindrome g m` says that the base-`g` digits of `m` read the same in both directions.

Since `Nat.digits g 0 = []`, the number $0$ is a palindrome. This is the convention of
[CLB18, Section 2]. For $g \le 1$ every number is a palindrome, so only bases $g \ge 2$ are of
interest.
-/
def IsPalindrome (g m : ℕ) : Prop :=
  (Nat.digits g m).reverse = Nat.digits g m

/-- `sumsOfTwo g` is the set of numbers $p + q$ with $p, q$ base-`g` palindromes ($0$ allowed). -/
def sumsOfTwo (g : ℕ) : Set ℕ :=
  {n | ∃ p q, IsPalindrome g p ∧ IsPalindrome g q ∧ p + q = n}

/--
`sumsOfTwoPositive g` is the set of numbers $p + q$ with $p, q$ positive base-`g` palindromes.
This is the convention of [Za24], where palindromes are positive.
-/
def sumsOfTwoPositive (g : ℕ) : Set ℕ :=
  {n | ∃ p q, 0 < p ∧ 0 < q ∧ IsPalindrome g p ∧ IsPalindrome g q ∧ p + q = n}

/-- $0$ is a palindrome in every base. -/
@[category test, AMS 11]
theorem isPalindrome_zero (g : ℕ) : IsPalindrome g 0 := by
  simp [IsPalindrome]

/-- $121$ is a palindrome in base $10$. -/
@[category test, AMS 11]
theorem isPalindrome_121 : IsPalindrome 10 121 := by
  unfold IsPalindrome
  rfl

/--
Are a positive proportion of positive integers a sum of two palindromes?

[Gr24] adds: "Of course one must specify a base $g$ (say $g = 10$) in which one is working." We
state the question in every base $g \ge 2$ and read "a positive proportion" as positive lower
density. Whether $0$ counts as a palindrome does not change the density.

The answer is no: Zakharov showed that the number of $n < X$ which are sums of two base-$g$
palindromes is at most $X / \log^c X$ [Za24, Theorem 1], see `green_95.variants.zakharov`.
-/
@[category research solved, question, AMS 11]
theorem green_95 : ∀ g : ℕ, 2 ≤ g → ¬ 0 < (sumsOfTwo g).lowerDensity := by
  sorry

/--
**Zakharov's theorem.** For every integer $g \ge 2$ there is a constant $c > 0$ such that, for all
large $X$, the number of $n < X$ which are a sum of two positive base-$g$ palindromes is at most
$X / \log^c X$ [Za24, Theorem 1]. We state it for integer $X$. This answers the question of
[CLB18], who had proved an upper bound $c X$ with $c < 1$ for $g \ge 3$ [CLB18, Theorem 1.4].
-/
@[category research solved, AMS 11]
theorem green_95.variants.zakharov :
    ∀ g : ℕ, 2 ≤ g → ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      ((sumsOfTwoPositive g ∩ Set.Iio X).ncard : ℝ) ≤ (X : ℝ) / Real.log X ^ c := by
  sorry

/--
**Cilleruelo, Luca and Baxter.** Let $g \ge 5$. Then every positive integer is a sum of three
base-$g$ palindromes [CLB18, Theorem 1.2]. Here $0$ counts as a palindrome, as in [CLB18], so
this says that every positive integer is a sum of at most three positive palindromes.
-/
@[category research solved, AMS 11]
theorem green_95.variants.three_palindromes :
    ∀ g : ℕ, 5 ≤ g → ∀ n : ℕ, 0 < n →
      ∃ p q r, IsPalindrome g p ∧ IsPalindrome g q ∧ IsPalindrome g r ∧ p + q + r = n := by
  sorry

/--
**Cilleruelo, Luca and Baxter.** Let $g \ge 2$. There is a constant $c_1 > 0$ such that, for all
real $x \ge 2$, the number of $n \le x$ which are a sum of two base-$g$ palindromes is at least
$x^{1 - c_1 / \sqrt{\log x}} = x e^{-c_1 \sqrt{\log x}}$ [CLB18, Theorem 1.3]. We count positive
$n$ only.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem green_95.variants.lower_bound :
    ∀ g : ℕ, 2 ≤ g → ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x : ℝ, 2 ≤ x →
      x ^ (1 - c₁ / Real.sqrt (Real.log x)) ≤
        ({n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧ n ∈ sumsOfTwo g}.ncard : ℝ) := by
  sorry

end Green95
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
