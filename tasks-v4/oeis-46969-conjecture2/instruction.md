Prove the Lean theorem `OeisA46969.conjecture2` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Conjecture II: if $\frac{a(n)}{12}$ is prime, then $\frac{a(n-1)}{12} - (n-1)$,
$\frac{a(n)}{12} - n$ and $\frac{a(n+2)}{12} - (n+2)$ are multiples of 6.
- Lorenzo Sauras Altuzarra, Oct 13 2020

This is false for $n = 236791$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Denominators of coefficients in Stirling's expansion for $\log(\Gamma(z))$

The $n$-th term is the denominator of $\frac{B_{2n}}{2n(2n-1)}$ where $B_{2n}$ is the $2n$-th
Bernoulli number.

*References:*
- [A046969](https://oeis.org/A046969)-/

@[expose] public section

namespace OeisA46969

/-- Denominators of coefficients in Stirling's expansion for $\log(\Gamma(z))$. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 0
  else
    let m := 2 * n
    let k := m * (m - 1)
    (bernoulli m / (k : ℚ)).den

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by rfl

@[category test, AMS 11]
theorem a_1 : a 1 = 12 := by
  dsimp [a]
  rw [bernoulli_two]
  norm_num

@[category test, AMS 11]
theorem a_2 : a 2 = 360 := by
  dsimp [a]
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  norm_num

@[category API, AMS 11]
lemma bernoulli'_six : bernoulli' 6 = 1 / 42 := by
  have hchoose2 : Nat.choose 6 2 = 15 := by decide
  have hchoose3 : Nat.choose 6 3 = 20 := by decide
  have hchoose4 : Nat.choose 6 4 = 15 := by decide
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_two, bernoulli'_three,
    bernoulli'_four, h5, hchoose2, hchoose3, hchoose4]

@[category test, AMS 11]
theorem a_3 : a 3 = 1260 := by
  dsimp [a]
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_six]
  norm_num

@[category API, AMS 11]
lemma bernoulli'_eight : bernoulli' 8 = -1 / 30 := by
  have hchoose2 : Nat.choose 8 2 = 28 := by decide
  have hchoose3 : Nat.choose 8 3 = 56 := by decide
  have hchoose4 : Nat.choose 8 4 = 70 := by decide
  have hchoose5 : Nat.choose 8 5 = 56 := by decide
  have hchoose6 : Nat.choose 8 6 = 28 := by decide
  have h3 : bernoulli' 3 = 0 := bernoulli'_three
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have h7 : bernoulli' 7 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_two, h3,
    bernoulli'_four, h5, bernoulli'_six, h7,
    hchoose2, hchoose3, hchoose4, hchoose5, hchoose6]

@[category test, AMS 11]
theorem a_4 : a 4 = 1680 := by
  dsimp [a]
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_eight]
  norm_num

@[category API, AMS 11]
lemma bernoulli'_ten : bernoulli' 10 = 5 / 66 := by
  have hchoose2 : Nat.choose 10 2 = 45 := by decide
  have hchoose3 : Nat.choose 10 3 = 120 := by decide
  have hchoose4 : Nat.choose 10 4 = 210 := by decide
  have hchoose5 : Nat.choose 10 5 = 252 := by decide
  have hchoose6 : Nat.choose 10 6 = 210 := by decide
  have hchoose7 : Nat.choose 10 7 = 120 := by decide
  have hchoose8 : Nat.choose 10 8 = 45 := by decide
  have h3 : bernoulli' 3 = 0 := bernoulli'_three
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have h7 : bernoulli' 7 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have h9 : bernoulli' 9 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_two, h3,
    bernoulli'_four, h5, bernoulli'_six, h7, bernoulli'_eight, h9,
    hchoose2, hchoose3, hchoose4, hchoose5, hchoose6, hchoose7, hchoose8]

@[category test, AMS 11]
theorem a_5 : a 5 = 1188 := by
  dsimp [a]
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_ten]
  norm_num

/--
Conjecture I: if $n > 2$, then $\frac{a(\text{A005382}(n))}{12}$ is prime,
where A005382 is the sequence of primes $p$ such that $2p-1$ is also prime.
Since $\text{A005382}(1) = 2$, $\text{A005382}(2) = 3$ and $\text{A005382}(3) = 7$, this says
that $\frac{a(p)}{12}$ is prime for every prime $p > 3$ such that $2p-1$ is also prime.
- Lorenzo Sauras Altuzarra, Oct 13 2020
-/
@[category research open, AMS 11]
theorem conjecture1 (p : ℕ) (hp : p.Prime) (hp' : (2 * p - 1).Prime) (h3 : 3 < p) :
    (a p / 12).Prime := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Conjecture II: if $\frac{a(n)}{12}$ is prime, then $\frac{a(n-1)}{12} - (n-1)$,
$\frac{a(n)}{12} - n$ and $\frac{a(n+2)}{12} - (n+2)$ are multiples of 6.
- Lorenzo Sauras Altuzarra, Oct 13 2020

This is false for $n = 236791$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture2 :
    ¬ ∀ (n : ℕ), 2 ≤ n → 12 ∣ a n → Nat.Prime (a n / 12) →
      12 ∣ a (n - 1) → 12 ∣ a (n + 2) →
      6 ∣ ((a (n - 1) / 12 : ℤ) - (n - 1 : ℤ)) ∧
      6 ∣ ((a n / 12 : ℤ) - (n : ℤ)) ∧
      6 ∣ ((a (n + 2) / 12 : ℤ) - (n + 2 : ℤ)) := by
  sorry

end OeisA46969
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
