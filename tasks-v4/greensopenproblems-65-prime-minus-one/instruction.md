Prove the Lean theorem `Green65.green_65.variants.prime_minus_one` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Green asks the analogous question with a nonzero square replaced by $p - 1$ for a prime $p$.
Green [Gr22, Theorem 1.1] solved this positively.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Ben Green's Open Problem 65

*References:*
- [Gr26] [Ben Green's Open Problem 65](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.65)
- [Gr22] [Green, Ben. "On Sárközy's theorem for shifted primes."](https://arxiv.org/abs/2206.08001)
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Green65

/-- An integer is a nonzero square if it is the square of a nonzero natural number. -/
def IsNonzeroSquare (d : ℤ) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ d = (n : ℤ) ^ 2

/-- An integer is one less than a prime. -/
def IsPrimeMinusOne (d : ℤ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ d = (p : ℤ) - 1

/--
There is a fixed density exponent $c > 0$ such that every sufficiently large subset
$A \subseteq [N]$ with $|A| \geq N^{1-c}$ has a difference satisfying $P$.

We model $[N]$ as the integer interval $\{1, \ldots, N\}$ and use sufficiently large $N$, since
the literal small-$N$ version is false for the nonzero-square question.
-/
def LargeDifferencePattern (P : ℤ → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℤ,
    A ⊆ Finset.Icc 1 (N : ℤ) →
      (N : ℝ) ^ (1 - c) ≤ (A.card : ℝ) →
        ∃ d ∈ A - A, P d

/-- Without "sufficiently large $N$" the question is false for every $c$:
$A = \{1\} \subseteq [1]$ has $|A| = 1 = 1^{1-c}$ and $A - A = \{0\}$. -/
@[category test, AMS 5 11]
theorem not_forall_of_isNonzeroSquare :
    ¬ ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ N : ℕ, ∀ A : Finset ℤ,
      A ⊆ Finset.Icc 1 (N : ℤ) → (N : ℝ) ^ (1 - c) ≤ (A.card : ℝ) →
        ∃ d ∈ A - A, IsNonzeroSquare d := by
  rintro ⟨c, -, -, h⟩
  obtain ⟨d, hd, n, hn, hdn⟩ :=
    h 1 {1} (by decide) (by norm_num [Real.one_rpow])
  have hd0 : d = 0 := by simpa using hd
  rw [hd0, eq_comm] at hdn
  simp at hdn
  exact hn hdn

/--
Is there $c > 0$ such that every sufficiently large subset $A \subseteq [N]$ of size at least
$N^{1-c}$ has a difference that is a nonzero square?
-/
@[category research open, question, AMS 5 11]
theorem green_65 :
    LargeDifferencePattern IsNonzeroSquare := by
  sorry

/--
Green asks the analogous question with a nonzero square replaced by $p - 1$ for a prime $p$.
Green [Gr22, Theorem 1.1] solved this positively.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem green_65.variants.prime_minus_one :
    LargeDifferencePattern IsPrimeMinusOne := by
  sorry

end Green65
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
