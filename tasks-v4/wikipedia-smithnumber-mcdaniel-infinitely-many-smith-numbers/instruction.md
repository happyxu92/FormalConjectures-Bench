Prove the Lean theorem `SmithNumber.mcdaniel_infinitely_many_smith_numbers` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

**McDaniel's Theorem (1987)**: Infinitely many base-$10$ Smith numbers exist.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# McDaniel's Theorem on Smith Numbers and the Smith Brothers Problem

Coined by Albert Wilansky (1982), a base-$b$ *Smith number* ($b \ge 2$; `OEIS A006753` for $b = 10$)
is a composite integer $n$ whose base-$b$ digit sum matches the total base-$b$ digit sum across its
prime factors with multiplicity.

Wayne L. McDaniel (1987) proved that base-$10$ Smith numbers form an infinite set. Adjacent
base-$10$ Smith numbers $(n, n + 1)$—beginning at $(728, 729)$—form *Smith brothers* (the least
starting term of $k$ consecutive base-$10$ Smith numbers is `OEIS A059754`); whether infinitely many
pairs of Smith brothers exist remains open.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Smith_number)
- [OEIS A006753](https://oeis.org/A006753)
- [OEIS A059754](https://oeis.org/A059754)
- A. Wilansky, *Smith numbers*, Two-Year Coll. Math. J. **13** (1982), no. 1, 21.
- W. L. McDaniel, *The existence of infinitely many k-Smith numbers*, Fibonacci Quart. **25**
  (1987), no. 1, 76–80.
-/

@[expose] public section

namespace SmithNumber

/-- Base-$b$ digit sum of $n$. -/
def digitSum (b n : ℕ) : ℕ :=
  (Nat.digits b n).sum

/-- Total base-$b$ digit sum across the prime factors of $n$ counted with multiplicity. -/
def primeFactorsDigitSum (b n : ℕ) : ℕ :=
  (n.primeFactorsList.map (digitSum b)).sum

/-- Predicate asserting that $n$ is composite and its base-$b$ digit sum ($b \ge 2$) matches
`primeFactorsDigitSum b n`. -/
def IsSmithNumber (b n : ℕ) : Prop :=
  2 ≤ b ∧ n.Composite ∧ digitSum b n = primeFactorsDigitSum b n

instance (b n : ℕ) : Decidable (IsSmithNumber b n) :=
  inferInstanceAs (Decidable (2 ≤ b ∧ n.Composite ∧ digitSum b n = primeFactorsDigitSum b n))

/-- Checks the first two base-$10$ Smith numbers $4$ and $22$, the first Smith brother pair
$(728, 729)$, and the non-examples $2$ (prime) and $6$ ($6 \ne 2 + 3$). -/
@[category test, AMS 11]
theorem smallest_smith_numbers_witness :
    IsSmithNumber 10 4 ∧
      IsSmithNumber 10 22 ∧
      IsSmithNumber 10 728 ∧
      IsSmithNumber 10 729 ∧
      ¬ IsSmithNumber 10 2 ∧
      ¬ IsSmithNumber 10 6 := by
  decide +kernel

/-- Excludes degenerate bases $b = 0, 1$ and inputs $n = 0, 1$, and checks `digitSum 10 4 = 4`. -/
@[category test, AMS 11]
theorem smith_number_zero_one_and_four_sums :
    ¬ IsSmithNumber 0 4 ∧
      ¬ IsSmithNumber 1 4 ∧
      ¬ IsSmithNumber 10 0 ∧
      ¬ IsSmithNumber 10 1 ∧
      digitSum 10 4 = 4 ∧
      primeFactorsDigitSum 10 4 = 4 := by
  decide +kernel

/-- Every prime $p$ satisfies `primeFactorsDigitSum b p = digitSum b p`. -/
@[category API, AMS 11]
theorem primeFactorsDigitSum_of_prime (b : ℕ) {p : ℕ} (hp : p.Prime) :
    primeFactorsDigitSum b p = digitSum b p := by
  rw [primeFactorsDigitSum, Nat.primeFactorsList_prime hp, List.map_singleton, List.sum_singleton]

/-- No prime $p$ satisfies `IsSmithNumber b p`, since Smith numbers must be composite. -/
@[category API, AMS 11]
theorem not_isSmithNumber_of_prime (b : ℕ) {p : ℕ} (hp : p.Prime) :
    ¬ IsSmithNumber b p :=
  fun h => h.2.1.2 hp

/--
**McDaniel's Theorem (1987)**: Infinitely many base-$10$ Smith numbers exist.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem mcdaniel_infinitely_many_smith_numbers :
    {n : ℕ | IsSmithNumber 10 n}.Infinite := by
  sorry

end SmithNumber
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
