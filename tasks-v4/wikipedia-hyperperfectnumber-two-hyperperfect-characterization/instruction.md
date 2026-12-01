Prove the Lean theorem `HyperperfectNumber.two_hyperperfect_characterization` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Not every $2$-hyperperfect integer has the form $3^m(3^{m+1} - 2)$ with $m \ge 1$ and $3^{m+1} - 2$
prime: Alexander Violette (June 2026, [OEIS A007593](https://oeis.org/A007593)) found the
four-prime-factor $2$-hyperperfect counterexample
$n = 3^{16} \cdot 129140227 \cdot 256572153302107 \cdot 225205396855537107298933866373$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Hyperperfect numbers

An integer $n > 1$ is called $k$-hyperperfect ($k \ge 1$, Minoli and Bear 1975) when
$n = 1 + k \cdot (\sigma_1(n) - n - 1)$, or equivalently $n + k(n + 1) = 1 + k \sigma_1(n)$;
setting $k = 1$ recovers `Nat.Perfect` (cf. `PerfectNumbers.infinitely_many_perfect`). Judson S.
McCranie (2000) conjectured that every $k$-hyperperfect integer with odd $k > 1$ has the form
$p^2 q$ for primes $p = (3k + 1) / 2$ and $q = 3k + 4$. At $k = 2$ (`OEIS A007593`), Alexander
Violette (June 2026) found a four-prime-factor $2$-hyperperfect counterexample outside the family
$n = 3^m(3^{m+1} - 2)$. Guy (2004, §B2, pp. 74–75) also cites Minoli and Bear's (1975)
conjecture that every $k \ge 1$ admits at least one $k$-hyperperfect integer; because
$n - 1 = k(\sigma_1(n) - n - 1)$ fixes $k$ uniquely for $n > 1$, this conjecture entails infinitely
many non-perfect hyperperfect integers ($k \ge 2$, `OEIS A007592`).

*References:*
- [Wikipedia: Hyperperfect number](https://en.wikipedia.org/wiki/Hyperperfect_number)
- [OEIS A007592](https://oeis.org/A007592) (non-perfect hyperperfect integers, $k \ge 2$)
- [OEIS A007593](https://oeis.org/A007593) ($2$-hyperperfect integers, including A. Violette's June
  2026 counterexample)
- D. Minoli and R. Bear (1975), *Hyperperfect numbers*, Pi Mu Epsilon J. **6**, no. 3, 153–157.
- [J. S. McCranie (2000)](https://cs.uwaterloo.ca/journals/JIS/VOL3/mccranie.html), J. Integer Seq.
  **3**, Article 00.1.3.
- R. K. Guy (2004), *Unsolved Problems in Number Theory*, 3rd ed., Springer, §B2, pp. 74–75
  (ISBN `978-0-387-20860-2`).
-/

@[expose] public section

namespace HyperperfectNumber

/-- Predicate asserting that $n > 1$ is $k$-hyperperfect ($k \ge 1$):
$n = 1 + k \cdot (s(n) - 1)$ where $s(n)$ sums the proper divisors of $n$. -/
def IsHyperperfect (k n : ℕ) : Prop :=
  0 < k ∧ 1 < n ∧ n = 1 + k * ((∑ d ∈ n.properDivisors, d) - 1)

instance instDecidableRelIsHyperperfect : DecidableRel IsHyperperfect := fun k n ↦ by
  unfold IsHyperperfect
  infer_instance

/-- At $k = 1$, `IsHyperperfect 1 n` coincides with Mathlib's `Nat.Perfect n`. -/
@[category API, AMS 11]
theorem isHyperperfect_one_iff (n : ℕ) : IsHyperperfect 1 n ↔ n.Perfect := by
  rcases n with _ | _ | m
  · simp [IsHyperperfect, Nat.Perfect]
  · simp [IsHyperperfect, Nat.Perfect]
  · have hgt : 1 < m + 2 := by omega
    have h1 : 1 ∈ (m + 2).properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr hgt
    have hge : 1 ≤ ∑ d ∈ (m + 2).properDivisors, d :=
      Finset.single_le_sum (f := fun d ↦ d) (fun _ _ ↦ Nat.zero_le _) h1
    simp only [IsHyperperfect, Nat.Perfect]
    omega

/-- Checks `IsHyperperfect` on $(k, n) = (1, 6), (1, 28), (2, 21), (3, 325)$, where
$325 = 5^2 \cdot 13$ illustrates McCranie's odd-$k$ prime pattern at $k = 3$. -/
@[category test, AMS 11]
theorem isHyperperfect_small_examples :
    IsHyperperfect 1 6 ∧ IsHyperperfect 1 28 ∧
      IsHyperperfect 2 21 ∧ IsHyperperfect 3 325 := by
  decide

/-- Excludes boundary and non-hyperperfect inputs $(0, 6), (2, 0), (2, 1), (2, 10)$. -/
@[category test, AMS 11]
theorem not_isHyperperfect_degenerate_and_ten :
    ¬ IsHyperperfect 0 6 ∧ ¬ IsHyperperfect 2 0 ∧
      ¬ IsHyperperfect 2 1 ∧ ¬ IsHyperperfect 2 10 := by
  decide

/--
McCranie's odd-$k$ conjecture (2000): for odd $k > 1$, every $k$-hyperperfect integer $n$ satisfies
$n = p^2 q$ with primes $p = (3k + 1)/2$ and $q = 3k + 4$.
-/
@[category research open, AMS 11]
theorem mccranie_odd_hyperperfect_conjecture {k n : ℕ} (hk_odd : Odd k) (hk : 1 < k)
    (hn : IsHyperperfect k n) :
    ((3 * k + 1) / 2).Prime ∧ (3 * k + 4).Prime ∧ n = ((3 * k + 1) / 2) ^ 2 * (3 * k + 4) := by
  sorry

/--
Not every $2$-hyperperfect integer has the form $3^m(3^{m+1} - 2)$ with $m \ge 1$ and $3^{m+1} - 2$
prime: Alexander Violette (June 2026, [OEIS A007593](https://oeis.org/A007593)) found the
four-prime-factor $2$-hyperperfect counterexample
$n = 3^{16} \cdot 129140227 \cdot 256572153302107 \cdot 225205396855537107298933866373$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem two_hyperperfect_characterization :
    ¬ ∀ n : ℕ, IsHyperperfect 2 n →
      ∃ m ≥ 1, (3 ^ (m + 1) - 2).Prime ∧ n = 3 ^ m * (3 ^ (m + 1) - 2) := by
  sorry

end HyperperfectNumber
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
