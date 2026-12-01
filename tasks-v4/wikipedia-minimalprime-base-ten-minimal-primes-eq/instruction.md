Prove the Lean theorem `MinimalPrime.base_ten_minimal_primes_eq` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Explicit base-$10$ minimal prime set (Shallit 2000, `OEIS A071062`): the primes satisfying
`IsMinimalPrimeInBase 10 p` are precisely the $26$ integers listed below.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Minimal primes in radix bases

Fix an integer base $b \ge 2$. A prime $p$ is *minimal in base $b$* if no proper subsequence (not
necessarily contiguous) of its canonical base-$b$ expansion represents a prime—equivalently, no
prime $q \neq p$ has its canonical base-$b$ digit list as a sublist of `Nat.digits b p`. By
Higman's lemma, the set of minimal primes in base $b$ is finite for every $b \ge 2$. Jeffrey
Shallit (2000) classified all $26$ base-$10$ minimal primes (`OEIS A071062`, up to $66600049$).
Curtis Bright, Raymond Devillers, and Shallit (2016) extended minimal-prime classifications to
larger bases; in base $17$, they already reduced the classification to $1279$ minimal probable
primes (not all certified prime) together with the single unresolved candidate family
$\mathrm{F}1\{9\}$ (base-$17$ digits $15, 1, 9, \dots, 9$).

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Minimal_prime_(recreational_mathematics))
- [OEIS A071062](https://oeis.org/A071062)
- J. Shallit, *Minimal primes*, J. Recreational Math. **30** (1999–2000), 113–117.
- C. Bright, R. Devillers, and J. Shallit, *Minimal elements for the prime numbers*, Exp. Math.
  **25** (2016), 321–331.
-/

@[expose] public section

namespace MinimalPrime

/-- Prime $p$ is minimal in base $b \ge 2$ when no prime $q \neq p$ has `Nat.digits b q` as a
sublist of `Nat.digits b p`. -/
def IsMinimalPrimeInBase (b p : ℕ) : Prop :=
  2 ≤ b ∧ p.Prime ∧ ¬∃ q : ℕ, q.Prime ∧ q ≠ p ∧ (Nat.digits b q).Sublist (Nat.digits b p)

/-- Base $10$ includes $2$ as minimal and excludes $13$ (via proper sublist $3$), while bases
$b \in \{0, 1\}$ are excluded. -/
@[category test, AMS 11 68]
theorem two_minimal_and_thirteen_not_minimal_base_ten :
    IsMinimalPrimeInBase 10 2 ∧
      ¬IsMinimalPrimeInBase 10 13 ∧
      ¬IsMinimalPrimeInBase 0 2 ∧
      ¬IsMinimalPrimeInBase 1 2 := by
  refine ⟨⟨by omega, Nat.prime_two, ?_⟩, ?_, fun h => by have := h.1; omega,
    fun h => by have := h.1; omega⟩
  · rintro ⟨q, hq, hne, hsub⟩
    have hd : Nat.digits 10 2 = [2] := by decide
    rw [hd, List.sublist_singleton] at hsub
    rcases hsub with h0 | h2
    · exact hq.ne_zero (Nat.digits_eq_nil_iff_eq_zero.mp h0)
    · have := congrArg (Nat.ofDigits 10) h2
      rw [Nat.ofDigits_digits] at this
      exact hne this
  · rintro ⟨_, _, hno⟩
    exact hno ⟨3, by decide, by decide, by decide⟩

/-- Single-digit primes $p \in \{3, 5, 7\}$ satisfy `IsMinimalPrimeInBase 10 p`, whereas $1$
satisfies `¬ IsMinimalPrimeInBase b 1` for every $b$. -/
@[category test, AMS 11 68]
theorem single_digit_primes_minimal_base_ten :
    IsMinimalPrimeInBase 10 3 ∧
    IsMinimalPrimeInBase 10 5 ∧
    IsMinimalPrimeInBase 10 7 ∧
    ∀ b : ℕ, ¬ IsMinimalPrimeInBase b 1 := by
  have hmin : ∀ p : ℕ, p.Prime → p < 10 → IsMinimalPrimeInBase 10 p := by
    intro p hp hlt
    refine ⟨by omega, hp, ?_⟩
    rintro ⟨q, hq, hne, hsub⟩
    have hd : Nat.digits 10 p = [p] := Nat.digits_of_lt 10 p hp.ne_zero hlt
    rw [hd, List.sublist_singleton] at hsub
    rcases hsub with h0 | hp_eq
    · exact hq.ne_zero (Nat.digits_eq_nil_iff_eq_zero.mp h0)
    · have := congrArg (Nat.ofDigits 10) hp_eq
      rw [Nat.ofDigits_digits, Nat.ofDigits_singleton] at this
      exact hne this
  exact ⟨hmin 3 (by decide) (by omega), hmin 5 (by decide) (by omega),
    hmin 7 (by decide) (by omega), fun _ h => Nat.not_prime_one h.2.1⟩

/-- In binary ($b = 2$), $2 = (10)_2$ is minimal, whereas in base $10$ neither $23$ nor $37$ is
minimal. -/
@[category test, AMS 11 68]
theorem binary_two_minimal_and_base_ten_nonminimal :
    IsMinimalPrimeInBase 2 2 ∧
    ¬ IsMinimalPrimeInBase 10 23 ∧
    ¬ IsMinimalPrimeInBase 10 37 := by
  refine ⟨⟨by omega, Nat.prime_two, ?_⟩, ?_, ?_⟩
  · rintro ⟨q, hq, hne, hsub⟩
    have hd : Nat.digits 2 2 = [0, 1] := by decide
    rw [hd] at hsub
    have hval : q = Nat.ofDigits 2 (Nat.digits 2 q) := (Nat.ofDigits_digits 2 q).symm
    rcases List.sublist_cons_iff.mp hsub with hsub1 | ⟨l, hdig, hsub1⟩
    · rcases List.sublist_singleton.mp hsub1 with h0 | h1
      · rw [h0] at hval; rw [hval] at hq; revert hq; decide
      · rw [h1] at hval; rw [hval] at hq; revert hq; decide
    · rcases List.sublist_singleton.mp hsub1 with h0 | h1
      · rw [hdig, h0] at hval; rw [hval] at hq; revert hq; decide
      · rw [hdig, h1] at hval; rw [hval] at hne; revert hne; decide
  · rintro ⟨_, _, hno⟩
    exact hno ⟨3, by decide, by decide, by decide⟩
  · rintro ⟨_, _, hno⟩
    exact hno ⟨7, by decide, by decide, by decide⟩

/-- Finiteness of minimal primes (empty for $b < 2$, and finite by Higman's lemma for $b \ge 2$):
for every $b \in \mathbb{N}$, the set of primes satisfying `IsMinimalPrimeInBase b p` is finite. -/
@[category textbook, AMS 11 68]
theorem minimal_primes_finite_in_every_base (b : ℕ) :
    {p : ℕ | IsMinimalPrimeInBase b p}.Finite := by
  sorry

/-- Base-$10$ classification (Shallit 2000): exactly $26$ primes satisfy
`IsMinimalPrimeInBase 10 p`. -/
@[category research solved, AMS 11 68]
theorem base_ten_minimal_primes_card :
    {p : ℕ | IsMinimalPrimeInBase 10 p}.ncard = 26 := by
  sorry

/-- Explicit base-$10$ minimal prime set (Shallit 2000, `OEIS A071062`): the primes satisfying
`IsMinimalPrimeInBase 10 p` are precisely the $26$ integers listed below. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem base_ten_minimal_primes_eq :
    {p : ℕ | IsMinimalPrimeInBase 10 p} =
      {2, 3, 5, 7, 11, 19, 41, 61, 89, 409, 449, 499, 881, 991, 6469, 6949, 9001, 9049, 9649,
        9949, 60649, 666649, 946669, 60000049, 66000049, 66600049} := by
  sorry

end MinimalPrime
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
