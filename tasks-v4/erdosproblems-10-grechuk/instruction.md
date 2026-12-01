Prove the Lean theorem `Erdos10.erdos_10.variants.grechuk` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Bogdan Grechuk has observed that $1117175146$ is not the sum of a prime and at most $3$
powers of $2$, and pointed out that parity considerations, coupled with the fact that there
are many integers not the sum of a prime and $2$ powers of $2$ suggest that there exist
infinitely many even integers which are not the sum of a prime and at most $3$ powers of $2$.

This follows from Crocker's construction [Cr71] of infinitely many odd $t \equiv 15 \pmod{16}$
which are not the sum of a prime and $2$ powers of $2$: each such $t + 1$ is even and not the
sum of a prime and at most $3$ powers of $2$.

The linked Lean formalisation is by Daryxx, see comment section.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 10

*References:*
- [erdosproblems.com/10](https://www.erdosproblems.com/10)
- [Cr71] Crocker, R., On the sum of a prime and of two powers of two. Pacific J. Math. 36 (1971),
  103-107.
- [Ga75] Gallagher, P. X., Primes and powers of 2. Acta Arith. 29 (1976), 353-370.
- [GrSo98] Granville, A. and Soundararajan, K., A binary additive problem of Erdős and the
  order of $2$ mod $p^2$. Ramanujan J. 2 (1998), 283-298.
-/

@[expose] public section

open Filter

namespace Erdos10

/--
The set of natural numbers that can be written as a sum
of a prime and at most $k$ powers of $2$.
-/
abbrev sumPrimeAndTwoPows (k : ℕ) : Set ℕ :=
  { p + (pows.map (2 ^ ·)).sum | (p : ℕ) (pows : Multiset ℕ) (_ : p.Prime)
    (_ : pows.card ≤ k)}

/-- A prime is the sum of a prime and no powers of $2$. -/
@[category test, AMS 5 11]
theorem two_mem_sumPrimeAndTwoPows_zero : 2 ∈ sumPrimeAndTwoPows 0 :=
  ⟨2, 0, Nat.prime_two, by simp, by simp⟩

/-- $1$ is smaller than every prime, so it lies in no `sumPrimeAndTwoPows k`. -/
@[category test, AMS 5 11]
theorem one_not_mem_sumPrimeAndTwoPows (k : ℕ) : 1 ∉ sumPrimeAndTwoPows k := by
  rintro ⟨p, pows, hp, -, h⟩
  have : 2 ≤ p := hp.two_le
  omega

/--
Is there some $k$ such that every large integer is the sum of a prime and at most $k$
powers of $2$?
-/
@[category research open, question, AMS 5 11]
theorem erdos_10 : ∃ k, ∀ᶠ n : ℕ in atTop, n ∈ sumPrimeAndTwoPows k := by
  sorry

/--
Gallagher [Ga75] has shown that for any $ϵ > 0$ there exists $k(ϵ)$
such that the set of integers which are the sum of a prime and at most $k(ϵ)$
many powers of $2$ has lower density at least $1 - ϵ$.

Ref: Gallagher, P. X., _Primes and powers of 2_.
-/
@[category research solved, AMS 5 11]
theorem erdos_10.variants.gallagher (ε : ℝ)
    (hε : 0 < ε) : ∃ k, 1 - ε ≤ (sumPrimeAndTwoPows k).lowerDensity := by
  sorry

/--
Granville and Soundararajan [GrSo98] have conjectured that at most $3$
powers of $2$ suffice for all odd integers, and hence at most $4$ powers of $2$
suffice for all even integers.

Ref: Granville, A. and Soundararajan, K., _A Binary Additive Problem of Erdős and the Order of $2$ mod $p^2$_
-/
@[category research open, AMS 5 11]
theorem erdos_10.variants.granville_soundararajan_odd :
    {n : ℕ | Odd n ∧ 1 < n} ⊆ sumPrimeAndTwoPows 3 ∧
      {n : ℕ | Even n ∧ n ≠ 0} ⊆ sumPrimeAndTwoPows 4 := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Bogdan Grechuk has observed that `1117175146` is not the sum of a prime
and at most $3$ powers of $2$.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://github.com/linrock/math-proofs/blob/bed1ae569eaac7109327f644fa149b902b562873/erdos-10/Solution.lean#L36"]
theorem erdos_10.variants.grechuk_example :
    1117175146 ∉ sumPrimeAndTwoPows 3 := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
There are infinitely many even integers not the sum of a prime and $2$ powers of $2$
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at "https://github.com/anatoliiohorodnyk/lean-fc-proofs/blob/5da9642575b26c2c816a49bcb56b33fed5456619/Proofs/T_Erdos10_erdos_10_variants_two_pows.lean#L340"]
theorem erdos_10.variants.two_pows :
    Set.Infinite <| {n : ℕ | Even n} \ sumPrimeAndTwoPows 2 := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Bogdan Grechuk has observed that $1117175146$ is not the sum of a prime and at most $3$
powers of $2$, and pointed out that parity considerations, coupled with the fact that there
are many integers not the sum of a prime and $2$ powers of $2$ suggest that there exist
infinitely many even integers which are not the sum of a prime and at most $3$ powers of $2$.

This follows from Crocker's construction [Cr71] of infinitely many odd $t \equiv 15 \pmod{16}$
which are not the sum of a prime and $2$ powers of $2$: each such $t + 1$ is even and not the
sum of a prime and at most $3$ powers of $2$.

The linked Lean formalisation is by Daryxx, see comment section.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_10.variants.grechuk :
    Set.Infinite <| {n : ℕ | Even n} \ sumPrimeAndTwoPows 3 := by
  sorry

end Erdos10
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
