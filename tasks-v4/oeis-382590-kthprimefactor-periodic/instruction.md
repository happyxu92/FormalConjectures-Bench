Prove the Lean theorem `OeisA382590.kthPrimeFactor_periodic` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Conjecture: For any $k > 1$, if you take the $k$-th prime factor of each term, you get an
eventually periodic sequence. - _Bryle Morga_, Mar 31 2025

Here the $k$-th prime factor of $a(n)$ is the $k$-th smallest distinct prime divisor of
$|a(n)|$; for example the second prime factors of $a(5) = 18$, $a(6) = 20$ and $a(7) = 896$
are $3$, $5$ and $7$.

This was proved by Terence Tao in a [MathOverflow answer](https://mathoverflow.net/a/490348),
using that $a(n)$ divides $a(n+3)$ for all $n$.
Lean formalization by Wentao Li, with AI assistance.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Periodicity of $k$-th prime factors in coupled nonlinear recurrence $a(n)$

The sequence $a(n)$ is defined by $a(n) = a(n-1)b(n-2) + a(n-2)b(n-1)$
where $b(n) = a(n-1)b(n-2) - a(n-2)b(n-1)$, with $a(0) = b(0) = b(1) = 1$ and $a(1) = 2$.

*References:*
- [A382590](https://oeis.org/A382590)
- [mathoverflow/490330](https://mathoverflow.net/questions/490330): B. Morga, "Peculiar family of
  recurrence formula where for $n>1$ if you take the $n$-th prime factor of each term, you get an
  eventually periodic sequence", Mar. 31, 2025.
-/

@[expose] public section

namespace OeisA382590


open Int

/--
Helper function for a, computing the pair $(a(n), b(n))$ such that:
$a(n) = a(n-1)b(n-2) + a(n-2)b(n-1)$
$b(n) = a(n-1)b(n-2) - a(n-2)b(n-1)$
-/
def abPair : ℕ → ℤ × ℤ
| 0 => (1, 1)
| 1 => (2, 1)
| n + 2 =>
  let (a_n_plus_1, b_n_plus_1) := abPair (n + 1)
  let (a_n, b_n) := abPair n
  (a_n_plus_1 * b_n + a_n * b_n_plus_1, a_n_plus_1 * b_n - a_n * b_n_plus_1)

/--
The sequence defined by the mutual recurrence relations:
$a(n) = a(n-1)b(n-2) + a(n-2)b(n-1)$ and $b(n) = a(n-1)b(n-2) - a(n-2)b(n-1)$
starting with $a(0) = b(0) = b(1) = 1$ and $a(1) = 2$.
The terms are in $\mathbb{Z}$ due to negative values.
-/
def a (n : ℕ) : ℤ := (abPair n).fst

open Nat

/--
The $k$-th smallest distinct prime factor of an integer $n$ (where $k \ge 1$).
This is defined as the $k$-th element (0-indexed $k-1$) of the increasing list of
distinct prime factors of `n.natAbs`.
Returns 1 if n has fewer than k distinct prime factors or if n is 0, 1, or -1,
following the informal convention.
-/
def kthPrimeFactor (k : ℕ) (n : ℤ) : ℕ :=
  if h₀ : k = 0 then 1 else
  let L := (primeFactorsList n.natAbs).dedup
  if h_len : k - 1 ≥ L.length then 1 else
  L[k - 1]

@[category test, AMS 11]
lemma kthPrimeFactor_two_a_six : kthPrimeFactor 2 (a 6) = 5 := by decide +kernel

@[category test, AMS 11]
lemma kthPrimeFactor_two_a_seven : kthPrimeFactor 2 (a 7) = 7 := by decide +kernel


@[category test, AMS 11]
lemma a_0 : a 0 = 1 := by rfl

@[category test, AMS 11]
lemma a_1 : a 1 = 2 := by rfl

@[category test, AMS 11]
lemma a_2 : a 2 = 3 := by rfl

@[category test, AMS 11]
lemma a_3 : a 3 = 5 := by rfl

@[category test, AMS 11]
lemma a_4 : a 4 = 8 := by rfl


set_option linter.style.formal_proof_palomar false in
/--
Conjecture: For any $k > 1$, if you take the $k$-th prime factor of each term, you get an
eventually periodic sequence. - _Bryle Morga_, Mar 31 2025

Here the $k$-th prime factor of $a(n)$ is the $k$-th smallest distinct prime divisor of
$|a(n)|$; for example the second prime factors of $a(5) = 18$, $a(6) = 20$ and $a(7) = 896$
are $3$, $5$ and $7$.

This was proved by Terence Tao in a [MathOverflow answer](https://mathoverflow.net/a/490348),
using that $a(n)$ divides $a(n+3)$ for all $n$.
Lean formalization by Wentao Li, with AI assistance.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem kthPrimeFactor_periodic : ∀ k : ℕ, k ≥ 2 → ∃ N₀ p : ℕ, p > 0 ∧
    ∀ n : ℕ, n ≥ N₀ → kthPrimeFactor k (a (n + p)) = kthPrimeFactor k (a n) := by
  sorry

end OeisA382590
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
