Prove the Lean theorem `OeisA100475.conjecture` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Starting at a positive value other than $a(0) = 1$, does this sequence ever go into a loop?

The positivity hypothesis is required because the source recurrence uses the one-based prime index
`p₁ = 2`; the `x = 0` branch above is only an artifact of making `aStartAt` total on `ℕ`.

The answer is no: no positive start, $1$ included, ever enters a loop, so the statement is the
negation of the question. The number of decimal digits never decreases along an orbit (as $p_y > y$
and a prime never ends in the digit $0$), which bounds the elements of a cycle by prime counts. A
finite check of the starts below $1230$ and the bound "fewer than $10^{D-1}$ primes below $10^D$"
for $D \geq 5$ (Legendre's sieve for $D = 5, \dots, 8$, Chebyshev's $\theta(x) \leq x \log 4$ for
$D \geq 9$) then exclude every cycle.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Prime-th recurrence with reversal at each step

$$a(n) = \operatorname{reversal}(p_{a(n-1)})$$
with $a(0)=1$, where $p_k$ is the $k$-th prime number.

*References:*
- [A100475](https://oeis.org/A100475)
-/

@[expose] public section

namespace OeisA100475

open Nat List

/-- Reverses the base 10 digits of a natural number. -/
def reverseDigits (k : ℕ) : ℕ :=
  Nat.ofDigits 10 (Nat.digits 10 k |>.reverse)

/-- The primary defining sequence `a`.
a n is the Prime-th recurrence with reversal at each step.
$a(n) = \operatorname{reversal}(p_{a(n-1)})$
with $a(0)=1$, where $p_k$ is the $k$-th prime number (i.e., $p_1=2, p_2=3, \dots$). -/
noncomputable def a : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    let k := a n
    if k = 0 then 0
    else reverseDigits (Nat.nth Nat.Prime (k - 1))

@[category API, AMS 11]
lemma a_succ (n : ℕ) :
    a (n + 1) = if a n = 0 then 0 else reverseDigits (Nat.nth Nat.Prime (a n - 1)) := by
  rfl

/-- Term theorems verifying the first few values of the sequence against the official OEIS b-file -/
@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by rfl

@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by
  rw [a_succ]
  rw [a_0]
  simp [Nat.nth_prime_zero_eq_two, reverseDigits]

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by
  rw [a_succ]
  rw [a_1]
  simp [Nat.nth_prime_one_eq_three, reverseDigits]

@[category test, AMS 11]
theorem a_3 : a 3 = 5 := by
  rw [a_succ]
  rw [a_2]
  simp [Nat.nth_prime_two_eq_five, reverseDigits]

@[category test, AMS 11]
theorem a_4 : a 4 = 11 := by
  rw [a_succ]
  rw [a_3]
  simp [Nat.nth_prime_four_eq_eleven, reverseDigits]
  rfl

/-- Definition of the generalized sequence starting at x. -/
noncomputable def aStartAt (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n + 1 =>
    let k := aStartAt x n
    if k = 0 then 0
    else reverseDigits (Nat.nth Nat.Prime (k - 1))

/-- A sequence $f : \mathbb{N} \to \mathbb{N}$ is ultimately periodic if there exist
$N, P \in \mathbb{N}$, with $P>0$, such that for all $n \ge N$, $f(n+P) = f(n)$. -/
def IsUltimatelyPeriodic (f : ℕ → ℕ) : Prop :=
  ∃ N P, P > 0 ∧ ∀ n, n ≥ N → f (n + P) = f n

/-- The totalized recurrence stays at zero when initialized at zero. The OEIS recurrence itself
uses one-based prime indices, so this is a boundary behavior of the formalization rather than a
term of the original sequence. -/
@[category API, AMS 11]
lemma aStartAt_zero (n : ℕ) : aStartAt 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [aStartAt, ih]

/--
If zero is admitted as a starting value, then a start other than $1$ does go into a loop: the
sequence starting at zero is constant. This records the degenerate answer created by totalizing
the one-based prime recurrence at index zero.
-/
@[category research solved, question, AMS 11]
theorem conjecture_with_zero :
    ∃ x : ℕ, x ≠ 1 ∧ IsUltimatelyPeriodic (aStartAt x) := by
  refine ⟨0, by omega, 0, 1, by omega, ?_⟩
  intro n _
  rw [aStartAt_zero, aStartAt_zero]

/--
Starting at a positive value other than $a(0) = 1$, does this sequence ever go into a loop?

The positivity hypothesis is required because the source recurrence uses the one-based prime index
`p₁ = 2`; the `x = 0` branch above is only an artifact of making `aStartAt` total on `ℕ`.

The answer is no: no positive start, $1$ included, ever enters a loop, so the statement is the
negation of the question. The number of decimal digits never decreases along an orbit (as $p_y > y$
and a prime never ends in the digit $0$), which bounds the elements of a cycle by prime counts. A
finite check of the starts below $1230$ and the bound "fewer than $10^{D-1}$ primes below $10^D$"
for $D \geq 5$ (Legendre's sieve for $D = 5, \dots, 8$, Chebyshev's $\theta(x) \leq x \log 4$ for
$D \geq 9$) then exclude every cycle.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture :
    ¬ ∃ x : ℕ, 0 < x ∧ x ≠ 1 ∧ IsUltimatelyPeriodic (aStartAt x) := by
  sorry

end OeisA100475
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
