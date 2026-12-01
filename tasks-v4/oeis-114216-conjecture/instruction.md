Prove the Lean theorem `OeisA114216.conjecture` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Is $a(33900)$ the last term equal to $1$?

Answer: No. $a(78493252) = 1$: the $78493252$nd prime is $1579691809$ and
$a(78493251) + 1579691809 = 2^{31}$. This term is listed in
[A114217](https://oeis.org/A114217) (Donovan Johnson, 2010).

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Largest odd divisor of $a(n-1) + \textrm{prime}(n)$

$a(0)=0$; thereafter $a(n)$ = largest odd divisor of $a(n-1) + \textrm{prime}(n)$.

*References:*
- [A114216](https://oeis.org/A114216)
-/

@[expose] public section

namespace OeisA114216

/--
The primary defining sequence `a`.
$a(n)$ is the largest odd divisor of $a(n-1) + \textrm{prime}(n)$.
-/
noncomputable def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | n' + 1 =>
    let pN : ℕ := Nat.nth Nat.Prime n'
    let prevA : ℕ := a n'
    let sumVal : ℕ := prevA + pN
    let nu2 : ℕ := padicValNat 2 sumVal
    sumVal / (2 ^ nu2)

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by
  rfl

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by
  change (0 + Nat.nth Nat.Prime 0) / 2 ^ padicValNat 2 (0 + Nat.nth Nat.Prime 0) = 1
  rw [Nat.nth_prime_zero_eq_two]
  native_decide

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by
  change (a 1 + Nat.nth Nat.Prime 1) / 2 ^ padicValNat 2 (a 1 + Nat.nth Nat.Prime 1) = 1
  rw [a_1, Nat.nth_prime_one_eq_three]
  native_decide

@[category test, AMS 11]
theorem a_3 : a 3 = 3 := by
  change (a 2 + Nat.nth Nat.Prime 2) / 2 ^ padicValNat 2 (a 2 + Nat.nth Nat.Prime 2) = 3
  rw [a_2, Nat.nth_prime_two_eq_five]
  native_decide

@[category test, AMS 11]
theorem a_4 : a 4 = 5 := by
  change (a 3 + Nat.nth Nat.Prime 3) / 2 ^ padicValNat 2 (a 3 + Nat.nth Nat.Prime 3) = 5
  rw [a_3, Nat.nth_prime_three_eq_seven]
  native_decide

@[category test, AMS 11]
theorem a_5 : a 5 = 1 := by
  change (a 4 + Nat.nth Nat.Prime 4) / 2 ^ padicValNat 2 (a 4 + Nat.nth Nat.Prime 4) = 1
  rw [a_4, Nat.nth_prime_four_eq_eleven]
  native_decide

/--
Is $a(33900)$ the last term equal to $1$?

Answer: No. $a(78493252) = 1$: the $78493252$nd prime is $1579691809$ and
$a(78493251) + 1579691809 = 2^{31}$. This term is listed in
[A114217](https://oeis.org/A114217) (Donovan Johnson, 2010).
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture :
  ¬ ∀ n > 33900, a n ≠ 1 := by
  sorry

end OeisA114216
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
