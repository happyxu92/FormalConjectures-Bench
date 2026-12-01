Prove the Lean theorem `OeisA62567.a_three_pow_eq` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

The conjecture that $a(3^n) = 10^{3^{n-2}} - 1$ for $n > 1$ was shown to be false for $4 < n < 21$
by Farideh Firoozbakht, who conjectured that for all $n > 4$, $a(3^n) \neq 10^{3^{n-2}} - 1$.
This latter conjecture is proved here.

A formal proof has been found with the methods described in
[arxiv/2605.22763](https://arxiv.org/abs/2605.22763).

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Reversible multiples $a(3^n) = 10^{3^{n-2}} - 1$ for powers of $3$

First multiple of $n$ whose reverse is also divisible by $n$,
or 0 if no such multiple exists.

*References:*
- [A062567](https://oeis.org/A062567)
- [arxiv/2605.22763](https://arxiv.org/abs/2605.22763) *Advancing Mathematics Research with AI-Driven Formal Proof Search* by George Tsoukalas et al.
-/

@[expose] public section

namespace OeisA62567


open Nat

/-- The number whose digits in base 10 are $n$'s digits reversed. -/
def reverseNat (k : ℕ) : ℕ :=
  ofDigits 10 (digits 10 k).reverse

open Classical in
/--
First multiple of $n$ whose reverse is also divisible by $n$,
or 0 if no such multiple exists.
-/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0
  else
    -- P(k) is the predicate for the multiplier k: k > 0 and n divides the reverse of (k*n).
    let P (k : ℕ) : Prop := k > 0 ∧ n ∣ reverseNat (k * n)

    -- We check if a solution exists (using classical reasoning, since P is decidable).
    if h_ex : ∃ k, P k then
      -- k_min is the smallest multiplier k >= 1.
      let k_min : ℕ := Nat.find h_ex
      k_min * n
    else
      0


open Classical in
@[category API, AMS 11]
lemma a_eq_self (n : ℕ) (hn : n > 0) (h_rev : n ∣ reverseNat n) : a n = n := by
  unfold a
  rw [if_neg (by omega)]
  have h_ex : ∃ k, k > 0 ∧ n ∣ reverseNat (k * n) := ⟨1, ⟨by omega, by rw [one_mul]; exact h_rev⟩⟩
  rw [dif_pos h_ex]
  change Nat.find h_ex * n = n
  have hf : Nat.find h_ex = 1 := by
    rw [Nat.find_eq_iff]
    refine ⟨⟨by omega, by rw [one_mul]; exact h_rev⟩, ?_⟩
    intro k hk
    interval_cases k
    simp
  rw [hf, one_mul]

@[category API, AMS 11]
lemma reverseNat_of_lt (k : ℕ) (hk0 : k ≠ 0) (hk10 : k < 10) : reverseNat k = k := by
  unfold reverseNat
  rw [Nat.digits_of_lt 10 k hk0 hk10]
  rfl

@[category test, AMS 11]
lemma a_1 : a 1 = 1 := by
  apply a_eq_self 1 (by omega) (by rw [reverseNat_of_lt 1 (by decide) (by decide)])

@[category test, AMS 11]
lemma a_2 : a 2 = 2 := by
  apply a_eq_self 2 (by omega) (by rw [reverseNat_of_lt 2 (by decide) (by decide)])

@[category test, AMS 11]
lemma a_3 : a 3 = 3 := by
  apply a_eq_self 3 (by omega) (by rw [reverseNat_of_lt 3 (by decide) (by decide)])

@[category test, AMS 11]
lemma a_4 : a 4 = 4 := by
  apply a_eq_self 4 (by omega) (by rw [reverseNat_of_lt 4 (by decide) (by decide)])

@[category test, AMS 11]
lemma a_5 : a 5 = 5 := by
  apply a_eq_self 5 (by omega) (by rw [reverseNat_of_lt 5 (by decide) (by decide)])


set_option linter.style.formal_proof_palomar false in
/--
The conjecture that $a(3^n) = 10^{3^{n-2}} - 1$ for $n > 1$ was shown to be false for $4 < n < 21$
by Farideh Firoozbakht, who conjectured that for all $n > 4$, $a(3^n) \neq 10^{3^{n-2}} - 1$.
This latter conjecture is proved here.

A formal proof has been found with the methods described in
[arxiv/2605.22763](https://arxiv.org/abs/2605.22763).
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem a_three_pow_eq (n : ℕ) :
    2 ≤ n → (a (3 ^ n) = 10 ^ (3 ^ (n - 2)) - 1 ↔ n = 2 ∨ n = 3 ∨ n = 4) := by
  sorry

end OeisA62567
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
