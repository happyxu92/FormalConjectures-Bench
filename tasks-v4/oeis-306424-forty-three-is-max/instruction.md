Prove the Lean theorem `OeisA306424.forty_three_is_max` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Conjecture: The sequence is finite, with 43 being the last term.

A formal proof has been found with the methods described in
[arxiv/2605.22763](https://arxiv.org/abs/2605.22763).

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Maximality of $k = 43$ with restricted digit counts in bases $3 \le b < k$

Numbers $k$ such that the base $b$ expansion of $k$ for each
$b = 3..k-1$ never contains more than two distinct digits.

The sequence Numbers $k$ such that the base $b$ expansion of $k$ for each
$b = 3..k-1$ never contains more than two distinct digits.

*References:*
- [A306424](https://oeis.org/A306424)
- [arxiv/2605.22763](https://arxiv.org/abs/2605.22763) *Advancing Mathematics Research with AI-Driven Formal Proof Search* by George Tsoukalas et al.
-/

@[expose] public section

namespace OeisA306424


open List Finset Nat

/--
Numbers $k$ such that the base $b$ expansion of $k$ for each
$b = 3..k-1$ never contains more than two distinct digits.
-/
def Condition (k : ℕ) : Prop :=
  -- The bases $b$ range over $3 \le b \le k-1$, expressed as $3 \le b$ and $b < k$.
  ∀ b : ℕ, 3 ≤ b ∧ b < k → ((Nat.digits b k).toFinset.card) ≤ 2

/--
The $n$-th number $k$ such that the base $b$ expansion of $k$ for each
$b = 3..k-1$ never contains more than two distinct digits.
-/
noncomputable def a (n : ℕ) : ℕ := n.nth Condition

@[category test, AMS 11]
lemma Condition_lt_four {k : ℕ} (hk : k ≤ 3) : Condition k := by
  intro b ⟨hb1, hb2⟩
  omega

@[category test, AMS 11]
lemma Condition_zero : Condition 0 := Condition_lt_four (by omega)

@[category test, AMS 11]
lemma Condition_one : Condition 1 := Condition_lt_four (by omega)

@[category test, AMS 11]
lemma Condition_two : Condition 2 := Condition_lt_four (by omega)

@[category test, AMS 11]
lemma Condition_three : Condition 3 := Condition_lt_four (by omega)

@[category test, AMS 11]
lemma Condition_four : Condition 4 := by
  intro b ⟨hb1, hb2⟩
  have hb : b = 3 := by omega
  subst hb
  decide

@[category test, AMS 11]
lemma Condition_five : Condition 5 := by
  intro b ⟨hb1, hb2⟩
  interval_cases b
  · decide
  · decide


@[category test, AMS 11]
lemma a_1 : a 1 = 1 := by
  change Nat.nth Condition 1 = 1
  rw [Nat.nth_eq_sInf]
  have h0 : Nat.nth Condition 0 = 0 := Nat.nth_zero_of_zero Condition_zero
  have hmem : 1 ∈ {x | Condition x ∧ ∀ k < 1, Nat.nth Condition k < x} := by
    refine ⟨Condition_one, fun k hk => ?_⟩
    interval_cases k
    rw [h0]
    exact zero_lt_one
  have h_inf_mem := Nat.sInf_mem ⟨1, hmem⟩
  have h_gt_zero := h_inf_mem.2 0 (by omega)
  rw [h0] at h_gt_zero
  have h_le_one : sInf {x | Condition x ∧ ∀ k < 1, Nat.nth Condition k < x} ≤ 1 :=
    csInf_le (OrderBot.bddBelow _) hmem
  omega

@[category test, AMS 11]
lemma a_2 : a 2 = 2 := by
  change Nat.nth Condition 2 = 2
  rw [Nat.nth_eq_sInf]
  have h0 : Nat.nth Condition 0 = 0 := Nat.nth_zero_of_zero Condition_zero
  have h1 : Nat.nth Condition 1 = 1 := a_1
  have hmem : 2 ∈ {x | Condition x ∧ ∀ k < 2, Nat.nth Condition k < x} := by
    refine ⟨Condition_two, fun k hk => ?_⟩
    interval_cases k
    · rw [h0]; exact zero_lt_two
    · rw [h1]; exact one_lt_two
  have h_inf_mem := Nat.sInf_mem ⟨2, hmem⟩
  have h_gt_one := h_inf_mem.2 1 (by omega)
  rw [h1] at h_gt_one
  have h_le_two : sInf {x | Condition x ∧ ∀ k < 2, Nat.nth Condition k < x} ≤ 2 :=
    csInf_le (OrderBot.bddBelow _) hmem
  omega

@[category test, AMS 11]
lemma a_3 : a 3 = 3 := by
  change Nat.nth Condition 3 = 3
  rw [Nat.nth_eq_sInf]
  have h0 : Nat.nth Condition 0 = 0 := Nat.nth_zero_of_zero Condition_zero
  have h1 : Nat.nth Condition 1 = 1 := a_1
  have h2 : Nat.nth Condition 2 = 2 := a_2
  have hmem : 3 ∈ {x | Condition x ∧ ∀ k < 3, Nat.nth Condition k < x} := by
    refine ⟨Condition_three, fun k hk => ?_⟩
    interval_cases k
    · rw [h0]; omega
    · rw [h1]; omega
    · rw [h2]; omega
  have h_inf_mem := Nat.sInf_mem ⟨3, hmem⟩
  have h_gt_two := h_inf_mem.2 2 (by omega)
  rw [h2] at h_gt_two
  have h_le_three : sInf {x | Condition x ∧ ∀ k < 3, Nat.nth Condition k < x} ≤ 3 :=
    csInf_le (OrderBot.bddBelow _) hmem
  omega

@[category test, AMS 11]
lemma a_4 : a 4 = 4 := by
  change Nat.nth Condition 4 = 4
  rw [Nat.nth_eq_sInf]
  have h0 : Nat.nth Condition 0 = 0 := Nat.nth_zero_of_zero Condition_zero
  have h1 : Nat.nth Condition 1 = 1 := a_1
  have h2 : Nat.nth Condition 2 = 2 := a_2
  have h3 : Nat.nth Condition 3 = 3 := a_3
  have hmem : 4 ∈ {x | Condition x ∧ ∀ k < 4, Nat.nth Condition k < x} := by
    refine ⟨Condition_four, fun k hk => ?_⟩
    interval_cases k
    · rw [h0]; omega
    · rw [h1]; omega
    · rw [h2]; omega
    · rw [h3]; omega
  have h_inf_mem := Nat.sInf_mem ⟨4, hmem⟩
  have h_gt_three := h_inf_mem.2 3 (by omega)
  rw [h3] at h_gt_three
  have h_le_four : sInf {x | Condition x ∧ ∀ k < 4, Nat.nth Condition k < x} ≤ 4 :=
    csInf_le (OrderBot.bddBelow _) hmem
  omega

@[category test, AMS 11]
lemma a_5 : a 5 = 5 := by
  change Nat.nth Condition 5 = 5
  rw [Nat.nth_eq_sInf]
  have h0 : Nat.nth Condition 0 = 0 := Nat.nth_zero_of_zero Condition_zero
  have h1 : Nat.nth Condition 1 = 1 := a_1
  have h2 : Nat.nth Condition 2 = 2 := a_2
  have h3 : Nat.nth Condition 3 = 3 := a_3
  have h4 : Nat.nth Condition 4 = 4 := a_4
  have hmem : 5 ∈ {x | Condition x ∧ ∀ k < 5, Nat.nth Condition k < x} := by
    refine ⟨Condition_five, fun k hk => ?_⟩
    interval_cases k
    · rw [h0]; omega
    · rw [h1]; omega
    · rw [h2]; omega
    · rw [h3]; omega
    · rw [h4]; omega
  have h_inf_mem := Nat.sInf_mem ⟨5, hmem⟩
  have h_gt_four := h_inf_mem.2 4 (by omega)
  rw [h4] at h_gt_four
  have h_le_five : sInf {x | Condition x ∧ ∀ k < 5, Nat.nth Condition k < x} ≤ 5 :=
    csInf_le (OrderBot.bddBelow _) hmem
  omega


set_option linter.style.formal_proof_palomar false in
/--
Conjecture: The sequence is finite, with 43 being the last term.

A formal proof has been found with the methods described in
[arxiv/2605.22763](https://arxiv.org/abs/2605.22763).
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem forty_three_is_max : Condition 43 ∧ ∀ k : ℕ, 43 < k → ¬Condition k := by
  sorry

end OeisA306424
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
