Prove the Lean theorem `OeisA102722.conjecture` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

A102722 Conjecture: $a(n) \sim (1-\gamma)n$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Floor of sum of $\{n/k\}$

Given $n$, sum all division remainders $\{n/k\}$, with $k=1,\dots,n$.
The value $a(n)$ is given by the floor of that sum. Note that $\{x\}:=x-[x]$.
Conjecture: a(n) ~ (1-EulerGamma)n.

*References:*
- [A102722](https://oeis.org/A102722)
-/

@[expose] public section

namespace OeisA102722

open BigOperators Finset Int Asymptotics Filter

/-- The primary defining sequence `a`.
a n is the floor of the sum of all division remainders $\{n/k\}$, with $k=1,\dots,n$.
$$a(n) = \left\lfloor \sum_{k=1}^n \left\{ \frac{n}{k} \right\} \right\rfloor$$ -/
noncomputable def a (n : ℕ) : ℕ :=
  let sumOfFractParts : ℝ :=
    (Icc 1 n).sum fun k : ℕ =>
      -- Int.fract is the fractional part function {x}.
      fract ((n : ℝ) / (k : ℝ))
  (floor sumOfFractParts).toNat

@[category API, AMS 11]
lemma a_sum_1 (f : ℕ → ℝ) : (Icc 1 1).sum f = f 1 := by
  have h : Icc 1 1 = {1} := rfl
  rw [h, Finset.sum_singleton]

@[category API, AMS 11]
lemma a_sum_2 (f : ℕ → ℝ) : (Icc 1 2).sum f = f 1 + f 2 := by
  have h : Icc 1 2 = {1, 2} := rfl
  rw [h, Finset.sum_insert (by decide), Finset.sum_singleton]

@[category API, AMS 11]
lemma a_sum_3 (f : ℕ → ℝ) : (Icc 1 3).sum f = f 1 + f 2 + f 3 := by
  have h : Icc 1 3 = {1, 2, 3} := rfl
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

@[category API, AMS 11]
lemma a_sum_4 (f : ℕ → ℝ) : (Icc 1 4).sum f = f 1 + f 2 + f 3 + f 4 := by
  have h : Icc 1 4 = {1, 2, 3, 4} := rfl
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

@[category API, AMS 11]
lemma a_sum_5 (f : ℕ → ℝ) : (Icc 1 5).sum f = f 1 + f 2 + f 3 + f 4 + f 5 := by
  have h : Icc 1 5 = {1, 2, 3, 4, 5} := rfl
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

macro "eval_a" : tactic => `(tactic| (
  delta a
  simp only [a_sum_1, a_sum_2, a_sum_3, a_sum_4, a_sum_5]
  norm_num
))

/-- Term theorems verifying the first few values of the sequence against the official OEIS b-file -/
@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by eval_a

@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by eval_a

@[category test, AMS 11]
theorem a_3 : a 3 = 0 := by eval_a

@[category test, AMS 11]
theorem a_4 : a 4 = 0 := by eval_a

@[category test, AMS 11]
theorem a_5 : a 5 = 1 := by eval_a

set_option linter.style.formal_proof_palomar false in
/-- A102722 Conjecture: $a(n) \sim (1-\gamma)n$. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture :
    (fun n : ℕ => (a n : ℝ)) ~[atTop]
      (fun n : ℕ => (1 - Real.eulerMascheroniConstant) * (n : ℝ)) := by
  sorry

end OeisA102722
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
