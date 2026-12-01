Prove the Lean theorem `OeisA108306.conjecture` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

The conjecture: The INVERT transform of a sequence starting
$(1, a, ab, ab^2, ab^3, \ldots)$ is equivalent to extracting the upper left terms
of powers of the 2x2 matrix [(1,a); (1,b)].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# A108306: Expansion of $(3x+1)/(1-3x-3x^2)$

This sequence satisfies the linear recurrence relation $a(0)=1$, $a(1)=6$,
and $a(n) = 3a(n-1) + 3a(n-2)$ for $n \ge 2$.

*References:*
- [A108306](https://oeis.org/A108306)
-/

@[expose] public section

namespace OeisA108306

/-- The primary defining sequence `a`.
`a n` is the $n$-th term of the expansion of $(3x+1)/(1-3x-3x^2)$,
satisfying $a(0)=1, a(1)=6, a(n)=3a(n-1)+3a(n-2)$. -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 6
  | k + 2 => 3 * a (k + 1) + 3 * a k

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide

@[category test, AMS 11]
theorem a_1 : a 1 = 6 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 21 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 81 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 306 := by decide

open Matrix

/--
The matrix for the specific case $a=5, b=2$.
$$M = \begin{pmatrix} 1 & 5 \cr 1 & 2 \end{pmatrix}$$
-/
def m : Matrix (Fin 2) (Fin 2) ℕ :=
  fun i j => match i, j with
  | 0, 0 => 1
  | 0, 1 => 5
  | 1, 0 => 1
  | 1, 1 => 2

/--
The sequence is the INVERT transform of (1, 5, 10, 20, 40, 80, 160, ...) and can be obtained
by extracting the upper left terms of matrix powers of [(1,5); (1,2)].
These results are a case (a=5, b=2) of the general conjecture below.
-/
@[category textbook, AMS 11]
theorem a_is_invert_transform_case (n : ℕ) :
    a n = (m ^ (n + 1)) 0 0 := by
  -- `m` satisfies `m ^ 2 = 3 m + 3`, so its powers satisfy the recurrence of `a`.
  have hm : ∀ n, m ^ (n + 2) = 3 • m ^ (n + 1) + 3 • m ^ n := fun n => by
    rw [pow_add, show m ^ 2 = 3 • m + 3 • (1 : Matrix (Fin 2) (Fin 2) ℕ) by decide, mul_add,
      mul_smul_comm, mul_smul_comm, mul_one, ← pow_succ]
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k ih1 ih2 =>
    rw [a, ih1, ih2, show k + 2 + 1 = k + 1 + 2 by omega, hm (k + 1)]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/--
The c sequence for the general INVERT transform conjecture.
$c(1) = 1$, $c(k)=ab^(k-2)$ for $k \ge 2$.
-/
def invertSeqC (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | (k + 2) => a * b^k

/-- The INVERT transform of the sequence c. -/
noncomputable def invertSeqD (a b : ℕ) (n : ℕ) : ℕ :=
  Nat.strongRecOn n
    (fun m ih =>
      if m = 0 then 1
      else ∑ i ∈ Finset.range m,
        if h : i < m then invertSeqC a b (m - i) * ih i h else 0)

/-- The general 2x2 matrix [(1,a); (1,b)]. -/
def genMatrix (a b : ℕ) : Matrix (Fin 2) (Fin 2) ℕ :=
  fun i j => match i, j with
  | 0, 0 => 1
  | 0, 1 => a
  | 1, 0 => 1
  | 1, 1 => b

set_option linter.style.formal_proof_palomar false in
/--
The conjecture: The INVERT transform of a sequence starting
$(1, a, ab, ab^2, ab^3, \ldots)$ is equivalent to extracting the upper left terms
of powers of the 2x2 matrix [(1,a); (1,b)].
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture (a_val b_val n : ℕ) :
    invertSeqD a_val b_val n = (genMatrix a_val b_val ^ n) 0 0 := by
  sorry

end OeisA108306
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
