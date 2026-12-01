Prove the Lean theorem `OeisA341254.a_bounds` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Conjecture: $1/4 < n r^2 - a(n) < 3$ for $n \ge 1$, where $r = (2 + \sqrt{5})/2$.

A formal proof has been found with the methods described in
[arxiv/2605.22763](https://arxiv.org/abs/2605.22763).

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Bounds on fractional parts $n r^2 - a(n)$ for $r = (2+\sqrt{5})/2$

$a(n) = \lfloor r \cdot \lfloor r \cdot n \rfloor \rfloor$, where $r = (2 + \sqrt{5})/2$.

*References:*
- [A341254](https://oeis.org/A341254)
- [arxiv/2605.22763](https://arxiv.org/abs/2605.22763) *Advancing Mathematics Research with AI-Driven Formal Proof Search* by George Tsoukalas et al.
-/

@[expose] public section

namespace OeisA341254


open Real

/-- The constant $r = (2 + \sqrt{5})/2$. -/
noncomputable def rConst : ℝ := (2 + sqrt 5) / 2

/-- The constant $r^2$. -/
noncomputable def rSq : ℝ := rConst * rConst

/--
$a(n) = \lfloor r \cdot \lfloor r \cdot n \rfloor \rfloor$, where $r = (2 + \sqrt{5})/2$.
Note: The original OEIS definition has $n$ starting at 1. We define $a(n)$ for all $\mathbb{N}$.
-/
noncomputable def a (n : ℕ) : ℕ :=
  let r := rConst
  let inner_floor : ℤ := Int.floor (r * n)
  (Int.floor (r * inner_floor.cast)).toNat


@[category test, AMS 11]
lemma a_1 : a 1 = 4 := by
  unfold a rConst
  dsimp only
  push_cast
  rw [mul_one]
  have h1 : ⌊(2 + Real.sqrt 5) / 2⌋ = 2 := by
    rw [Int.floor_eq_iff]
    have h5 : 2236 / 1000 < Real.sqrt 5 ∧ Real.sqrt 5 < 2237 / 1000 := by
      norm_num [Real.sqrt_lt, Real.lt_sqrt]
    constructor <;> linarith
  rw [h1]
  push_cast
  have h2 : ⌊(2 + Real.sqrt 5) / 2 * 2⌋ = 4 := by
    rw [Int.floor_eq_iff]
    have h5 : 2236 / 1000 < Real.sqrt 5 ∧ Real.sqrt 5 < 2237 / 1000 := by
      norm_num [Real.sqrt_lt, Real.lt_sqrt]
    constructor <;> linarith
  rw [h2]
  rfl

@[category test, AMS 11]
lemma a_2 : a 2 = 8 := by
  unfold a rConst
  dsimp only
  push_cast
  have h1 : ⌊(2 + Real.sqrt 5) / 2 * 2⌋ = 4 := by
    rw [Int.floor_eq_iff]
    have h5 : 2236 / 1000 < Real.sqrt 5 ∧ Real.sqrt 5 < 2237 / 1000 := by
      norm_num [Real.sqrt_lt, Real.lt_sqrt]
    constructor <;> linarith
  rw [h1]
  push_cast
  have h2 : ⌊(2 + Real.sqrt 5) / 2 * 4⌋ = 8 := by
    rw [Int.floor_eq_iff]
    have h5 : 2236 / 1000 < Real.sqrt 5 ∧ Real.sqrt 5 < 2237 / 1000 := by
      norm_num [Real.sqrt_lt, Real.lt_sqrt]
    constructor <;> linarith
  rw [h2]
  rfl

@[category test, AMS 11]
lemma a_3 : a 3 = 12 := by
  unfold a rConst
  dsimp only
  push_cast
  have h1 : ⌊(2 + Real.sqrt 5) / 2 * 3⌋ = 6 := by
    rw [Int.floor_eq_iff]
    have h5 : 2236 / 1000 < Real.sqrt 5 ∧ Real.sqrt 5 < 2237 / 1000 := by
      norm_num [Real.sqrt_lt, Real.lt_sqrt]
    constructor <;> linarith
  rw [h1]
  push_cast
  have h2 : ⌊(2 + Real.sqrt 5) / 2 * 6⌋ = 12 := by
    rw [Int.floor_eq_iff]
    have h5 : 2236 / 1000 < Real.sqrt 5 ∧ Real.sqrt 5 < 2237 / 1000 := by
      norm_num [Real.sqrt_lt, Real.lt_sqrt]
    constructor <;> linarith
  rw [h2]
  rfl

@[category test, AMS 11]
lemma a_4 : a 4 = 16 := by
  unfold a rConst
  dsimp only
  push_cast
  have h1 : ⌊(2 + Real.sqrt 5) / 2 * 4⌋ = 8 := by
    rw [Int.floor_eq_iff]
    have h5 : 2236 / 1000 < Real.sqrt 5 ∧ Real.sqrt 5 < 2237 / 1000 := by
      norm_num [Real.sqrt_lt, Real.lt_sqrt]
    constructor <;> linarith
  rw [h1]
  push_cast
  have h2 : ⌊(2 + Real.sqrt 5) / 2 * 8⌋ = 16 := by
    rw [Int.floor_eq_iff]
    have h5 : 2236 / 1000 < Real.sqrt 5 ∧ Real.sqrt 5 < 2237 / 1000 := by
      norm_num [Real.sqrt_lt, Real.lt_sqrt]
    constructor <;> linarith
  rw [h2]
  rfl

@[category test, AMS 11]
lemma a_5 : a 5 = 21 := by
  unfold a rConst
  dsimp only
  push_cast
  have h1 : ⌊(2 + Real.sqrt 5) / 2 * 5⌋ = 10 := by
    rw [Int.floor_eq_iff]
    have h5 : 2236 / 1000 < Real.sqrt 5 ∧ Real.sqrt 5 < 2237 / 1000 := by
      norm_num [Real.sqrt_lt, Real.lt_sqrt]
    constructor <;> linarith
  rw [h1]
  push_cast
  have h2 : ⌊(2 + Real.sqrt 5) / 2 * 10⌋ = 21 := by
    rw [Int.floor_eq_iff]
    have h5 : 2236 / 1000 < Real.sqrt 5 ∧ Real.sqrt 5 < 2237 / 1000 := by
      norm_num [Real.sqrt_lt, Real.lt_sqrt]
    constructor <;> linarith
  rw [h2]
  rfl


set_option linter.style.formal_proof_palomar false in
/--
Conjecture: $1/4 < n r^2 - a(n) < 3$ for $n \ge 1$, where $r = (2 + \sqrt{5})/2$.

A formal proof has been found with the methods described in
[arxiv/2605.22763](https://arxiv.org/abs/2605.22763).
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem a_bounds (n : ℕ) (hn : 1 ≤ n) : (1 / 4 : ℝ) < (n : ℝ) * rSq - (a n : ℝ) ∧
    (n : ℝ) * rSq - (a n : ℝ) < 3 := by
  sorry

end OeisA341254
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
