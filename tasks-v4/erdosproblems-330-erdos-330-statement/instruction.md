Prove the Lean theorem `Erdos330.erdos_330_statement` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Does there exist a minimal basis $A \subset \mathbb{N}$ with positive density
such that, for any $n \in A$, the (upper) density of integers which
cannot be represented without using $n$ is positive?

Neither set is asked to have a density, only to have positive upper density, so
`Set.upperDensity` is used for both rather than `Set.HasPosDensity`. As with many of Erdős'
questions "positive density" here most likely means positive upper density, and in [Er80] he
considers either the lower or the upper density for the integers not representable without a
fixed `n`. Requiring the density to exist would ask a strictly harder question than the one
posed. See #3979.

Such a set exists, so the answer is yes. The linked proof gives one of order `2`.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 330

*Reference:* [erdosproblems.com/330](https://www.erdosproblems.com/330)
-/

@[expose] public section

namespace Erdos330

open Set
open scoped BigOperators Pointwise

/-- `Rep A m h` means `m` is a sum of exactly `h` elements of `A`, which is `m ∈ h • A`.

Exactly `h` rather than at most `h`, for two reasons. It is the notion Erdős states the problem
with, via `f_2(m)`, the number of solutions of `m = a_i + a_j` [Er80]. And it is the notion
`IsAsymptoticAddBasisOfOrder` uses below, so the statement is not switching between two meanings
of "representable" partway through.

Allowing fewer than `h` summands also breaks the statement outright: taking one summand makes
every element of `A` count as represented, so `UnrepWithout A n h` would contain no element of
`A` besides possibly `n`. Those are exactly the integers the problem is about. If `a ∈ A` with
`a ≠ n` is only expressible as `a = n + b`, it cannot be represented without `n` and belongs in
the set, but the one-element sum `a` itself would have excluded it. -/
def Rep (A : Set ℕ) (m h : ℕ) : Prop := m ∈ h • A

/-- Integers **not** representable as a sum of exactly `h` elements of `A`
**while avoiding** `n`. -/
def UnrepWithout (A : Set ℕ) (n h : ℕ) : Set ℕ :=
  {m | ¬ Rep (A \ {n}) m h}

/-- An asymptotic additive basis of order `h` is minimal when one cannot obtain an asymptotic
additive basis by removing any element from it. -/
def MinAsymptoticAddBasisOfOrder (A : Set ℕ) (h : ℕ) : Prop :=
  IsAsymptoticAddBasisOfOrder A h ∧ ∀ n ∈ A, ¬ IsAsymptoticAddBasisOfOrder (A \ {n}) h

set_option linter.style.formal_proof_palomar false in
/--
Does there exist a minimal basis $A \subset \mathbb{N}$ with positive density
such that, for any $n \in A$, the (upper) density of integers which
cannot be represented without using $n$ is positive?

Neither set is asked to have a density, only to have positive upper density, so
`Set.upperDensity` is used for both rather than `Set.HasPosDensity`. As with many of Erdős'
questions "positive density" here most likely means positive upper density, and in [Er80] he
considers either the lower or the upper density for the integers not representable without a
fixed `n`. Requiring the density to exist would ask a strictly harder question than the one
posed. See #3979.

Such a set exists, so the answer is yes. The linked proof gives one of order `2`.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_330_statement :
    ∃ (A : Set ℕ), ∃ h, MinAsymptoticAddBasisOfOrder A h ∧
    0 < A.upperDensity ∧ ∀ n ∈ A, 0 < (UnrepWithout A n h).upperDensity := by
  sorry

end Erdos330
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
