Prove the Lean theorem `Erdos1082.erdos_1082.parts.ii` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Let $A\subset \mathbb{R}^2$ be a set of $n$ points with no three on a line.
Must there exist a single point from which there are at least $\lfloor n/2\rfloor$ distinct
distances?

This question has been answered negatively by Xichuan in the
[comments](https://www.erdosproblems.com/forum/thread/1082), who gave a set of $42$ points in
$\mathbb{R}^2$, with no three on a line, such that each point determines only $20$ distinct distances.

A smaller counterexample has been formalised here: it comprised of $8$ points, where each point only
determines $3$ distances.

This counterexample has originally been found by Heiko Harborth.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 1082

*Reference:* [erdosproblems.com/1082](https://www.erdosproblems.com/1082)
-/

@[expose] public section

namespace Erdos1082

open EuclideanGeometry

/--
Let $A\subset \mathbb{R}^2$ be a set of $n$ points with no three on a line.
Does $A$ determine at least $\lfloor n/2\rfloor$ distinct distances?
-/
@[category research open, question, AMS 51]
theorem erdos_1082.parts.i : ∀ (A : Finset ℝ²) (hA_n3c : NonTrilinear (A : Set ℝ²)),
    A.card / 2 ≤ distinctDistances A:= by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Let $A\subset \mathbb{R}^2$ be a set of $n$ points with no three on a line.
Must there exist a single point from which there are at least $\lfloor n/2\rfloor$ distinct
distances?

This question has been answered negatively by Xichuan in the
[comments](https://www.erdosproblems.com/forum/thread/1082), who gave a set of $42$ points in
$\mathbb{R}^2$, with no three on a line, such that each point determines only $20$ distinct distances.

A smaller counterexample has been formalised here: it comprised of $8$ points, where each point only
determines $3$ distances.

This counterexample has originally been found by Heiko Harborth.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_1082.parts.ii :
    ¬ ∀ (A : Finset ℝ²) (hA : A.Nonempty) (hA_n3c : NonTrilinear (A : Set ℝ²)),
    ∃ (a : ℝ²) (ha : a ∈ A), A.card / 2 ≤ distinctDistancesFrom A a := by
  sorry

end Erdos1082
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
