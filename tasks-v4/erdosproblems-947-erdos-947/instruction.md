Prove the Lean theorem `Erdos947.erdos_947` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

There is no exact covering system - that is, a finite collection of congruence classes
$a_i\pmod{n_i}$ with distinct $n_i$ such that every integer satisfies exactly one of these
congruence classes.

This is true, and was proved independently by Mirsky and Newman and by Davenport and Rado; the
Mirsky–Newman proof first appeared in [Er50]. See also [Er77c].

A `StrictCoveringSystem ℤ` is a finite family of congruence classes with distinct moduli
$n_i \geq 2$ covering $\mathbb{Z}$; the trivial exact covering system consisting of the single
class $0 \pmod 1$ is therefore excluded.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 947

*References:*
- [erdosproblems.com/947](https://www.erdosproblems.com/947)
- [Er77c] Erdős, Paul, *Problems and results on combinatorial number theory. III*. Number theory
  day (Proc. Conf., Rockefeller Univ., New York, 1976) (1977), 43-72.
- [Er50] Erdős, P., *On integers of the form $2^k+p$ and some related problems*. Summa Brasil.
  Math. (1950), 113-123.
-/

@[expose] public section

open Function

namespace Erdos947

set_option linter.style.formal_proof_palomar false in
/--
There is no exact covering system - that is, a finite collection of congruence classes
$a_i\pmod{n_i}$ with distinct $n_i$ such that every integer satisfies exactly one of these
congruence classes.

This is true, and was proved independently by Mirsky and Newman and by Davenport and Rado; the
Mirsky–Newman proof first appeared in [Er50]. See also [Er77c].

A `StrictCoveringSystem ℤ` is a finite family of congruence classes with distinct moduli
$n_i \geq 2$ covering $\mathbb{Z}$; the trivial exact covering system consisting of the single
class $0 \pmod 1$ is therefore excluded.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_947 : ¬ ∃ c : StrictCoveringSystem ℤ, Pairwise (Disjoint on c.coset) := by
  sorry

end Erdos947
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
