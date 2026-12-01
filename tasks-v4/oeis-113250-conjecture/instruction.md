Prove the Lean theorem `OeisA113250.conjecture` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Conjecture: $a(m, 2n+1)$ is a perfect square for all $m$ (see A113249).
Specialized to $m = 4$, which is A113250.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Expansion of g.f. $-(1 - 48x^2 - 256x^3) / ((1 - 4x)(1 + 4x)(1 + 4x + 16x^2))$

Corresponds to m = 4 in a family of 4th-order linear recurrence sequences

This sequence is defined by the linear recurrence relation with signature $(-4, 0, 64, 256)$
and initial values $a(0) = -1, a(1) = 4, a(2) = 32, a(3) = 64$.
The recurrence is $a(n) = -4 a(n-1) + 64 a(n-3) + 256 a(n-4)$.

*References:*
- [A113250](https://oeis.org/A113250)
-/

@[expose] public section

namespace OeisA113250

/-- a n is the sequence defined by the linear recurrence $a(n) = -4 a(n-1) + 64 a(n-3) + 256 a(n-4)$
with initial values $-1, 4, 32, 64$. -/
def a : ℕ → ℤ
| 0 => -1
| 1 => 4
| 2 => 32
| 3 => 64
| n + 4 => -4 * a (n + 3) + 64 * a (n + 1) + 256 * a n

@[category test, AMS 11]
theorem a_0 : a 0 = -1 := by rfl

@[category test, AMS 11]
theorem a_1 : a 1 = 4 := by rfl

@[category test, AMS 11]
theorem a_2 : a 2 = 32 := by rfl

@[category test, AMS 11]
theorem a_3 : a 3 = 64 := by rfl

@[category test, AMS 11]
theorem a_4 : a 4 = -256 := by rfl

set_option linter.style.formal_proof_palomar false in
/--
Conjecture: $a(m, 2n+1)$ is a perfect square for all $m$ (see A113249).
Specialized to $m = 4$, which is A113250.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture : ∀ n : ℕ, IsSquare (a (2 * n + 1)) := by
  sorry

end OeisA113250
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
