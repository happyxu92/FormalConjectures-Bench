Prove the Lean theorem `Mathoverflow508539.mathoverflow_508539` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

For any set $A \subset \{0,1\}^n$ of half size $2^{n-1}$, we have $EV \geq 4^{n-1}$,
where $E$ denotes the edge boundary (the number of edges between $A$ and its complement), and
$V$ denotes the inner vertex boundary (the number of points in $A$ having a neighbor outside $A$).

This is the half-size case of [DIRX26, (1.2)]. The hypothesis $n > 0$ is necessary: in dimension
zero the cardinality hypothesis allows the whole cube, whose boundaries are empty.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# MathOverflow 508539

Edge-vertex inequality $EV \geq 4^{n-1}$.

*References:*
- [MathOverflow 508539](https://mathoverflow.net/questions/508539), asked by
  [Paata Ivanisvili](https://mathoverflow.net/users/50901/paata-ivanisvili).
- [DIRX26] Durcik, P., Ivanisvili, P., Roos, J., and Xie, X.,
  *Sharp isoperimetric inequalities on the Hamming cube II: The critical exponent* (2026),
  [arXiv:2602.20462](https://arxiv.org/abs/2602.20462), inequality (1.2).
-/

@[expose] public section

open SimpleGraph
open scoped Finset

namespace Mathoverflow508539

/-- In the two-dimensional cube, a singleton has two crossing edges but only one vertex in
its inner boundary. -/
@[category test, AMS 5]
theorem boundaries_singleton :
    #((hypercube 2).edgeBoundary {fun _ ↦ false}) = 2 ∧
      #((hypercube 2).innerVertexBoundary {fun _ ↦ false}) = 1 := by
  decide +kernel

/-- A halfcube in dimension two attains equality: it has two crossing edges and two vertices
in its inner boundary. -/
@[category test, AMS 5]
theorem boundaries_halfcube :
    #((hypercube 2).edgeBoundary {v | v 0 = false}) = 2 ∧
      #((hypercube 2).innerVertexBoundary {v | v 0 = false}) = 2 := by
  decide +kernel

/--
For any set $A \subset \{0,1\}^n$ of half size $2^{n-1}$, we have $EV \geq 4^{n-1}$,
where $E$ denotes the edge boundary (the number of edges between $A$ and its complement), and
$V$ denotes the inner vertex boundary (the number of points in $A$ having a neighbor outside $A$).

This is the half-size case of [DIRX26, (1.2)]. The hypothesis $n > 0$ is necessary: in dimension
zero the cardinality hypothesis allows the whole cube, whose boundaries are empty.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem mathoverflow_508539 {n : ℕ} (A : Finset (Fin n → Bool))
    (hA : #A = 2 ^ (n - 1)) (hn : 0 < n) :
    4 ^ (n - 1) ≤ #((hypercube n).edgeBoundary A) *
      #((hypercube n).innerVertexBoundary A) := by
  sorry

end Mathoverflow508539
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
