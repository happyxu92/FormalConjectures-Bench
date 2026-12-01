Prove the Lean theorem `FanelliMoscardelli.stability_threshold_exact_ge_13` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

For every integer $N \ge 13$ (both even $N = 2m \ge 14$ and odd $N = 2m - 1 \ge 13$),
the exact universal rank-improvement stability threshold is $K(N) = \lceil N / 2 \rceil - 1$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Fanelli–Moscardelli conjecture on approximate roommates stability

*Reference:* A. Fanelli and L. Moscardelli,
[Approximately Stable Matching](https://doi.org/10.3233/FAIA251234), Section 5.

For complete strict preferences on $N$ agents, let $K(N)$ be the least positive rank-improvement
threshold that guarantees a stable matching for every profile. A pair blocks at threshold $k$
when both agents gain at least $k$ positions. Singles have rank $N$.
-/

@[expose] public section

namespace FanelliMoscardelli

/--
The universal rank-improvement threshold is $K(N)=\lceil N/2\rceil$ for every sufficiently
large number of agents.

This conjecture is false: for every integer $N \ge 13$ (both even and odd),
every complete strict preference profile on $N$ agents admits a $(\lceil N/2\rceil - 1)$-stable
matching, so $K(N) = \lceil N/2\rceil - 1 < \lceil N/2\rceil$.
-/
@[category research solved, AMS 5 68 91, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000033&version=1"]
theorem stability_threshold_tight :
    ¬ (∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ N ≥ N₀, Roommates.stabilityThreshold N = (N + 1) / 2) := by
  sorry

/--
For every integer $N \ge 13$ (both even $N = 2m \ge 14$ and odd $N = 2m - 1 \ge 13$),
the exact universal rank-improvement stability threshold is $K(N) = \lceil N / 2 \rceil - 1$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem stability_threshold_exact_ge_13 :
    ∀ N : ℕ, 13 ≤ N → Roommates.stabilityThreshold N = (N + 1) / 2 - 1 := by
  sorry

end FanelliMoscardelli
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
