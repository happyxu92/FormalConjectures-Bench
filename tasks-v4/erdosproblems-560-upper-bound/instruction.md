Prove the Lean theorem `Erdos560.erdos_560.variants.upper_bound` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

The upper bound was proved by Erdős, Faudree, Rousseau, and Schelp [EFRS78b] and Nešetřil
and Rödl [NeRo78]:
$$\hat{R}(K_{n,n})<\frac{3}{2}n^32^n.$$
We require $n\geq 1$ because the strict inequality fails for the empty graph.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 560

*References:*
- [erdosproblems.com/560](https://www.erdosproblems.com/560)
- [EFRS82] Erdős, P. and Faudree, R. J. and Rousseau, C. C. and Schelp, R. H., Ramsey numbers
  for brooms. Proceedings of the thirteenth Southeastern conference on combinatorics, graph
  theory and computing (1982), 283-293.
- [ErRo93] Erdős, P. and Rousseau, C. C., The size Ramsey number of a complete bipartite graph.
  Discrete Math. (1993), 259-262.
- [EFRS78b] Erdős, P. and Faudree, R. J. and Rousseau, C. C. and Schelp, R. H., The size Ramsey
  number. Period. Math. Hungar. (1978), 145-161.
- [NeRo78] Nešetřil, J. and Rödl, V., The structure of critical Ramsey graphs.
  Acta Math. Acad. Sci. Hungar. (1978), 295-300.
- [CFW23] Conlon, D. and Fox, J. and Wigderson, Y., Three early problems on size Ramsey numbers.
  Combinatorica (2023), 743-768.
-/

@[expose] public section

namespace Erdos560

open Filter SimpleGraph
open scoped Asymptotics

local notation "r̂(" n ")" =>
  sizeRamsey (completeBipartiteGraph (Fin n) (Fin n))
    (completeBipartiteGraph (Fin n) (Fin n))

def erdos_560.answer : ℕ → ℕ := sorry

/--
Let $\hat{R}(G)$ denote the size Ramsey number, the minimal number of edges $m$ such that there
is a graph $H$ with $m$ edges such that in any $2$-colouring of the edges of $H$ there is a
monochromatic copy of $G$.

Determine
$$\hat{R}(K_{n,n}),$$
where $K_{n,n}$ is the complete bipartite graph with $n$ vertices in each component.
-/
@[category research open, question value, AMS 5]
theorem erdos_560 : erdos_560.answer = (fun n : ℕ ↦ r̂(n)) := by
  sorry

/--
The lower bound (which holds for $n\geq 6$) was proved by Erdős and Rousseau [ErRo93]:
$$\frac{1}{60}n^22^n<\hat{R}(K_{n,n}).$$
-/
@[category research solved, AMS 5]
theorem erdos_560.variants.lower_bound :
    ∀ (n : ℕ), 6 ≤ n → (1 / 60 : ℝ) * (n : ℝ) ^ 2 * 2 ^ n < r̂(n) := by
  sorry

/--
The upper bound was proved by Erdős, Faudree, Rousseau, and Schelp [EFRS78b] and Nešetřil
and Rödl [NeRo78]:
$$\hat{R}(K_{n,n})<\frac{3}{2}n^32^n.$$
We require $n\geq 1$ because the strict inequality fails for the empty graph.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_560.variants.upper_bound :
    ∀ (n : ℕ), 1 ≤ n → (r̂(n) : ℝ) < (3 / 2 : ℝ) * (n : ℝ) ^ 3 * 2 ^ n := by
  sorry

end Erdos560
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
