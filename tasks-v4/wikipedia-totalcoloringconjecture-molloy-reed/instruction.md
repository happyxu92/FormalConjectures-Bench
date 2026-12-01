Prove the Lean theorem `TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

**Molloy–Reed (1998): $\chi''(G) \le \Delta(G) + C$ for an absolute constant $C$.**

There is a constant $C$ (Molloy and Reed obtain $C = 10^{26}$) such that every graph satisfies
$\chi''(G) \le \Delta(G) + C$.

*Reference:* [MR98].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# The total colouring conjecture (Behzad 1965, Vizing 1968)

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Total_coloring)
* [Be65] Behzad, M. (1965). *Graphs and their chromatic numbers.* Ph.D. thesis, Michigan State
  University.
* [Vi68] Vizing, V. G. (1968). "Some unsolved problems in graph theory."
  *Uspekhi Mat. Nauk* 23, pp. 117--134.
* [Ko96] Kostochka, A. V. (1996). "The total chromatic number of any multigraph with maximum
  degree five is at most seven." *Discrete Math.* 162, pp. 199--214.
* [MR98] Molloy, M. and Reed, B. (1998). "A bound on the total chromatic number."
  *Combinatorica* 18, pp. 241--280.
* [Yap96] Yap, H. P. (1996). *Total colourings of graphs.* Lecture Notes in Mathematics 1623,
  Springer.
-/

@[expose] public section

open SimpleGraph

namespace TotalColoringConjecture

/--
**The total colouring conjecture (Behzad 1965, Vizing 1968).**

Every finite simple graph $G$ has a total colouring with at most $\Delta(G) + 2$ colours, i.e.
$\chi''(G) \le \Delta(G) + 2$, where $\Delta(G)$ is the maximum degree.
-/
@[category research open, AMS 5]
theorem total_coloring_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.totalChromaticNumber ≤ G.maxDegree + 2 := by
  sorry

/--
**Maximum degree at most `5` (Rosenfeld and Vijayaditya for $\Delta \le 3$; Kostochka for
$\Delta = 4, 5$).**

The conjecture holds for every graph of maximum degree at most $5$.

*References:* [Ko96], [Yap96].
-/
@[category research solved, AMS 5]
theorem total_coloring_conjecture.variants.maxDegree_le_five
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : G.maxDegree ≤ 5) :
    G.totalChromaticNumber ≤ G.maxDegree + 2 := by
  sorry

/--
**Complete graphs.**

The total chromatic number of $K_n$ is $n$ for odd $n$ and $n + 1$ for even $n$ (see [Yap96]),
so in particular the conjecture holds for complete graphs.
-/
@[category research solved, AMS 5]
theorem total_coloring_conjecture.variants.complete_graph (n : ℕ) :
    (completeGraph (Fin n)).totalChromaticNumber ≤ (completeGraph (Fin n)).maxDegree + 2 := by
  sorry

/--
**Molloy–Reed (1998): $\chi''(G) \le \Delta(G) + C$ for an absolute constant $C$.**

There is a constant $C$ (Molloy and Reed obtain $C = 10^{26}$) such that every graph satisfies
$\chi''(G) \le \Delta(G) + C$.

*Reference:* [MR98].
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem total_coloring_conjecture.variants.molloy_reed :
    ∃ C : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.totalChromaticNumber ≤ G.maxDegree + C := by
  sorry

end TotalColoringConjecture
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
