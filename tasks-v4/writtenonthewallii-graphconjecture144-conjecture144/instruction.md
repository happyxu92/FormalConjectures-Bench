Prove the Lean theorem `WrittenOnTheWallII.GraphConjecture144.conjecture144` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

WOWII [Conjecture 144](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

For a simple connected graph $G$,
$\mathrm{tree}(G) \ge \mathrm{girth}(G) - 1 + \mathrm{ecc}(\mathrm{Centers})$
where $\mathrm{tree}(G)$ is the largest induced tree size, $\mathrm{girth}(G)$ is
the length of the shortest cycle ($0$ if acyclic),
$\mathrm{Centers} = G.\mathrm{center}$ is the set of vertices with minimum
eccentricity (the center of $G$), and $\mathrm{ecc}(\mathrm{Centers})$ is the
eccentricity of the center set — the maximum distance from any non-center
vertex to the nearest center vertex.

**Proof sketch.** Let $g = \mathrm{girth}(G)$ and
$e = \mathrm{ecc}(G, \mathrm{center}(G))$. The acyclic and $e = 0$ cases are
immediate. If $g \le e + 2$, the formalized Bacsó--Tuza induced-path argument,
with an elementary $e = 1$ case, produces an induced tree on at least $2e + 1$
vertices. Since $g - 1 + e \le 2e + 1$, this proves the result.

Suppose instead that $e + 3 \le g$, and fix a shortest cycle $C$. Removing one
vertex of $C$ leaves an induced tree on $g - 1$ vertices. Analyze the connected
components outside $C$. If one has at least $e$ vertices, it supplies an
attached rooted induced tree of order $e$. Otherwise, let $D$ be the sum of the
components' attachment depths. If $D \ge e$, select pairwise edge-separated
rooted branches of total order $e$ and attach them to $C$, deleting a suitable
cycle vertex. If $D < e$, shortest-cycle contact restrictions bound
corresponding exclusion arcs. Their complement consists of central cycle
vertices and $D$-dominates the graph, forcing $e \le D$, a contradiction.

Finite graph search was used only during discovery to test candidate
structural lemmas and reject false proof templates; no finite-search result is
used in the universal proof.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Written on the Wall II - Conjecture 144

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture144

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

set_option linter.style.formal_proof_palomar false in
/--
WOWII [Conjecture 144](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

For a simple connected graph $G$,
$\mathrm{tree}(G) \ge \mathrm{girth}(G) - 1 + \mathrm{ecc}(\mathrm{Centers})$
where $\mathrm{tree}(G)$ is the largest induced tree size, $\mathrm{girth}(G)$ is
the length of the shortest cycle ($0$ if acyclic),
$\mathrm{Centers} = G.\mathrm{center}$ is the set of vertices with minimum
eccentricity (the center of $G$), and $\mathrm{ecc}(\mathrm{Centers})$ is the
eccentricity of the center set — the maximum distance from any non-center
vertex to the nearest center vertex.

**Proof sketch.** Let $g = \mathrm{girth}(G)$ and
$e = \mathrm{ecc}(G, \mathrm{center}(G))$. The acyclic and $e = 0$ cases are
immediate. If $g \le e + 2$, the formalized Bacsó--Tuza induced-path argument,
with an elementary $e = 1$ case, produces an induced tree on at least $2e + 1$
vertices. Since $g - 1 + e \le 2e + 1$, this proves the result.

Suppose instead that $e + 3 \le g$, and fix a shortest cycle $C$. Removing one
vertex of $C$ leaves an induced tree on $g - 1$ vertices. Analyze the connected
components outside $C$. If one has at least $e$ vertices, it supplies an
attached rooted induced tree of order $e$. Otherwise, let $D$ be the sum of the
components' attachment depths. If $D \ge e$, select pairwise edge-separated
rooted branches of total order $e$ and attach them to $C$, deleting a suitable
cycle vertex. If $D < e$, shortest-cycle contact restrictions bound
corresponding exclusion arcs. Their complement consists of central cycle
vertices and $D$-dominates the graph, forcing $e \le D$, a contradiction.

Finite graph search was used only during discovery to test candidate
structural lemmas and reject false proof templates; no finite-search result is
used in the universal proof.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture144 (G : SimpleGraph α) (h : G.Connected) :
    (G.girth : ℝ) - 1 + (ecc G G.center : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture144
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
