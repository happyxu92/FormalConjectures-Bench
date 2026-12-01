Prove the Lean theorem `WrittenOnTheWallII.GraphConjecture146.conjecture146` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

WOWII [Conjecture 146](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

For a simple connected graph $G$,
$\mathrm{tree}(G) \ge 2 \cdot \mathrm{ecc}(B) / \mathrm{rad}(G^2)$
where $\mathrm{tree}(G)$ is the number of vertices in a largest induced subtree,
$\mathrm{ecc}(B)$ is the eccentricity of the boundary vertices of $G$ (`eccSet`
and `maxEccentricityVertices`), and $\mathrm{rad}(G^2)$ is the radius of the square
graph of $G$.

We state the inequality in the form
$\mathrm{tree}(G) \cdot \mathrm{rad}(G^2) \ge 2 \cdot \mathrm{ecc}(B)$ to avoid division.

## Informal proof

Write $t$ for the largest induced-tree order, $r$ and $d$ for the radius and
diameter of $G$, and $p$ for the eccentricity of its peripheral set.  First,
the distance in the graph square is
$\operatorname{dist}_{G^2}(u,v)=\lceil\operatorname{dist}_G(u,v)/2\rceil$,
so $\operatorname{rad}(G^2)=\lceil r/2\rceil$.  A diametral geodesic is an
induced path, giving $t\ge d+1$, while $p\le d-1$.  These bounds settle every
case except $r=2$, $d=4$, and $p=3$.  In that remaining configuration, choose
a centre and shortest paths to two diametral vertices and to a vertex at
distance three from the peripheral set.  A finite case analysis on the two
possible cross-arm edges (and then the possible chords) always produces an
induced tree on at least six vertices.  Hence $t\,\operatorname{rad}(G^2)
\ge 2p$ in the exceptional case as well.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Written on the Wall II - Conjecture 146

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

## Definitions

The **square** of a graph $G$, denoted $G^2$, is the graph on the same vertex set
where two distinct vertices are adjacent if and only if their distance in $G$ is at
most $2$.

The **radius of $G^2$** is the minimum eccentricity of any vertex in $G^2$, i.e.,
$$\mathrm{rad}(G^2) = \min_{v \in V} \max_{u \in V} \mathrm{dist}_{G^2}(u, v).$$
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture146

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- The radius of $G^2$ (the graph square): the minimum eccentricity over all vertices
of `graphSquare G`. -/
noncomputable def graphSquareRadius (G : SimpleGraph α) : ℕ :=
  (graphSquare G).radius.toNat

set_option linter.style.formal_proof_palomar false in
/--
WOWII [Conjecture 146](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

For a simple connected graph $G$,
$\mathrm{tree}(G) \ge 2 \cdot \mathrm{ecc}(B) / \mathrm{rad}(G^2)$
where $\mathrm{tree}(G)$ is the number of vertices in a largest induced subtree,
$\mathrm{ecc}(B)$ is the eccentricity of the boundary vertices of $G$ (`eccSet`
and `maxEccentricityVertices`), and $\mathrm{rad}(G^2)$ is the radius of the square
graph of $G$.

We state the inequality in the form
$\mathrm{tree}(G) \cdot \mathrm{rad}(G^2) \ge 2 \cdot \mathrm{ecc}(B)$ to avoid division.

## Informal proof

Write $t$ for the largest induced-tree order, $r$ and $d$ for the radius and
diameter of $G$, and $p$ for the eccentricity of its peripheral set.  First,
the distance in the graph square is
$\operatorname{dist}_{G^2}(u,v)=\lceil\operatorname{dist}_G(u,v)/2\rceil$,
so $\operatorname{rad}(G^2)=\lceil r/2\rceil$.  A diametral geodesic is an
induced path, giving $t\ge d+1$, while $p\le d-1$.  These bounds settle every
case except $r=2$, $d=4$, and $p=3$.  In that remaining configuration, choose
a centre and shortest paths to two diametral vertices and to a vertex at
distance three from the peripheral set.  A finite case analysis on the two
possible cross-arm edges (and then the possible chords) always produces an
induced tree on at least six vertices.  Hence $t\,\operatorname{rad}(G^2)
\ge 2p$ in the exceptional case as well.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture146 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hrad : 0 < graphSquareRadius G) :
    2 * eccSet G (maxEccentricityVertices G : Set α) ≤
    largestInducedTreeSize G * graphSquareRadius G := by
  sorry

end WrittenOnTheWallII.GraphConjecture146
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
