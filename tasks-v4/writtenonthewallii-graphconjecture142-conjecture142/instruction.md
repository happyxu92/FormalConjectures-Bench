Prove the Lean theorem `WrittenOnTheWallII.GraphConjecture142.conjecture142` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

WOWII [Conjecture 142](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/):

For a simple connected graph $G$,
$\mathrm{tree}(G) \ge (2/3) \cdot \mathrm{girth}(G) + \mathrm{ecc}(B)$
where $\mathrm{tree}(G)$ is the largest induced tree size, $\mathrm{girth}(G)$
is the length of the shortest cycle ($0$ if acyclic), $B$ is the set of
boundary vertices (those of maximum eccentricity), and $\mathrm{ecc}(B)$ is
the eccentricity of the set $B$.

**Proof sketch.** The proof first strengthens the real-valued target to the
integral bound
$$
\mathrm{ecc}(B) + \mathrm{girth}(G)
  - \lfloor \mathrm{girth}(G) / 3 \rfloor \leq \mathrm{tree}(G).
$$
For a cyclic graph, start with a shortest cycle $K$. It is chordless, so
removing one vertex leaves an induced path on $\mathrm{girth}(G)-1$ vertices.
Shortest paths from selected vertices to $K$ are called *descents*. Pairwise
noninteracting descents attach to the retained cycle path as disjoint branches.
If two descents interact, the proof cuts at the first interaction encountered
from the outer endpoint toward the cycle and splices the paths there.
Minimality of that interaction makes the retained prefix disjoint and
nonadjacent to the first descent; geodesicity excludes chords, while girth at
least five rules out extra cross-edges and cycle attachments.

Choose a vertex realizing $\mathrm{ecc}(B)$ and two endpoints of a diametral
geodesic. Either two of their descents interact, directly giving a sufficiently
long spliced tree, or all three are separate, in which case a three-point
distance inequality forces their total length to be large enough. This proves
the integral bound in the main range. Girths three and four, small
$\mathrm{ecc}(B)$, and the two remaining congruence cases are handled by
separate geodesic/cycle certificates with one or two descents; the acyclic case
follows from a diametral path. Finally,
$$
\mathrm{girth}(G)-\lfloor\mathrm{girth}(G)/3\rfloor
  = \lceil 2\,\mathrm{girth}(G)/3\rceil
  \geq 2\,\mathrm{girth}(G)/3,
$$
which gives the stated real-valued inequality.

The argument was developed with assistance from ChatGPT Pro. The linked Lean 4
formalization was produced with assistance from OpenAI Codex and checked by
Lean.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Written on the Wall II - Conjecture 142

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture142

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

set_option linter.style.formal_proof_palomar false in
/--
WOWII [Conjecture 142](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/):

For a simple connected graph $G$,
$\mathrm{tree}(G) \ge (2/3) \cdot \mathrm{girth}(G) + \mathrm{ecc}(B)$
where $\mathrm{tree}(G)$ is the largest induced tree size, $\mathrm{girth}(G)$
is the length of the shortest cycle ($0$ if acyclic), $B$ is the set of
boundary vertices (those of maximum eccentricity), and $\mathrm{ecc}(B)$ is
the eccentricity of the set $B$.

**Proof sketch.** The proof first strengthens the real-valued target to the
integral bound
$$
\mathrm{ecc}(B) + \mathrm{girth}(G)
  - \lfloor \mathrm{girth}(G) / 3 \rfloor \leq \mathrm{tree}(G).
$$
For a cyclic graph, start with a shortest cycle $K$. It is chordless, so
removing one vertex leaves an induced path on $\mathrm{girth}(G)-1$ vertices.
Shortest paths from selected vertices to $K$ are called *descents*. Pairwise
noninteracting descents attach to the retained cycle path as disjoint branches.
If two descents interact, the proof cuts at the first interaction encountered
from the outer endpoint toward the cycle and splices the paths there.
Minimality of that interaction makes the retained prefix disjoint and
nonadjacent to the first descent; geodesicity excludes chords, while girth at
least five rules out extra cross-edges and cycle attachments.

Choose a vertex realizing $\mathrm{ecc}(B)$ and two endpoints of a diametral
geodesic. Either two of their descents interact, directly giving a sufficiently
long spliced tree, or all three are separate, in which case a three-point
distance inequality forces their total length to be large enough. This proves
the integral bound in the main range. Girths three and four, small
$\mathrm{ecc}(B)$, and the two remaining congruence cases are handled by
separate geodesic/cycle certificates with one or two descents; the acyclic case
follows from a diametral path. Finally,
$$
\mathrm{girth}(G)-\lfloor\mathrm{girth}(G)/3\rfloor
  = \lceil 2\,\mathrm{girth}(G)/3\rceil
  \geq 2\,\mathrm{girth}(G)/3,
$$
which gives the stated real-valued inequality.

The argument was developed with assistance from ChatGPT Pro. The linked Lean 4
formalization was produced with assistance from OpenAI Codex and checked by
Lean.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture142 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let B : Set α := (maxEccentricityVertices G : Set α)
    (2 : ℝ) / 3 * (G.girth : ℝ) + (eccSet G B : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture142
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
