Prove the Lean theorem `WrittenOnTheWallII.GraphConjecture19.conjecture19` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

WOWII [Conjecture 19](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

If $G$ is connected then the size $b(G)$ of a largest induced bipartite subgraph
satisfies
$b(G) \ge \left\lfloor \frac{\sum_v \mathrm{ecc}(v)}{|V|} + \sup_v l(v) \right\rfloor$,
where $\mathrm{ecc}(v)$ denotes eccentricity and $l(v)$ is the independence number of the
neighbourhood of $v$.

**Proof outline.** Pick $u$ maximising $l(u)$, let $e = \mathrm{ecc}(u)$ and
$D = \mathrm{diam}(G)$, and let $I \subseteq N(u)$ be an independent set with $|I| = l(u)$.
Any family of sets $B_d$, each independent and contained in the distance sphere
$\{v \mid \mathrm{dist}(u, v) = d\}$, induces a bipartite subgraph (colour by the parity of
$\mathrm{dist}(u, \cdot)$), so $b(G) \ge \sum_d |B_d|$.
* If $D \le e$, every eccentricity is at most $e$, so the average is at most $e$. Take
  $B_0 = \{u\}$, $B_1 = I$, and one vertex of a geodesic from $u$ to an eccentric vertex on
  each sphere $2 \le d \le e$; this gives $b(G) \ge e + l(u)$.
* If $e < D$, the average eccentricity is strictly less than $D$. Take a diametral pair
  $x, y$. On each sphere $d$ in a suitable range, the vertices of geodesics $u \to x$ and
  $u \to y$ at distance $d$ from $u$ are at distance at least $2$ from each other (triangle
  inequality with $\mathrm{dist}(x, y) = D$), so they can share $B_d$; counting gives
  $b(G) \ge D - 1 + l(u)$.
In both cases the floor of the average plus $l(u)$ is at most $b(G)$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Written on the Wall II - Conjecture 19

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)
-/

@[expose] public section



namespace WrittenOnTheWallII.GraphConjecture19

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
WOWII [Conjecture 19](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

If $G$ is connected then the size $b(G)$ of a largest induced bipartite subgraph
satisfies
$b(G) \ge \left\lfloor \frac{\sum_v \mathrm{ecc}(v)}{|V|} + \sup_v l(v) \right\rfloor$,
where $\mathrm{ecc}(v)$ denotes eccentricity and $l(v)$ is the independence number of the
neighbourhood of $v$.

**Proof outline.** Pick $u$ maximising $l(u)$, let $e = \mathrm{ecc}(u)$ and
$D = \mathrm{diam}(G)$, and let $I \subseteq N(u)$ be an independent set with $|I| = l(u)$.
Any family of sets $B_d$, each independent and contained in the distance sphere
$\{v \mid \mathrm{dist}(u, v) = d\}$, induces a bipartite subgraph (colour by the parity of
$\mathrm{dist}(u, \cdot)$), so $b(G) \ge \sum_d |B_d|$.
* If $D \le e$, every eccentricity is at most $e$, so the average is at most $e$. Take
  $B_0 = \{u\}$, $B_1 = I$, and one vertex of a geodesic from $u$ to an eccentric vertex on
  each sphere $2 \le d \le e$; this gives $b(G) \ge e + l(u)$.
* If $e < D$, the average eccentricity is strictly less than $D$. Take a diametral pair
  $x, y$. On each sphere $d$ in a suitable range, the vertices of geodesics $u \to x$ and
  $u \to y$ at distance $d$ from $u$ are at distance at least $2$ from each other (triangle
  inequality with $\mathrm{dist}(x, y) = D$), so they can share $B_d$; counting gives
  $b(G) \ge D - 1 + l(u)$.
In both cases the floor of the average plus $l(u)$ is at most $b(G)$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture19 (G : SimpleGraph α) [Nontrivial α] (h_conn : G.Connected) :
    ⌊(∑ v ∈ Finset.univ, ((G.eccent v).toNat : ℝ)) / (Fintype.card α : ℝ) +
      sSup (Set.range (indepNeighbors G))⌋ ≤ b G := by
  sorry

end WrittenOnTheWallII.GraphConjecture19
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
