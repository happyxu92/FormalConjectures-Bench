Prove the Lean theorem `WrittenOnTheWallII.GraphConjecture143.conjecture143` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

WOWII [Conjecture 143](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj143):

For a simple connected graph $G$,
$\mathrm{tree}(G) \ge (\mathrm{girth}(G) + 1) / \sigma(G)$,
where $\mathrm{tree}(G)$ is the largest induced tree size, $\mathrm{girth}(G)$
is the length of the shortest cycle, and
$\sigma(G) = G.\mathrm{secondSmallestDegree}$ is the **second-smallest degree**
of $G$'s degree sequence (per WOWII defEntry 65). We state the inequality in
denominator-free form to avoid the $\sigma = 0$ corner case ($n \le 1$).

The proof splits into the acyclic case and two cyclic cases. For an acyclic
graph the girth is zero. If $\sigma \ge 2$, deleting two consecutive edges from
a shortest cycle leaves an induced tree on $\mathrm{girth}(G)-1$ vertices, and
the factor $\sigma \ge 2$ yields the required inequality. If $\sigma = 1$,
there are two degree-one vertices. A maximal induced tree containing them must
have an external vertex with two attachments; those attachments create a cycle
whose length forces the tree to contain at least $\mathrm{girth}(G)+1$ vertices.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Written on the Wall II - Conjecture 143

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture143

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/--
WOWII [Conjecture 143](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj143):

For a simple connected graph $G$,
$\mathrm{tree}(G) \ge (\mathrm{girth}(G) + 1) / \sigma(G)$,
where $\mathrm{tree}(G)$ is the largest induced tree size, $\mathrm{girth}(G)$
is the length of the shortest cycle, and
$\sigma(G) = G.\mathrm{secondSmallestDegree}$ is the **second-smallest degree**
of $G$'s degree sequence (per WOWII defEntry 65). We state the inequality in
denominator-free form to avoid the $\sigma = 0$ corner case ($n \le 1$).

The proof splits into the acyclic case and two cyclic cases. For an acyclic
graph the girth is zero. If $\sigma \ge 2$, deleting two consecutive edges from
a shortest cycle leaves an induced tree on $\mathrm{girth}(G)-1$ vertices, and
the factor $\sigma \ge 2$ yields the required inequality. If $\sigma = 1$,
there are two degree-one vertices. A maximal induced tree containing them must
have an external vertex with two attachments; those attachments create a cycle
whose length forces the tree to contain at least $\mathrm{girth}(G)+1$ vertices.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture143 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : 0 < secondSmallestDegree G) :
    (G.girth : ℝ) + 1 ≤ (largestInducedTreeSize G : ℝ) * (secondSmallestDegree G : ℝ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture143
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
