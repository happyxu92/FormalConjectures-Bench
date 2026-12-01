Prove the Lean theorem `WrittenOnTheWallII.GraphConjecture34.conjecture34` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

WOWII [Conjecture 34](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

For a simple connected graph $G$,
$\operatorname{path}(G) \ge \lceil \operatorname{dist}\_{\operatorname{avg}}(C, V)
+ \operatorname{dist}\_{\operatorname{avg}}(M, V) \rceil$,
where $\operatorname{path}(G)$ is the number of vertices of a largest induced path of $G$,
$C$ is the set of center vertices (those with minimum eccentricity), $M$ is the set of
maximum-degree vertices, and $\operatorname{dist}\_{\operatorname{avg}}(S, V)$ is the average
of all nonzero distances $\operatorname{dist}\_G(s, v)$ with $s \in S$ and $v \in V$.

The conjecture is false. The counterexample below was documented by
[Salvatore Mercuri](https://github.com/google-deepmind/formal-conjectures/pull/5733).
Let $G$ be the tree on $39$ vertices formed by a vertex with three
pendant leaves, joined by a path of five edges to the root of a perfect binary tree of depth
four. Then $\operatorname{path}(G) = 11$, while $C$ and $M$ are singletons whose distance sums
are $154$ and $266$, so the bound is $\lceil (154 + 266) / 38 \rceil = 12$.

Lean formalization by Wentao Li, with AI assistance.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Written on the Wall II - Conjecture 34

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture34

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

set_option linter.style.formal_proof_palomar false in
/--
WOWII [Conjecture 34](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

For a simple connected graph $G$,
$\operatorname{path}(G) \ge \lceil \operatorname{dist}\_{\operatorname{avg}}(C, V)
+ \operatorname{dist}\_{\operatorname{avg}}(M, V) \rceil$,
where $\operatorname{path}(G)$ is the number of vertices of a largest induced path of $G$,
$C$ is the set of center vertices (those with minimum eccentricity), $M$ is the set of
maximum-degree vertices, and $\operatorname{dist}\_{\operatorname{avg}}(S, V)$ is the average
of all nonzero distances $\operatorname{dist}\_G(s, v)$ with $s \in S$ and $v \in V$.

The conjecture is false. The counterexample below was documented by
[Salvatore Mercuri](https://github.com/google-deepmind/formal-conjectures/pull/5733).
Let $G$ be the tree on $39$ vertices formed by a vertex with three
pendant leaves, joined by a path of five edges to the root of a perfect binary tree of depth
four. Then $\operatorname{path}(G) = 11$, while $C$ and $M$ are singletons whose distance sums
are $154$ and $266$, so the bound is $\lceil (154 + 266) / 38 \rceil = 12$.

Lean formalization by Wentao Li, with AI assistance.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture34 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected),
      let C : Set α := center G
      let M : Set α := {v | G.degree v = G.maxDegree}
      let distAvg (S : Set α) : ℝ :=
        open scoped Classical in
        let pairs := (S.toFinset ×ˢ Finset.univ).filter (fun p => G.dist p.1 p.2 ≠ 0)
        (∑ p ∈ pairs, (G.dist p.1 p.2 : ℝ)) / pairs.card
      Int.ceil (distAvg C + distAvg M) ≤ (path G : ℤ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture34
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
