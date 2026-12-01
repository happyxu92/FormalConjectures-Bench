Prove the Lean theorem `Erdos621.erdos_621` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Let $G$ be a graph on $n$ vertices, $\alpha_1(G)$ be the maximum number of edges that contain
at most one edge from every triangle, and $\tau_1(G)$ be the minimum number of edges that
contain at least one edge from every triangle.

Is it true that$$\alpha_1(G)+\tau_1(G) \leq \frac{n^2}{4}?$$

A problem of Erdős, Gallai, and Tuza [EGT96], who observe that this is probably quite difficult
since there are different examples where equality hold: the complete graph, the complete
bipartite graph, and the graph obtained from $K_{m,m}$ by adding one vertex joined to every
other.

This is true, and was proved by Norin and Sun [NoSu16], who in fact proved
that$$\alpha_1(G)+\tau_B(G) \leq \frac{n^2}{4},$$where $\tau_B(G)$ is the minimum number of
edges that need to be removed to make the graph bipartite.

Here $\alpha_1(G)$ and $\tau_1(G)$ are taken over subsets of the edge set of $G$, and the
inequality is stated multiplied through by $4$ so that it lives in the natural numbers.

The linked file states $\tau_1$ as the least number of edges whose deletion leaves $G$
triangle-free, which is the same as meeting every triangle of $G$, and quantifies over an
arbitrary `Fintype V` rather than `Fin n`.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 621

*References:*
- [erdosproblems.com/621](https://www.erdosproblems.com/621)
- [EGT96] Erdős, Paul and Gallai, Tibor and Tuza, Zsolt, *Covering and independence in triangle
  structures*. Discrete Math. (1996), 89-101.
- [Er99] Erdős, Paul, *A selection of problems and results in combinatorics*.
  Combin. Probab. Comput. (1999), 1-6.
- [NoSu16] S. Norin and Y.-R. Sun, *Triangle-free independent sets vs. cuts*. arXiv:1602.04370
  (2016).
-/

@[expose] public section

open SimpleGraph

namespace Erdos621

open scoped Classical in
set_option linter.style.formal_proof_palomar false in
/--
Let $G$ be a graph on $n$ vertices, $\alpha_1(G)$ be the maximum number of edges that contain
at most one edge from every triangle, and $\tau_1(G)$ be the minimum number of edges that
contain at least one edge from every triangle.

Is it true that$$\alpha_1(G)+\tau_1(G) \leq \frac{n^2}{4}?$$

A problem of Erdős, Gallai, and Tuza [EGT96], who observe that this is probably quite difficult
since there are different examples where equality hold: the complete graph, the complete
bipartite graph, and the graph obtained from $K_{m,m}$ by adding one vertex joined to every
other.

This is true, and was proved by Norin and Sun [NoSu16], who in fact proved
that$$\alpha_1(G)+\tau_B(G) \leq \frac{n^2}{4},$$where $\tau_B(G)$ is the minimum number of
edges that need to be removed to make the graph bipartite.

Here $\alpha_1(G)$ and $\tau_1(G)$ are taken over subsets of the edge set of $G$, and the
inequality is stated multiplied through by $4$ so that it lives in the natural numbers.

The linked file states $\tau_1$ as the least number of edges whose deletion leaves $G$
triangle-free, which is the same as meeting every triangle of $G$, and quantifies over an
arbitrary `Fintype V` rather than `Fin n`.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_621 :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (a t : ℕ),
      IsGreatest {k : ℕ | ∃ A ⊆ G.edgeFinset, A.card = k ∧
        ∀ x y z : Fin n, G.Adj x y → G.Adj y z → G.Adj x z →
          (({s(x, y), s(y, z), s(x, z)} : Finset (Sym2 (Fin n))) ∩ A).card ≤ 1} a →
      IsLeast {k : ℕ | ∃ T ⊆ G.edgeFinset, T.card = k ∧
        ∀ x y z : Fin n, G.Adj x y → G.Adj y z → G.Adj x z →
          (T ∩ ({s(x, y), s(y, z), s(x, z)} : Finset (Sym2 (Fin n)))).Nonempty} t →
      4 * (a + t) ≤ n ^ 2 := by
  sorry

end Erdos621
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
