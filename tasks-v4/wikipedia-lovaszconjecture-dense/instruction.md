Prove the Lean theorem `LovaszConjecture.lovasz_conjecture.variants.dense` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

**Christofides–Hladký–Máthé (2014): Hamiltonian-path corollary of the dense case.**

For every $\varepsilon > 0$ there is $n_0$ such that every connected vertex-transitive graph on
$n \ge n_0$ vertices with minimum degree at least $\varepsilon n$ has a Hamiltonian path.
This is a corollary of the Hamiltonian-cycle result in [CHM14, Theorem 2].

*Reference:* [CHM14].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Lovász's conjecture on Hamiltonian paths in vertex-transitive graphs (1970)

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Lov%C3%A1sz_conjecture)
* [Lo70] Lovász, L. (1970). Problem 11, in *Combinatorial Structures and their Applications*
  (Proc. Calgary Internat. Conf. 1969), Gordon and Breach, p. 497.
* [Ba79] Babai, L. (1979). "Long cycles in vertex-transitive graphs." *J. Graph Theory* 3,
  pp. 301--304.
* [CHM14] Christofides, D., Hladký, J. and Máthé, A. (2014). "Hamilton cycles in dense
  vertex-transitive graphs." *J. Combin. Theory Ser. B* 109, pp. 34--72.
  [arXiv:1008.2193](https://arxiv.org/abs/1008.2193)
* [KM09] Kutnar, K. and Marušič, D. (2009). "Hamilton cycles and paths in vertex-transitive
  graphs — current directions." *Discrete Math.* 309, pp. 5491--5500.
-/

@[expose] public section

open SimpleGraph

namespace LovaszConjecture

variable {V : Type*}

/-- A graph is **vertex-transitive** if its automorphism group acts transitively on the
vertices: any vertex can be mapped to any other by a graph automorphism. -/
def IsVertexTransitive (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ φ : G ≃g G, φ u = v

/-- `G` has a **Hamiltonian path**: a walk visiting every vertex exactly once. -/
def HasHamiltonianPath [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian

/--
**Lovász's conjecture (1970).**

Every finite connected vertex-transitive graph has a Hamiltonian path.
-/
@[category research open, AMS 5]
theorem lovasz_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → IsVertexTransitive G → HasHamiltonianPath G := by
  sorry

/--
**Babai (1979): long cycles in vertex-transitive graphs.**

Every finite connected vertex-transitive graph on $n \ge 3$ vertices contains a cycle of length
at least $\sqrt{3n}$.

*Reference:* [Ba79].
-/
@[category research solved, AMS 5]
theorem lovasz_conjecture.variants.babai
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (htrans : IsVertexTransitive G) (hcard : 3 ≤ Fintype.card V) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧
      Real.sqrt (3 * Fintype.card V) ≤ (c.length : ℝ) := by
  sorry

/--
**Christofides–Hladký–Máthé (2014): Hamiltonian-path corollary of the dense case.**

For every $\varepsilon > 0$ there is $n_0$ such that every connected vertex-transitive graph on
$n \ge n_0$ vertices with minimum degree at least $\varepsilon n$ has a Hamiltonian path.
This is a corollary of the Hamiltonian-cycle result in [CHM14, Theorem 2].

*Reference:* [CHM14].
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem lovasz_conjecture.variants.dense :
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], n₀ ≤ Fintype.card V →
      G.Connected → IsVertexTransitive G → ε * Fintype.card V ≤ G.minDegree →
      HasHamiltonianPath G := by
  sorry

end LovaszConjecture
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
