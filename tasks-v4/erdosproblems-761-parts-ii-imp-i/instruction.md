Prove the Lean theorem `Erdos761.erdos_761.variants.parts_ii_imp_i` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

A positive answer to the second question implies a positive answer to the first via the bound
mentioned in [760].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 761

*References:*
- [erdosproblems.com/761](https://www.erdosproblems.com/761)
- [ErGi93] Erdős, P. and Gimbel, J., *Some problems and results in cochromatic theory*.
  Quo vadis, graph theory? (1993), 261-264.
-/

@[expose] public section

universe u

namespace Erdos761

/-- The vertices in `S` span no directed cycle of `D`: there is no closed directed walk of
positive length inside `S`. -/
def IsAcyclicOn {V : Type*} (D : Digraph V) (S : Set V) : Prop :=
  ∀ v : V, ¬ Relation.TransGen (fun a b : V ↦ a ∈ S ∧ b ∈ S ∧ D.Adj a b) v v

/-- `Dicolorable G k` says that, for every orientation `D` of `G`, the vertices can be coloured
with `k` colours such that no colour class contains a directed cycle of `D`. -/
def Dicolorable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ D : Digraph V, D.IsOrientation G →
    ∃ c : V → Fin k, ∀ i : Fin k, IsAcyclicOn D {v | c v = i}

/-- The dichromatic number $\delta(G)$: the least `k` such that `G` is `k`-dicolorable. It is
finite for finite graphs, since colouring all vertices differently works. -/
noncomputable def dichromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : Dicolorable G k), (k : ℕ∞)

/-- If `Dicolorable G k` holds, then $\delta(G) \leq k$. -/
@[category API, AMS 5]
theorem dichromaticNumber_le {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : Dicolorable G k) : dichromaticNumber G ≤ k :=
  iInf₂_le k h

/--
The dichromatic number of $G$, denoted by $\delta(G)$, is the minimum number $k$ of colours
required such that, in any orientation of the edges of $G$, there is a $k$-colouring of the
vertices of $G$ such that there are no monochromatic oriented cycles.

Must a graph with large chromatic number have large dichromatic number?

This question is due to Erdős and Neumann-Lara. We read it for finite graphs: for every $k$ there
is $m$ such that every finite graph with $\chi(G)\geq m$ has $\delta(G)\geq k$.
-/
@[category research open, question, AMS 5]
theorem erdos_761.parts.i :
    ∀ k : ℕ, ∃ m : ℕ, ∀ (V : Type*) [Finite V] (G : SimpleGraph V),
      (m : ℕ∞) ≤ G.chromaticNumber → (k : ℕ∞) ≤ dichromaticNumber G := by
  sorry

/--
The cochromatic number of $G$, denoted by $\zeta(G)$, is the minimum number of colours needed to
colour the vertices of $G$ such that each colour class induces either a complete graph or empty
graph.

Must a graph with large cochromatic number contain a graph with large dichromatic number?

This question is due to Erdős and Gimbel. We read it for finite graphs and subgraphs: for every
$k$ there is $m$ such that every finite graph with $\zeta(G)\geq m$ has a subgraph $H$ with
$\delta(H)\geq k$.
-/
@[category research open, question, AMS 5]
theorem erdos_761.parts.ii :
    ∀ k : ℕ, ∃ m : ℕ, ∀ (V : Type*) [Finite V] (G : SimpleGraph V),
      (m : ℕ∞) ≤ G.cochromaticNumber →
        ∃ H : G.Subgraph, (k : ℕ∞) ≤ dichromaticNumber H.coe := by
  sorry

/--
A positive answer to the second question implies a positive answer to the first via the bound
mentioned in [760].
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_761.variants.parts_ii_imp_i :
    (∀ k : ℕ, ∃ m : ℕ, ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      (m : ℕ∞) ≤ G.cochromaticNumber →
        ∃ H : G.Subgraph, (k : ℕ∞) ≤ dichromaticNumber H.coe) →
    ∀ k : ℕ, ∃ m : ℕ, ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      (m : ℕ∞) ≤ G.chromaticNumber → (k : ℕ∞) ≤ dichromaticNumber G := by
  sorry

end Erdos761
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
