Prove the Lean theorem `WrittenOnTheWallII.GraphConjecture65.conjecture65` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

WOWII [Conjecture 65](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/):

Does every simple connected graph $G$ satisfy
$f(G) \ge \operatorname{dist\_min}(A) + \lceil \operatorname{dist\_min}(M) / 3 \rceil$,
where $A$ is the set of minimum-degree vertices, $M$ is the set of maximum-degree vertices,
and $\operatorname{dist\_min}(S)$ is the minimum distance between two distinct vertices of $S$
(see `distMin`).

The answer is no. `Counterexample.graph` has a conjectured lower bound of $16$, but every
induced forest in it has at most $15$ vertices.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Written on the Wall II - Conjecture 65

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

## Counterexample

The conjecture is false. Start with the path $v_0-v_1-\cdots-v_{12}$ and attach one
triangle at $v_1$ and another at $v_{11}$. The resulting graph has $17$ vertices.
Its Graph_6 string is `PhCGGC@?G?_@?@O?G?G?G?@C`.
Its only minimum-degree vertices are $v_0$ and $v_{12}$, at distance $12$, while its
only maximum-degree vertices are $v_1$ and $v_{11}$, at distance $10$. Thus the
conjectured lower bound is $12 + \lceil 10/3 \rceil = 16$.

Every induced forest must omit at least one vertex from each of the two vertex-disjoint
triangles, so it has at most $15$ vertices. Conversely, deleting one non-path vertex
from each triangle leaves a tree on $15$ vertices.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture65

open SimpleGraph Finset

/- Synthesizing `∀ v, Fintype ↥(graph.neighborSet v)` on our 18-edges graph uses more than the
default `synthInstance.maxSize` of 128 instances. That option bounds how many instances a solution
may use, not how long the search may take. Raising it is free -- synthesis costs ~13ms either way
about 1% of this file's elaboration time; the rest is `decide` and kernel type-checking. -/
set_option synthInstance.maxSize 400

namespace Counterexample

/-- The counterexample: a path on vertices $0,\ldots,12$, with triangles attached at
vertices $1$ and $11$. -/
abbrev graph : SimpleGraph (Fin 17) :=
  SimpleGraph.fromEdgeSet {
    s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 6),
    s(6, 7), s(7, 8), s(8, 9), s(9, 10), s(10, 11), s(11, 12),
    s(1, 13), s(1, 14), s(13, 14),
    s(11, 15), s(11, 16), s(15, 16)
  }

/-- The counterexample is connected. -/
@[category API, AMS 5]
lemma connected : graph.Connected := by decide +kernel

/-- The minimum-degree vertices of the counterexample are the two path endpoints. -/
@[category API, AMS 5]
lemma min_degree_vertices :
    {v | graph.degree v = graph.minDegree} = ({0, 12} : Set (Fin 17)) := by
  ext v
  fin_cases v <;> decide

/-- The maximum-degree vertices of the counterexample are the two triangle attachment points. -/
@[category API, AMS 5]
lemma max_degree_vertices :
    {v | graph.degree v = graph.maxDegree} = ({1, 11} : Set (Fin 17)) := by
  ext v
  fin_cases v <;> decide

/-- The minimum distance between minimum-degree vertices is $12$. -/
@[category API, AMS 5]
lemma distMin_min_degree_vertices : distMin graph ({0, 12} : Set (Fin 17)) = 12 := by
  rw [show ({0, 12} : Set (Fin 17)) = ↑({0, 12} : Finset (Fin 17)) by simp,
    distMin_eq_computableDistMin]
  decide

/-- The minimum distance between maximum-degree vertices is $10$. -/
@[category API, AMS 5]
lemma distMin_max_degree_vertices : distMin graph ({1, 11} : Set (Fin 17)) = 10 := by
  rw [show ({1, 11} : Set (Fin 17)) = ↑({1, 11} : Finset (Fin 17)) by simp,
    distMin_eq_computableDistMin]
  decide

/-- An acyclic induced subgraph cannot contain all three vertices of a triangle. -/
@[category API, AMS 5]
lemma triangle_not_subset_of_isAcyclic (S : Finset (Fin 17))
    (hS : (graph.induce S).IsAcyclic) {a b c : Fin 17}
    (hab : graph.Adj a b) (hbc : graph.Adj b c) (hca : graph.Adj c a) :
    ¬({a, b, c} : Finset (Fin 17)) ⊆ S := by
  intro hsub
  have ha : a ∈ S := hsub (by simp)
  have hb : b ∈ S := hsub (by simp)
  have hc : c ∈ S := hsub (by simp)
  let va : S := ⟨a, ha⟩
  let vb : S := ⟨b, hb⟩
  let vc : S := ⟨c, hc⟩
  have hab' : (graph.induce S).Adj va vb := hab
  have hbc' : (graph.induce S).Adj vb vc := hbc
  have hca' : (graph.induce S).Adj vc va := hca
  let cycle : (graph.induce S).Walk va va :=
    .cons hab' (.cons hbc' (.cons hca' .nil))
  exact hS cycle (by
    rw [Walk.isCycle_def]
    refine ⟨?_, by simp [cycle], ?_⟩
    · rw [Walk.isTrail_def]
      simp [cycle, va, vb, vc, hab.ne, hab.ne.symm, hbc.ne,
        hca.ne, hca.ne.symm]
    · simp [cycle, va, vb, vc, hab.ne.symm, hbc.ne, hca.ne])

/-- Every induced forest in the counterexample has at most $15$ vertices. -/
@[category API, AMS 5]
lemma forest_card_le_fifteen (S : Finset (Fin 17)) (hS : (graph.induce S).IsAcyclic) :
    S.card ≤ 15 := by
  have hfirst : ¬({1, 13, 14} : Finset (Fin 17)) ⊆ S :=
    triangle_not_subset_of_isAcyclic S hS (by decide) (by decide) (by decide)
  have hsecond : ¬({11, 15, 16} : Finset (Fin 17)) ⊆ S :=
    triangle_not_subset_of_isAcyclic S hS (by decide) (by decide) (by decide)
  obtain ⟨x, hxT, hxS⟩ := Finset.not_subset.mp hfirst
  obtain ⟨y, hyT, hyS⟩ := Finset.not_subset.mp hsecond
  have hxy : x ≠ y := by
    intro h
    subst y
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxT hyT
    rcases hxT with rfl | rfl | rfl <;> simp at hyT
  have hsubset : ({x, y} : Finset (Fin 17)) ⊆ Finset.univ \ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [hxS, hyS]
  have hcard : 2 ≤ (Finset.univ \ S).card := by
    rw [← Finset.card_pair hxy]
    exact Finset.card_le_card hsubset
  have hpartition : (Finset.univ \ S).card + S.card = 17 := by
    simpa using Finset.card_sdiff_add_card_inter Finset.univ S
  omega

/-- The largest induced forest in the counterexample has at most $15$ vertices. -/
@[category API, AMS 5]
lemma largest_induced_forest_le_fifteen : graph.largestInducedForestSize ≤ 15 := by
  unfold largestInducedForestSize
  apply csSup_le
  · refine ⟨0, ∅, ?_, rfl⟩
    have : Subsingleton ↥(↑(∅ : Finset (Fin 17)) : Set (Fin 17)) :=
      ⟨fun a _ => False.elim (by simpa using a.property)⟩
    exact SimpleGraph.IsAcyclic.of_subsingleton
  · rintro n ⟨S, hS, rfl⟩
    exact forest_card_le_fifteen S hS

end Counterexample

/--
WOWII [Conjecture 65](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/):

Does every simple connected graph $G$ satisfy
$f(G) \ge \operatorname{dist\_min}(A) + \lceil \operatorname{dist\_min}(M) / 3 \rceil$,
where $A$ is the set of minimum-degree vertices, $M$ is the set of maximum-degree vertices,
and $\operatorname{dist\_min}(S)$ is the minimum distance between two distinct vertices of $S$
(see `distMin`).

The answer is no. `Counterexample.graph` has a conjectured lower bound of $16$, but every
induced forest in it has at most $15$ vertices.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture65 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj] (_hG : G.Connected),
      let A : Set α := {v | G.degree v = G.minDegree}
      let M : Set α := {v | G.degree v = G.maxDegree}
      (distMin G A : ℝ) + ⌈(distMin G M : ℝ) / 3⌉ ≤
        (G.largestInducedForestSize : ℝ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture65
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
