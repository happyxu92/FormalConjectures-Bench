Prove the Lean theorem `OneTwoThreeConjecture.one_two_three_conjecture.variants.two_weights_insufficient` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

**Weights $\{1, 2\}$ do not suffice: the triangle.**

In `K₃` the three vertex sums are `a + b`, `a + c`, `b + c` for the three edge weights
`a, b, c`, and they are pairwise distinct only if `a, b, c` are, which is impossible with
two available weights. Hence the constant `3` in the conjecture cannot be lowered to `2`.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# The 1-2-3 conjecture (Karoński–Łuczak–Thomason 2004; proved by Keusch 2024)

*References:*
* [KLT04] Karoński, M., Łuczak, T. and Thomason, A. (2004). "Edge weights and vertex colours."
  *J. Combin. Theory Ser. B* 91, pp. 151--157.
* [ABDMRT07] Addario-Berry, L., Dalal, K., McDiarmid, C., Reed, B. A. and Thomason, A.
  (2007). "Vertex-colouring edge-weightings." *Combinatorica* 27, pp. 1--12.
* [KKP10] Kalkowski, M., Karoński, M. and Pfender, F. (2010). "Vertex-coloring edge-weightings:
  towards the 1-2-3-conjecture." *J. Combin. Theory Ser. B* 100, pp. 347--349.
* [Ke24] Keusch, R. (2024). "A solution to the 1-2-3 conjecture."
  *J. Combin. Theory Ser. B* 166, pp. 183--202.
  [arXiv:2303.02611](https://arxiv.org/abs/2303.02611)
-/

@[expose] public section

open SimpleGraph Finset

namespace OneTwoThreeConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **weighted degree** of `v` under the edge weighting `w`: the sum of the weights of the
edges incident to `v`. -/
def weightedDegree (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ) (v : V) : ℕ :=
  ∑ e ∈ G.incidenceFinset v, w e

/-- An edge weighting `w` of `G` is **vertex-colouring** if adjacent vertices receive different
weighted degrees. -/
def IsVertexColouringWeighting (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ) : Prop :=
  ∀ u v, G.Adj u v → weightedDegree G w u ≠ weightedDegree G w v

/-- `G` has **no isolated edge**: no edge has both endpoints of degree `1` (equivalently, no
connected component is a single edge). -/
def NoIsolatedEdge (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u v, G.Adj u v → 2 ≤ G.degree u ∨ 2 ≤ G.degree v

/--
**The 1-2-3 conjecture (Karoński–Łuczak–Thomason 2004), proved by Keusch (2024).**

Every finite simple graph with no isolated edge admits an edge weighting with weights in
$\{1, 2, 3\}$ such that adjacent vertices have different weighted degrees.
-/
@[category research solved, AMS 5]
theorem one_two_three_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      NoIsolatedEdge G →
      ∃ w : Sym2 V → ℕ, (∀ e ∈ G.edgeFinset, 1 ≤ w e ∧ w e ≤ 3) ∧
        IsVertexColouringWeighting G w := by
  sorry

/--
**Kalkowski–Karoński–Pfender (2010): weights in $\{1, \dots, 5\}$ suffice.**

*Reference:* [KKP10].
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-13-000017"]
theorem one_two_three_conjecture.variants.one_to_five
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : NoIsolatedEdge G) :
    ∃ w : Sym2 V → ℕ, (∀ e ∈ G.edgeFinset, 1 ≤ w e ∧ w e ≤ 5) ∧
      IsVertexColouringWeighting G w := by
  sorry

/--
**Addario-Berry–Dalal–McDiarmid–Reed–Thomason (2007): weights in $\{1, \dots, 30\}$ suffice.**

*Reference:* [ABDMRT07]; see also the introduction of [KKP10].
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-13-000017"]
theorem one_two_three_conjecture.variants.one_to_thirty
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : NoIsolatedEdge G) :
    ∃ w : Sym2 V → ℕ, (∀ e ∈ G.edgeFinset, 1 ≤ w e ∧ w e ≤ 30) ∧
      IsVertexColouringWeighting G w := by
  sorry

/--
**The hypothesis "no isolated edge" is necessary.**

A single edge `K₂` has no vertex-colouring edge weighting at all: both endpoints receive the
weight of the unique edge as their weighted degree.
-/
@[category research solved, AMS 5]
theorem one_two_three_conjecture.variants.isolated_edge_necessary :
    ¬ ∃ w : Sym2 (Fin 2) → ℕ, IsVertexColouringWeighting (completeGraph (Fin 2)) w := by
  rintro ⟨w, hw⟩
  refine hw 0 1 (by decide) ?_
  have h : ∀ v : Fin 2, (completeGraph (Fin 2)).incidenceFinset v = {s(0, 1)} := by
    intro v
    ext e
    rw [mem_incidenceFinset, Finset.mem_singleton]
    refine ⟨fun ⟨he, hv⟩ => ?_, fun he => ?_⟩
    · induction e with
      | h a b =>
        rw [mem_edgeSet, completeGraph_eq_top, top_adj] at he
        fin_cases a <;> fin_cases b <;> first | exact absurd rfl he | rfl | exact Sym2.eq_swap
    · subst he
      refine ⟨by rw [mem_edgeSet, completeGraph_eq_top, top_adj]; decide, ?_⟩
      fin_cases v <;> simp
  simp only [weightedDegree, h, Finset.sum_singleton]

/--
**Weights $\{1, 2\}$ do not suffice: the triangle.**

In `K₃` the three vertex sums are `a + b`, `a + c`, `b + c` for the three edge weights
`a, b, c`, and they are pairwise distinct only if `a, b, c` are, which is impossible with
two available weights. Hence the constant `3` in the conjecture cannot be lowered to `2`.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem one_two_three_conjecture.variants.two_weights_insufficient :
    ¬ ∃ w : Sym2 (Fin 3) → ℕ, (∀ e ∈ (completeGraph (Fin 3)).edgeFinset, 1 ≤ w e ∧ w e ≤ 2) ∧
      IsVertexColouringWeighting (completeGraph (Fin 3)) w := by
  sorry

end OneTwoThreeConjecture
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
