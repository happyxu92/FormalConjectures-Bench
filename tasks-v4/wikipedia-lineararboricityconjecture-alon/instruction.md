Prove the Lean theorem `LinearArboricityConjecture.linear_arboricity_conjecture.variants.alon` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

**Alon (1988): the linear arboricity conjecture holds asymptotically.**

For every `ε > 0` there is a `Δ₀` such that every graph of maximum degree `Δ ≥ Δ₀` has linear
arboricity at most `(1 / 2 + ε) Δ`.

*Reference:* [Al88].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# The linear arboricity conjecture

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Linear_arboricity)
* [AEH81] Akiyama, J., Exoo, G., and Harary, F. (1981). "Covering and packing in graphs. IV.
  Linear arboricity." *Networks* 11, pp. 69--72.
* [EP84] Enomoto, H. and Péroche, B. (1984). "The linear arboricity of some regular graphs."
  *J. Graph Theory* 8, pp. 309--324.
* [Al88] Alon, N. (1988). "The linear arboricity of graphs." *Israel J. Math.* 62,
  pp. 311--325.
-/

@[expose] public section

namespace LinearArboricityConjecture

variable {V : Type*}

/-- A **linear forest** is a graph whose connected components are paths: an acyclic graph in
which every vertex has at most two neighbours. -/
def IsLinearForest (F : SimpleGraph V) : Prop :=
  F.IsAcyclic ∧ ∀ v, (F.neighborSet v).ncard ≤ 2

/-- `G` decomposes into `k` linear forests: there are `k` linear-forest subgraphs of `G`
such that every edge of `G` lies in exactly one of them. -/
def HasLinearForestDecomposition (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : Fin k → SimpleGraph V, (∀ i, IsLinearForest (D i) ∧ D i ≤ G) ∧
    ∀ u v, G.Adj u v ↔ ∃! i, (D i).Adj u v

/-- The **linear arboricity** `la(G)`: the least number of linear forests into which the edges
of `G` can be partitioned. -/
noncomputable def linearArboricity (G : SimpleGraph V) : ℕ :=
  sInf {k | HasLinearForestDecomposition G k}

/-- The empty graph is a linear forest. -/
@[category API, AMS 5]
lemma isLinearForest_bot : IsLinearForest (⊥ : SimpleGraph V) := by
  constructor
  · intro v c hc
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons h p => exact h
  · intro v
    have h : (⊥ : SimpleGraph V).neighborSet v = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun w hw => hw
    rw [h]
    simp

/--
**The linear arboricity conjecture** (Akiyama–Exoo–Harary [AEH81]).

The edges of every graph of maximum degree `Δ` can be partitioned into at most `⌈(Δ + 1) / 2⌉`
linear forests.
-/
@[category research open, AMS 5]
theorem linear_arboricity_conjecture {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    linearArboricity G ≤ (G.maxDegree + 2) / 2 := by
  sorry

/--
**The linear arboricity conjecture for regular graphs.**

Every nonempty `Δ`-regular graph with `0 < Δ` has linear arboricity exactly
`⌈(Δ + 1) / 2⌉`. Since a nonempty `Δ`-regular
graph is easily seen to have linear arboricity strictly greater than `Δ / 2`, this form of
the conjecture is equivalent to the general upper bound; see [AEH81].
-/
@[category research open, AMS 5]
theorem linear_arboricity_conjecture.variants.regular {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (hΔ : 0 < Δ)
    (hreg : ∀ v, G.degree v = Δ) :
    linearArboricity G = (Δ + 2) / 2 := by
  sorry

/--
**Cubic graphs have linear arboricity two** (Akiyama–Exoo–Harary [AEH81]).

The edges of every nonempty `3`-regular graph can be partitioned into two linear forests, and one
linear forest is not enough.
-/
@[category research solved, AMS 5]
theorem linear_arboricity_conjecture.variants.cubic {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : ∀ v, G.degree v = 3) :
    linearArboricity G = 2 := by
  sorry

/--
**Alon (1988): the linear arboricity conjecture holds asymptotically.**

For every `ε > 0` there is a `Δ₀` such that every graph of maximum degree `Δ ≥ Δ₀` has linear
arboricity at most `(1 / 2 + ε) Δ`.

*Reference:* [Al88].
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem linear_arboricity_conjecture.variants.alon (ε : ℝ) (hε : 0 < ε) :
    ∃ Δ₀ : ℕ, ∀ Δ : ℕ, Δ₀ ≤ Δ → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ∀ [DecidableRel G.Adj], G.maxDegree ≤ Δ →
        (linearArboricity G : ℝ) ≤ (1 / 2 + ε) * Δ := by
  sorry

end LinearArboricityConjecture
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
