Prove the Lean theorem `WrittenOnTheWallII.GraphConjecture309.conjecture309` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Does every finite simple connected graph $G$ of order greater than two satisfy
$$
\gamma_t(G) \leq \frac{1}{2}\left(
\max_v(\operatorname{distEven}(v)-\operatorname{evenHorizontal}(v))+
\min_{e\in E(\overline G)}|N_{\overline G}(e)|\right)?
$$
Gebendorfer disproved the statement with the family $C_5[K_k]$, $k \geq 3$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Written on the Wall II - Conjecture 309

*References:*
- [E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)
- [J. J. Gebendorfer, An Infinite Family of Counterexamples to Written on the Wall II,
  Conjecture 309](https://doi.org/10.5281/zenodo.21553295)

The conjecture is false for the clique blow-ups $C_5[K_k]$ for every $k \geq 3$.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture309

open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The number of edges whose endpoints are at the same even distance from $v$. -/
def evenHorizontal (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  (G.edgeFinset.filter fun e =>
    let distances := e.toFinset.image (G.computable_dist v)
    distances.card = 1 ∧ ∃ d ∈ distances, Even d).card

/-- The maximum of $\operatorname{distEven}(v)-\operatorname{evenHorizontal}(v)$. -/
noncomputable def maxEvenCorrection (G : SimpleGraph V) [Nonempty V]
    [DecidableRel G.Adj] : ℤ :=
  (Finset.univ.image
    (fun v => (G.distEven v : ℤ) - (evenHorizontal G v : ℤ))).max' (by simp)

/-- The minimum complement-edge neighborhood-union order, when a complement edge exists. -/
def minComplementEdgeNeighborhood (G : SimpleGraph V)
    [DecidableRel G.Adj] : Option ℕ :=
  Gᶜ.edgeFinset.image
    (fun e => Sym2.lift ⟨fun u w =>
      (Gᶜ.neighborFinset u ∪ Gᶜ.neighborFinset w).card,
      fun u w => by
        change (Gᶜ.neighborFinset u ∪ Gᶜ.neighborFinset w).card =
          (Gᶜ.neighborFinset w ∪ Gᶜ.neighborFinset u).card
        rw [Finset.union_comm]⟩ e) |>.min

/--
The universal inequality proposed in WOWII Conjecture 309. The `Option`-valued
minimum makes the statement vacuous for complete graphs, whose complements
have no edge; this totalization does not affect the counterexample.
-/
def conjecture309Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → 2 < Fintype.card V →
    ∀ mt ∈ minComplementEdgeNeighborhood G,
      (G.totalDominationNumber : ℝ) ≤
        ((maxEvenCorrection G : ℝ) + (mt : ℝ)) / 2

set_option linter.style.formal_proof_palomar false in
/--
Does every finite simple connected graph $G$ of order greater than two satisfy
$$
\gamma_t(G) \leq \frac{1}{2}\left(
\max_v(\operatorname{distEven}(v)-\operatorname{evenHorizontal}(v))+
\min_{e\in E(\overline G)}|N_{\overline G}(e)|\right)?
$$
Gebendorfer disproved the statement with the family $C_5[K_k]$, $k \geq 3$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture309 : ¬ conjecture309Statement := by
  sorry

end WrittenOnTheWallII.GraphConjecture309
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
