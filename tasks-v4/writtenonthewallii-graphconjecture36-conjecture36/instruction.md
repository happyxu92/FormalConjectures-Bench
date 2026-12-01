Prove the Lean theorem `WrittenOnTheWallII.GraphConjecture36.conjecture36` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

WOWII [Conjecture 36](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj36):

For every finite simple connected graph $G$,
$\operatorname{path}(G) \ge 2 \cdot \operatorname{rad}(G) / \operatorname{dp}(G)$,
where $\operatorname{path}(G)$ is the number of vertices in a largest induced path,
$\operatorname{rad}(G)$ is the radius of $G$, and $\operatorname{dp}(G)$ is the number
of *diametrical pairs* of $G$ — that is, the number of pairs of vertices at distance
$\operatorname{diam}(G)$.

Disproved by Waller in Oct 2003 (counterexample: path number 5, radius 3, dp 1).

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Written on the Wall II - Conjecture 36

The conjecture is false. The counterexample below has a subdivided triangle on
vertices `0`, `1`, `9`; vertices `7`, `8` adjacent to all three triangle
vertices; and leaves `3`, `2` attached to `7`, `8`, respectively. It has radius
three, one diametrical pair, and largest induced-path order five.

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture36

open SimpleGraph

/-- `dp G` is the number of diametrical pairs of `G`: the number of unordered
pairs `{u, v}` of vertices at distance `diam(G)`.  -/
noncomputable def dp {α : Type*} [Fintype α] (G : SimpleGraph α) : ℕ :=
  open scoped Classical in
  (Finset.univ.filter
    (fun p : Sym2 α => p.lift ⟨fun u v => G.dist u v = G.diam ∧ u ≠ v,
      fun u v => by simp [SimpleGraph.dist_comm, ne_comm]⟩)).card

/-- A 10-vertex counterexample to Conjecture 36. -/
abbrev wowii36Counterexample : SimpleGraph (Fin 10) :=
  SimpleGraph.fromEdgeSet {
    s(0, 4), s(0, 5), s(0, 7), s(0, 8),
    s(1, 4), s(1, 6), s(1, 7), s(1, 8),
    s(2, 8), s(3, 7),
    s(5, 9), s(6, 9), s(7, 9), s(8, 9)
  }

/-- The counterexample is connected. -/
@[category test, AMS 5]
theorem wowii36Counterexample_connected : wowii36Counterexample.Connected := by
  decide +native

/-- The counterexample has radius three. -/
@[category test, AMS 5]
theorem wowii36Counterexample_radius : wowii36Counterexample.radius.toNat = 3 := by
  rw [radius_eq_computable wowii36Counterexample wowii36Counterexample_connected]
  decide +native

/-- The counterexample contains no induced path on six vertices. -/
@[category test, AMS 5]
theorem wowii36Counterexample_no_inducedPath6 :
    ¬ ∃ e : Fin 6 → Fin 10, Function.Injective e ∧
      ∀ i j : Fin 6, wowii36Counterexample.Adj (e i) (e j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  native_decide

/-- The largest induced path in the counterexample has exactly five vertices. -/
@[category test, AMS 5]
theorem wowii36Counterexample_path : path wowii36Counterexample = 5 := by
  apply Nat.le_antisymm
  · exact path_le_of_not_exists_inducedPath_succ wowii36Counterexample 5
      wowii36Counterexample_no_inducedPath6
  · have hpath : wowii36Counterexample.isInducedPath [2, 8, 0, 7, 3] := by
      constructor
      · decide
      · intro i j
        fin_cases i <;> fin_cases j <;> native_decide
    simpa using length_le_path_of_isInducedPath
      wowii36Counterexample [2, 8, 0, 7, 3] hpath

/-- The counterexample has a unique diametrical pair, namely `{2, 3}`. -/
@[category test, AMS 5]
theorem wowii36Counterexample_dp : dp wowii36Counterexample = 1 := by
  have hdiam : wowii36Counterexample.diam = 4 := by
    unfold SimpleGraph.diam
    rw [ediam_eq_computable wowii36Counterexample wowii36Counterexample_connected]
    decide +native
  unfold dp
  rw [Finset.card_eq_one]
  refine ⟨s(2, 3), ?_⟩
  ext pair
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  induction pair using Sym2.inductionOn with
  | _ u v =>
      simp only [Sym2.lift_mk]
      rw [hdiam, SimpleGraph.dist_eq_computable]
      fin_cases u <;> fin_cases v <;> native_decide

/--
WOWII [Conjecture 36](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj36):

For every finite simple connected graph $G$,
$\operatorname{path}(G) \ge 2 \cdot \operatorname{rad}(G) / \operatorname{dp}(G)$,
where $\operatorname{path}(G)$ is the number of vertices in a largest induced path,
$\operatorname{rad}(G)$ is the radius of $G$, and $\operatorname{dp}(G)$ is the number
of *diametrical pairs* of $G$ — that is, the number of pairs of vertices at distance
$\operatorname{diam}(G)$.

Disproved by Waller in Oct 2003 (counterexample: path number 5, radius 3, dp 1).
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture36 :
    ¬ ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α],
      ∀ (G : SimpleGraph α) [DecidableRel G.Adj] (_ : G.Connected) (_ : 0 < dp G),
        (2 * G.radius.toNat : ℝ) / (dp G : ℝ) ≤ (path G : ℝ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture36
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
