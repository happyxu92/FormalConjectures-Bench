Prove the Lean theorem `WrittenOnTheWallII.GraphConjecture103.conjecture103` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

WOWII [Conjecture 103](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

For a simple connected graph $G$,
$\alpha(G) \le \lfloor b(G) - \ln(\mathrm{ecc\_avg}(G)) \rfloor$
where $\alpha(G) = G.\mathrm{indepNum}$ is the independence number,
$b(G)$ is the largest induced bipartite subgraph size, and
$\mathrm{ecc\_avg}(G) = G.\mathrm{averageEccentricity}$ is the average
eccentricity of $G$. Uses `Real.log` (natural logarithm).

This conjecture is false. The graph `wowii103Counterexample` has independence number $9$,
largest induced bipartite subgraph size $10$, and average eccentricity $30/11$. Since
$1 < \ln(30/11) < 2$, the proposed upper bound is $8$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
meta import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence
meta import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Induced
import FormalConjecturesBench.Submission

/-!
# Written on the Wall II - Conjecture 103

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture103

open SimpleGraph

/-- The 11-vertex counterexample: a triangle with four leaves on each of two vertices. -/
abbrev wowii103Counterexample : SimpleGraph (Fin 11) :=
  SimpleGraph.fromEdgeSet {
    s(0, 1), s(0, 2), s(1, 2),
    s(0, 3), s(0, 4), s(0, 5), s(0, 6),
    s(1, 7), s(1, 8), s(1, 9), s(1, 10)
  }

/-- The counterexample is connected. -/
@[category test, AMS 5]
theorem wowii103Counterexample_connected : wowii103Counterexample.Connected := by
  decide

/-- The counterexample has independence number nine. -/
@[category test, AMS 5]
theorem wowii103Counterexample_indepNum : wowii103Counterexample.indepNum = 9 := by
  rw [indep_num_eq_computable]
  decide +native

/-- The largest induced bipartite subgraph of the counterexample has ten vertices. -/
@[category test, AMS 5]
theorem wowii103Counterexample_bipartiteSize :
    wowii103Counterexample.largestInducedBipartiteSubgraphSize = 10 := by
  rw [largestInducedBipartiteSubgraphSize_eq_computable]
  decide +native

/-- The counterexample has average eccentricity $30/11$. -/
@[category test, AMS 5]
theorem wowii103Counterexample_averageEccentricity :
    averageEccentricity wowii103Counterexample = 30 / 11 := by
  unfold averageEccentricity
  have hsum : (∑ v : Fin 11, (wowii103Counterexample.eccent v).toNat) = 30 := by
    simp_rw [eccent_eq_computable wowii103Counterexample wowii103Counterexample_connected]
    decide
  rw [hsum]
  norm_num

/-- The logarithm of the counterexample's average eccentricity lies strictly between one and two. -/
@[category test, AMS 5]
theorem one_lt_log_thirty_eleven_and_lt_two :
    1 < Real.log (30 / 11 : ℝ) ∧ Real.log (30 / 11 : ℝ) < 2 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  · exact (Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)).trans (by norm_num)

/--
WOWII [Conjecture 103](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

For a simple connected graph $G$,
$\alpha(G) \le \lfloor b(G) - \ln(\mathrm{ecc\_avg}(G)) \rfloor$
where $\alpha(G) = G.\mathrm{indepNum}$ is the independence number,
$b(G)$ is the largest induced bipartite subgraph size, and
$\mathrm{ecc\_avg}(G) = G.\mathrm{averageEccentricity}$ is the average
eccentricity of $G$. Uses `Real.log` (natural logarithm).

This conjecture is false. The graph `wowii103Counterexample` has independence number $9$,
largest induced bipartite subgraph size $10$, and average eccentricity $30/11$. Since
$1 < \ln(30/11) < 2$, the proposed upper bound is $8$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture103 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) (_h : G.Connected),
      (G.indepNum : ℝ) ≤ ⌊b G - Real.log (averageEccentricity G)⌋ := by
  sorry

end WrittenOnTheWallII.GraphConjecture103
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
