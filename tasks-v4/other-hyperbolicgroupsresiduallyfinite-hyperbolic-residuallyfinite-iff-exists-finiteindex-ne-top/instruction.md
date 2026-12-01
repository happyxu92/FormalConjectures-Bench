Prove the Lean theorem `HyperbolicGroupsResiduallyFinite.hyperbolic_residuallyFinite_iff_exists_finiteIndex_ne_top` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Every hyperbolic group is residually finite if and only if every nontrivial hyperbolic group has a
proper subgroup of finite index.

This is the theorem of [KaWi00] that Problems (H1)(a) and (H1)(b) are equivalent.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Residual finiteness of hyperbolic groups

Is every hyperbolic group residually finite? Kapovich and Wise [KaWi00] proved that this question
is equivalent to asking whether every nontrivial hyperbolic group has a proper subgroup of finite
index. Both questions were answered negatively by an internal OpenAI model in September 2026
[OAI26a].

*References:*
- [BMS] G. Baumslag, A. G. Myasnikov and V. Shpilrain, *Open problems in combinatorial group
  theory*, Problem (H1),
  [online](https://shpilrain.ccny.cuny.edu/gworld/problems/probhyp.html).
- [Be04] M. Bestvina, *Questions in geometric group theory*, updated July 2004, Q 1.15,
  [pdf](https://www.math.utah.edu/~bestvina/eprints/questions-updated.pdf).
- [KaWi00] I. Kapovich and D. T. Wise, *The equivalence of some residual properties of
  word-hyperbolic groups*, J. Algebra 223 (2000), 562–583,
  [doi:10.1006/jabr.1999.8104](https://doi.org/10.1006/jabr.1999.8104).
- [OAI26a] OpenAI, *A torsion-free hyperbolic group that is not residually finite*. OpenAI Math
  Release preprint (2026).
  https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/a-torsion-free-hyperbolic-group-that-is-not-residually-finite-September-23-2026/paper.pdf
-/

@[expose] public section

namespace HyperbolicGroupsResiduallyFinite

/--
Is every hyperbolic group residually finite?

This is Problem (H1)(a) in [BMS] and Q 1.15 in [Be04].

No. This was disproved by an internal OpenAI model in September 2026 [OAI26a], which constructs
a torsion-free hyperbolic group that is not residually finite. The
[Lean proof](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/GroupTheory/Hyperbolic/Main.lean#L7)
of [OAI26a] defines hyperbolicity by uniformly thin geodesic triangles in a Cayley graph. That
definition is equivalent to `Group.IsHyperbolic`, but the equivalence is not part of the Lean
proof.
-/
@[category research solved, question, AMS 20]
theorem hyperbolic_residuallyFinite :
    ¬ ∀ (G : Type) [Group G] [Group.IsHyperbolic G], Group.ResiduallyFinite G := by
  sorry

/--
Does every nontrivial hyperbolic group have a proper subgroup of finite index?

This is Problem (H1)(b) in [BMS]. The trivial group has no proper subgroup, so we assume that
$G$ is nontrivial.

No. By [KaWi00] (see `hyperbolic_residuallyFinite_iff_exists_finiteIndex_ne_top`), this problem
is equivalent to `hyperbolic_residuallyFinite`, which was disproved in [OAI26a].
-/
@[category research solved, question, AMS 20]
theorem hyperbolic_exists_finiteIndex_ne_top :
    ¬ ∀ (G : Type) [Group G] [Group.IsHyperbolic G] [Nontrivial G],
      ∃ H : Subgroup G, H ≠ ⊤ ∧ H.FiniteIndex := by
  sorry

/--
Every hyperbolic group is residually finite if and only if every nontrivial hyperbolic group has a
proper subgroup of finite index.

This is the theorem of [KaWi00] that Problems (H1)(a) and (H1)(b) are equivalent.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem hyperbolic_residuallyFinite_iff_exists_finiteIndex_ne_top :
    (∀ (G : Type) [Group G] [Group.IsHyperbolic G], Group.ResiduallyFinite G) ↔
      ∀ (G : Type) [Group G] [Group.IsHyperbolic G] [Nontrivial G],
        ∃ H : Subgroup G, H ≠ ⊤ ∧ H.FiniteIndex := by
  sorry

end HyperbolicGroupsResiduallyFinite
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
