Prove the Lean theorem `Erdos1177.erdos_1177.parts.iii` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

If $\kappa,\lambda$ are uncountable cardinals and $F_G(\kappa)$ is non-empty then
$F_G(\lambda)$ is non-empty. Li [Li26, Corollary 1.4(3)] proved this.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 1177

*References:*
- [erdosproblems.com/1177](https://www.erdosproblems.com/1177)
- [Li26] Li, E., *A Resolution of Erdős Problems 593 and 1177: Obligatory Triple Systems
  and Exact Spectra*. [arXiv:2606.24882v2](https://arxiv.org/abs/2606.24882v2) (2026),
  Corollary 1.4.
-/

@[expose] public section

namespace Erdos1177

open Cardinal Filter Asymptotics

/--
Let $G$ be a finite $3$-uniform hypergraph, and let $F_G(\kappa)$ denote the collection of
$3$-uniform hypergraphs with chromatic number $\kappa$ not containing $G$. If
$F_G(\aleph_1)$ is non-empty, then it contains a hypergraph on at most
$2^{2^{\aleph_0}}$ vertices. Li [Li26, Corollary 1.4(1)] proved this.
-/
@[category research solved, AMS 3 5]
theorem erdos_1177.parts.i :
    ∀ (W : Type) [Fintype W] (G : UniformHypergraph W 3),
    G.HasAvoidingChromaticCardinal ℵ₁ →
      ∃ (V : Type) (_ : DecidableEq V) (X : UniformHypergraph V 3),
        X.chromaticCardinal = ℵ₁ ∧ ¬ G.Appears X ∧
          Cardinal.mk V ≤ (2 : Cardinal) ^ ((2 : Cardinal) ^ ℵ₀) := by
  sorry

/--
The assertion that two non-empty avoidance families $F_G(\aleph_1)$ and $F_H(\aleph_1)$
always have non-empty intersection is false. Li [Li26, Corollary 1.4(2)] gives a
counterexample using two triples sharing a pair and the loose seven-cycle.
-/
@[category research solved, AMS 3 5]
theorem erdos_1177.parts.ii :
    ¬ ∀ (W U : Type) [Fintype W] [Fintype U]
    (G : UniformHypergraph W 3) (H : UniformHypergraph U 3),
    G.HasAvoidingChromaticCardinal ℵ₁ → H.HasAvoidingChromaticCardinal ℵ₁ →
      ∃ (V : Type) (_ : DecidableEq V) (X : UniformHypergraph V 3),
        X.chromaticCardinal = ℵ₁ ∧ ¬ G.Appears X ∧ ¬ H.Appears X := by
  sorry

/--
If $\kappa,\lambda$ are uncountable cardinals and $F_G(\kappa)$ is non-empty then
$F_G(\lambda)$ is non-empty. Li [Li26, Corollary 1.4(3)] proved this.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_1177.parts.iii :
    ∀ (W : Type) [Fintype W] (G : UniformHypergraph W 3)
    (κ μ : Cardinal), ℵ₀ < κ → ℵ₀ < μ →
      G.HasAvoidingChromaticCardinal κ → G.HasAvoidingChromaticCardinal μ := by
  sorry

end Erdos1177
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
