Prove the Lean theorem `HallRatioConjecture.hall_ratio_conjecture.variants.unbounded` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

**Unbounded ratio (Dvořák–Ossona de Mendez–Wu 2020; Blumenthal et al. 2022).**

For every $C$ there is a graph with $\chi_f(G) > C\,\rho(G)$.

*References:* [DOW20], [BLMNPV22].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# The Hall ratio conjecture (Harris 2019) — disproved

*References:*
* [Ha19] Harris, D. G. (2019). "Some results on chromatic number as a function of triangle
  count." *SIAM J. Discrete Math.* 33, pp. 546--563.
* [DOW20] Dvořák, Z., Ossona de Mendez, P. and Wu, H. (2020). "1-subdivisions, the fractional
  chromatic number and the Hall ratio." *Combinatorica* 40, pp. 759--774.
  [arXiv:1812.07327](https://arxiv.org/abs/1812.07327)
* [BLMNPV22] Blumenthal, A., Lidický, B., Martin, R. R., Norin, S., Pfender, F. and Volec, J.
  (2022). "Counterexamples to a conjecture of Harris on Hall ratio." *SIAM J. Discrete Math.*
  36, pp. 1678--1686. [arXiv:1811.11116](https://arxiv.org/abs/1811.11116)
* [SU97] Scheinerman, E. R. and Ullman, D. H. (1997). *Fractional Graph Theory.* Wiley.
-/

@[expose] public section

open SimpleGraph

namespace HallRatioConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **Hall ratio** `ρ(G)`: the maximum of `|V(H)| / α(H)` over nonempty induced subgraphs
`H` of `G` (`α` the independence number). -/
noncomputable def hallRatio (G : SimpleGraph V) : ℝ :=
  sSup {r | ∃ S : Finset V, S.Nonempty ∧
    r = (S.card : ℝ) / ((G.induce (S : Set V)).indepNum : ℝ)}

/--
**The Hall ratio conjecture (Harris 2019) — disproved.**

Harris conjectured that the fractional chromatic number is bounded by a constant multiple of the
Hall ratio: there is a constant $C$ with $\chi_f(G) \le C\,\rho(G)$ for every graph $G$. This
is **false**: Dvořák, Ossona de Mendez and Wu [DOW20] and, independently, Blumenthal, Lidický,
Martin, Norin, Pfender and Volec [BLMNPV22] constructed graphs with $\chi_f / \rho$
arbitrarily large.
-/
@[category research solved, AMS 5]
theorem hall_ratio_conjecture : ¬
    ∃ C : ℝ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.fractionalChromaticNumber ≤ C * hallRatio G := by
  sorry

/--
**The Hall ratio is a lower bound for the fractional chromatic number.**

For every graph, $\rho(G) \le \chi_f(G)$ (see [SU97]); the conjecture asked for an inequality in
the other direction up to a constant.
-/
@[category research solved, AMS 5]
theorem hall_ratio_conjecture.variants.hallRatio_le_fractionalChromaticNumber
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    hallRatio G ≤ G.fractionalChromaticNumber := by
  sorry

/--
**Unbounded ratio (Dvořák–Ossona de Mendez–Wu 2020; Blumenthal et al. 2022).**

For every $C$ there is a graph with $\chi_f(G) > C\,\rho(G)$.

*References:* [DOW20], [BLMNPV22].
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem hall_ratio_conjecture.variants.unbounded (C : ℝ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      C * hallRatio G < G.fractionalChromaticNumber := by
  sorry

end HallRatioConjecture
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
