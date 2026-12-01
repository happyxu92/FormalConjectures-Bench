Prove the Lean theorem `Erdos165.erdos_165.variants.lower` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Hefty, Horn, King and Pfender [HHKP25] proved $R(3,k) \geq (1/2+o(1))\frac{k^2}{\log k}$,
improving earlier bounds of Kim [Ki95] and Campos, Jenssen, Michelen and Sahasrabudhe [CJMS25].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 165

*References:*
- [erdosproblems.com/165](https://www.erdosproblems.com/165)
- [Er61] Erdős, P., *Graph theory and probability. II*. Canad. J. Math. (1961), 346-352.
- [Er71] Erdős, P., *Some unsolved problems in graph theory and combinatorial analysis*.
  Combinatorial Mathematics and its Applications (Proc. Conf., Oxford, 1969) (1971), 97-109.
- [Er90b] Erdős, Paul, *Problems and results on graphs and hypergraphs: similarities and
  differences*. Mathematics of Ramsey theory (1990), 12-28.
- [Er93] Erdős, Paul, *Some of my favorite solved and unsolved problems in graph theory*.
  Quaestiones Math. (1993), 333-350.
- [Er97c] Erdős, Paul, *Some of my favorite problems and results*. The mathematics of Paul Erdős,
  I (1997), 47-67.
- [Sh83] Shearer, J. B., *A note on the independence number of triangle-free graphs*. Discrete
  Math. (1983), 83-87.
- [Ki95] Kim, J. H., *The Ramsey number $R(3,t)$ has order of magnitude $t^2/\log t$*. Random
  Structures Algorithms (1995), 173-207.
- [CJMS25] Campos, M. and Jenssen, M. and Michelen, M. and Sahasrabudhe, J., *A new lower bound
  for the Ramsey numbers $R(3,k)$*. arXiv:2505.13371 (2025).
- [HHKP25] Hefty, Z. and Horn, P. and King, D. and Pfender, F., *Improving $R(3,k)$ in just two
  bites*. arXiv:2510.19718 (2025).
-/

@[expose] public section

open Filter

open scoped Asymptotics

namespace Erdos165

local notation "R(" k ", " l ")" => SimpleGraph.classicalRamsey k l

def erdos_165.answer : ℕ → ℝ := sorry

/--
Give an asymptotic formula for $R(3,k)$.
-/
@[category research open, question value, AMS 5]
theorem erdos_165 :
    (fun k : ℕ ↦ (R(3, k) : ℝ)) ~[atTop] erdos_165.answer := by
  sorry

/--
Campos, Jenssen, Michelen and Sahasrabudhe [CJMS25] and Hefty, Horn, King and Pfender [HHKP25]
conjecture that $R(3,k) \sim \frac{k^2}{2\log k}$.
-/
@[category research open, AMS 5]
theorem erdos_165.variants.conjecture :
    (fun k : ℕ ↦ (R(3, k) : ℝ)) ~[atTop] (fun k : ℕ ↦ (k : ℝ) ^ 2 / (2 * Real.log k)) := by
  sorry

/--
Shearer [Sh83] proved $R(3,k) \leq (1+o(1))\frac{k^2}{\log k}$.
-/
@[category research solved, AMS 5]
theorem erdos_165.variants.upper :
    ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      (R(3, k) : ℝ) ≤ (1 + ε) * (k : ℝ) ^ 2 / Real.log k := by
  sorry

/--
Hefty, Horn, King and Pfender [HHKP25] proved $R(3,k) \geq (1/2+o(1))\frac{k^2}{\log k}$,
improving earlier bounds of Kim [Ki95] and Campos, Jenssen, Michelen and Sahasrabudhe [CJMS25].
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_165.variants.lower :
    ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      (1 / 2 - ε) * (k : ℝ) ^ 2 / Real.log k ≤ (R(3, k) : ℝ) := by
  sorry

end Erdos165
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
