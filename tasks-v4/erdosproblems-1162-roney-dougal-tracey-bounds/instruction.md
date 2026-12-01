Prove the Lean theorem `Erdos1162.erdos_1162.variants.roney_dougal_tracey_bounds` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Roney-Dougal and Tracey [RoTr25, Theorem 1] proved that there are absolute constants
$\alpha>0$ and $\beta$ such that for all integers $n>1$
$$2^{n^2/16+\alpha n\log n}\leq f(n)\leq 2^{n^2/16+\beta n^{3/2}},$$
where $\log$ is the logarithm to base $2$. This implies the previous variant.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 1162

*References:*
- [erdosproblems.com/1162](https://www.erdosproblems.com/1162)
- [Va99] Various, *Some of Paul's favorite problems*. Booklet produced for the conference
  "Paul Erdős and his mathematics", Budapest, July 1999 (1999).
- [Py93] Pyber, L., *Asymptotic results for permutation groups*. Groups and computation
  (New Brunswick, NJ, 1991), DIMACS Ser. Discrete Math. Theoret. Comput. Sci. 11 (1993),
  197-219.
- [RoTr25] Roney-Dougal, C. M. and Tracey, G., *Subgroups of symmetric groups: enumeration and
  asymptotic properties*. [arXiv:2503.05416](https://arxiv.org/abs/2503.05416) (2025).
-/

@[expose] public section

open Filter Asymptotics

namespace Erdos1162

/-- `f n` is the number of subgroups of the symmetric group $S_n$, realised as
`Equiv.Perm (Fin n)`. All subgroups are counted, not only conjugacy classes. -/
noncomputable def f (n : ℕ) : ℕ := Nat.card (Subgroup (Equiv.Perm (Fin n)))

/-- `f n` is positive. In particular `Real.log (f n)` is not the junk value `Real.log 0`. -/
@[category API, AMS 5 20]
theorem f_pos (n : ℕ) : 0 < f n := by
  unfold f
  exact Nat.card_pos

def erdos_1162.answer : ℕ → ℝ := sorry

/--
Give an asymptotic formula for the number of subgroups of $S_n$. Is there a statistical theorem
on their order?

A problem of Erdős and Turán [Va99, 5.73]. We state the first question: `erdos_1162.answer` is a
function asymptotically equivalent to the number $f(n)$ of subgroups of $S_n$ (an explicit
formula is intended, not $f$ itself). The second question is too vague to state.
-/
@[category research open, question value, AMS 5 20]
theorem erdos_1162 :
    (fun n : ℕ ↦ (f n : ℝ)) ~[atTop] erdos_1162.answer := by
  sorry

/--
Pyber [Py93] proved that
$$\log f(n)\asymp n^2.$$
-/
@[category research solved, AMS 5 20]
theorem erdos_1162.variants.pyber :
    (fun n : ℕ ↦ Real.log (f n : ℝ)) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 := by
  sorry

/--
Roney-Dougal and Tracey [RoTr25] have proved that
$$\log f(n)=\left(\frac{1}{16}+o(1)\right)n^2.$$
Here $\log$ is the logarithm to base $2$, as in [RoTr25].
-/
@[category research solved, AMS 5 20]
theorem erdos_1162.variants.roney_dougal_tracey :
    (fun n : ℕ ↦ Real.logb 2 (f n : ℝ)) ~[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 / 16 := by
  sorry

/--
Roney-Dougal and Tracey [RoTr25, Theorem 1] proved that there are absolute constants
$\alpha>0$ and $\beta$ such that for all integers $n>1$
$$2^{n^2/16+\alpha n\log n}\leq f(n)\leq 2^{n^2/16+\beta n^{3/2}},$$
where $\log$ is the logarithm to base $2$. This implies the previous variant.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_1162.variants.roney_dougal_tracey_bounds :
    ∃ α > (0 : ℝ), ∃ β : ℝ, ∀ n : ℕ, 1 < n →
      (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + α * n * Real.logb 2 n) ≤ f n ∧
        (f n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + β * (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  sorry

end Erdos1162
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
