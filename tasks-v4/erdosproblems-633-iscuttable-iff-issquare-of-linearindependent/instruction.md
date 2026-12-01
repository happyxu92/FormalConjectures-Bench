Prove the Lean theorem `Erdos633.isCuttable_iff_isSquare_of_linearIndependent` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

A triangle whose side lengths and angles are integrally independent is cuttable only into
a non-zero square number of congruent triangles. This is proved in [So09c].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 633

*Reference:*
* [erdosproblems.com/633](https://www.erdosproblems.com/633)
* [So09] Soifer, Alexander, How Does One Cut a Triangle? I
* [So09c] Soifer, Alexander, Is there anything beyond the solution?
* [BLZ26] Beeson, Michael, Laczkovich, Miklós, and Zhang, Yan,
  [*Solution of Erdős problem 633*](https://arxiv.org/abs/2604.03609).
-/

@[expose] public section

open Affine
open scoped Congruent EuclideanGeometry Similar

namespace Erdos633
variable {n : ℕ} {T : Triangle ℝ ℝ²}

variable (n T) in
/-- A triangle is `n`-cuttable if it can be decomposed into `n` congruent triangles. -/
def IsCuttable : Prop :=
  ∃ Ts : Fin n → Triangle ℝ ℝ²,
    (∀ i j, (Ts i).points ≅ (Ts j).points) ∧
      Pairwise (fun i j ↦ Disjoint (Ts i).interior (Ts j).interior) ∧
      ⋃ i, (Ts i).closedInterior = T.closedInterior

/-- A triangle isn't cuttable into zero triangles. -/
@[category API, AMS 5 51]
lemma IsCuttable.ne_zero (hT : IsCuttable n T) : n ≠ 0 := by
  rintro rfl
  obtain ⟨Ts, -, -, hT⟩ := hT
  exact T.closedInterior_nonempty.ne_empty <| by simpa using hT.symm

/-- Every triangle is cuttable into any non-zero square number of congruent triangles. -/
@[category API, AMS 5 51]
protected lemma IsCuttable.sq (hn : n ≠ 0) : IsCuttable (n ^ 2) T := sorry

/-- Every triangle is cuttable into any non-zero square number of congruent triangles. -/
@[category API, AMS 5 51]
lemma IsCuttable.of_isSquare (hn₀ : n ≠ 0) (hn : IsSquare n) : IsCuttable n T := by
  obtain ⟨n, rfl⟩ := hn; rw [← sq]; exact .sq <| by simpa using hn₀

/-- A triangle whose side lengths and angles are integrally independent is cuttable only into
a non-zero square number of congruent triangles. This is proved in [So09c]. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
lemma isCuttable_iff_isSquare_of_linearIndependent
    (hTsides : LinearIndependent ℤ
      ![dist (T.points 0) (T.points 1),
        dist (T.points 1) (T.points 2),
        dist (T.points 2) (T.points 0)])
    (hTangles : LinearIndependent ℤ
      ![∠ (T.points 0) (T.points 1) (T.points 2),
        ∠ (T.points 1) (T.points 2) (T.points 0),
        ∠ (T.points 2) (T.points 0) (T.points 1)]) :
    IsCuttable n T ↔ n ≠ 0 ∧ IsSquare n := by
  sorry

end Erdos633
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
