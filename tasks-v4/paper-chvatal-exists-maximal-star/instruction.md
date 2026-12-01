Prove the Lean theorem `Chvatal.exists_maximal_star` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

If F is a decreasing family of sets of some finite type α, then there is some element
x of α such that the family consisting of all members of F containing x is an intersecting
subfamily of F with maximal cardinality.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Chvátal's Conjecture

*References:*

* [A Conjecture in Extremal Combinatorics](https://users.encs.concordia.ca/~chvatal/conjecture.html)
* [Chvátal's Conjecture and Correlation Inequalities](https://arxiv.org/abs/1608.08954)
* [A proof of Chvátal's conjecture via a sharp correlation inequality](https://arxiv.org/abs/2609.19123)
-/

@[expose] public section

namespace Chvatal

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

/-- A family F of sets is Decreasing if it is closed under taking subsets. -/
def Decreasing (F : Finset (Finset α)) : Prop :=
    ∀ A B : Finset α, B ⊆ A → A ∈ F → B ∈ F

/-- A family F of sets is Intersecting if each pair of members has nonempty intersection. -/
def Intersecting (F : Finset (Finset α)) : Prop :=
    ∀ A ∈ F, ∀ B ∈ F, A ∩ B ≠ ∅

set_option linter.style.formal_proof_palomar false in
/--
If F is a decreasing family of sets of some finite type α, then there is some element
x of α such that the family consisting of all members of F containing x is an intersecting
subfamily of F with maximal cardinality.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem exists_maximal_star :
    ∀ F : Finset (Finset α), Decreasing F →
        ∃ x : α, ∀ G, G ⊆ F → Intersecting G → G.card ≤ { A ∈ F | x ∈ A }.card := by
  sorry

end Chvatal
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
