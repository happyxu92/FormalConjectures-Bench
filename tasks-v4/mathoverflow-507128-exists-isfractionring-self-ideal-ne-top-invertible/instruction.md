Prove the Lean theorem `Mathoverflow507128.exists_isFractionRing_self_ideal_ne_top_invertible` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

There exists a proper ideal `I` in a (commutative) total ring `R` of fractions that is an invertible module.
If `I ⊊ R` is such an example, `I` must have infinite order in the Picard group.
Moreover, `R` must not be Noetherian (otherwise it must be semi-local and therefore have trivial Picard group).

The linked formal proof gives the following explicit construction.

Let `D = ℂ[X, Y] / (Y² - X³)` be the coordinate ring of the cuspidal cubic.
Let `P = (X - 1, Y - 1)`, which is an invertible ideal.
Let `M` be the direct sum of the evaluation fibres at cusp parameters `r ≠ 1`.
Form the idealization `R = D ⋉ M`.
The desired ideal is the range of the multiplication map `R ⊗[D] P → R`.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission
/-!
# Mathoverflow 507128

*Reference:* [mathoverflow/507128](https://mathoverflow.net/questions/507128/embeddability-order-on-picard-groups)
asked by user [*Junyan Xu*](https://mathoverflow.net/users/3332/junyan-xu)
-/

@[expose] public section

namespace Mathoverflow507128

set_option linter.style.formal_proof_palomar false in
/-- There exists a proper ideal `I` in a (commutative) total ring `R` of fractions that is an invertible module.
If `I ⊊ R` is such an example, `I` must have infinite order in the Picard group.
Moreover, `R` must not be Noetherian (otherwise it must be semi-local and therefore have trivial Picard group).

The linked formal proof gives the following explicit construction.

Let `D = ℂ[X, Y] / (Y² - X³)` be the coordinate ring of the cuspidal cubic.
Let `P = (X - 1, Y - 1)`, which is an invertible ideal.
Let `M` be the direct sum of the evaluation fibres at cusp parameters `r ≠ 1`.
Form the idealization `R = D ⋉ M`.
The desired ideal is the range of the multiplication map `R ⊗[D] P → R`.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem exists_isFractionRing_self_ideal_ne_top_invertible :
    ∃ (R : Type) (_ : CommRing R) (_ : IsFractionRing R R) (I : Ideal R),
      I ≠ ⊤ ∧ Module.Invertible R I := by
  sorry

end Mathoverflow507128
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
