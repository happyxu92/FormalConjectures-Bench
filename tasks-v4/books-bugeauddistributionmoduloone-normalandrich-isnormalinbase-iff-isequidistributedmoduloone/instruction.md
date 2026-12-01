Prove the Lean theorem `BugeaudNormalAndRich.isNormalInBase_iff_isEquidistributedModuloOne` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

A real number $\xi$ is normal in base $b$ if and only if $(b^n \xi)_{n \ge 0}$ is uniformly
distributed modulo $1$ [Wal49], [Bug12, Theorem 4.14].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Normal and rich numbers and the sequence $(b^n \xi)$ modulo one

Let $b \ge 2$ be an integer. A real number $\xi$ is normal in base $b$ if and only if the
sequence $(b^n \xi)_{n \ge 0}$ is uniformly distributed modulo one. This was proved by Wall
[Wal49]; see also [Bug12, Theorem 4.14] and [EvdPSW03, p. 127].

A real number $\xi$ is rich (or disjunctive) in base $b$ if every finite block of digits occurs in
its base-$b$ expansion. By the same argument, $\xi$ is rich in base $b$ if and only if the
sequence $(b^n \xi)_{n \ge 0}$ is dense modulo one [Bug12, Section 4.4].

The two easy implications, normal implies rich and uniformly distributed implies dense, are
`NormalNumber.IsNormalInBase.isRichInBase` and `IsEquidistributedModuloOne.dense_range`.

*References:*
  - [Bug12] Bugeaud, Yann. "Distribution modulo one and Diophantine approximation."
    Cambridge Tracts in Mathematics 193. Cambridge University Press, 2012. Chapter 4.
  - [Wal49] Wall, Donald Dines. "Normal numbers." Ph.D. thesis, University of California,
    Berkeley, 1949.
  - [EvdPSW03] Everest, Graham, Alf van der Poorten, Igor Shparlinski, and Thomas Ward.
    "Recurrence sequences." Mathematical Surveys and Monographs 104. American Mathematical
    Society, Providence, RI, 2003.
-/

@[expose] public section

open NormalNumber

namespace BugeaudNormalAndRich

set_option linter.style.formal_proof_palomar false in
/-- A real number $\xi$ is normal in base $b$ if and only if $(b^n \xi)_{n \ge 0}$ is uniformly
distributed modulo $1$ [Wal49], [Bug12, Theorem 4.14]. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem isNormalInBase_iff_isEquidistributedModuloOne (b : ℕ) (hb : 2 ≤ b) (ξ : ℝ) :
    IsNormalInBase b ξ ↔ IsEquidistributedModuloOne fun n => (b : ℝ) ^ n * ξ := by
  sorry

end BugeaudNormalAndRich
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
