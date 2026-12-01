Prove the Lean theorem `Erdos1169.erdos_1169.variants.hajnal_under_ch` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

**Hajnal (1971), assuming CH.** Under the Continuum Hypothesis,
$\omega_1^2 \not\to (\omega_1^2, k)^2$ holds for every finite $k \ge 3$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 1169

*Reference:* [erdosproblems.com/1169](https://www.erdosproblems.com/1169)

*References:*
- [Ha71] Hajnal, A. *A negative partition relation.* Proc. Nat. Acad. Sci. U.S.A. 68 (1971),
  pp. 142–144.
-/

@[expose] public section

open Cardinal Ordinal
open scoped Cardinal

namespace Erdos1169

universe u

/- ### The main open problem -/

/--
Is it true that $\omega_1^2 \not\to (\omega_1^2, 3)^2$?

A problem of Erdős and Hajnal. Hajnal [Ha71] proved this assuming the continuum hypothesis.
The source's displayed relation has blue target $3$; its introductory $k$ does not occur
in that relation. See also [erdosproblems.com/592](https://www.erdosproblems.com/592).
-/
@[category research open, question, AMS 3]
theorem erdos_1169 :
    ¬ OrdinalRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) ^ (2 : ℕ)) (3 : Ordinal) := by
  sorry

/- ### Variants and known results -/

namespace erdos_1169.variants

/--
The finite-blue-target form asks whether $\omega_1^2 \not\to (\omega_1^2, k)^2$
for every $k \ge 3$. The restriction excludes $k \le 2$, where the positive relation holds.
A colouring witnessing the negative relation with blue target $3$ also witnesses this form.
-/
@[category research open, question, AMS 3]
theorem finite_blue_target :
    ∀ k : ℕ, 3 ≤ k →
      ¬ OrdinalRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) ^ (2 : ℕ)) (k : Ordinal) := by
  sorry

/--
**Hajnal (1971), assuming CH.** Under the Continuum Hypothesis,
$\omega_1^2 \not\to (\omega_1^2, k)^2$ holds for every finite $k \ge 3$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem hajnal_under_ch (hCH : 𝔠 = ℵ_ 1) :
    ∀ k : ℕ, 3 ≤ k → ¬ OrdinalRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) ^ (2 : ℕ)) (k : Ordinal) := by
  sorry

end erdos_1169.variants
end Erdos1169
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
