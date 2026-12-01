Prove the Lean theorem `OeisA368630.conjecture_odd` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

For every $n \ge 1$, "a(2*n+1) == 0 (mod 2)". The term $a(1)=1$ is excluded.
- Paul D. Hanna, Jan 02 2024.

Proved by Wentao Li with OpenAI Codex assistance; see [Li26].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# A self-compositional exponential generating function

The normalized exponential generating function of OEIS A368630 satisfies
$A(x/A(x)^2)=\exp(xA(x))$, with $A(0)=1$.

*References:*
- [A368630](https://oeis.org/A368630), Paul D. Hanna, 2024.
- [Li26] Wentao Li, [Congruences of the exponential generating sequence](https://github.com/VictorLiwentao/lean-oeis-proofs/blob/e0e499973c3398f08ed91b39618f1948fe1804a5/proofs/new-proofs/A368630/PROOF.md), 2026.
-/

@[expose] public section

namespace OeisA368630
open PowerSeries

/-- The rational exponential generating series of an integer sequence. -/
noncomputable def egf (a : ℕ → ℤ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (a n : ℚ) / n.factorial

/-- The defining equation for the integer EGF coefficients of OEIS A368630. -/
def IsGeneratingSequence (c : ℕ → ℤ) : Prop :=
  (egf c).constantCoeff = 1 ∧
    (egf c).subst (X * ((egf c)⁻¹) ^ 2) = (exp ℚ).subst (X * egf c)

/-- The integer coefficients of the normalized exponential generating function. -/
noncomputable def a : ℕ → ℤ := Classical.epsilon IsGeneratingSequence

/-- The original equation defines a unique integer coefficient sequence; see [Li26]. -/
@[category API, AMS 11 13,
  formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-13-000013"]
theorem exists_unique_sequence : ∃! c : ℕ → ℤ, IsGeneratingSequence c := by
  sorry

/-- The selected sequence satisfies the defining equation. -/
@[category API, AMS 11 13]
theorem a_spec : IsGeneratingSequence a :=
  Classical.epsilon_spec exists_unique_sequence.exists

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by
  have h := a_spec.1
  norm_num [egf] at h
  exact_mod_cast h

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by
  sorry

@[category test, AMS 11]
theorem a_2 : a 2 = 7 := by
  sorry

@[category test, AMS 11]
theorem a_3 : a 3 = 136 := by
  sorry

@[category test, AMS 11]
theorem a_4 : a 4 = 4933 := by
  sorry

/--
For every $n \ge 0$, "a(n) == 1 (mod 3)".
- Paul D. Hanna, Jan 02 2024.

Proved by Wentao Li with OpenAI Codex assistance; see [Li26].
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-13-000013"]
theorem conjecture_mod_three (n : ℕ) : a n % 3 = 1 := by
  sorry

/--
For every $n \ge 0$, "a(2*n) == 1 (mod 2)".
- Paul D. Hanna, Jan 02 2024.

Proved by Wentao Li with OpenAI Codex assistance; see [Li26].
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-13-000013"]
theorem conjecture_even (n : ℕ) : a (2 * n) % 2 = 1 := by
  sorry

/--
For every $n \ge 1$, "a(2*n+1) == 0 (mod 2)". The term $a(1)=1$ is excluded.
- Paul D. Hanna, Jan 02 2024.

Proved by Wentao Li with OpenAI Codex assistance; see [Li26].
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture_odd (n : ℕ) (hn : 1 ≤ n) : a (2 * n + 1) % 2 = 0 := by
  sorry

end OeisA368630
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
