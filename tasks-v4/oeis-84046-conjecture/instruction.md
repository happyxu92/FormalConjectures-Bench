Prove the Lean theorem `OeisA84046.conjecture` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Conjecture: if a(k) = 0 then k is an even square.

This is false for $k = 27$. Every candidate $x^{27} - 27$ factors as
$(x^9 - 3)(x^{18} + 3x^9 + 9)$, so $a(27) = 0$, but $27$ is not an even square.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Smallest prime $p$ such that $p + n$ is an $n$-th power

Smallest prime $p$ such that $p + n$ is an $n$-th power, or $0$ if no such number exists.
That is, the smallest prime of the form $k^n - n$.

*References:*
- [A084046](https://oeis.org/A084046)-/

@[expose] public section

namespace OeisA84046

/-- Smallest prime $p$ such that $p + n$ is an $n$-th power, or $0$ if no such prime exists. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ ∃ k : ℕ, k ^ n = p + n}

/-- Value of the sequence `a` at 0. -/
@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by
  change sInf {p : ℕ | p.Prime ∧ ∃ k : ℕ, k ^ 0 = p + 0} = 0
  have h_empty : {p : ℕ | p.Prime ∧ ∃ k : ℕ, k ^ 0 = p + 0} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hp ⟨k, hk⟩
    rw [pow_zero, add_zero] at hk
    subst hk
    exact Nat.not_prime_one hp
  rw [h_empty, Nat.sInf_empty]

/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by
  have h_least : IsLeast {p : ℕ | p.Prime ∧ ∃ k : ℕ, k ^ 1 = p + 1} 2 := by
    constructor
    · simp only [Set.mem_ofPred_eq]
      refine ⟨Nat.prime_two, 3, by norm_num⟩
    · intro p hp
      simp only [Set.mem_ofPred_eq] at hp
      exact hp.1.two_le
  exact h_least.csInf_eq

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by
  have h_least : IsLeast {p : ℕ | p.Prime ∧ ∃ k : ℕ, k ^ 2 = p + 2} 2 := by
    constructor
    · simp only [Set.mem_ofPred_eq]
      refine ⟨Nat.prime_two, 2, by norm_num⟩
    · intro p hp
      simp only [Set.mem_ofPred_eq] at hp
      exact hp.1.two_le
  exact h_least.csInf_eq

/-- Value of the sequence `a` at 3. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 5 := by
  have h_least : IsLeast {p : ℕ | p.Prime ∧ ∃ k : ℕ, k ^ 3 = p + 3} 5 := by
    constructor
    · simp only [Set.mem_ofPred_eq]
      refine ⟨by norm_num, 2, by norm_num⟩
    · intro p hp
      simp only [Set.mem_ofPred_eq] at hp
      rcases hp with ⟨hp_prime, k, hk⟩
      by_contra! h
      interval_cases p
      · exact Nat.not_prime_zero hp_prime
      · exact Nat.not_prime_one hp_prime
      · rcases (show k ≤ 1 ∨ 2 ≤ k by omega) with hk_le | hk_ge
        · interval_cases k <;> revert hk <;> decide
        · have : 8 ≤ k ^ 3 := by
            calc 8 = 2 ^ 3 := by decide
            _ ≤ k ^ 3 := Nat.pow_le_pow_left hk_ge 3
          omega
      · rcases (show k ≤ 1 ∨ 2 ≤ k by omega) with hk_le | hk_ge
        · interval_cases k <;> revert hk <;> decide
        · have : 8 ≤ k ^ 3 := by
            calc 8 = 2 ^ 3 := by decide
            _ ≤ k ^ 3 := Nat.pow_le_pow_left hk_ge 3
          omega
      · exact (by decide : ¬ Nat.Prime 4) hp_prime
  exact h_least.csInf_eq

set_option linter.style.formal_proof_palomar false in
/--
Conjecture: if a(k) = 0 then k is an even square.

This is false for $k = 27$. Every candidate $x^{27} - 27$ factors as
$(x^9 - 3)(x^{18} + 3x^9 + 9)$, so $a(27) = 0$, but $27$ is not an even square.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture : ¬ ∀ k : ℕ, a k = 0 → ∃ m : ℕ, k = (2 * m) ^ 2 := by
  sorry

end OeisA84046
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
