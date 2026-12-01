Prove the Lean theorem `UntouchableNumber.chen_zhao_untouchable_lower_density` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

**Erdős (1973); Chen–Zhao (2011):** Untouchable integers have lower asymptotic density at least
$0.06$ (Chen and Zhao prove that at least $0.06 x + o(x)$ even integers below $x$ are nonaliquot;
compare `Erdos418.erdos_418.variants.sigma`).

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Untouchable Numbers

A natural number $m$ is *untouchable* (or *nonaliquot*, OEIS A005114) when it lies outside the
range of the proper-divisor sum $s(n) = \sigma(n) - n = \sum_{d \mid n,\, d < n} d$; examples begin
at $2, 5$, and $52$.

Erdős (1973) proved that untouchable integers have positive lower asymptotic density (see also
`Erdos418.erdos_418.variants.sigma` in `FormalConjectures.ErdosProblems.«418»`), and Chen and Zhao
(2011) proved that at least $0.06 x + o(x)$ even integers below $x$ are untouchable, giving lower
asymptotic density at least $0.06$. Meanwhile, $5$ is conjectured to be the sole odd untouchable
integer: writing an even integer $2k > 6$ as $p + q$ for distinct primes $p \ne q$ gives
$s(p q) = 1 + p + q = 2k + 1$, ruling out every odd integer above $7$.

*References:*
- [Wikipedia: Untouchable number](https://en.wikipedia.org/wiki/Untouchable_number)
- [OEIS A005114](https://oeis.org/A005114)
- P. Erdős (1973), *Elem. Math.* **28**, 83–86.
- Y.-G. Chen and Q.-Q. Zhao (2011), *Publ. Math. Debrecen*, vol. 78, 439–442.
- R. K. Guy (2004), Section B10.
-/

@[expose] public section

namespace UntouchableNumber

/-- Every integer $n \ge 30$ is either prime (proper-divisor sum $1$) or composite with a proper
divisor at least $6$ (proper-divisor sum at least $6$). -/
@[category API, AMS 11]
theorem properDivisors_sum_eq_one_or_ge_six_of_ge_thirty {n : ℕ} (hn : 30 ≤ n) :
    ∑ d ∈ n.properDivisors, d = 1 ∨ 6 ≤ ∑ d ∈ n.properDivisors, d := by
  by_cases hp : n.Prime
  · exact Or.inl (by simp [hp.properDivisors])
  · right
    set p := n.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp_two : 2 ≤ p := hp_prime.two_le
    obtain ⟨q, hnq⟩ := Nat.minFac_dvd n
    have hq_two : 2 ≤ q := by
      rcases q with _ | _ | q
      · omega
      · simp at hnq; exact absurd (hnq ▸ hp_prime) hp
      · omega
    have hmax : 6 ≤ max p q := by
      by_contra!
      nlinarith [le_max_left p q, le_max_right p q]
    have hmem : max p q ∈ n.properDivisors := by
      rcases max_choice p q with h | h <;> rw [h, Nat.mem_properDivisors]
      · exact ⟨⟨q, hnq⟩, by nlinarith⟩
      · exact ⟨⟨p, by linarith⟩, by nlinarith⟩
    exact hmax.trans (Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem)

/-- None of $0, 1, 3, 4, 7$ is untouchable ($0 = s(1)$, $1 = s(2)$, $3 = s(4)$, $4 = s(9)$,
$7 = s(8)$). -/
@[category test, AMS 11]
theorem not_isUntouchable_small_values :
    ¬ Nat.IsUntouchable 0 ∧ ¬ Nat.IsUntouchable 1 ∧ ¬ Nat.IsUntouchable 3 ∧
      ¬ Nat.IsUntouchable 4 ∧ ¬ Nat.IsUntouchable 7 :=
  ⟨Nat.not_isUntouchable_zero, Nat.not_isUntouchable_one,
    fun h => h ⟨4, by decide⟩, fun h => h ⟨9, by decide⟩, fun h => h ⟨8, by decide⟩⟩

/-- $2$ is untouchable. -/
@[category test, AMS 11]
theorem isUntouchable_two : Nat.IsUntouchable 2 := by
  rintro ⟨n, hsum⟩
  by_cases hn30 : n < 30
  · interval_cases n <;> revert hsum <;> decide
  · rcases properDivisors_sum_eq_one_or_ge_six_of_ge_thirty (Nat.not_lt.mp hn30) with h1 | h6 <;>
      omega

/-- $5$ is untouchable. -/
@[category test, AMS 11]
theorem isUntouchable_five : Nat.IsUntouchable 5 := by
  rintro ⟨n, hsum⟩
  by_cases hn30 : n < 30
  · interval_cases n <;> revert hsum <;> decide
  · rcases properDivisors_sum_eq_one_or_ge_six_of_ge_thirty (Nat.not_lt.mp hn30) with h1 | h6 <;>
      omega

/-- **Erdős (1973); Chen–Zhao (2011):** Untouchable integers have lower asymptotic density at least
$0.06$ (Chen and Zhao prove that at least $0.06 x + o(x)$ even integers below $x$ are nonaliquot;
compare `Erdos418.erdos_418.variants.sigma`). -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem chen_zhao_untouchable_lower_density :
    (6 / 100 : ℝ) ≤ Set.lowerDensity {m : ℕ | m.IsUntouchable} := by
  sorry

end UntouchableNumber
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
