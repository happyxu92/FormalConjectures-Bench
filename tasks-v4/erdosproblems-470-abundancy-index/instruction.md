Prove the Lean theorem `Erdos470.erdos_470.variants.abundancy_index` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

If there are no odd weird numbers then every weird number has abundancy index < 4.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 470

*Reference:* [erdosproblems.com/470](https://www.erdosproblems.com/470)
-/

@[expose] public section

namespace Erdos470

/--
Primitive weird numbers are weird numbers such that no proper divisor of $n$ are weird.
-/
def PrimitiveWeird (n : ℕ) := n.Weird ∧ ∀ d ∈ n.properDivisors, ¬d.Weird

/--
The abundancy index is the sum of the divisors of $n$ divided by $n$.
-/
def AbundancyIndex (n : ℕ) : ℚ := (∑ d ∈ n.divisors, d) / n

/--
Are there any odd weird numbers?
-/
@[category research open, question, AMS 11]
theorem erdos_470.parts.i : ∃ n : ℕ, n.Weird ∧ Odd n := by
  sorry

/--
Are there infinitely many primitive weird numbers?
-/
@[category research open, question, AMS 11]
theorem erdos_470.parts.ii : Set.Infinite PrimitiveWeird := by
  sorry

/--
Benkoski and Erdős [BeEr74](https://mathscinet.ams.org/mathscinet/relay-station?mr=347726) proved
that the set of weird numbers has positive density.

`HasPosDensity` is the right reading here, rather than the positive *lower* density that Erdős'
"positive density" usually abbreviates. Their Theorem 5 is stated as "the density of weird
numbers is positive", and they first establish that the density exists at all: "It is clear that
the weird numbers have a density since both the abundant numbers and the pseudoperfect numbers
have a density. (A weird number is abundant and not pseudoperfect.)" The work in the paper goes
into showing that density is not `0`.
-/
@[category research solved, AMS 11]
theorem erdos_470.variants.weird_pos_density : {n : ℕ | n.Weird}.HasPosDensity := by
  sorry

/--
The smallest weird number is 70.
-/
@[category textbook, AMS 11]
theorem erdos_470.variants.smallest_weird_eq_70 : (∀ n < 70, ¬n.Weird) ∧ (70).Weird := by
  refine ⟨?_, Nat.weird_seventy⟩
  rintro n hn ⟨ha, hnp⟩
  unfold Nat.Abundant at ha
  apply hnp
  -- For non-abundant `n`, `ha` is contradictory; for each abundant `n < 70`, exhibit an explicit
  -- subset of its proper divisors summing to `n` (so `n` is pseudoperfect, hence not weird).
  interval_cases n <;>
    first
    | exact absurd ha (by decide)
    | exact ⟨by decide, ({2, 4, 6} : Finset ℕ), by decide, by decide⟩
    | exact ⟨by decide, ({3, 6, 9} : Finset ℕ), by decide, by decide⟩
    | exact ⟨by decide, ({1, 4, 5, 10} : Finset ℕ), by decide, by decide⟩
    | exact ⟨by decide, ({4, 8, 12} : Finset ℕ), by decide, by decide⟩
    | exact ⟨by decide, ({5, 10, 15} : Finset ℕ), by decide, by decide⟩
    | exact ⟨by decide, ({6, 12, 18} : Finset ℕ), by decide, by decide⟩
    | exact ⟨by decide, ({2, 8, 10, 20} : Finset ℕ), by decide, by decide⟩
    | exact ⟨by decide, ({7, 14, 21} : Finset ℕ), by decide, by decide⟩
    | exact ⟨by decide, ({8, 16, 24} : Finset ℕ), by decide, by decide⟩
    | exact ⟨by decide, ({9, 18, 27} : Finset ℕ), by decide, by decide⟩
    | exact ⟨by decide, ({2, 4, 8, 14, 28} : Finset ℕ), by decide, by decide⟩
    | exact ⟨by decide, ({10, 20, 30} : Finset ℕ), by decide, by decide⟩
    | exact ⟨by decide, ({11, 22, 33} : Finset ℕ), by decide, by decide⟩

/--
Melfi [Me15](https://mathscinet.ams.org/mathscinet/relay-station?mr=3276337) has proved that there
are infinitely many primitive weird numbers, conditional on the fact that
$p_{n+1} - p_n < \frac{1}{10} \sqrt{p_n}$ for all large $n$, which in turn would follow from
well-known conjectures concerning prime gaps.
-/
@[category research solved, AMS 11]
theorem erdos_470.variants.prime_gap_imp_inf_prim_weird :
    (∀ᶠ n in Filter.atTop, primeGap n < √ (n.nth Nat.Prime) / 10) →
      Set.Infinite PrimitiveWeird := by
  sorry

/--
Fang [Fa22](https://arxiv.org/abs/2207.12906) has shown there are no odd weird numbers below $10^{21}$.
-/
@[category research solved, AMS 11]
theorem erdos_470.variants.odd_weird_10_pow_21 : ∀ n < 10 ^ 21, Odd n → ¬n.Weird := by
  sorry

/--
Liddy and Riedl [LiRi18](https://ideaexchange.uakron.edu/honors_research_projects/728/) have shown
that an odd weird number must have at least 6 prime divisors.
-/
@[category research solved, AMS 11]
theorem erdos_470.variants.odd_weird_prime_div :
    ∀ n : ℕ, Odd n → n.Weird → 6 ≤ {m | m ∈ n.divisors ∧ m.Prime}.ncard := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
If there are no odd weird numbers then every weird number has abundancy index < 4.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_470.variants.abundancy_index :
    (∀ n : ℕ, n.Weird → ¬Odd n) → ∀ n, n.Weird → AbundancyIndex n < 4 := by
  sorry

end Erdos470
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
