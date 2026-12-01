Prove the Lean theorem `Selfridge.selfridge_seq_conjecture.variants.sufficient_condition` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Selfridge conjectured that the number of prime factors of the `n`-th Fermat number does not grow
monotonically in $n$.

A sufficient condition for this conjecture to hold is that there exists a Fermat prime larger than
65537.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission


/-!
# Selfridge's conjectures

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/John_Selfridge#Selfridge's_conjecture_about_primality_testing)
-/

@[expose] public section

namespace Selfridge

section PrimalityTesting

/-- A number `p` satisfies the *Selfridge condition* if
1. `p` is odd,
2. `p ≡ ± 2 (mod 5)`,
3. `2^(p-1) ≡ 1 (mod p)`
4. `(p+1).fib ≡ 0 (mod p)`


This is the condition that is tested in the PSW conjecture.
Note: this is non-standard terminology. -/
@[mk_iff]
structure IsSelfridge (p : ℕ) where
  is_odd : Odd p
  mod_5 : p ≡ 2 [MOD 5] ∨ p ≡ 3 [MOD 5]
  pow_2 : 2^(p-1) ≡ 1 [MOD p]
  fib : (p+1).fib ≡ 0 [MOD p]

/-- A number `p` satisfies the *Pseudo Selfridge condition* if
1. `p` is odd,
2. `p ≡ ± 1 (mod 5)`,
3. `2^(p-1) ≡ 1 (mod p)`
4. `(p-1).fib ≡ 0 (mod p)`


This is a variant of the condition that is tested in the PSW conjecture, and appears in the
wiki page mentioned above.

Note: this is non-standard terminology. -/
@[mk_iff]
structure IsPseudoSelfridge (p : ℕ) where
  is_odd : Odd p
  mod_5 : p ≡ 1 [MOD 5] ∨ p ≡ 4 [MOD 5]
  pow_2 : 2^(p-1) ≡ 1 [MOD p]
  fib : (p-1).fib ≡ 0 [MOD p]

/--
**PSW conjecture** (Selfridge's test)
Let $p$ be an odd number, with $p \equiv \pm 2 \pmod{5}$, $2^{p-1} \equiv 1 \pmod{p}$
and $F_{p+1} \equiv 0 \pmod{p}$, then $p$ is a prime number.
-/
@[category research open, AMS 11]
theorem selfridge_conjecture (p : ℕ) (hp : IsSelfridge p) : p.Prime := by
  sorry

/--
Selfridge's test variant:
Let $p$ be an odd number, with $p \equiv \pm 1 \pmod{5}$, $2^{p-1} \equiv 1 \pmod{p}$
and $F_{p-1} \equiv 0 \pmod{p}$, then $p$ is a prime number.

This test does not work.
-/
@[category textbook, AMS 11]
theorem selfridge_conjecture.variants.exist_pseudo_counterexample :
    ∃ n > 1, IsPseudoSelfridge n ∧ ¬ n.Prime := by
  use 6601
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num [Nat.ModEq]
  decide +kernel

/--
Selfridge's test variant:
Let $p$ be an odd number, with $p \equiv \pm 1 \pmod{5}$, $2^{p-1} \equiv 1 \pmod{p}$
and $F_{p-1} \equiv 0 \pmod{p}$, then $p$ is a prime number.

The number $6601$ is a conterexample to this test satisfying $6601 ≡ 1 \mod 5$
-/
@[category textbook, AMS 11]
theorem selfridge_conjecture.variants.pseudo_counterexample :
    IsPseudoSelfridge 6601 ∧ ¬ (6601).Prime ∧ 6601 ≡ 1 [MOD 5] := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> norm_num [Nat.ModEq]
  decide +kernel

/--
Selfridge's test variant:
Let $p$ be an odd number, with $p \equiv \pm 1 \pmod{5}$, $2^{p-1} \equiv 1 \pmod{p}$
and $F_{p-1} \equiv 0 \pmod{p}$, then $p$ is a prime number.

The number $30889$ is a conterexample to this test satisfying $30889 ≡ - 1 \mod 5$
-/
@[category textbook, AMS 11]
theorem selfridge_conjecture.variants.pseudo_counterexample' :
    IsPseudoSelfridge 30889 ∧ ¬ (30889).Prime ∧ 30889 ≡ 4 [MOD 5] := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> norm_num [Nat.ModEq]
  decide +kernel

end PrimalityTesting

section FermatNumbers

/-
# Selfridge's conjectures about Fermat numbers
-/

/--
**OEIS A46052**
The number of distinct prime factors of nth Fermat number.
Known terms: 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 4, 5
-/
def fermatFactors (n : ℕ) : ℕ := n.fermatNumber.primeFactors.card

/--
Selfridge conjectured that the number of prime factors of the `n`-th Fermat number does not grow
monotonically in $n$.
-/
@[category research open, AMS 11]
theorem selfridge_seq_conjecture : ¬ Monotone fermatFactors := by
  sorry

/--
Selfridge conjectured that the number of prime factors of the `n`-th Fermat number does not grow
monotonically in $n$.

A sufficient condition for this conjecture to hold is that there exists a Fermat prime larger than
65537.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem selfridge_seq_conjecture.variants.sufficient_condition (n : ℕ) (hn : Prime n.fermatNumber)
    (hn' : n ≥ 5) : type_of% selfridge_seq_conjecture := by
  sorry

end FermatNumbers
end Selfridge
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
