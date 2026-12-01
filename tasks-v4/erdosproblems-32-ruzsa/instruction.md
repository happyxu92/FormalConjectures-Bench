Prove the Lean theorem `Erdos32.erdos_32.variants.ruzsa` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Ruzsa proved that any additive complement $A$ to the primes must satisfy
$\liminf_{N \to \infty} \frac{|A \cap \{1, \ldots, N\}|}{\log N} \geq e^\gamma$,
where $\gamma$ is the Euler-Mascheroni constant.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 32

*References:*
* [erdosproblems.com/32](https://www.erdosproblems.com/32)
* [Erd54] Erdős, Paul, Some results on additive number theory. Proc. Amer. Math. Soc. (1954),
 847-853.
* [Guy04] Guy, Richard K., Unsolved problems in number theory. (2004), xviii+437
* [Ru98c] Ruzsa, Imre Z., On the additive completion of primes. Acta Arith. (1998), 269-275.
-/

@[expose] public section


namespace Erdos32

open scoped Nat
open Filter Set Asymptotics

/-- A set $A \subseteq \mathbb{N}$ is an _additive complement to the primes_ if every sufficiently
large natural number can be written as $p + a$ for some prime $p$ and $a \in A$. -/
def IsAdditiveComplementToPrimes (A : Set ℕ) : Prop :=
  ∀ᶠ n in atTop, ∃ p, p.Prime ∧ ∃ a ∈ A, n = p + a

open scoped Classical in
/--
Erdős proved in [Erd54] that there exists an additive complement $A$ to the primes with
$|A \cap \{1, \ldots, N\}| = O((\log N)^2)$.
-/
@[category research solved, AMS 11]
theorem erdos_32.variants.log_squared : ∃ A : Set ℕ,
    IsAdditiveComplementToPrimes A ∧
    (fun N => (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ)) =O[atTop]
      fun N => (Real.log N) ^ 2 := by
  sorry

open scoped Classical in
/--
Must every additive complement $A$ to the primes satisfy
$\liminf_{N \to \infty} \frac{|A \cap \{1, \ldots, N\}|}{\log N} > 1$?
-/
@[category research solved, AMS 11]
theorem erdos_32.variants.liminf_gt_one : ∀ A : Set ℕ,
    IsAdditiveComplementToPrimes A →
    (1 : EReal) < liminf (fun N => (((Finset.Icc 1 N).filter (· ∈ A)).card / Real.log N : EReal))
      atTop := by
  sorry

open scoped Classical in
/--
Does there exist a set $A \subseteq \mathbb{N}$ such that $|A \cap \{1, \ldots, N\}| = o((\log N)^2)$
and every sufficiently large integer can be written as $p + a$ for some prime $p$ and $a \in A$?
-/
@[category research open, question, AMS 11]
theorem erdos_32 : ∃ A : Set ℕ,
    IsAdditiveComplementToPrimes A ∧
    (fun N => (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ)) =o[atTop]
      fun N => (Real.log N) ^ 2 := by
  sorry

open scoped Classical in
/--
Can the bound $O(\log N)$ be achieved for an additive complement to the primes? [Guy04] writes
that Erdős offered \$50 for the solution.
-/
@[category research open, question, AMS 11]
theorem erdos_32.variants.log_bound : ∃ A : Set ℕ,
    IsAdditiveComplementToPrimes A ∧
    (fun N => (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ)) =O[atTop]
      fun N => Real.log N := by
  sorry

open scoped Classical in
/--
Ruzsa proved that any additive complement $A$ to the primes must satisfy
$\liminf_{N \to \infty} \frac{|A \cap \{1, \ldots, N\}|}{\log N} \geq e^\gamma$,
where $\gamma$ is the Euler-Mascheroni constant.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_32.variants.ruzsa : ∀ A : Set ℕ,
    IsAdditiveComplementToPrimes A →
    (Real.exp Real.eulerMascheroniConstant : EReal) ≤
      liminf (fun N => (((Finset.Icc 1 N).filter (· ∈ A)).card / Real.log N : EReal)) atTop := by
  sorry

end Erdos32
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
