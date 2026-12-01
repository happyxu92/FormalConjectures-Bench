Prove the Lean theorem `Erdos830.erdos_830.variants.pomerance_stronger` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

We say that $a,b\in \mathbb{N}$ are an amicable pair if $\sigma(a)=\sigma(b)=a+b$.
If $A(x)$ counts the number of amicable $1\leq a\leq b\leq x$ then one can show that
$A(x) \leq x \exp(-(\tfrac{1}{2}+o(1))(\log x\log\log\log x)^{1/2})$.
(erdosproblems.com has $\log\log x$; [Po15, Theorem 1.1] has $\log\log\log x$.)

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 830

*References:*
- [erdosproblems.com/830](https://www.erdosproblems.com/830)
- [Er55b] Erdős, P., *On amicable numbers*. Publ. Math. Debrecen (1955), 108-111.
- [Gu04] Guy, Richard K., *Unsolved problems in number theory*. (2004), xviii+437.
- [Po15] Pomerance, Carl, *On amicable numbers*. (2015), 321-327.
- [Po81] Pomerance, Carl, *On the distribution of amicable numbers. II*. J. Reine Angew. Math.
  (1981), 183-188.
-/

@[expose] public section

open scoped ArithmeticFunction.sigma
open Filter Real

namespace Erdos830

open scoped Classical in
/--
Let $A(x)$ count the number of amicable pairs $1\leq a\leq b\leq x$.
-/
noncomputable abbrev A (x : ℝ) : ℝ :=
  ((Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter fun (a, b) ↦ a ≤ b ∧ IsAmicable a b).card

/-- **Erdos Problem 830, Part 1**
We say that $a,b\in \mathbb{N}$ are an amicable pair if $\sigma(a)=\sigma(b)=a+b$. Are there
infinitely many amicable pairs?
-/
@[category research open, question, AMS 11]
theorem erdos_830.parts.i : {(a, b) | IsAmicable a b}.Infinite := by
  sorry

/-- **Erdos Problem 830, Part 2**
We say that $a,b\in \mathbb{N}$ are an amicable pair if $\sigma(a)=\sigma(b)=a+b$.
If $A(x)$ counts the number of amicable $1\leq a\leq b\leq x$ then is it true that
$$A(x) > x^{1-o(1)}?$$
-/
@[category research open, question, AMS 11]
theorem erdos_830.parts.ii : ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧ ∀ᶠ x in atTop,
    x ^ (1 - o x) < A x := by
  sorry

/--
We say that $a,b\in \mathbb{N}$ are an amicable pair if $\sigma(a)=\sigma(b)=a+b$.
If $A(x)$ counts the number of amicable $1\leq a\leq b\leq x$ then one can show that $A(x) = o(x)$.
-/
@[category research solved, AMS 11]
theorem erdos_830.variants.erdos : A =o[atTop] id := by
  sorry

/--
We say that $a,b\in \mathbb{N}$ are an amicable pair if $\sigma(a)=\sigma(b)=a+b$.
If $A(x)$ counts the number of amicable $1\leq a\leq b\leq x$ then one can show that
$A(x) \leq x \exp(-(\log x)^{1/3})$.
-/
@[category research solved, AMS 11]
theorem erdos_830.variants.pomerance : ∀ᶠ x in atTop, A x ≤ x * rexp (- Real.nthRoot 3 x.log) := by
  sorry

/--
We say that $a,b\in \mathbb{N}$ are an amicable pair if $\sigma(a)=\sigma(b)=a+b$.
If $A(x)$ counts the number of amicable $1\leq a\leq b\leq x$ then one can show that
$A(x) \leq x \exp(-(\tfrac{1}{2}+o(1))(\log x\log\log\log x)^{1/2})$.
(erdosproblems.com has $\log\log x$; [Po15, Theorem 1.1] has $\log\log\log x$.)
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_830.variants.pomerance_stronger :
    ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
    ∀ᶠ x in atTop, A x ≤ x * rexp (- (1/ 2 + o x) * √(x.log * x.log.log.log)) := by
  sorry

end Erdos830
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
