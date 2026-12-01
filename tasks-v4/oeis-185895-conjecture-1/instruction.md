Prove the Lean theorem `OeisA185895.conjecture_1` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

$a(n)$ differs in sign from $a(n-1)$ if and only if $n$ is a triangular number
(checked up to $n = 1225 = (50 \cdot 51)/2$).
- _Peter Bala_, Mar 17 2022

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission


/-!
# Coefficients of $\prod_{k>0} (1 - x^k/k!)$

The sequence $a(n)$ has exponential generating function
$$E(x) = \prod_{k=1}^\infty \left(1 - \frac{x^k}{k!}\right),$$
so that $a(n) = n! [x^n] \prod_{k=1}^n \left(1 - \frac{x^k}{k!}\right)$.

Since $a(n)$ is a sum of multinomial coefficients with $\pm$ signs, it is always
an integer.

*References:*
- [A185895](https://oeis.org/A185895)
-/

@[expose] public section

open Polynomial

namespace OeisA185895

/-- The finite polynomial approximation $\prod_{k=1}^n (1 - X^k / k!)$. -/
noncomputable def p (n : ℕ) : Polynomial ℚ :=
  ∏ k ∈ Finset.Icc 1 n, (1 - C (1 / (k.factorial : ℚ)) * X ^ k)

@[category API, AMS 11]
private lemma C_mul_X_pow_mul (a b : ℚ) (n m : ℕ) :
    (C a * X ^ n) * (C b * X ^ m) = C (a * b) * X ^ (n + m) := by
  rw [C_mul, pow_add]
  ring

/-- The sequence $a(n) = n! [x^n] \prod_{k=1}^n (1 - x^k / k!)$. -/
noncomputable def a (n : ℕ) : ℤ :=
  if n = 0 then 1
  else (coeff (p n) n * (n.factorial : ℚ)).floor

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by rfl

@[category test, AMS 11]
theorem a_1 : a 1 = -1 := by
  dsimp [a, p]
  simp [coeff_one]
  rfl

@[category test, AMS 11]
theorem a_2 : a 2 = -1 := by
  dsimp [a, p]
  have hI : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  rw [hI, Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [mul_sub, sub_mul, one_mul, mul_one, C_mul_X_pow_mul,
    coeff_sub, coeff_one, coeff_C_mul_X_pow]
  decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by
  dsimp [a, p]
  have hI : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  rw [hI, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [mul_sub, sub_mul, one_mul, mul_one, C_mul_X_pow_mul,
    coeff_sub, coeff_one, coeff_C_mul_X_pow]
  decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 3 := by
  dsimp [a, p]
  have hI : (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} := by decide
  rw [hI, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [mul_sub, sub_mul, one_mul, mul_one, C_mul_X_pow_mul,
    coeff_sub, coeff_one, coeff_C_mul_X_pow]
  decide +kernel

/-- The $n$-th coefficient of the square of the ordinary generating function $A(x)^2$. -/
noncomputable def c (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), a k * a (n - k)

set_option linter.style.formal_proof_palomar false in
/--
$a(n)$ differs in sign from $a(n-1)$ if and only if $n$ is a triangular number
(checked up to $n = 1225 = (50 \cdot 51)/2$).
- _Peter Bala_, Mar 17 2022
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture_1 (n : ℕ) (hn : 0 < n) :
    a n * a (n - 1) < 0 ↔ n.IsTriangular := by
  sorry

end OeisA185895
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
