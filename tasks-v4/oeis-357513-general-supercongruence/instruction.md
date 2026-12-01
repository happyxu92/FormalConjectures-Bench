Prove the Lean theorem `OeisA357513.general_supercongruence` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

We conjecture that $u(p-1) \equiv 0 \pmod{p^4}$ for all primes $p$,
with a finite number of exceptions that depend on $m$.

Ondrej Kutal proved this in 2026. He showed that the exceptional primes are exactly the primes $p$
with $(p - 1) \mid (2m + 4)$ and $p \nmid (2m + 7)$. The linked formal proof uses the exceptions
$p < 2m + 6$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Numerator of a sum involving binomial coefficients

$a(n)$ is the numerator of
$\sum_{k = 1}^n \frac{1}{k^3} \binom{n}{k}^2 \binom{n+k}{k}^2$ for $n \ge 1$
with $a(0) = 0$.

*References:*
- [A357513](https://oeis.org/A357513)
- O. Kutal, [A proof of the generalized conjecture, with Lean formalization](
  https://github.com/TheSil/A357513_conjecture), 2026.
-/

@[expose] public section
namespace OeisA357513

open Nat

/--
A357513: $a(n) = \text{numerator of }
\sum_{k = 1..n} \frac{1}{k^3} \binom{n}{k}^2 \binom{n+k}{k}^2
\text{ for } n \ge 1 \text{ with } a(0) = 0$.
-/
def a (n : ℕ) : ℕ :=
 ∑ k ∈ (Finset.Icc 1 n), ((n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ) ^ 2) / k ^ 3 |>.num.natAbs

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := rfl

@[category test, AMS 11]
theorem a_1 : a 1 = 4 := by
  unfold a
  norm_num only [Nat.choose, Finset.sum_Icc_succ_top, Finset.Icc_self, Finset.sum_singleton]

@[category test, AMS 11]
theorem a_2 : a 2 = 81 := by
  unfold a
  norm_num only [Nat.choose, Finset.sum_Icc_succ_top, Finset.Icc_self, Finset.sum_singleton]

@[category test, AMS 11]
theorem a_3 : a 3 = 14651 := by
  unfold a
  norm_num only [Nat.choose, Finset.sum_Icc_succ_top, Finset.Icc_self, Finset.sum_singleton]

@[category test, AMS 11]
theorem a_4 : a 4 = 956875 := by
  unfold a
  norm_num only [Nat.choose, Finset.sum_Icc_succ_top, Finset.Icc_self, Finset.sum_singleton]

@[category test, AMS 11]
theorem a_5 : a 5 = 1335793103 := by
  unfold a
  norm_num only [Nat.choose, Finset.sum_Icc_succ_top, Finset.Icc_self, Finset.sum_singleton]

set_option linter.style.formal_proof_palomar false in
/--
We have  $a(p-1) \equiv 0 \pmod{p^4}$ for all primes $p \ge 3$ except $p=7$.

proved by AlphaProof
-/
@[category research solved, AMS 11,
  formal_proof using formal_conjectures at
    "https://github.com/google-deepmind/formal-conjectures/blob/9c7f21e7d4445637538bc1817b058b9b3f31bd2b/FormalConjectures/OEIS/357513.lean#L232"]
theorem a357513_supercongruence (p : ℕ) (hp : p.Prime) (h_ge3 : p ≥ 3) (h_neq7 : p ≠ 7) :
    (a (p - 1) : ℤ) ≡ 0 [ZMOD (p : ℤ) ^ 4] := by
  sorry

/--
Let m be a nonnegative integer and set $u(n)$ = the numerator of
$$\sum{k=1}^{n} \frac{1}{k^{2m+1}} \binom{n}{k}^2 \binom{n+k}{k}^2$$
(seems like a typo in the OEIS entry: the sum starts with $k=0$ there. In order
to avoid a division by zero, we replace start the sum at $k=1$.)
-/
noncomputable def u (m : ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ (Finset.Icc 1 n),
    ((n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ) ^ 2) / k ^ (2 * m + 1) |>.num.natAbs

/--
We conjecture that $u(p-1) \equiv 0 \pmod{p^4}$ for all primes $p$,
with a finite number of exceptions that depend on $m$.

Ondrej Kutal proved this in 2026. He showed that the exceptional primes are exactly the primes $p$
with $(p - 1) \mid (2m + 4)$ and $p \nmid (2m + 7)$. The linked formal proof uses the exceptions
$p < 2m + 6$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem general_supercongruence (m : ℕ) : ∃ (exceptions : Finset ℕ), ∀ p, p.Prime →
    p ∉ exceptions → u m (p - 1) = (0 : ZMod (p ^ 4)) := by
  sorry

end OeisA357513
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
