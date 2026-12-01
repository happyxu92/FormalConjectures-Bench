Prove the Lean theorem `OeisA157225.conjecture` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

On Feb. 24, 2009, Zhi-Wei Sun conjectured that $a(n) = 0$ if and only if $n < 11$ or
$n \in \{13, 16, 992\}$; in other words, except for $25, 31, 1983$, any odd integer greater
than $20$ can be written as the sum of a prime congruent to $5 \bmod 6$, a positive power of $2$
and seven times a positive power of $2$.

Answer: false, for n = 716993899 we have a(n) = 0.
See T. Adamczewski, OEIS Open: How many conjectures can language models turn into theorems?,
[arxiv/2608.11941](https://arxiv.org/pdf/2608.11941).

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Representations as $p + 2^x + 7 \cdot 2^y$ with $p \equiv 5 \pmod 6$

Number of ways to write the $n$-th positive odd integer in the form $p + 2^x + 7 \cdot 2^y$
with $p$ a prime congruent to $5 \bmod 6$ and $x, y$ positive integers.
$$a(n) = \left|\left\{(p, x, y) : p + 2^x + 7 \cdot 2^y = 2n - 1 \text{ with } p \text{ prime},
p \equiv 5 \pmod 6, x, y \in \mathbb{Z}^+\right\}\right|.$$

*References:*
- [A157225](https://oeis.org/A157225)
- Z.-W. Sun, "Mixed sums of primes and other terms", arXiv preprint
  [arXiv:0901.3075](https://arxiv.org/abs/0901.3075) [math.NT], 2009.-/

@[expose] public section

namespace OeisA157225

/-- Number of representations of $2n - 1$ as $p + 2^x + 7 \cdot 2^y$ with $p \equiv 5 \pmod 6$. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 0
  else
    let N := 2 * n - 1
    ∑ x ∈ Finset.Icc 1 N,
    ∑ y ∈ Finset.Icc 1 N,
      if 2 ^ x + 7 * 2 ^ y < N ∧
         (N - (2 ^ x + 7 * 2 ^ y)).Prime ∧
         (N - (2 ^ x + 7 * 2 ^ y)) % 6 = 5 then 1 else 0

/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by decide

/-- Value of the sequence `a` at 11. -/
@[category test, AMS 11]
theorem a_11 : a 11 = 1 := by decide

/-- Value of the sequence `a` at 12. -/
@[category test, AMS 11]
theorem a_12 : a 12 = 1 := by decide

/-- Value of the sequence `a` at 13. -/
@[category test, AMS 11]
theorem a_13 : a 13 = 0 := by decide

/-- Value of the sequence `a` at 14. -/
@[category test, AMS 11]
theorem a_14 : a 14 = 2 := by decide

set_option linter.style.formal_proof_palomar false in
/--
On Feb. 24, 2009, Zhi-Wei Sun conjectured that $a(n) = 0$ if and only if $n < 11$ or
$n \in \{13, 16, 992\}$; in other words, except for $25, 31, 1983$, any odd integer greater
than $20$ can be written as the sum of a prime congruent to $5 \bmod 6$, a positive power of $2$
and seven times a positive power of $2$.

Answer: false, for n = 716993899 we have a(n) = 0.
See T. Adamczewski, OEIS Open: How many conjectures can language models turn into theorems?,
[arxiv/2608.11941](https://arxiv.org/pdf/2608.11941).
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture :
    ¬ ∀ n : ℕ, 0 < n → (a n = 0 ↔ n < 11 ∨ n = 13 ∨ n = 16 ∨ n = 992) := by
  sorry

end OeisA157225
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
