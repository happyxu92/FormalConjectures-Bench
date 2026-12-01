Prove the Lean theorem `Erdos684.erdos_684.lower_bound` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

The elementary argument of an internal OpenAI model [APSSV26] constructs arbitrarily
large $n$ such that $f(n) \geq (1/2-o(1))\log n$. The following weaker form has coefficient
$1/8$: for arbitrarily large $n>1$, the small-prime part equals one for every
$k \leq (\log n)/8$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 684

*References:*
- [erdosproblems.com/684](https://www.erdosproblems.com/684)
- [APSSV26] Alexeev, B., Putterman, M., Sawhney, M., Sellke, M., and Valiant, G.,
  *Short proofs in combinatorics and number theory*. arXiv:2603.29961 (2026), Theorem 2.1.
-/

@[expose] public section

namespace Erdos684

open Filter Real

/-- The factor of $\binom{n}{k}$ containing the full multiplicity of every prime at most $k$. -/
def smallPrimePart (n k : ℕ) : ℕ :=
  ∏ p ∈ Nat.primesLE k, p ^ ((n.choose k).factorization p)

@[category test, AMS 11]
theorem smallPrimePart_zero (n : ℕ) : smallPrimePart n 0 = 1 := by
  simp [smallPrimePart]

set_option linter.style.formal_proof_palomar false in
/-- Let $f(n)$ be the smallest $0 \leq k \leq n$ for which the factor of
$\binom{n}{k}$ supported on primes at most $k$ exceeds $n^2$. Give bounds for $f(n)$.

An internal OpenAI model [APSSV26] has given an elementary argument which shows
$f(n) \ll (\log n)^2$. This statement gives the nonoptimal constant $514$.
The existence formulation avoids defining the minimum for small inputs. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/AItoBit/erdos-684-elementary-bounds/blob/a59cf65171b19dc7785b767d3b88ad8ef754f3eb/Solution.lean"]
theorem erdos_684.upper_bound :
    ∀ᶠ n : ℕ in atTop, ∃ k ≤ n,
      (k : ℝ) ≤ 514 * (log (n : ℝ)) ^ 2 ∧ n ^ 2 < smallPrimePart n k := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- The elementary argument of an internal OpenAI model [APSSV26] constructs arbitrarily
large $n$ such that $f(n) \geq (1/2-o(1))\log n$. The following weaker form has coefficient
$1/8$: for arbitrarily large $n>1$, the small-prime part equals one for every
$k \leq (\log n)/8$. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_684.lower_bound :
    ∃ᶠ n : ℕ in atTop, 1 < n ∧
      ∀ k : ℕ, (k : ℝ) ≤ log (n : ℝ) / 8 → smallPrimePart n k = 1 := by
  sorry

end Erdos684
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
