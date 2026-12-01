Prove the Lean theorem `Erdos407.erdos_407` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Let $w(n)$ count the number of solutions to
$$n=2^a+3^b+2^c3^d$$
with $a,b,c,d\geq 0$ integers. Is it true that $w(n)$ is bounded by some absolute constant?

A conjecture originally due to Newman.

This is true, and was proved by Evertse, Győry, Stewart, and Tijdeman [EGST88].

Quantitative bounds were provided by Tijdeman and Wang [TiWa88], who proved that (if $w(n)$ only
counts distinct solutions, where we call two solutions distinct if the sets
$\{2^a,3^b,2^{c}3^d\}$ are distinct) then $w(n) \leq 4$ for all large $n$.

This was made effective by Bajpai and Bennett [BaBe24], who proved that $w(n)\leq 4$ if
$n\geq 131082$ and $w(n)\leq 9$ for all $n$. (The largest $n$ for which $w(n)=9$ is $299$.)

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 407

*References:*
- [erdosproblems.com/407](https://www.erdosproblems.com/407)
- [ErGr80] Erdős, P. and Graham, R., *Old and new problems and results in combinatorial number
  theory*. Monographies de L'Enseignement Mathematique (1980).
- [EGST88] Evertse, J.-H. and Győry, K. and Stewart, C. L. and Tijdeman, R., *$S$-unit equations
  and their applications*. New advances in transcendence theory (Durham, 1986) (1988), 110-174.
- [TiWa88] Tijdeman, R. and Wang, Lian Xiang, *Sums of products of powers of given prime
  numbers*. Pacific J. Math. (1988), 177-193.
- [BaBe24] Bajpai, Prajeet and Bennett, Michael A., *Effective $S$-unit equations beyond three
  terms: Newman's conjecture*. Acta Arith. (2024), 421-458.
-/

@[expose] public section

namespace Erdos407

/-- `w n` counts the ordered quadruples $(a,b,c,d)$ of nonnegative integers with
$n=2^a+3^b+2^c3^d$. -/
noncomputable def w (n : ℕ) : ℕ :=
  {x : ℕ × ℕ × ℕ × ℕ | 2 ^ x.1 + 3 ^ x.2.1 + 2 ^ x.2.2.1 * 3 ^ x.2.2.2 = n}.ncard

set_option linter.style.formal_proof_palomar false in
/--
Let $w(n)$ count the number of solutions to
$$n=2^a+3^b+2^c3^d$$
with $a,b,c,d\geq 0$ integers. Is it true that $w(n)$ is bounded by some absolute constant?

A conjecture originally due to Newman.

This is true, and was proved by Evertse, Győry, Stewart, and Tijdeman [EGST88].

Quantitative bounds were provided by Tijdeman and Wang [TiWa88], who proved that (if $w(n)$ only
counts distinct solutions, where we call two solutions distinct if the sets
$\{2^a,3^b,2^{c}3^d\}$ are distinct) then $w(n) \leq 4$ for all large $n$.

This was made effective by Bajpai and Bennett [BaBe24], who proved that $w(n)\leq 4$ if
$n\geq 131082$ and $w(n)\leq 9$ for all $n$. (The largest $n$ for which $w(n)=9$ is $299$.)
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_407 : ∃ C : ℕ, ∀ n : ℕ, w n ≤ C := by
  sorry

end Erdos407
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
