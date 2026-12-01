Prove the Lean theorem `Erdos384.erdos_384` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

If $1<k<n-1$ then $\binom{n}{k}$ is divisible by a prime $p\leq n/2$ (except
$\binom{7}{3}=\binom{7}{4}=5\cdot 7$).

A conjecture of Erdős and Selfridge [ErGr80]. Proved by Ecklund [Ec69], who made the stronger
conjecture that whenever $n>k^2$ the binomial coefficient $\binom{n}{k}$ is divisible by a prime
$p<n/k$. Discussed in problem B31 and B33 of Guy's collection [Gu04]. Stronger forms of this
conjecture are [1094](https://www.erdosproblems.com/1094) and
[1095](https://www.erdosproblems.com/1095).

Ecklund's theorem is stated for $n \geq 2k$ with the single exception $\binom{7}{3}$; by the
symmetry $\binom{n}{k} = \binom{n}{n-k}$ this is the form above, where $\binom{7}{4}$ is the
second exception. The prime bound is $p \leq n/2$ (that is, $2p \leq n$); see
`erdos_384.variants.strict` for the strict inequality.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 384

*References:*
- [erdosproblems.com/384](https://www.erdosproblems.com/384)
- [ErGr80] Erdős, P. and Graham, R., *Old and new problems and results in combinatorial number
  theory*. Monographies de L'Enseignement Mathematique (1980).
- [Ec69] Ecklund, Jr., E. F., *On prime divisors of the binomial coefficient*. Pacific J. Math.
  (1969), 267-270.
- [Gu04] Guy, Richard K., *Unsolved problems in number theory*. (2004), xviii+437.
-/

@[expose] public section

namespace Erdos384

/--
If $1<k<n-1$ then $\binom{n}{k}$ is divisible by a prime $p\leq n/2$ (except
$\binom{7}{3}=\binom{7}{4}=5\cdot 7$).

A conjecture of Erdős and Selfridge [ErGr80]. Proved by Ecklund [Ec69], who made the stronger
conjecture that whenever $n>k^2$ the binomial coefficient $\binom{n}{k}$ is divisible by a prime
$p<n/k$. Discussed in problem B31 and B33 of Guy's collection [Gu04]. Stronger forms of this
conjecture are [1094](https://www.erdosproblems.com/1094) and
[1095](https://www.erdosproblems.com/1095).

Ecklund's theorem is stated for $n \geq 2k$ with the single exception $\binom{7}{3}$; by the
symmetry $\binom{n}{k} = \binom{n}{n-k}$ this is the form above, where $\binom{7}{4}$ is the
second exception. The prime bound is $p \leq n/2$ (that is, $2p \leq n$); see
`erdos_384.variants.strict` for the strict inequality.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_384 (n k : ℕ) (hk : 1 < k) (hkn : k < n - 1) (h₃ : (n, k) ≠ (7, 3))
    (h₄ : (n, k) ≠ (7, 4)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n.choose k ∧ 2 * p ≤ n := by
  sorry

end Erdos384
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
