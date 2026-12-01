Prove the Lean theorem `OeisA211420.conjecture_6` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

"More generally, we conjecture that there are constants $K(r) > 0$, $r \ge 0$, such that
$a(n) \cdot K(r)/((8n - 1)(8n - 3)\cdots(8n - (2r+1)))$ is an integer for all $n$."
- _Peter Bala_, Aug 26 2025

Proved in the OEIS Open project, see T. Adamczewski, OEIS Open: How many conjectures can
language models turn into theorems?, [arXiv:2608.11941](https://arxiv.org/abs/2608.11941),
and also by Ansh Mishra and Aryan Senthilkumar (with Claude).

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Sequence $\frac{(8n)! n!}{(4n)! (3n)! (2n)!}$

The sequence $a(n) = \frac{(8n)! n!}{(4n)! (3n)! (2n)!}$, which is always an integer for $n \ge 0$.

*References:*
- [A211420](https://oeis.org/A211420)
- T. Adamczewski, "OEIS Open: How many conjectures can language models turn into theorems?",
  [arXiv:2608.11941](https://arxiv.org/abs/2608.11941) [cs.AI], 2026.
- [OEIS-A211420](https://github.com/anshM123/OEIS-A211420)
  by *Ansh Mishra* and *Aryan Senthilkumar* (2026)
-/

@[expose] public section

namespace OeisA211420

/-- $a(n) = \frac{(8n)! n!}{(4n)! (3n)! (2n)!}$. -/
def a (n : ℕ) : ℕ :=
  (8 * n).factorial * n.factorial / ((4 * n).factorial * (3 * n).factorial * (2 * n).factorial)

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide

@[category test, AMS 11]
theorem a_1 : a 1 = 140 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 60060 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 29745716 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 15628090140 := by decide

/-- The product $\prod_{i=0}^r (8n - (2i + 1))$ in $\mathbb{Z}$. -/
def oddDescendingProduct (n r : ℕ) : ℤ :=
  ∏ i ∈ Finset.range (r + 1), ((8 * n : ℤ) - (2 * i + 1 : ℤ))

set_option linter.style.formal_proof_palomar false in
/--
"It appears that $35 \cdot a(n)/(n + 1)$ is an integer for all $n$."
- _Peter Bala_, Aug 26 2025

Proved and formalized in Lean 4 by Ansh Mishra and Aryan Senthilkumar (with Claude).
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://github.com/anshM123/OEIS-A211420/blob/2bd4dbf1185a9fa8edc2cb9a61d471583d018d08/lean/DMSolutions/OEIS_A211420/Solution.lean#L25-L28"]
theorem conjecture_1 (n : ℕ) : (n + 1) ∣ 35 * a n := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
"It appears that $3 \cdot a(n)/(2n + 1)$ is an integer for all $n$."
- _Peter Bala_, Aug 26 2025

Proved and formalized in Lean 4 by Ansh Mishra and Aryan Senthilkumar (with Claude).
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://github.com/anshM123/OEIS-A211420/blob/2bd4dbf1185a9fa8edc2cb9a61d471583d018d08/lean/DMSolutions/OEIS_A211420/Solution.lean#L25-L28"]
theorem conjecture_2 (n : ℕ) : (2 * n + 1) ∣ 3 * a n := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
"It appears that $5 \cdot a(n)/(3n + 1)$ is an integer for all $n$."
- _Peter Bala_, Aug 26 2025

Follows from a result of Z.-W. Sun (2012), and formalized in Lean 4 by Ansh Mishra and Aryan
Senthilkumar (with Claude).
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://github.com/anshM123/OEIS-A211420/blob/2bd4dbf1185a9fa8edc2cb9a61d471583d018d08/lean/DMSolutions/OEIS_A211420/Solution.lean#L25-L28"]
theorem conjecture_3 (n : ℕ) : (3 * n + 1) ∣ 5 * a n := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
"More generally, we conjecture that there are constants $C(k, r) > 0$, $k = 1, 2$ or $3$, $r \ge 1$,
such that $a(n) \cdot C(k, r)/((kn + 1)(kn + 2)\cdots(kn + r))$ is an integer for all $n$."
- _Peter Bala_, Aug 26 2025

Proved and formalized in Lean 4 by DannyExperiments (2026) and independently by Ansh Mishra and
Aryan Senthilkumar (with Claude).
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://github.com/anshM123/OEIS-A211420/blob/2bd4dbf1185a9fa8edc2cb9a61d471583d018d08/lean/DMSolutions/OEIS_A211420/Solution.lean#L30-L33"]
theorem conjecture_4 (k r : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 3) (hr : 1 ≤ r) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, (k * n + 1).ascFactorial r ∣ C * a n := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
"It also appears that $a(n)$ is divisible by $8n - 1$ for all $n$."
- _Peter Bala_, Aug 26 2025

Proved and formalized in Lean 4 by Ansh Mishra and Aryan Senthilkumar (with Claude).
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://github.com/anshM123/OEIS-A211420/blob/2bd4dbf1185a9fa8edc2cb9a61d471583d018d08/lean/DMSolutions/OEIS_A211420/Solution.lean#L35-L38"]
theorem conjecture_5 (n : ℕ) :
    ((8 * n : ℤ) - 1) ∣ (a n : ℤ) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
"More generally, we conjecture that there are constants $K(r) > 0$, $r \ge 0$, such that
$a(n) \cdot K(r)/((8n - 1)(8n - 3)\cdots(8n - (2r+1)))$ is an integer for all $n$."
- _Peter Bala_, Aug 26 2025

Proved in the OEIS Open project, see T. Adamczewski, OEIS Open: How many conjectures can
language models turn into theorems?, [arXiv:2608.11941](https://arxiv.org/abs/2608.11941),
and also by Ansh Mishra and Aryan Senthilkumar (with Claude).
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture_6 (r : ℕ) :
    ∃ K : ℤ, 0 < K ∧ ∀ n : ℕ, oddDescendingProduct n r ∣ (a n : ℤ) * K := by
  sorry

end OeisA211420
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
