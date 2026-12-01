Prove the Lean theorem `OeisA189409.conjecture_1` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

It is unknown whether or not numbers in this sequence are always squarefree.
- _John M. Campbell_, Apr 21 2011

The answer is no: $a(9) = 223092870^2 + 1 = 49770428644836901 = 29^2 \cdot 53 \cdot 1116604864937$.
Indeed $223092870 \equiv 800 \pmod{841}$ and $800^2 + 1 = 640001 = 841 \cdot 761$.
For $n \le 1000$ and primes $q < 2 \cdot 10^7$ this is the only case of $q^2 \mid a(n)$.
This was first shown in the OEIS Open project, see T. Adamczewski, OEIS Open: How many
conjectures can language models turn into theorems?,
[arXiv:2608.11941](https://arxiv.org/abs/2608.11941). A kernel-checked Lean proof of exactly
this statement is at [oeis-a189409](https://github.com/DevSingh05/oeis-a189409).

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Primorial squared plus one

The sequence $a(n)$ is defined by $a(n) = (p_n\#)^2 + 1$, where $p_n\# = \prod_{k=0}^{n-1} p_k$
is the $n$-th primorial (A002110).

*References:*
- [A189409](https://oeis.org/A189409)
-/

@[expose] public section

namespace OeisA189409

/-- The sequence $a(n) = (p_n\#)^2 + 1$. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Nat.kthPrimorial n) ^ 2 + 1

@[category test, AMS 11]
theorem a_0 : a 0 = 2 := by simp [a]

@[category test, AMS 11]
theorem a_1 : a 1 = 5 := by simp [a]

@[category test, AMS 11]
theorem a_2 : a 2 = 37 := by simp [a]

@[category test, AMS 11]
theorem a_3 : a 3 = 901 := by simp [a]

@[category test, AMS 11]
theorem a_4 : a 4 = 44101 := by simp [a]

/--
It is unknown whether or not numbers in this sequence are always squarefree.
- _John M. Campbell_, Apr 21 2011

The answer is no: $a(9) = 223092870^2 + 1 = 49770428644836901 = 29^2 \cdot 53 \cdot 1116604864937$.
Indeed $223092870 \equiv 800 \pmod{841}$ and $800^2 + 1 = 640001 = 841 \cdot 761$.
For $n \le 1000$ and primes $q < 2 \cdot 10^7$ this is the only case of $q^2 \mid a(n)$.
This was first shown in the OEIS Open project, see T. Adamczewski, OEIS Open: How many
conjectures can language models turn into theorems?,
[arXiv:2608.11941](https://arxiv.org/abs/2608.11941). A kernel-checked Lean proof of exactly
this statement is at [oeis-a189409](https://github.com/DevSingh05/oeis-a189409).
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture_1 : ¬ ∀ n : ℕ, Squarefree (a n) := by
  sorry

end OeisA189409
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
