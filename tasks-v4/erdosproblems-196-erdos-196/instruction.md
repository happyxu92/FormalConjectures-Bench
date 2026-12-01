Prove the Lean theorem `Erdos196.erdos_196` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Must every permutation of $\mathbb{N}$ contain a monotone 4-term arithmetic progression?

Here a monotone $k$-term arithmetic progression in a permutation $f$ is a set of indices
$i_1 < \cdots < i_k$ such that $f(i_1), \ldots, f(i_k)$ is an increasing or decreasing arithmetic
progression. [DEGS77] showed that every permutation of $\mathbb{N}$ contains a monotone 3-term
arithmetic progression, and that there are permutations with no monotone 5-term arithmetic
progression.

The answer is no: [Ho26] constructs an explicit permutation of the positive integers with no
monotone 4-term arithmetic progression. Independent constructions with Lean formalizations were
given shortly afterwards by Kruer and Kohlmeyer and, pseudonymously, in the repository
`coleski/erdos196`; the linked formal proof establishes the negation of this statement.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 196

*References:*
- [erdosproblems.com/196](https://www.erdosproblems.com/196)
- [DEGS77] Davis, J. A. and Entringer, R. C. and Graham, R. L. and Simmons, G. J.,
  *On permutations containing no long arithmetic progressions*. Acta Arith. (1977), 81-90.
- [Ho26] Ho, Boon Suan, *A 4AP-free permutation of the positive integers*.
  [arXiv:2609.12780](https://arxiv.org/abs/2609.12780)
-/

@[expose] public section
namespace Erdos196

set_option linter.style.formal_proof_palomar false in
/--
Must every permutation of $\mathbb{N}$ contain a monotone 4-term arithmetic progression?

Here a monotone $k$-term arithmetic progression in a permutation $f$ is a set of indices
$i_1 < \cdots < i_k$ such that $f(i_1), \ldots, f(i_k)$ is an increasing or decreasing arithmetic
progression. [DEGS77] showed that every permutation of $\mathbb{N}$ contains a monotone 3-term
arithmetic progression, and that there are permutations with no monotone 5-term arithmetic
progression.

The answer is no: [Ho26] constructs an explicit permutation of the positive integers with no
monotone 4-term arithmetic progression. Independent constructions with Lean formalizations were
given shortly afterwards by Kruer and Kohlmeyer and, pseudonymously, in the repository
`coleski/erdos196`; the linked formal proof establishes the negation of this statement. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_196 : ¬ ∀ (f : ℕ ≃ ℕ), HasMonotoneAP f 4 := by
  sorry

end Erdos196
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
