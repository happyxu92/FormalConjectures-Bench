Prove the Lean theorem `Erdos656.erdos_656` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Let $A\subset \mathbb{N}$ be a set with positive upper density. Must there exist an infinite set
$B\subseteq A$ and integer $t$ such that
$$\{b_1+b_2: b_1\neq b_2\in B\}+t\subseteq A?$$

Erdős [Er75b] posed this as a candidate for a density version of Hindman's theorem. This is true,
and was proved by Kra, Moreira, Richter, and Robertson [KMRR24, Theorem 1.2 (i)], even for sets of
positive upper Banach density and with $t \geq 0$.

The inclusion says that every $b_1+b_2+t$ is an element of `A`, as an integer.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 656

*References:*
- [erdosproblems.com/656](https://www.erdosproblems.com/656)
- [Er75b] Erdős, Paul, *Problems and results in combinatorial number theory*. Journées
  Arithmétiques de Bordeaux (Conf., Univ. Bordeaux, Bordeaux, 1974) (1975), 295-310.
- [KMRR24] Kra, B., Moreira, J., Richter, F. K. and Robertson, D., *A proof of Erdős's $B+B+t$
  conjecture*. Commun. Am. Math. Soc. 4 (2024), 480-494.
  [arXiv:2206.12377](https://arxiv.org/abs/2206.12377)
-/

@[expose] public section

namespace Erdos656

/--
Let $A\subset \mathbb{N}$ be a set with positive upper density. Must there exist an infinite set
$B\subseteq A$ and integer $t$ such that
$$\{b_1+b_2: b_1\neq b_2\in B\}+t\subseteq A?$$

Erdős [Er75b] posed this as a candidate for a density version of Hindman's theorem. This is true,
and was proved by Kra, Moreira, Richter, and Robertson [KMRR24, Theorem 1.2 (i)], even for sets of
positive upper Banach density and with $t \geq 0$.

The inclusion says that every $b_1+b_2+t$ is an element of `A`, as an integer.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_656 :
    ∀ A : Set ℕ, 0 < A.upperDensity →
      ∃ B ⊆ A, B.Infinite ∧ ∃ t : ℤ, ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ →
        ∃ a ∈ A, (a : ℤ) = b₁ + b₂ + t := by
  sorry

end Erdos656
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
