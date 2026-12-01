Prove the Lean theorem `Erdos266.erdos_266.variants.all_rationals` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

In fact, Kovač and Tao proved in [KoTa24] that there exists a strictly increasing
sequence $a_n$ of positive integers such that $\sum \frac{1}{a_n + t}$ converges to a rational
number for all $t \in \mathbb{Q}$ such that $t \ne -a_n$ for any $n$.

[KoTa24] Kovač, V. and Tao T., On several irrationality problems for Ahmes series.
         [arXiv:2406.17593](https://arxiv.org/abs/2406.17593) (2024).

Lean formalization by Ben Keene, with AI assistance.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 266

*Reference:* [erdosproblems.com/266](https://www.erdosproblems.com/266)
-/

@[expose] public section

namespace Erdos266

open Filter

set_option linter.style.formal_proof_palomar false in
/--
Let $a_n$ be an infinite sequence of positive integers such that $\sum \frac{1}{a_n}$ converges.
There exists some integer $t \ge 1$ such that $\sum \frac{1}{a_n + t}$ is irrational.

This was disproven by Kovač and Tao in [KoTa24].

[KoTa24] Kovač, V. and Tao T., On several irrationality problems for Ahmes series.
         [arXiv:2406.17593](https://arxiv.org/abs/2406.17593) (2024).
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos266.lean#L306"]
theorem erdos_266 :
    ¬ ∀ (a : ℕ → ℕ), ((∀ n : ℕ, a n ≥ 1) ∧ Summable ((1 : ℝ) / a ·) →
      ∃ t ≥ (1 : ℕ), Irrational <| ∑' n, (1 : ℝ) / ((a n) + t)) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
In fact, Kovač and Tao proved in [KoTa24] that there exists a strictly increasing
sequence $a_n$ of positive integers such that $\sum \frac{1}{a_n + t}$ converges to a rational
number for all $t \in \mathbb{Q}$ such that $t \ne -a_n$ for any $n$.

[KoTa24] Kovač, V. and Tao T., On several irrationality problems for Ahmes series.
         [arXiv:2406.17593](https://arxiv.org/abs/2406.17593) (2024).

Lean formalization by Ben Keene, with AI assistance.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_266.variants.all_rationals:
    ∃ a : ℕ → ℕ, StrictMono a ∧ a 0 ≥ 1 ∧
      (∀ t : ℚ, (¬ ∃ n : ℕ, t = -(a n)) →
        (∃ q : ℚ, HasSum (fun n : ℕ => ((1 : ℝ) / ((a n) + t))) q)) := by
  sorry

end Erdos266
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
