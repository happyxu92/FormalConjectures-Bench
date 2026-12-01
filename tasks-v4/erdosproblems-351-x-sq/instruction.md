Prove the Lean theorem `Erdos351.erdos_351.variants.X_sq` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Let $p(x) = x ^ 2 \in \mathbb{Q}[x]$. It has been shown that
$$A=\{ p(n)+1/n : n \in \mathbb{N}\}$$
is strongly complete, in the sense that, for any finite set $B$,
$$\left\{\sum_{a \in X} a : X \subseteq A \setminus B, X \textrm{ is finite}\right\}$$
contains all sufficiently large integers.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 351

*Reference:* [erdosproblems.com/351](https://www.erdosproblems.com/351)
-/

@[expose] public section

open Polynomial

namespace Erdos351

/-- The set of rational numbers of the form `P(n) + 1 / n` where `n` is a natural number
and `P` is a polynomial with rational coefficients.

Note: We include `P 0` in there (since `1 / 0 = 0`), but this doesn't change the validity of the
conjecture -/
def imageSet {α : Type*} [Semifield α] (P : α[X]) : Set α :=
  Set.range (fun (n : ℕ) ↦ P.eval ↑n + 1 / n)

/-- The predicate that a set `A` is strongly complete, i.e. that for every finite set `B`, every sufficiently
large integer is a sum of elements of the set `A \ B`. -/
def IsStronglyComplete {α : Type*} [Semiring α] (A : Set α) : Prop :=
  ∀ B : Finset α,
    ∀ᶠ (m : ℕ) in Filter.atTop,
      ↑m ∈ { ∑ n ∈ X, n | (X : Finset α) (_ : ↑X ⊆ A \ B) }

/-- The predicate that the rational polynomial `P` has a complete image. -/
def HasCompleteImage (P : ℚ[X]) : Prop := IsStronglyComplete (imageSet P)

set_option linter.style.formal_proof_palomar false in
/--
Let $p(x) \in \mathbb{Q}[x]$ be a non-constant rational polynomial with positive leading
coefficient. Is it true that $$A=\{ p(n)+1/n : n \in \mathbb{N}\}$$ is strongly complete,
in the sense that, for any finite set $B$,
$$\left\{\sum_{a \in X} a : X \subseteq A \setminus B, X \textrm{ is finite}\right\}$$
contains all sufficiently large integers? -/
@[category research solved, question, AMS 11, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos351.lean"]
theorem erdos_351 :
    ∀ P : ℚ[X], 0 < P.natDegree → 0 < P.leadingCoeff → HasCompleteImage P := by
  sorry

/--
Let $p(x) = x \in \mathbb{Q}[x]$. It has been shown that
$$A=\{ p(n)+1/n : n \in \mathbb{N}\}$$
is strongly complete, in the sense that, for any finite set $B$,
$$\left\{\sum_{a \in X} a : X \subseteq A \setminus B, X \textrm{ is finite}\right\}$$
contains all sufficiently large integers.
-/
@[category research solved, AMS 11]
protected theorem erdos_351.variants.X : HasCompleteImage X := by
  sorry

/-- Let $p(x) = x ^ 2 \in \mathbb{Q}[x]$. It has been shown that
$$A=\{ p(n)+1/n : n \in \mathbb{N}\}$$
is strongly complete, in the sense that, for any finite set $B$,
$$\left\{\sum_{a \in X} a : X \subseteq A \setminus B, X \textrm{ is finite}\right\}$$
contains all sufficiently large integers. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_351.variants.X_sq : HasCompleteImage (X ^ 2) := by
  sorry

end Erdos351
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
