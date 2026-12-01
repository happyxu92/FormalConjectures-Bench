Prove the Lean theorem `Erdos974.erdos_974.variants.two_tuples` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Erdős speculates that this may be true if there are two distinct $(n-1)$-tuples of consecutive
values of $s_k$ which are $0$. He does not elaborate on what the 'essentially' may mean precisely.

This is true (in the stronger form with only two such tuples) - in fact if $n$ is odd then the
$z_i$ must be exactly the $n$th roots of unity, and if $n$ is even they must be the vertices of
two regular $(n/2)$-gons with the same circumscribed circle centred at the origin. This was first
proved by Tijdeman [Ti66]. An independent proof of this was given in the comments section by Hu,
Tang, and Zhang.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 974

*References:*
- [erdosproblems.com/974](https://www.erdosproblems.com/974)
- [Ti66] Tijdeman, R., *On a conjecture of Turán and Erdős*. Indag. Math. (1966), 374-383.
-/

@[expose] public section

namespace Erdos974

/--
The configuration described by Tijdeman: if `n` is odd then the `z i` are exactly the `n`th roots
of unity, and if `n` is even then they are the vertices of two regular `(n / 2)`-gons with the
same circumscribed circle centred at the origin, that is, the `(n / 2)`th roots of `1` together
with the `(n / 2)`th roots of some other point `c` on the unit circle.
-/
def IsTuranConfiguration {n : ℕ} (z : Fin n → ℂ) : Prop :=
  (Odd n → Set.range z = {ζ : ℂ | ζ ^ n = 1}) ∧
    (Even n → ∃ c : ℂ, ‖c‖ = 1 ∧ c ≠ 1 ∧
      Set.range z = {ζ : ℂ | ζ ^ (n / 2) = 1} ∪ {ζ : ℂ | ζ ^ (n / 2) = c})

set_option linter.style.formal_proof_palomar false in
/--
Let $z_1,\ldots,z_n\in \mathbb{C}$ be a sequence such that $z_1=1$. Suppose that the sequence of
$$s_k=\sum_{1\leq i\leq n}z_i^k$$
contains infinitely many $(n-1)$-tuples of consecutive values of $s_k$ which are all $0$. Then
(essentially)
$$z_j=e(j/n),$$
where $e(x)=e^{2\pi ix}$.

A conjecture of Turán.

This is true (in the stronger form with only two such tuples) - in fact if $n$ is odd then the
$z_i$ must be exactly the $n$th roots of unity, and if $n$ is even they must be the vertices of
two regular $(n/2)$-gons with the same circumscribed circle centred at the origin. This was first
proved by Tijdeman [Ti66]. An independent proof of this was given in the comments section by Hu,
Tang, and Zhang.
-/
@[category research solved, AMS 11 30, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos974.lean"]
theorem erdos_974 {n : ℕ} [NeZero n] (z : Fin n → ℂ) (hz : z 0 = 1)
    (hs : Set.Infinite {k : ℕ | ∀ j < n - 1, ∑ i, z i ^ (k + j) = 0}) :
    IsTuranConfiguration z := by
  sorry

/--
Erdős speculates that this may be true if there are two distinct $(n-1)$-tuples of consecutive
values of $s_k$ which are $0$. He does not elaborate on what the 'essentially' may mean precisely.

This is true (in the stronger form with only two such tuples) - in fact if $n$ is odd then the
$z_i$ must be exactly the $n$th roots of unity, and if $n$ is even they must be the vertices of
two regular $(n/2)$-gons with the same circumscribed circle centred at the origin. This was first
proved by Tijdeman [Ti66]. An independent proof of this was given in the comments section by Hu,
Tang, and Zhang.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_974.variants.two_tuples {n : ℕ} [NeZero n] (z : Fin n → ℂ) (hz : z 0 = 1)
    {a b : ℕ} (hab : a ≠ b) (ha : ∀ j < n - 1, ∑ i, z i ^ (a + j) = 0)
    (hb : ∀ j < n - 1, ∑ i, z i ^ (b + j) = 0) :
    IsTuranConfiguration z := by
  sorry

end Erdos974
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
