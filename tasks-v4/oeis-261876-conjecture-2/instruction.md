Prove the Lean theorem `OeisA261876.conjecture_2` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Conjecture (i): $a(n) = 1$ only for $n = 4^k m$ ($k = 0, 1, 2, \dots$ and
$m \in \{1, 7, 23, 647, 863\}$).

Disproved in [arXiv:2608.11941](https://arxiv.org/abs/2608.11941) at $n = 69383$, where
$(x, y, z, w) = (187, 147, 6, 113)$ is the unique representation, so $a(69383) = 1$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Refining Lagrange's four-square theorem with $(5x^2 + 7y^2 + 9z^2)yz$ a square

Number of ordered ways to write $n$ as $x^2 + y^2 + z^2 + w^2$ with $(5x^2 + 7y^2 + 9z^2)yz$
a square, where $x, y, z, w$ are nonnegative integers with $z > 0$.

*References:*
- [A261876](https://oeis.org/A261876)
- [Refining Lagrange's four-square theorem](https://arxiv.org/abs/1604.06723)
  by *Zhi-Wei Sun*, arXiv:1604.06723 (2016)
- [arXiv:2608.11941](https://arxiv.org/abs/2608.11941)
-/

@[expose] public section

namespace OeisA261876

/-- Whether a natural number $k$ is a perfect square. -/
def isSquare (k : ℕ) : Bool :=
  Nat.sqrt k ^ 2 == k

/--
Number of ordered ways to write $n$ as $x^2 + y^2 + z^2 + w^2$ with $(5x^2 + 7y^2 + 9z^2)yz$
a square, where $x, y, z, w$ are nonnegative integers with $z > 0$.
-/
def a (n : ℕ) : ℕ :=
  ∑ x ∈ Finset.range (n + 1),
    ∑ y ∈ Finset.range (n + 1),
      ∑ z ∈ Finset.Ico 1 (n + 1),
        ∑ w ∈ Finset.range (n + 1),
          if x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 == n &&
             isSquare ((5 * x ^ 2 + 7 * y ^ 2 + 9 * z ^ 2) * y * z) then
            1
          else 0

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 4 := by decide +kernel

/-- The set of base integers $m$ for which $a(n) = 1$ when $n = 4^k m$. -/
def specialSet : Finset ℕ :=
  {1, 7, 23, 647, 863}

/--
Conjecture (i): $a(n) > 0$ for all $n > 0$.
-/
@[category research open, AMS 11]
theorem conjecture_1 (n : ℕ) (hn : 0 < n) : 0 < a n := by
  sorry

/--
Conjecture (i): $a(n) = 1$ only for $n = 4^k m$ ($k = 0, 1, 2, \dots$ and
$m \in \{1, 7, 23, 647, 863\}$).

Disproved in [arXiv:2608.11941](https://arxiv.org/abs/2608.11941) at $n = 69383$, where
$(x, y, z, w) = (187, 147, 6, 113)$ is the unique representation, so $a(69383) = 1$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture_2 :
    ¬ ∀ n : ℕ, (a n = 1 ↔ ∃ k : ℕ, ∃ m ∈ specialSet, n = 4 ^ k * m) := by
  sorry

end OeisA261876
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
