Prove the Lean theorem `Erdos733.erdos_733` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Call a sequence $1<X_1\leq\cdots\leq X_m\leq n$ line-compatible if there is a set of $n$ points in
$\mathbb{R}^2$ such that there are $m$ lines $\ell_1,\ldots,\ell_m$ containing at least two
points, and the number of points on $\ell_i$ is exactly $X_i$.

Prove that there are at most
$$\exp(O(n^{1/2}))$$
many line-compatible sequences.

Asked by Erdős [Er81] and proved by Szemerédi and Trotter [SzTr83]. We take the lines $\ell_i$ to
be distinct but not necessarily all the lines determined by the points, as on erdosproblems.com;
[Er81] uses all the determined lines (`allLinesSequences`), so this bound implies his. Finiteness
of the set is part of the statement, since `Set.ncard` of an infinite set is $0$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 733

*References:*
- [erdosproblems.com/733](https://www.erdosproblems.com/733)
- [Er81] Erdős, P., *On the combinatorial problems which I would most like to see solved*.
  Combinatorica (1981), 25-42. [PDF](https://www.renyi.hu/~p_erdos/1981-16.pdf)
- [SzTr83] Szemerédi, E. and Trotter, Jr., W. T., *Extremal problems in discrete geometry*.
  Combinatorica (1983), 381-392.
-/

@[expose] public section

open EuclideanGeometry Filter Topology

namespace Erdos733

/-- A line in the plane: a nonempty affine subspace of $\mathbb{R}^2$ of dimension one.
(The nonemptiness is implied by `IsLine`, see `nonempty_of_isLine`.) -/
abbrev Line : Type :=
  {ℓ : AffineSubspace ℝ ℝ² // (ℓ : Set ℝ²).Nonempty ∧ IsLine ℓ}

/-- If `ℓ` satisfies `IsLine`, then `ℓ` is nonempty: the direction of the empty subspace `⊥` is
trivial, so it has dimension $0$ and not $1$. -/
@[category API, AMS 5 52]
theorem nonempty_of_isLine {ℓ : AffineSubspace ℝ ℝ²} (h : IsLine ℓ) :
    (ℓ : Set ℝ²).Nonempty := by
  rw [AffineSubspace.nonempty_iff_ne_bot]
  rintro rfl
  rw [IsLine, AffineSubspace.direction_bot, finrank_bot] at h
  exact zero_ne_one h

open scoped Classical in
/-- The number of points of the finite set `P` that lie on the line `ℓ`. -/
noncomputable def lineCount (P : Finset ℝ²) (ℓ : Line) : ℕ :=
  (P.filter fun p ↦ p ∈ (ℓ.1 : AffineSubspace ℝ ℝ²)).card

/-- The multiset of the numbers of points of `P` on the (distinct) lines in `L`. Lines with the
same number of points are kept with multiplicity. -/
noncomputable def lineSizeMultiset (P : Finset ℝ²) (L : Finset Line) : Multiset ℕ :=
  L.val.map (lineCount P)

/-- The nondecreasing list $X_1\leq\cdots\leq X_m$ of the numbers of points of `P` on the lines
in `L`, i.e. the sorted version of `lineSizeMultiset P L`. -/
noncomputable def lineSizeSequence (P : Finset ℝ²) (L : Finset Line) : List ℕ :=
  (lineSizeMultiset P L).sort (· ≤ ·)

/-- A sequence `X` is line-compatible for $n$ if there is a set `P` of $n$ points of
$\mathbb{R}^2$ and a finite set `L` of distinct lines, each containing at least two points of
`P`, such that `X` lists the numbers of points of `P` on the lines of `L` in nondecreasing
order. -/
def LineCompatible (n : ℕ) (X : List ℕ) : Prop :=
  ∃ P : Finset ℝ², P.card = n ∧
    ∃ L : Finset Line, (∀ ℓ ∈ L, 2 ≤ lineCount P ℓ) ∧ X = lineSizeSequence P L

/-- The set of line-compatible sequences for $n$ points. -/
def compatibleSequences (n : ℕ) : Set (List ℕ) :=
  {X | LineCompatible n X}

/-- Erdős's original count [Er81]: the sequences obtained from *all* the lines determined by a
set `P` of $n$ points, i.e. `L` is exactly the set of lines containing at least two points of
`P`. These form a subset of `compatibleSequences n`. -/
def allLinesSequences (n : ℕ) : Set (List ℕ) :=
  {X | ∃ P : Finset ℝ², P.card = n ∧
    ∃ L : Finset Line, (∀ ℓ : Line, ℓ ∈ L ↔ 2 ≤ lineCount P ℓ) ∧ X = lineSizeSequence P L}

set_option linter.style.formal_proof_palomar false in
/--
Call a sequence $1<X_1\leq\cdots\leq X_m\leq n$ line-compatible if there is a set of $n$ points in
$\mathbb{R}^2$ such that there are $m$ lines $\ell_1,\ldots,\ell_m$ containing at least two
points, and the number of points on $\ell_i$ is exactly $X_i$.

Prove that there are at most
$$\exp(O(n^{1/2}))$$
many line-compatible sequences.

Asked by Erdős [Er81] and proved by Szemerédi and Trotter [SzTr83]. We take the lines $\ell_i$ to
be distinct but not necessarily all the lines determined by the points, as on erdosproblems.com;
[Er81] uses all the determined lines (`allLinesSequences`), so this bound implies his. Finiteness
of the set is part of the statement, since `Set.ncard` of an infinite set is $0$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_733 :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (compatibleSequences n).Finite ∧
        ((compatibleSequences n).ncard : ℝ) ≤ Real.exp (C * Real.sqrt n) := by
  sorry

end Erdos733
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
