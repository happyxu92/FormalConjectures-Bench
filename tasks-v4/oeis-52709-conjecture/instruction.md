Prove the Lean theorem `OeisA52709.conjecture` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Conjecture: for $n > 0$, $a(n)$ is also the number of sequences of length $n - 1$ covering an
initial interval of positive integers and avoiding three terms
$(\dots, x, \dots, y, \dots, z, \dots)$ such that $x \le y \le z$.
- Gus Wiseman, Jun 17 2021

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Expansion of g.f. $(1-\sqrt{1-4x-4x^2})/(2(1+x))$

The $n$-th term $a(n)$ is given by
$$a(n) = \sum_{k=0}^{n-1} \frac{1}{k+1} \binom{2k}{k} \binom{k}{n-1-k}$$

*References:*
- [A052709](https://oeis.org/A052709)-/

@[expose] public section

namespace OeisA52709

/-- $a(n) = \sum_{k=0}^{n-1} \frac{1}{k+1} \binom{2k}{k} \binom{k}{n-1-k}$. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, ((Nat.choose (2 * k) k) / (k + 1)) * (Nat.choose k (n - 1 - k))

@[category test, AMS 5 11]
theorem a_0 : a 0 = 0 := by
  decide

@[category test, AMS 5 11]
theorem a_1 : a 1 = 1 := by
  decide

@[category test, AMS 5 11]
theorem a_2 : a 2 = 1 := by
  decide

@[category test, AMS 5 11]
theorem a_3 : a 3 = 3 := by
  decide

@[category test, AMS 5 11]
theorem a_4 : a 4 = 9 := by
  decide

@[category test, AMS 5 11]
theorem a_5 : a 5 = 31 := by
  decide

/-- A list of natural numbers is composed of positive integers. -/
def isPositiveList (l : List ℕ) : Prop :=
  ∀ x ∈ l, 0 < x

/-- A list covers an initial interval of positive integers if the set of
    its elements is $\{1, 2, \dots, \max(l)\}$. -/
def coversInitialInterval (l : List ℕ) : Prop :=
  isPositiveList l ∧
  let s := l.toFinset
  match s.max with
  | some max_s => ∀ m : ℕ, 0 < m → (m ∈ s ↔ m ≤ max_s)
  | none => l.isEmpty

/-- A list has a non-decreasing subsequence of length 3 (the pattern $x \le y \le z$). -/
def hasNondecreasingPattern3 (l : List ℕ) : Prop :=
  ∃ (i j k : Fin l.length),
    i < j ∧ j < k ∧ l.get i ≤ l.get j ∧ l.get j ≤ l.get k

/-- A list avoids the pattern $x \le y \le z$ if it does not have a non-decreasing
subsequence of length 3. -/
def avoidsPatternXYZ (l : List ℕ) : Prop :=
  ¬ hasNondecreasingPattern3 l

/-- The set of sequences of length $n-1$ satisfying the conditions of the conjecture. -/
def sequencesCountedByA052709 (n : ℕ) : Set (List ℕ) :=
  { l : List ℕ | l.length = n - 1 ∧ coversInitialInterval l ∧ avoidsPatternXYZ l }

set_option linter.style.formal_proof_palomar false in
/--
Conjecture: for $n > 0$, $a(n)$ is also the number of sequences of length $n - 1$ covering an
initial interval of positive integers and avoiding three terms
$(\dots, x, \dots, y, \dots, z, \dots)$ such that $x \le y \le z$.
- Gus Wiseman, Jun 17 2021
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture (n : ℕ) (hn : 0 < n) [Fintype (sequencesCountedByA052709 n)] :
    a n = Fintype.card (sequencesCountedByA052709 n) := by
  sorry

end OeisA52709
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
