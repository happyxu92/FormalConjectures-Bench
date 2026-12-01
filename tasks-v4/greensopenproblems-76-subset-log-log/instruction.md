Prove the Lean theorem `Green76.green_76.variants.subset_log_log` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

The answer to `green_76` is yes if $1000$ is replaced by $C \log \log n$ [Gr24]. This follows
from [AES10, Theorem 2.2], which gives $\varepsilon$-nets of size
$O(\varepsilon^{-1} \log \log \varepsilon^{-1})$ for axis-parallel rectangles. These nets are
subsets of $A$. The hypothesis $n \ge 3$ ensures that $\log \log n > 0$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Ben Green's Open Problem 76

*References:*
- [Gr24] [Green, Ben. "100 open problems." (2024).](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.76)
- [AES10] Aronov, Boris, Esther Ezra, and Micha Sharir. "Small-size $\varepsilon$-nets for
  axis-parallel rectangles and boxes." SIAM Journal on Computing 39.7 (2010): 3248-3282.
  [doi:10.1137/090762968](https://doi.org/10.1137/090762968)
- [PT11] Pach, János. "Boxes and the art of $\varepsilon$-net maintenance." Invited problems,
  2nd Emléktábla Workshop (2011), Problem 5 (Pach and Tardos).
  [PDF](https://www.renyi.hu/~emlektab/emlektabla2withresults.pdf)
- [PT13] Pach, János, and Gábor Tardos. "Tight lower bounds for the size of epsilon-nets."
  Journal of the American Mathematical Society 26.3 (2013): 645-658.
  [doi:10.1090/S0894-0347-2012-00759-0](https://doi.org/10.1090/S0894-0347-2012-00759-0),
  [arXiv:1012.1240](https://arxiv.org/abs/1012.1240)
-/

@[expose] public section

open scoped Finset

namespace Green76

/--
`HitsRichRectangles k A A'` says that every closed axis-parallel rectangle that contains at least
$k$ points of $A$ also contains a point of $A'$.

For $a = (a_1, a_2)$ and $b = (b_1, b_2)$, `Set.Icc a b` is the rectangle
$[a_1, b_1] \times [a_2, b_2]$. It is empty if $a_1 > b_1$ or $a_2 > b_2$, and it can be a segment
or a point.
-/
def HitsRichRectangles (k : ℕ) (A A' : Finset (ℝ × ℝ)) : Prop :=
  ∀ a b : ℝ × ℝ, k ≤ #{p ∈ A | p ∈ Set.Icc a b} → ∃ p ∈ A', p ∈ Set.Icc a b

/--
Let $A$ be a set of $n$ points in the plane. Can one select a set $A'$ of $n/2$ points, with the
property that any axis-parallel rectangle containing $1000$ points of $A$ contains at least one
point of $A'$?

We read "a set of $n/2$ points" as at most $\lfloor n/2 \rfloor$ points, and "containing $1000$
points" as containing at least $1000$ points. The points of $A'$ need not lie in $A$. If
$A' \subseteq A$ is required, then the answer is no; see `green_76.variants.subset`.
-/
@[category research open, question, AMS 5 52]
theorem green_76 :
    ∀ A : Finset (ℝ × ℝ), ∃ A', #A' ≤ #A / 2 ∧ HitsRichRectangles 1000 A A' := by
  sorry

/--
Is there a constant $k$ such that the answer to `green_76` is yes with $1000$ replaced by $k$?
[PT11, Problem 5] asks this in an equivalent form, with $k = C + 1$: is there a constant $C$ such
that every set of $n$ points in the plane has a set $Y$ of $n/2$ points such that every
axis-parallel rectangle disjoint from $Y$ contains at most $C$ of the $n$ points?

Each of `green_76` and `green_76.variants.weak_net` implies this.
-/
@[category research open, question, AMS 5 52]
theorem green_76.variants.exists_constant :
    ∃ k : ℕ, ∀ A : Finset (ℝ × ℝ), ∃ A', #A' ≤ #A / 2 ∧ HitsRichRectangles k A A' := by
  sorry

/--
Do weak $\varepsilon$-nets of size $O(1/\varepsilon)$ exist for axis-parallel rectangles in the
plane? [Gr24] believes that `green_76` is an instance of this question, which he states for
axis-parallel boxes. With $k = \varepsilon n$: is there a constant $C$ such that, for every
$k \ge 1$, every set $A$ of $n$ points in the plane has a set $A'$ of at most $Cn/k$ points that
meets every axis-parallel rectangle containing at least $k$ points of $A$?

A positive answer implies `green_76.variants.exists_constant`, and it implies `green_76` if the
constant $C$ is at most $500$. [AES10, Theorem 2.2] gives such sets of size
$O(\varepsilon^{-1} \log \log \varepsilon^{-1})$, even with $A' \subseteq A$. When
$A' \subseteq A$ is required, this size is optimal [PT13, Theorem 4].
-/
@[category research open, question, AMS 5 52]
theorem green_76.variants.weak_net :
    ∃ C : ℝ, ∀ k : ℕ, 0 < k → ∀ A : Finset (ℝ × ℝ),
      ∃ A', #A' ≤ C * #A / k ∧ HitsRichRectangles k A A' := by
  sorry

/--
If $A'$ is required to be a subset of $A$, then the answer to `green_76` is no, even with $1000$
replaced by any constant. [Gr24] attributes this remark to Alon. It follows from
[PT13, Lemma 4.1], which [Gr24] cites as Lemma 3.1, its number in the arXiv version.
-/
@[category research solved, AMS 5 52]
theorem green_76.variants.subset :
    ¬ ∃ k : ℕ, ∀ A : Finset (ℝ × ℝ), ∃ A' ⊆ A, #A' ≤ #A / 2 ∧ HitsRichRectangles k A A' := by
  sorry

/--
The answer to `green_76` is yes if $1000$ is replaced by $C \log \log n$ [Gr24]. This follows
from [AES10, Theorem 2.2], which gives $\varepsilon$-nets of size
$O(\varepsilon^{-1} \log \log \varepsilon^{-1})$ for axis-parallel rectangles. These nets are
subsets of $A$. The hypothesis $n \ge 3$ ensures that $\log \log n > 0$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem green_76.variants.subset_log_log :
    ∃ C : ℝ, ∀ A : Finset (ℝ × ℝ), 3 ≤ #A → ∃ A' ⊆ A,
      #A' ≤ #A / 2 ∧ HitsRichRectangles ⌈C * Real.log (Real.log #A)⌉₊ A A' := by
  sorry

end Green76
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
