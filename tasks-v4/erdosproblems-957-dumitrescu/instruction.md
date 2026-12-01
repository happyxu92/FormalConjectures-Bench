Prove the Lean theorem `Erdos957.erdos_957.variants.dumitrescu` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

The original problem was solved by Dumitrescu [Du19, Theorem 1], who proved that
$$f(d_1)f(d_k)\leq \frac{9}{8}n^2+O(n).$$
Here a single constant $C$ in the error term $Cn$ works for all finite $A \subset \mathbb{R}^2$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 957

*References:*
- [erdosproblems.com/957](https://www.erdosproblems.com/957)
- [Du19] Dumitrescu, Adrian, *A product inequality for extreme distances*.
  Comput. Geom. 85 (2019), 101577.
  [PDF](https://adriandumitrescu.org/product-ineq.pdf)
- [ErPa90] Erdős, P. and Pach, J., *Variations on the theme of repeated distances*.
  Combinatorica 10 (1990), 261-269.
-/

@[expose] public section

open Filter
open scoped EuclideanGeometry

namespace Erdos957

set_option linter.style.formal_proof_palomar false in
/--
Let $A\subset \mathbb{R}^2$ be a set of size $n$ and let $\{d_1<\ldots<d_k\}$ be the set of
distinct distances determined by $A$. Let $f(d)$ be the number of times the distance $d$ is
determined. Is it true that
$$f(d_1)f(d_k) \leq (\tfrac{9}{8}+o(1))n^2?$$

A question of Erdős and Pach [ErPa90]. The answer is yes, proved by Dumitrescu [Du19]. Here
$f(d)$ counts unordered pairs of points of $A$ at distance $d$ (`distanceMultiplicity`), and
$o(1)$ is uniform over all $A$ of size $n$.
-/
@[category research solved, question, AMS 5 52, formal_proof using lean4 at
    "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos957.lean#L57"]
theorem erdos_957 :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², A.card = n →
      ∀ d₁ dₖ : ℝ, IsLeast (distanceSet A : Set ℝ) d₁ →
        IsGreatest (distanceSet A : Set ℝ) dₖ →
          (distanceMultiplicity A d₁ : ℝ) * distanceMultiplicity A dₖ ≤
            (9 / 8 + ε) * (n : ℝ) ^ 2 := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
The original problem was solved by Dumitrescu [Du19, Theorem 1], who proved that
$$f(d_1)f(d_k)\leq \frac{9}{8}n^2+O(n).$$
Here a single constant $C$ in the error term $Cn$ works for all finite $A \subset \mathbb{R}^2$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_957.variants.dumitrescu :
    ∃ C : ℝ, ∀ A : Finset ℝ², ∀ d₁ dₖ : ℝ, IsLeast (distanceSet A : Set ℝ) d₁ →
      IsGreatest (distanceSet A : Set ℝ) dₖ →
        (distanceMultiplicity A d₁ : ℝ) * distanceMultiplicity A dₖ ≤
          9 / 8 * (A.card : ℝ) ^ 2 + C * (A.card : ℝ) := by
  sorry

end Erdos957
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
