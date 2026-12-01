Prove the Lean theorem `Erdos81.erdos_81.variants.split` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Chen, Erdős, and Ordman [CEO94] have shown that any split graph can be partitioned
into $\frac{3}{16}n^2+O(n)$ many cliques.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 81

*References:*
- [erdosproblems.com/81](https://www.erdosproblems.com/81)
- [EOZ93] Erdős, Paul and Ordman, Edward T. and Zalcstein, Yechezkel,
  *Clique partitions of chordal graphs*. Combin. Probab. Comput. (1993), 409–415.
- [CEO94] Chen, Guan-Tao and Erdős, Paul and Ordman, Edward T.,
  *Clique partitions of split graphs*. Combinatorics, graph theory, algorithms and applications
  (Beijing, 1993) (1994), 21–30.
-/

@[expose] public section

namespace Erdos81

open SimpleGraph

/-- Let $G$ be a chordal graph on $n$ vertices - that is, $G$ has no induced cycles of
length greater than $3$. Can the edges of $G$ be partitioned into $n^2/6+O(n)$ many cliques? -/
@[category research open, question, AMS 5]
theorem erdos_81 :
    ∃ C : ℝ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), G.IsChordal →
      ∃ P : Finset (Finset (Fin n)), G.IsCliqueEdgePartition P ∧
        (P.card : ℝ) ≤ (n : ℝ) ^ 2 / 6 + C * n := by
  sorry

/-- Chen, Erdős, and Ordman [CEO94] have shown that any split graph can be partitioned
into $\frac{3}{16}n^2+O(n)$ many cliques. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_81.variants.split :
    ∃ C : ℝ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), G.IsSplitGraph →
      ∃ P : Finset (Finset (Fin n)), G.IsCliqueEdgePartition P ∧
        (P.card : ℝ) ≤ 3 * (n : ℝ) ^ 2 / 16 + C * n := by
  sorry

end Erdos81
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
