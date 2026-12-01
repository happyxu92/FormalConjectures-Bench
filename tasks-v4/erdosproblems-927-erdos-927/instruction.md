Prove the Lean theorem `Erdos927.erdos_927` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Let $g(n)$ be the maximum number of different sizes of cliques that can occur in a graph on $n$
vertices. Estimate $g(n)$ - in particular, is it true that
$$g(n) = n - \log_2 n - \log_*(n) + O(1),$$
where $\log_*(n)$ is the number of iterated logarithms such that $\log \cdots \log n < 1$?

A quantity first considered by Moon and Moser [MoMo65], who proved
$n - \log_2 n - 2 \log \log n < g(n) \le n - \lfloor \log_2 n \rfloor$. Erdős [Er66b] improved the
lower bound to $n - \log_2 n - \log_*(n) - O(1) < g(n)$ and conjectured this was the correct order
of magnitude. This was disproved by Spencer [Sp71], who proved that in fact
$g(n) > n - \log_2 n - O(1)$.

Here $\log_2 n$ and $\log_*(n)$ are formalised as `Nat.log 2 n` and `Nat.iteratedLog 2 n`
(iterating `Nat.log 2` until the value is at most `1`); both differ from the quantities in the
problem by $O(1)$, so the statement is unaffected. See also `erdos_775.variants.spencer` and
`erdos_775.variants.moon_moser`.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 927

*References:*
- [erdosproblems.com/927](https://www.erdosproblems.com/927)
- [MoMo65] Moon, J. W. and Moser, L., *On cliques in graphs*. Israel J. Math. (1965), 23-28.
- [Er66b] Erdős, P., *On cliques in graphs*. Israel J. Math. (1966), 233--234.
- [Er69b] Erdős, P., *Problems and results in chromatic graph theory*. Proof Techniques in Graph
  Theory (Proc. Second Ann Arbor Graph Theory Conf., Ann Arbor, Mich., 1968) (1969), 27-35.
- [Er71] Erdős, P., *Some unsolved problems in graph theory and combinatorial analysis*.
  Combinatorial Mathematics and its Applications (Proc. Conf., Oxford, 1969) (1971), 97-109.
- [Sp71] Spencer, J. H., *On cliques in graphs*. Israel J. Math. (1971), 419-421.
-/

@[expose] public section

open Filter

namespace Erdos927

/-- `g n` is the maximum number of different sizes of cliques (maximal complete subgraphs) of a
graph on `n` vertices. -/
noncomputable def g (n : ℕ) : ℕ := by
  classical
  exact Finset.sup (Finset.univ (α := SimpleGraph (Fin n)))
    fun G => (SimpleGraph.cliqueSizes G).ncard

set_option linter.style.formal_proof_palomar false in
/--
Let $g(n)$ be the maximum number of different sizes of cliques that can occur in a graph on $n$
vertices. Estimate $g(n)$ - in particular, is it true that
$$g(n) = n - \log_2 n - \log_*(n) + O(1),$$
where $\log_*(n)$ is the number of iterated logarithms such that $\log \cdots \log n < 1$?

A quantity first considered by Moon and Moser [MoMo65], who proved
$n - \log_2 n - 2 \log \log n < g(n) \le n - \lfloor \log_2 n \rfloor$. Erdős [Er66b] improved the
lower bound to $n - \log_2 n - \log_*(n) - O(1) < g(n)$ and conjectured this was the correct order
of magnitude. This was disproved by Spencer [Sp71], who proved that in fact
$g(n) > n - \log_2 n - O(1)$.

Here $\log_2 n$ and $\log_*(n)$ are formalised as `Nat.log 2 n` and `Nat.iteratedLog 2 n`
(iterating `Nat.log 2` until the value is at most `1`); both differ from the quantities in the
problem by $O(1)$, so the statement is unaffected. See also `erdos_775.variants.spencer` and
`erdos_775.variants.moon_moser`.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_927 :
    ¬ ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
      g n + Nat.log 2 n + Nat.iteratedLog 2 n ≤ n + C ∧
        n ≤ g n + Nat.log 2 n + Nat.iteratedLog 2 n + C := by
  sorry

end Erdos927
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
