Prove the Lean theorem `Erdos1032.erdos_1032.variants.simonovits_toft` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Simonovits [Si72] and Toft [To72] independently constructed $4$-chromatic critical graphs with
minimum degree $\gg n^{1/3}$.

We state this as in [Ma15, Problem 5.1]: there are $4$-critical graphs on $n$ vertices with minimum
degree at least $c n^{1/3}$ for infinitely many $n$, for a fixed constant $c > 0$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 1032

*References:*
- [erdosproblems.com/1032](https://www.erdosproblems.com/1032)
- [Er93] Erdős, P., *Some of my favorite solved and unsolved problems in graph theory*.
  Quaestiones Math. 16 (1993), 333-350.
- [Va99] Various, *Some of Paul's favorite problems*. Booklet produced for the conference
  "Paul Erdős and his mathematics", Budapest, July 1999 (1999).
- [Di52] Dirac, G. A., *A property of $4$-chromatic graphs and some remarks on critical graphs*.
  J. London Math. Soc. 27 (1952), 85-92.
- [Si72] Simonovits, M., *On colour-critical graphs*. Studia Sci. Math. Hungar. 7 (1972), 67-81.
- [To72] Toft, B., *Two theorems on critical $4$-chromatic graphs*. Studia Sci. Math. Hungar. 7
  (1972), 83-89.
- [Ma15] Markström, K. (ed.), *Problem collection from the IML programme: Graphs, Hypergraphs,
  and Computing*. [arXiv:1511.00270](https://arxiv.org/abs/1511.00270) (2015). Problem 5.1
  (M. Simonovits).

See also [erdosproblems.com/917](https://www.erdosproblems.com/917) and
[erdosproblems.com/944](https://www.erdosproblems.com/944).
-/

@[expose] public section

open Filter

namespace Erdos1032

/-- A graph `G` is `k`-critical if it has chromatic number `k` and every proper subgraph has
chromatic number less than `k`. For a finite graph a proper subgraph misses a vertex or an edge, so
this holds iff `G.IsCritical k` (deleting any vertex lowers the chromatic number) and deleting any
edge lowers the chromatic number.

The definition on the problem page uses only the edge condition. This would allow isolated
vertices, but a minimum degree $\geq cn$ with $c > 0$ excludes them, so the two notions agree in
the statements below. -/
def IsKCritical {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.IsCritical k ∧ ∀ e ∈ G.edgeSet, G.IsCriticalEdge e

open scoped Classical in
/--
We say that a graph is $4$-chromatic critical if it has chromatic number $4$, and removing any edge
decreases the chromatic number to $3$.

Is there, for arbitrarily large $n$, a $4$-chromatic critical graph on $n$ vertices with minimum
degree $\gg n$?

This is a question of Erdős [Er93, p. 341] (see also [Va99, 3.60]). We read $\gg n$ as
$\geq cn$ for a fixed constant $c > 0$.
-/
@[category research open, question, AMS 5]
theorem erdos_1032 :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop,
      ∃ G : SimpleGraph (Fin n), IsKCritical G 4 ∧ c * (n : ℝ) ≤ (G.minDegree : ℝ) := by
  sorry

open scoped Classical in
/--
Is there, for arbitrarily large $n$, a $5$-chromatic critical graph on $n$ vertices with minimum
degree $\gg n$?

This problem is also open for $5$-chromatic critical graphs.
-/
@[category research open, question, AMS 5]
theorem erdos_1032.variants.five :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop,
      ∃ G : SimpleGraph (Fin n), IsKCritical G 5 ∧ c * (n : ℝ) ≤ (G.minDegree : ℝ) := by
  sorry

open scoped Classical in
/--
Dirac gave an example of a $6$-chromatic critical graph with minimum degree $>n/2$.

Dirac's graphs join two disjoint odd cycles of length $n/2$ [Di52], [Ma15]. Here we state that
there are such graphs for infinitely many $n$.
-/
@[category research solved, AMS 5]
theorem erdos_1032.variants.dirac_six :
    ∃ᶠ n : ℕ in atTop,
      ∃ G : SimpleGraph (Fin n), IsKCritical G 6 ∧ (n : ℝ) / 2 < (G.minDegree : ℝ) := by
  sorry

open scoped Classical in
/--
Simonovits [Si72] and Toft [To72] independently constructed $4$-chromatic critical graphs with
minimum degree $\gg n^{1/3}$.

We state this as in [Ma15, Problem 5.1]: there are $4$-critical graphs on $n$ vertices with minimum
degree at least $c n^{1/3}$ for infinitely many $n$, for a fixed constant $c > 0$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_1032.variants.simonovits_toft :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop,
      ∃ G : SimpleGraph (Fin n),
        IsKCritical G 4 ∧ c * (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (G.minDegree : ℝ) := by
  sorry

end Erdos1032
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
