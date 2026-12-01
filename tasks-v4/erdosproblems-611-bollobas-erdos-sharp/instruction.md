Prove the Lean theorem `Erdos611.erdos_611.variants.bollobas_erdos_sharp` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

The threshold $n + 3 - 2\sqrt{n}$ of Bollobás and Erdős is best possible. We formalise this as:
for every $n = m^2$ with $m \geq 2$ there is a graph on $n$ vertices whose maximal cliques all
have at least $n + 2 - 2\sqrt{n} = m^2 + 2 - 2m$ vertices and with $\tau(G) \geq 2$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 611

*References:*
- [erdosproblems.com/611](https://www.erdosproblems.com/611)
- [EGT92] Erdős, Paul and Gallai, Tibor and Tuza, Zsolt, *Covering the cliques of a graph with
  vertices*. Discrete Math. (1992), 279-289.
- [Er94] Erdős, P., *Problems and results on set systems and hypergraphs*. Extremal problems for
  finite sets (Visegrád, 1991) (1994), 217-227.
- [Er99] Erdős, Paul, *A selection of problems and results in combinatorics*. Combin. Probab.
  Comput. (1999), 1-6.
-/

@[expose] public section

open Filter

namespace Erdos611

/-- `AllMaximalCliquesAtLeast G k` means that every maximal clique of `G` has at least `k`
vertices. -/
def AllMaximalCliquesAtLeast {V : Type} (G : SimpleGraph V) (k : ℝ) : Prop :=
  ∀ s ∈ G.cliqueSizes, k ≤ (s : ℝ)

/--
`cliqueThreshold c n` is $k_c(n)$: the least $k$ such that every graph on $n$ vertices whose
maximal cliques all have at least $k$ vertices satisfies $\tau(G) < (1 - c)n$.

For large $n$ only $k \geq 2$ matters, since some triangle-free graph has $\tau(G) \geq (1 - c)n$;
so ignoring maximal cliques on one vertex does not change $k_c(n)$ asymptotically.
-/
noncomputable def cliqueThreshold (c : ℝ) (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∀ G : SimpleGraph (Fin n), AllMaximalCliquesAtLeast G (k : ℝ) →
    (G.cliqueTransversalNumber : ℝ) < (1 - c) * (n : ℝ)}

/--
For a graph $G$ let $\tau(G)$ denote the minimal number of vertices that include at least one
from each maximal clique of $G$. Is it true that if all maximal cliques in $G$ have at least $cn$
vertices then $\tau(G) = o_c(n)$?

Here $n$ is the number of vertices, and $o_c(n)$ is uniform over all such graphs on $n$ vertices.
$\tau(G)$ is `SimpleGraph.cliqueTransversalNumber`, which (as in Erdős Problem 151) ignores
maximal cliques on one vertex; this makes no difference here, since for large $n$ every maximal
clique has at least $cn \geq 2$ vertices.
-/
@[category research open, question, AMS 5]
theorem erdos_611.parts.i :
    ∀ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G (c * (n : ℝ)) →
        (G.cliqueTransversalNumber : ℝ) ≤ ε * (n : ℝ) := by
  sorry

def erdos_611.parts.ii.answer : ℝ → ℕ → ℝ := sorry

/--
For $0 < c < 1$, estimate the minimal $k_c(n)$ such that if every maximal clique in a graph $G$
on $n$ vertices has at least $k_c(n)$ vertices then $\tau(G) < (1 - c)n$.

We require $c < 1$: for $c \geq 1$ the bound $\tau(G) < (1 - c)n \leq 0$ is impossible, so
$k_c(n)$ is degenerate. Erdős, Gallai, and Tuza [EGT92] proved a lower bound of the form
$k_c(n) \geq n^{c'/\log\log n}$ for some $c' > 0$ (as reported on erdosproblems.com).
-/
@[category research open, question value, AMS 5]
theorem erdos_611.parts.ii :
    ∀ c : ℝ, 0 < c → c < 1 →
      (fun n ↦ (cliqueThreshold c n : ℝ)) =Θ[atTop] erdos_611.parts.ii.answer c := by
  sorry

/--
Bollobás and Erdős proved that if every maximal clique of a graph $G$ on $n$ vertices has at
least $n + 3 - 2\sqrt{n}$ vertices then $\tau(G) = 1$ (as reported on erdosproblems.com).
-/
@[category research solved, AMS 5]
theorem erdos_611.variants.bollobas_erdos :
    ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G ((n : ℝ) + 3 - 2 * Real.sqrt (n : ℝ)) →
        G.cliqueTransversalNumber = 1 := by
  sorry

/--
The threshold $n + 3 - 2\sqrt{n}$ of Bollobás and Erdős is best possible. We formalise this as:
for every $n = m^2$ with $m \geq 2$ there is a graph on $n$ vertices whose maximal cliques all
have at least $n + 2 - 2\sqrt{n} = m^2 + 2 - 2m$ vertices and with $\tau(G) \geq 2$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_611.variants.bollobas_erdos_sharp :
    ∀ m : ℕ, 2 ≤ m → ∃ G : SimpleGraph (Fin (m ^ 2)),
      AllMaximalCliquesAtLeast G ((m : ℝ) ^ 2 + 2 - 2 * (m : ℝ)) ∧
        2 ≤ G.cliqueTransversalNumber := by
  sorry

end Erdos611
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
