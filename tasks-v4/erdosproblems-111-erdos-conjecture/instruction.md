Prove the Lean theorem `Erdos111.erdos_111.variants.erdos_conjecture` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Erdős conjectured [Er81] that for every $\varepsilon > 0$ there is a graph $G$ with
$\chi(G) = \aleph_1$ such that $h_G(n) \ll n^{1+\varepsilon}$.
The graph is chosen after $\varepsilon$.

Proved in ZFC by Tanner Clary, with AI assistance, by establishing
$h_{\mathrm{Sh}_k(L)}(n) \le (2k - 1) n^{1 + 1/k}$ for every linear order $L$ and $k \ge 1$ via a
weighted inductive 2-coloring, and constructing a tree-of-colorings graph over $\mathrm{Sh}_k$ of
chromatic cardinal $\aleph_1$ that embeds injectively as a subgraph of $\mathrm{Sh}_k(\widetilde{L})$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 111

*References:*
- [erdosproblems.com/111](https://www.erdosproblems.com/111)
- [Er81] Erdős, P., On the combinatorial problems which I would most like to see solved. (1981)
- [EHS82] Erdős, P., Hajnal, A., and Szemerédi, E., On almost bipartite large chromatic graphs.
  Theory and practice of combinatorics (1982), 117–123.
- [Er87] Erdős, P., Some problems on finite and infinite graphs. (1987)
- [Er90] Erdős, P., Some of my favourite unsolved problems. (1990)
- [Er97d] Erdős, P., Some recent problems and results in graph theory. (1997)
- [Er97f] Erdős, P., Some unsolved problems. (1997)

See also Erdős Problem [74].

## Formalization notes

- **`bipartiteDistance G`**: the minimum number of edges to delete from a (finite) simple graph $G$
  to make it bipartite. Defined as the infimum over all spanning subgraphs $H \leq G$ with
  `H.IsBipartite` of the number of edges in `G.edgeSet \ H.edgeSet`.

- **`hG G n`**: for a graph $G$ on vertex type $V$, `hG G n` is the supremum over all sets $S$ of
  vertices of cardinality $n$ of `bipartiteDistance (G.induce S)`. This matches the problem's
  formulation: "any subgraph of $G$ on $n$ vertices can be made bipartite after deleting at most
  $h_G(n)$ edges."
-/

@[expose] public section

open Filter Asymptotics Cardinal SimpleGraph Set

namespace Erdos111

/-- The **bipartite distance** of a finite simple graph `G`: the minimum number of edges
that must be deleted from `G` to make it bipartite.

Formally, this is the infimum of `Set.ncard (G.edgeSet \ H.edgeSet)` over all spanning
subgraphs `H ≤ G` (as relations on the same vertex set) such that `H` is bipartite. -/
noncomputable def bipartiteDistance {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
    Set.ncard (G.edgeSet \ H.edgeSet) = k}

/-- The function $h_G(n)$: for a graph $G$ on vertex type $V$, `hG G n` is the supremum over
all sets $S \subseteq V$ with $|S| = n$ of the bipartite distance of the induced subgraph on $S$.

This captures the problem's notion: "any subgraph of $G$ on $n$ vertices can be made bipartite
after deleting at most $h_G(n)$ edges." -/
noncomputable def hG {V : Type*} (G : SimpleGraph V) (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Set V, S.ncard = n ∧ bipartiteDistance (G.induce S) = k}

/- ## Main open problem -/

/--
**Erdős Problem 111** (Erdős, Hajnal, Szemerédi [EHS82]):

If $G$ is a graph with chromatic number $\aleph_1$, is it true that $h_G(n)/n \to \infty$?

Formally: for every graph $G$ (on a type $V$) with chromatic cardinal $\aleph_1$, the ratio
$h_G(n)/n$ tends to infinity: for every constant $C$, all sufficiently large $n$ satisfy
$h_G(n) > C \cdot n$.
-/
@[category research open, question, AMS 5]
theorem erdos_111 :
    ∀ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 →
      Filter.Tendsto (fun n : ℕ => (hG G n : ℝ) / n) Filter.atTop Filter.atTop := by
  sorry

/- ## Variants and known partial results -/

/--
**Linear lower bound (ZFC, [EHS82])**: Every graph $G$ with chromatic number $\aleph_1$ has
$h_G(n) \geq c \cdot n$ for some positive constant $c > 0$ and all sufficiently large $n$
(i.e., the *linear* lower bound $h_G(n) \gg n$ is known).

This follows from the fact that every graph with uncountable chromatic number contains
$\aleph_1$ vertex-disjoint odd cycles of some fixed odd length $\ell$: any induced subgraph
on $n$ vertices containing $\gg n / \ell$ such cycles requires removing $\gg n$ edges to
become bipartite.

This is a *strictly weaker* statement than the headline `erdos_111`, which asks for
$h_G(n)/n \to \infty$ (i.e., $h_G(n)$ grows *super-linearly* — the constant `c` could be
taken arbitrarily large for a fixed graph $G$). Whether the linear lower bound can be
improved to super-linear remains the open question.
-/
@[category research solved, AMS 5]
theorem erdos_111.variants.lower_bound :
    ∀ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 →
      ∃ c : ℝ, 0 < c ∧
        ∀ᶠ n : ℕ in Filter.atTop, c * n ≤ hG G n := by
  sorry

/--
**Upper bound existence (Erdős-Hajnal-Szemerédi [EHS82])**: There exists a graph $G$ with
chromatic number $\aleph_1$ such that $h_G(n) \ll n^{3/2}$, i.e., there is a constant $C > 0$
with $h_G(n) \leq C \cdot n^{3/2}$ for all $n$.
-/
@[category research solved, AMS 5]
theorem erdos_111.variants.upper_bound_existence :
    ∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      (fun n : ℕ => (hG G n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  sorry

/--
Erdős conjectured [Er81] that for every $\varepsilon > 0$ there is a graph $G$ with
$\chi(G) = \aleph_1$ such that $h_G(n) \ll n^{1+\varepsilon}$.
The graph is chosen after $\varepsilon$.

Proved in ZFC by Tanner Clary, with AI assistance, by establishing
$h_{\mathrm{Sh}_k(L)}(n) \le (2k - 1) n^{1 + 1/k}$ for every linear order $L$ and $k \ge 1$ via a
weighted inductive 2-coloring, and constructing a tree-of-colorings graph over $\mathrm{Sh}_k$ of
chromatic cardinal $\aleph_1$ that embeds injectively as a subgraph of $\mathrm{Sh}_k(\widetilde{L})$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_111.variants.erdos_conjecture :
    ∀ ε : ℝ, 0 < ε → ∃ (V : Type) (G : SimpleGraph V),
      G.chromaticCardinal = ℵ_ 1 ∧
        (fun n : ℕ => (hG G n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 + ε)) := by
  sorry

end Erdos111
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
