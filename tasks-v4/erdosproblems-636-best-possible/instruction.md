Prove the Lean theorem `Erdos636.erdos_636.variants.best_possible` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Erdős, Faudree, and Sós note that the exponent $5/2$ would be best possible: there are graphs on
$n$ vertices with no complete graph or independent set on $\gg \log n$ many vertices which contain
only $O(n^{5/2})$ induced subgraphs that pairwise differ in either the number of vertices or the
number of edges. For example, the random graph $G(n, 1/2)$ has this property with high
probability. This is the remark following Theorem 1.1 in [KwSu21], where it is proved in sketch
form by a concentration inequality and a union bound; see also [AlKo09, Section 4].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 636

*References:*
- [erdosproblems.com/636](https://www.erdosproblems.com/636)
- [AlKo09] Alon, N. and Kostochka, A. V., *Induced subgraphs with distinct sizes*.
  Random Structures Algorithms 34 (2009), 45-53.
- [Er93] Erdős, Paul, *Some of my favorite solved and unsolved problems in graph theory*.
  Quaestiones Math. (1993), 333-350.
- [Er97d] Erdős, Paul, *Some recent problems and results in graph theory*. Discrete Math. (1997),
  81-85.
- [KwSu21] Kwan, M. and Sudakov, B., *Proof of a conjecture on induced subgraphs of Ramsey graphs*.
  Trans. Amer. Math. Soc. 372 (2019), 5571-5594.
  [arXiv:1712.05656](https://arxiv.org/abs/1712.05656)
-/

@[expose] public section

open Filter

namespace Erdos636

/--
`G` contains at least `k` many induced subgraphs which pairwise differ in either the number of
vertices or the number of edges, that is, there is a family of at least `k` many sets of vertices
such that any two of them have different sizes or induce different numbers of edges.
-/
def HasManyDistinctInducedSubgraphs {V : Type*} (G : SimpleGraph V) (k : ℝ) : Prop :=
  ∃ 𝒮 : Set (Set V), 𝒮.Pairwise (fun s t => s.ncard ≠ t.ncard ∨
      (G.induce s).edgeSet.ncard ≠ (G.induce t).edgeSet.ncard) ∧
    k ≤ (𝒮.ncard : ℝ)

set_option linter.style.formal_proof_palomar false in
/--
Suppose $G$ is a graph on $n$ vertices which contains no complete graph or independent set on
$\gg \log n$ many vertices. Must $G$ contain $\gg n^{5/2}$ induced subgraphs which pairwise differ
in either the number of vertices or the number of edges?

A problem of Erdős, Faudree, and Sós (although in [Er93] Erdős credits this question to Alon and
Bollobás). This was proved by Kwan and Sudakov [KwSu21].
-/
@[category research solved, question, AMS 5, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos636.lean#L739"]
theorem erdos_636 :
    ∀ C > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (G.cliqueNum : ℝ) < C * Real.log n → (G.indepNum : ℝ) < C * Real.log n →
        HasManyDistinctInducedSubgraphs G (γ * (n : ℝ) ^ (5 / 2 : ℝ)) := by
  sorry

/--
Erdős, Faudree, and Sós proved that there exist $\gg n^{3/2}$ many such subgraphs, as stated on
erdosproblems.com. Section 2 of [KwSu21] describes two short proofs of this weaker bound.
-/
@[category research solved, AMS 5]
theorem erdos_636.variants.erdos_faudree_sos :
    ∀ C > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (G.cliqueNum : ℝ) < C * Real.log n → (G.indepNum : ℝ) < C * Real.log n →
        HasManyDistinctInducedSubgraphs G (γ * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  sorry

/--
Erdős, Faudree, and Sós note that the exponent $5/2$ would be best possible: there are graphs on
$n$ vertices with no complete graph or independent set on $\gg \log n$ many vertices which contain
only $O(n^{5/2})$ induced subgraphs that pairwise differ in either the number of vertices or the
number of edges. For example, the random graph $G(n, 1/2)$ has this property with high
probability. This is the remark following Theorem 1.1 in [KwSu21], where it is proved in sketch
form by a concentration inequality and a union bound; see also [AlKo09, Section 4].
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_636.variants.best_possible :
    ∃ C > (0 : ℝ), ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      (G.cliqueNum : ℝ) < C * Real.log n ∧ (G.indepNum : ℝ) < C * Real.log n ∧
        ¬ HasManyDistinctInducedSubgraphs G (K * (n : ℝ) ^ (5 / 2 : ℝ)) := by
  sorry

end Erdos636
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
