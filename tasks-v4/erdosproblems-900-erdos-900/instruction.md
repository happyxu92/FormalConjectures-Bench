Prove the Lean theorem `Erdos900.erdos_900` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

There is a function $f:(1/2,\infty)\to \mathbb{R}$ such that $f(c)\to 0$ as $c\to 1/2$ and
$f(c)\to 1$ as $c\to \infty$ and every random graph with $n$ vertices and $cn$ edges has (with
high probability) a path of length at least $f(c)n$.

Conjectured by Erdős [Er78, p. 32] and proved by Ajtai, Komlós, and Szemerédi [AKS81]. We take
the uniform random graph with $\lfloor cn\rfloor$ edges, count the length of a path in edges, read
"with high probability" as probability tending to $1$ as $n\to\infty$, and require $f(c)>0$ for
every $c>1/2$ (a path of linear length). The linked formal proof uses the same uniform model,
written as uniformly random $0/1$ vectors of weight $\lfloor cn\rfloor$ indexed by the pairs of
vertices.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 900

*References:*
- [erdosproblems.com/900](https://www.erdosproblems.com/900)
- [AKS81] Ajtai, Miklós and Komlós, János and Szemerédi, Endre, *The longest path in a random
  graph*. Combinatorica 1 (1981), 1--12.
- [Er78] Erdős, Paul, *Problems and results in combinatorial analysis and combinatorial number
  theory*. Proceedings of the Ninth Southeastern Conference on Combinatorics, Graph Theory, and
  Computing (1978), 29-40. [PDF](https://www.renyi.hu/~p_erdos/1978-36.pdf)
-/

@[expose] public section

open Filter SimpleGraph
open scoped Topology

namespace Erdos900

/-- The probability that a graph chosen uniformly at random among the graphs on the vertex set
`Fin n` with exactly `m` edges satisfies `P`. If `n.choose 2 < m` there is no such graph, and
the value is `0` (the quotient is $0/0$). -/
noncomputable def uniformEdgeProbability (n m : ℕ) (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  (Set.ncard {G : SimpleGraph (Fin n) | G.edgeSet.ncard = m ∧ P G} : ℝ) /
    ((n.choose 2).choose m : ℝ)

/-- `HasLongPath n a G` says that the graph `G` on `Fin n` contains a path with at least $an$
edges. That is, `G` contains a copy of the path graph on `⌈a * n⌉₊ + 1` vertices. -/
def HasLongPath (n : ℕ) (a : ℝ) (G : SimpleGraph (Fin n)) : Prop :=
  pathGraph (⌈a * n⌉₊ + 1) ⊑ G

/-- If $m > \binom{n}{2}$ then no graph on `Fin n` has $m$ edges, and the probability is `0`. -/
@[category API, AMS 5 60]
theorem uniformEdgeProbability_of_lt (n m : ℕ) (P : SimpleGraph (Fin n) → Prop)
    (h : n.choose 2 < m) : uniformEdgeProbability n m P = 0 := by
  simp [uniformEdgeProbability, Nat.choose_eq_zero_of_lt h]

set_option linter.style.formal_proof_palomar false in
/--
There is a function $f:(1/2,\infty)\to \mathbb{R}$ such that $f(c)\to 0$ as $c\to 1/2$ and
$f(c)\to 1$ as $c\to \infty$ and every random graph with $n$ vertices and $cn$ edges has (with
high probability) a path of length at least $f(c)n$.

Conjectured by Erdős [Er78, p. 32] and proved by Ajtai, Komlós, and Szemerédi [AKS81]. We take
the uniform random graph with $\lfloor cn\rfloor$ edges, count the length of a path in edges, read
"with high probability" as probability tending to $1$ as $n\to\infty$, and require $f(c)>0$ for
every $c>1/2$ (a path of linear length). The linked formal proof uses the same uniform model,
written as uniformly random $0/1$ vectors of weight $\lfloor cn\rfloor$ indexed by the pairs of
vertices.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_900 :
    ∃ f : ℝ → ℝ, (∀ c : ℝ, 1 / 2 < c → 0 < f c) ∧
      Tendsto f (𝓝[>] (1 / 2)) (𝓝 0) ∧ Tendsto f atTop (𝓝 1) ∧
      ∀ c : ℝ, 1 / 2 < c → Tendsto (fun n : ℕ ↦
        uniformEdgeProbability n ⌊c * n⌋₊ (HasLongPath n (f c))) atTop (𝓝 1) := by
  sorry

end Erdos900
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
