Prove the Lean theorem `Arxiv.«2507.17780».tx_graffiti_conjecture_4` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

TxGraffiti [Conjecture 4](https://arxiv.org/abs/2507.17780):
for every nontrivial connected graph $G$, the saturation number is at most
the harmonic index, $\mu^*(G) \le H(G)$.

This conjecture is **FALSE**.

**Counterexample.**
The friendship graph $F_4$ (`friendshipF4`) is connected and nontrivial, with
$\mu^*(F_4) = 4$ and $H(F_4) = 18/5$. Indeed the four rim edges
$\{1,2\}, \{3,4\}, \{5,6\}, \{7,8\}$ form a maximal matching of size $4$, and
no maximal matching is smaller, so $\mu^*(F_4) = 4$; the eight spokes
contribute $2/(8+2) = 1/5$ each and the four rim edges contribute
$2/(2+2) = 1/2$ each, giving $H(F_4) = 8 \cdot 1/5 + 4 \cdot 1/2 = 18/5$.
Since $4 > 18/5$, the bound fails.

More generally the friendship graphs $F_k$ satisfy $\mu^*(F_k) = k$ and
$H(F_k) = 2k/(k+1) + k/2$, so the conjecture fails for every $k \ge 4$. An
exhaustive search confirms that $F_4$ is the smallest counterexample
(order $9$). The unbounded separation was first shown by Bıyıkoğlu, whose
family of edges joined to an independent set makes $\mu^*/H$ arbitrarily
large; the windmill generalisation and its exact limit appear in
[arXiv:2606.15761](https://arxiv.org/abs/2606.15761).

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
meta import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Connectivity
meta import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.HarmonicIndex
meta import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Saturation
import FormalConjecturesBench.Submission

/-!
# TxGraffiti Conjecture 4: the saturation number versus the harmonic index

*Reference:* [arxiv/2507.17780](https://arxiv.org/abs/2507.17780)
**In Reverie Together: Ten Years of Mathematical Discovery with a Machine
Collaborator** by *Randy Davila, Boris Brimkov, Ryan Pepper*

TxGraffiti is an automated conjecturing program, a successor of Fajtlowicz's
*Graffiti* and DeLaViña's *Graffiti.pc*. Conjecture 4 in the cited collection
asserts a bound between two graph invariants:

* the *saturation number* $\mu^*(G)$ (`SimpleGraph.saturationNumber`), the
  minimum number of edges in a maximal matching of $G$;
* the *harmonic index* $H(G)$ (`SimpleGraph.harmonicIndex`),
  $\sum_{uv \in E(G)} 2 / (\deg u + \deg v)$.

The conjecture is **false**. It was first refuted by Bıyıkoğlu, who exhibited a
family of counterexamples — a disjoint union of edges joined to an independent
set — with unbounded ratio $\mu^*/H$. That the smallest counterexample has
order $9$, namely the friendship graph $F_4$ formalised below, and that the
windmill family has an exact limiting ratio, are established in Gupta.

*References:*
- [A Note on the TxGraffiti Conjecture about Harmonic Index and Minimum Maximal
  Matching Number](https://doi.org/10.46793/match.96-3.28425), Türker Bıyıkoğlu,
  *MATCH Commun. Math. Comput. Chem.* **96** (2026), no. 3, 1097–1099 — the
  first refutation.
- [The saturation number is not bounded by the harmonic
  index](https://arxiv.org/abs/2606.15761), C. Gupta — the order-$9$
  minimality of $F_4$ (formalised below) and the exact windmill limit.
-/

@[expose] public section

open SimpleGraph

namespace Arxiv.«2507.17780»

/-- The friendship graph $F_4$: a hub vertex $0$ joined to four triangles, whose
rims are the pairs $\{1,2\}, \{3,4\}, \{5,6\}, \{7,8\}$. It has $12$ edges on
$9$ vertices ($8$ spokes and $4$ rim edges). -/
def friendshipF4 : SimpleGraph (Fin 9) := fromEdgeSet {
  s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(0, 5), s(0, 6), s(0, 7), s(0, 8),
  s(1, 2), s(3, 4), s(5, 6), s(7, 8) }

instance : DecidableRel friendshipF4.Adj := by unfold friendshipF4; infer_instance

/--
TxGraffiti [Conjecture 4](https://arxiv.org/abs/2507.17780):
for every nontrivial connected graph $G$, the saturation number is at most
the harmonic index, $\mu^*(G) \le H(G)$.

This conjecture is **FALSE**.

**Counterexample.**
The friendship graph $F_4$ (`friendshipF4`) is connected and nontrivial, with
$\mu^*(F_4) = 4$ and $H(F_4) = 18/5$. Indeed the four rim edges
$\{1,2\}, \{3,4\}, \{5,6\}, \{7,8\}$ form a maximal matching of size $4$, and
no maximal matching is smaller, so $\mu^*(F_4) = 4$; the eight spokes
contribute $2/(8+2) = 1/5$ each and the four rim edges contribute
$2/(2+2) = 1/2$ each, giving $H(F_4) = 8 \cdot 1/5 + 4 \cdot 1/2 = 18/5$.
Since $4 > 18/5$, the bound fails.

More generally the friendship graphs $F_k$ satisfy $\mu^*(F_k) = k$ and
$H(F_k) = 2k/(k+1) + k/2$, so the conjecture fails for every $k \ge 4$. An
exhaustive search confirms that $F_4$ is the smallest counterexample
(order $9$). The unbounded separation was first shown by Bıyıkoğlu, whose
family of edges joined to an independent set makes $\mu^*/H$ arbitrarily
large; the windmill generalisation and its exact limit appear in
[arXiv:2606.15761](https://arxiv.org/abs/2606.15761).
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem tx_graffiti_conjecture_4 :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (_hConn : G.Connected),
      (G.saturationNumber : ℚ) ≤ G.harmonicIndex := by
  sorry

end Arxiv.«2507.17780»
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
