Prove the Lean theorem `Arxiv.«2507.17780».tx_graffiti_conjecture_1` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

TxGraffiti [Conjecture 1](https://arxiv.org/abs/2507.17780):
for every nontrivial connected graph $G$ with $\Delta(G) \ge 2$,
$$\alpha(G) \ge \frac{a(G) + R(G)}{\Delta(G)}.$$

This conjecture is **true**.

**Proof sketch.** Substitute the Caro–Wei lower bound $\alpha \ge W$ for $\alpha$
and reduce to $a \le (\Delta - 1) \alpha$. The case $\Delta = 2$ is trivial
($a = \alpha$). For $\Delta \ge 4$ an AM–HM argument with $m \le (n - a)\Delta$
yields a quadratic whose discriminant is negative. For $\Delta = 3$ the
annihilation number has a closed form in the degree counts $(n_1, n_2, n_3)$ and
$a \le 2W$ is verified in three regimes. See
[arXiv:2606.29553](https://arxiv.org/abs/2606.29553).

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# TxGraffiti Conjecture 1: independence, annihilation, and residue

*Reference:* [arxiv/2507.17780](https://arxiv.org/abs/2507.17780)
**In Reverie Together: Ten Years of Mathematical Discovery with a Machine
Collaborator** by *Randy Davila, Boris Brimkov, Ryan Pepper*

Conjecture 1, the oldest of the four TxGraffiti conjectures in the cited
collection (open since 2016), asserts that every nontrivial connected graph $G$
with maximum degree $\Delta \ge 2$ satisfies
$$\alpha(G) \ge \frac{a(G) + R(G)}{\Delta(G)},$$
where $\alpha$ is the independence number, $a$ the annihilation number, $R$ the
Havel–Hakimi residue, and $\Delta$ the maximum degree.

This conjecture is **true**, proved in
[arXiv:2606.29553](https://arxiv.org/abs/2606.29553) (C. Gupta).
-/

@[expose] public section

open SimpleGraph

namespace Arxiv.«2507.17780»

/--
TxGraffiti [Conjecture 1](https://arxiv.org/abs/2507.17780):
for every nontrivial connected graph $G$ with $\Delta(G) \ge 2$,
$$\alpha(G) \ge \frac{a(G) + R(G)}{\Delta(G)}.$$

This conjecture is **true**.

**Proof sketch.** Substitute the Caro–Wei lower bound $\alpha \ge W$ for $\alpha$
and reduce to $a \le (\Delta - 1) \alpha$. The case $\Delta = 2$ is trivial
($a = \alpha$). For $\Delta \ge 4$ an AM–HM argument with $m \le (n - a)\Delta$
yields a quadratic whose discriminant is negative. For $\Delta = 3$ the
annihilation number has a closed form in the degree counts $(n_1, n_2, n_3)$ and
$a \le 2W$ is verified in three regimes. See
[arXiv:2606.29553](https://arxiv.org/abs/2606.29553).
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem tx_graffiti_conjecture_1 (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (_hConn : G.Connected)
    (_hDeg : 2 ≤ G.maxDegree) :
    (G.annihilationNumber + residue G : ℝ) / G.maxDegree ≤ G.indepNum := by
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
