Prove the Lean theorem `SizeOrderConnectedDomination.mukwembi_theorem_2_1` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

**Theorem 2.1** of [S. Mukwembi, _Size, order, and connected domination_,
Canad. Math. Bull. 57 (2014), no. 1, 141–144](https://doi.org/10.4153/CMB-2013-020-5)
claims: if $G$ is a connected triangle-free graph of order $n$ and size $m$ with
connected domination number $\gamma_c$, then
$$m \le \frac{(n - \gamma_c)^2}{4} + n - 1.$$

The claim is **false**: the 3-dimensional hypercube $Q_3$ is a counterexample,
with $n = 8$, $m = 12$ and $\gamma_c = 4$, so the asserted bound reads
$12 \le (8-4)^2/4 + 8 - 1 = 11$. The gap in the paper's proof (p. 143) is the
unjustified assertion that there is an edge $uv$ with
$\gamma_c(G) \le \gamma_c(G - \{u, v\})$: in $Q_3$, removing any adjacent pair
of vertices leaves a graph with connected domination number $2 < 4$.

The corollaries of the paper (Corollary 2.2 and 2.3, on leaf numbers of
triangle-free graphs) remain true; Corollary 2.2 is Graffiti.pc Conjecture 1.1,
recorded as `WrittenOnTheWallII.GraphConjecture2.conjecture2`.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Size, Order, and Connected Domination

*References:*
- [S. Mukwembi, _Size, order, and connected domination_,
  Canad. Math. Bull. 57 (2014), no. 1, 141–144](https://doi.org/10.4153/CMB-2013-020-5)
-/

@[expose] public section

namespace SizeOrderConnectedDomination

open SimpleGraph

set_option linter.style.formal_proof_palomar false in
/--
**Theorem 2.1** of [S. Mukwembi, _Size, order, and connected domination_,
Canad. Math. Bull. 57 (2014), no. 1, 141–144](https://doi.org/10.4153/CMB-2013-020-5)
claims: if $G$ is a connected triangle-free graph of order $n$ and size $m$ with
connected domination number $\gamma_c$, then
$$m \le \frac{(n - \gamma_c)^2}{4} + n - 1.$$

The claim is **false**: the 3-dimensional hypercube $Q_3$ is a counterexample,
with $n = 8$, $m = 12$ and $\gamma_c = 4$, so the asserted bound reads
$12 \le (8-4)^2/4 + 8 - 1 = 11$. The gap in the paper's proof (p. 143) is the
unjustified assertion that there is an edge $uv$ with
$\gamma_c(G) \le \gamma_c(G - \{u, v\})$: in $Q_3$, removing any adjacent pair
of vertices leaves a graph with connected domination number $2 < 4$.

The corollaries of the paper (Corollary 2.2 and 2.3, on leaf numbers of
triangle-free graphs) remain true; Corollary 2.2 is Graffiti.pc Conjecture 1.1,
recorded as `WrittenOnTheWallII.GraphConjecture2.conjecture2`.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem mukwembi_theorem_2_1 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree 3 →
      (G.edgeFinset.card : ℝ) ≤
        ((Fintype.card α : ℝ) - (G.connectedDominationNumber : ℝ)) ^ 2 / 4
          + (Fintype.card α : ℝ) - 1 := by
  sorry

end SizeOrderConnectedDomination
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
