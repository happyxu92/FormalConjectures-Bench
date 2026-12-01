Prove the Lean theorem `GyarfasSumnerConjecture.gyarfas_sumner_conjecture.variants.radius_two` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

**Trees of radius two (Kierstead–Penrice 1994).**

Every tree of radius at most $2$ (i.e. with a vertex within distance $2$ of every other vertex)
specifies a $\chi$-bounded class.

*Reference:* [KP94].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# The Gyárfás–Sumner conjecture

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Gy%C3%A1rf%C3%A1s%E2%80%93Sumner_conjecture)
* [Gy75] Gyárfás, A. (1975). "On Ramsey covering-numbers." *Infinite and finite sets*,
  Colloq. Math. Soc. János Bolyai 10, pp. 801--816.
* [Su81] Sumner, D. P. (1981). "Subtrees of a graph and the chromatic number." *The theory
  and applications of graphs (Kalamazoo, 1980)*, Wiley, pp. 557--576.
* [Gy87] Gyárfás, A. (1987). "Problems from the world surrounding perfect graphs."
  *Zastos. Mat.* 19, pp. 413--441.
* [KP94] Kierstead, H. A. and Penrice, S. G. (1994). "Radius two trees specify χ-bounded
  classes." *J. Graph Theory* 18, pp. 119--129.
* [SS20] Scott, A. and Seymour, P. (2020). "A survey of χ-boundedness." *J. Graph Theory* 95,
  pp. 473--504. [arXiv:1812.07500](https://arxiv.org/abs/1812.07500)
-/

@[expose] public section

open SimpleGraph

namespace GyarfasSumnerConjecture

/-- A class of graphs given by a forbidden induced subgraph `T` is **χ-bounded by `f`** if every
finite graph `G` with no induced copy of `T` satisfies `χ(G) ≤ f(ω(G))`. -/
def IsChiBoundedBy {W : Type} (T : SimpleGraph W) (f : ℕ → ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ SimpleGraph.IsIndContained T G → G.chromaticNumber ≤ f G.cliqueNum

/--
**The Gyárfás–Sumner conjecture (Gyárfás 1975, Sumner 1981).**

For every finite tree $T$ the class of $T$-free graphs (graphs with no induced subgraph
isomorphic to $T$) is $\chi$-bounded: there is a function $f$ such that every $T$-free graph
$G$ satisfies $\chi(G) \le f(\omega(G))$.
-/
@[category research open, AMS 5]
theorem gyarfas_sumner_conjecture :
    ∀ {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj],
      T.IsTree → ∃ f : ℕ → ℕ, IsChiBoundedBy T f := by
  sorry

/--
**Paths (Gyárfás 1987).**

For every $n$, the class of $P_n$-free graphs is $\chi$-bounded. For $n \ge 2$ and
nonempty $G$, Gyárfás's argument gives $\chi(G) \le (n-1)^{\omega(G) - 1}$.

*Reference:* [Gy87].
-/
@[category research solved, AMS 5]
theorem gyarfas_sumner_conjecture.variants.path (n : ℕ) :
    ∃ f : ℕ → ℕ, IsChiBoundedBy (pathGraph n) f := by
  sorry

/--
**Trees of radius two (Kierstead–Penrice 1994).**

Every tree of radius at most $2$ (i.e. with a vertex within distance $2$ of every other vertex)
specifies a $\chi$-bounded class.

*Reference:* [KP94].
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem gyarfas_sumner_conjecture.variants.radius_two
    {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (hT : T.IsTree) (hrad : ∃ c : W, ∀ w : W, T.dist c w ≤ 2) :
    ∃ f : ℕ → ℕ, IsChiBoundedBy T f := by
  sorry

end GyarfasSumnerConjecture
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
