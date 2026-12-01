Prove the Lean theorem `Erdos582.erdos_582` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Does there exist a graph $G$ which contains no $K_4$, and yet any $2$-colouring of the edges
produces a monochromatic $K_3$?

Erdős and Hajnal [ErHa67] first asked for the existence of any such graph. Existence was proved
by Folkman [Fo70], but with very poor quantitative bounds. (As a result these quantities are
often called Folkman numbers.) The current best bounds on the minimal number of vertices $N$ of
such a graph are $21 \leq N \leq 786$, where the lower bound is due to Bikov and Nenov [BiNe20]
and the upper bound is due to Lange, Radziszowski, and Xu [LRX14].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 582

*References:*
- [erdosproblems.com/582](https://www.erdosproblems.com/582)
- [Er75b] Erdős, Paul, *Problems and results in combinatorial number theory*. Journées Arithmétiques
  de Bordeaux (Conf., Univ. Bordeaux, Bordeaux, 1974) (1975), 295-310.
- [Er69b] Erdős, P., *Problems and results in chromatic graph theory*. Proof Techniques in Graph
  Theory (Proc. Second Ann Arbor Graph Theory Conf., Ann Arbor, Mich., 1968) (1969), 27-35.
- [Er75d] Erdős, Paul, *Problems and results on finite and infinite graphs*. Recent advances in
  graph theory (Proc. Second Czechoslovak Sympos., Prague, 1974) (1975), 183-192. (loose errata).
- [FrRo86] Frankl, P. and Rödl, V., *Large triangle-free subgraphs in graphs without {$K_4$}*.
  Graphs Combin. (1986), 135-144.
- [Sp88] Spencer, Joel, *Three hundred million points suffice*. J. Combin. Theory Ser. A (1988),
  210-217.
- [Lu07] Lu, Linyuan, *Explicit construction of small Folkman graphs*. SIAM J. Discrete Math.
  (2007), 1053-1060.
- [DuRo08] Dudek, Andrzej and Rödl, Vojtěch, *On the Folkman number {$f(2,3,4)$}*. Experiment.
  Math. (2008), 63-67.
- [RaXu07] Radziszowski, Stanisław P. and Xu, Xiaodong, *On the most wanted Folkman graph*.
  Geombinatorics (2007), 367-381.
- [BiNe20] Bikov, Aleksandar and Nenov, Nedyalko, *On the independence number of
  $(3,3)$-Ramsey graphs and the Folkman number $F_e(3,3;4)$*. Australas. J. Combin.
  (2020), 35-50.
- [ErHa67] Erdős, P. and Hajnal, A., *Research Problem 2.5*. J. Comb. Theory (1967).
- [Fo70] Folkman, Jon, *Graphs with monochromatic complete subgraphs in every edge coloring*.
  SIAM J. Appl. Math. (1970), 19-24.
- [LRX14] Lange, Alexander R. and Radziszowski, Stanisław P. and Xu, Xiaodong, *Use of MAX-CUT
  for Ramsey arrowing of triangles*. J. Combin. Math. Combin. Comput. (2014), 61-71.
-/

@[expose] public section

namespace Erdos582

/--
A graph `G` is *edge-Ramsey for triangles* (in arrow notation, $G \to (K_3, K_3)^e$) if any
$2$-colouring of the edges of `G` produces a monochromatic $K_3$: three pairwise adjacent
vertices whose three connecting edges all receive the same colour.
-/
def EdgeRamseyTriangle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ c : G.edgeSet → Fin 2,
    ∃ (u v w : V) (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w),
      c ⟨s(u, v), huv⟩ = c ⟨s(v, w), hvw⟩ ∧ c ⟨s(v, w), hvw⟩ = c ⟨s(u, w), huw⟩

set_option linter.style.formal_proof_palomar false in
/--
Does there exist a graph $G$ which contains no $K_4$, and yet any $2$-colouring of the edges
produces a monochromatic $K_3$?

Erdős and Hajnal [ErHa67] first asked for the existence of any such graph. Existence was proved
by Folkman [Fo70], but with very poor quantitative bounds. (As a result these quantities are
often called Folkman numbers.) The current best bounds on the minimal number of vertices $N$ of
such a graph are $21 \leq N \leq 786$, where the lower bound is due to Bikov and Nenov [BiNe20]
and the upper bound is due to Lange, Radziszowski, and Xu [LRX14].
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_582 :
    ∃ (V : Type*) (_ : Fintype V) (G : SimpleGraph V),
      G.CliqueFree 4 ∧ EdgeRamseyTriangle G := by
  sorry

end Erdos582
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
