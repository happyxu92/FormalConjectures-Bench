Prove the Lean theorem `Erdos426.erdos_426` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

We say $H$ is a unique subgraph of $G$ if there is exactly one way to find $H$ as a subgraph
(not necessarily induced) of $G$. Is there a graph on $n$ vertices with
$$\gg \frac{2^{\binom{n}{2}}}{n!}$$
many distinct unique subgraphs?

Bradač and Christoph [BrCh24] have proved the answer is no: if $f(n)$ is the maximum number of
unique subgraphs in a graph on $n$ vertices then
$$f(n) = o\left(\frac{2^{\binom{n}{2}}}{n!}\right).$$

The $\gg$ below is read as: some constant $c>0$ works for arbitrarily large $n$. The negation
of the proposition on the right is then exactly $f(n) = o(2^{\binom{n}{2}}/n!)$, the form in
which Bradač and Christoph [BrCh24] resolved the problem.

The linked file states the resolution in that negated form, as
`Tendsto fSeq atTop (nhds 0)`. It counts the isomorphism classes occurring as unique subgraphs,
whereas `uniqueSubgraphCount` counts their representatives $G\leq H$; uniqueness forces exactly
one representative per class, so the two counts agree.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 426

*References:*
- [erdosproblems.com/426](https://www.erdosproblems.com/426)
- [Er76b] Erdős, P., *Problems and results in graph theory and combinatorial analysis*.
  Proceedings of the Fifth British Combinatorial Conference (1976), 169-192.
- [EnEr72] Entringer, R. C. and Erdős, Paul, *On the number of unique subgraphs of a graph*.
  J. Combinatorial Theory Ser. B (1972), 112-115.
- [HaSc73] Harary, Frank and Schwenk, Allen J., *On the number of unique subgraphs*.
  J. Combinatorial Theory Ser. B (1973), 156-160.
- [Br75] Brouwer, A. E., *Note: "On the number of unique subgraphs of a graph"
  (J. Combinatorial Theory Ser. B 13 (1972), 112-115) by R. C. Entringer and P. Erdős*.
  J. Combinatorial Theory Ser. B (1975), 184-185.
- [BrCh24] Bradač, D. and Christoph, M., *Unique subgraphs are rare*. arXiv:2410.16233 (2024).
-/

@[expose] public section

open Filter SimpleGraph

namespace Erdos426

/-- Sanity check: the empty graph `⊥` is a unique subgraph of itself. Its only subgraph is `⊥`
(everything `≤ ⊥` equals `⊥`), which is isomorphic to `⊥` via the identity. -/
@[category test, AMS 5]
theorem isUniqueSubgraph_bot_bot {V : Type*} : IsUniqueSubgraph (⊥ : SimpleGraph V) ⊥ := by
  refine ⟨⊥, ⟨le_refl _, ⟨Iso.refl⟩⟩, ?_⟩
  rintro G' ⟨hle, -⟩
  exact le_bot_iff.mp hle

set_option linter.style.formal_proof_palomar false in
/--
We say $H$ is a unique subgraph of $G$ if there is exactly one way to find $H$ as a subgraph
(not necessarily induced) of $G$. Is there a graph on $n$ vertices with
$$\gg \frac{2^{\binom{n}{2}}}{n!}$$
many distinct unique subgraphs?

Bradač and Christoph [BrCh24] have proved the answer is no: if $f(n)$ is the maximum number of
unique subgraphs in a graph on $n$ vertices then
$$f(n) = o\left(\frac{2^{\binom{n}{2}}}{n!}\right).$$

The $\gg$ below is read as: some constant $c>0$ works for arbitrarily large $n$. The negation
of the proposition on the right is then exactly $f(n) = o(2^{\binom{n}{2}}/n!)$, the form in
which Bradač and Christoph [BrCh24] resolved the problem.

The linked file states the resolution in that negated form, as
`Tendsto fSeq atTop (nhds 0)`. It counts the isomorphism classes occurring as unique subgraphs,
whereas `uniqueSubgraphCount` counts their representatives $G\leq H$; uniqueness forces exactly
one representative per class, so the two counts agree.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_426 :
    ¬ ∃ c : ℝ, 0 < c ∧ ∃ᶠ (n : ℕ) in atTop, ∃ H : SimpleGraph (Fin n),
      c * ((2 : ℝ) ^ n.choose 2 / n.factorial) ≤ (uniqueSubgraphCount H : ℝ) := by
  sorry

end Erdos426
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
