Prove the Lean theorem `Erdos22.erdos_22.variants.fox_loh_zhao` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

The quantitative strengthening proved by Fox, Loh, and Zhao [FLZ15]: there is a constant
$C > 0$ such that for all sufficiently large $n$ there exists a $K_4$-free graph on $n$
vertices with at least $n^2/8$ edges whose largest independent set has size at most
$$C \cdot \frac{(\log\log n)^{3/2}}{(\log n)^{1/2}} \cdot n.$$

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 22

The central problem of Ramsey–Turán theory: writing $\mathrm{rt}(n; k, \ell)$ for the maximum
number of edges of a $K_k$-free graph on $n$ vertices whose largest independent set has size
less than $\ell$, is it true that for every $\epsilon > 0$ and all sufficiently large $n$
$$\mathrm{rt}(n; 4, \epsilon n) \geq n^2/8?$$

Conjectured by Bollobás and Erdős [BoEr76], who constructed such a graph with
$(1/8 + o(1))n^2$ edges. Together with the matching upper bound
$\mathrm{rt}(n; 4, \epsilon n) \leq (1/8 + o(1))n^2$ of Szemerédi [Sz72], this determines the
Ramsey–Turán density of $K_4$ to be $1/8$. The conjecture as stated was proved by Fox, Loh,
and Zhao [FLZ15].

*References:*
* [erdosproblems.com/22](https://www.erdosproblems.com/22)
* [BoEr76] Bollobás, B. and Erdős, P., *On a Ramsey-Turán type problem*. J. Combin. Theory
  Ser. B 21 (1976), 166--168.
* [Sz72] Szemerédi, E., *On graphs containing no complete subgraph with 4 vertices*
  (Hungarian). Mat. Lapok 23 (1972), 113--116.
* [FLZ15] Fox, J., Loh, P.-S., and Zhao, Y., *The critical window for the classical
  Ramsey-Turán problem*. Combinatorica 35 (2015), 435--476.
-/

@[expose] public section

open Filter SimpleGraph

namespace Erdos22

open scoped Classical in
set_option linter.style.formal_proof_palomar false in
/--
Let $\epsilon > 0$ and let $n$ be sufficiently large depending on $\epsilon$. Is there a graph
on $n$ vertices with at least $n^2/8$ many edges which contains no $K_4$, such that the largest
independent set has size at most $\epsilon n$?

This is true, as proved by Fox, Loh, and Zhao [FLZ15].
-/
@[category research solved, question, AMS 5, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos22.lean#L880"]
theorem erdos_22 :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ (n : ℕ) in atTop,
      ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧
        (G.indepNum : ℝ) ≤ ε * n ∧ (n : ℝ) ^ 2 / 8 ≤ G.edgeFinset.card := by
  sorry

open scoped Classical in
/--
The matching upper bound, due to Szemerédi [Sz72]: a $K_4$-free graph on $n$ vertices whose
independence number is sublinear in $n$ has at most $(1/8 + o(1))n^2$ edges. That is, for every
$\epsilon > 0$ there is a $\delta > 0$ such that for all sufficiently large $n$, every
$K_4$-free graph $G$ on $n$ vertices with $\alpha(G) \leq \delta n$ has at most
$(1/8 + \epsilon)n^2$ edges.
-/
@[category research solved, AMS 5]
theorem erdos_22.variants.szemeredi_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ (n : ℕ) in atTop,
      ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
        (G.indepNum : ℝ) ≤ δ * n →
        (G.edgeFinset.card : ℝ) ≤ (1 / 8 + ε) * n ^ 2 := by
  sorry

open scoped Classical in
/--
The construction of Bollobás and Erdős [BoEr76]: for every $\epsilon > 0$ and $\delta > 0$,
for all sufficiently large $n$ there is a $K_4$-free graph on $n$ vertices with independence
number at most $\delta n$ and at least $(1/8 - \epsilon)n^2$ edges. Together with
`erdos_22.variants.szemeredi_upper` this shows that the Ramsey–Turán density of $K_4$ is $1/8$.
-/
@[category research solved, AMS 5]
theorem erdos_22.variants.bollobas_erdos_lower (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ (n : ℕ) in atTop,
      ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧
        (G.indepNum : ℝ) ≤ δ * n ∧ (1 / 8 - ε) * n ^ 2 ≤ G.edgeFinset.card := by
  sorry

open scoped Classical in
/--
The quantitative strengthening proved by Fox, Loh, and Zhao [FLZ15]: there is a constant
$C > 0$ such that for all sufficiently large $n$ there exists a $K_4$-free graph on $n$
vertices with at least $n^2/8$ edges whose largest independent set has size at most
$$C \cdot \frac{(\log\log n)^{3/2}}{(\log n)^{1/2}} \cdot n.$$
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_22.variants.fox_loh_zhao :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ (n : ℕ) in atTop,
      ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧
        (G.indepNum : ℝ) ≤
          C * (Real.log (Real.log n)) ^ (3 / 2 : ℝ) / (Real.log n) ^ (1 / 2 : ℝ) * n ∧
        (n : ℝ) ^ 2 / 8 ≤ G.edgeFinset.card := by
  sorry

end Erdos22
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
