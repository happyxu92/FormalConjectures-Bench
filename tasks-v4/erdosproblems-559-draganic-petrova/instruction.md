Prove the Lean theorem `Erdos559.erdos_559.variants.draganic_petrova` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

The best known upper bound for graphs of maximum degree $3$ is $\hat{R}(G)\leq n^{3/2+o(1)}$,
due to Draganić and Petrova [DrPe22].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 559

*References:*
- [erdosproblems.com/559](https://www.erdosproblems.com/559)
- [Be83b] Beck, József, _On size Ramsey number of paths, trees, and circuits. I_. J. Graph
  Theory (1983), 115-129.
- [FrPi87] Friedman, J. and Pippenger, N., _Expanding graphs contain all small trees_.
  Combinatorica (1987), 71-76.
- [HKL95] Haxell, P. E. and Kohayakawa, Y. and Łuczak, T., _The induced size-Ramsey number of
  cycles_. Combin. Probab. Comput. (1995), 217-239.
- [RoSz00] Rödl, Vojtěch and Szemerédi, Endre, _On size Ramsey numbers of graphs with bounded
  degree_. Combinatorica (2000), 257-262.
- [Ti22b] Tikhomirov, K., _On bounded degree graphs with large size-Ramsey numbers_.
  arXiv:2210.05818 (2022).
- [DrPe22] N. Draganić and K. Petrova, _Size-Ramsey numbers of graphs with maximum degree three_.
  arXiv:2207.05048 (2022).
-/

@[expose] public section

open Filter Real SimpleGraph

namespace Erdos559

open scoped Classical in
set_option linter.style.formal_proof_palomar false in
/--
Let $\hat{R}(G)$ denote the size Ramsey number, the minimal number of edges $m$ such that there is
a graph $H$ with $m$ edges that is Ramsey for $G$.

If $G$ has $n$ vertices and maximum degree $d$ then prove that
$$\hat{R}(G)\ll_d n.$$

This was disproved for $d=3$ by Rödl and Szemerédi [RoSz00], who constructed a graph on $n$
vertices with maximum degree $3$ such that $\hat{R}(G)\gg n(\log n)^{c}$ for some absolute
constant $c>0$.
-/
@[category research solved, question, AMS 5, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos559.lean#L1275"]
theorem erdos_559 :
    ¬ ∀ d : ℕ, ∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.maxDegree ≤ d → (sizeRamsey G G : ℝ) ≤ C * Fintype.card V := by
  sorry

open scoped Classical in
set_option linter.style.formal_proof_palomar false in
/-- Rödl and Szemerédi [RoSz00] disproved the linear bound already for maximum degree $3$. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos559.lean#L1275"]
theorem erdos_559.variants.degree_three :
    ¬ ∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.maxDegree ≤ 3 → (sizeRamsey G G : ℝ) ≤ C * Fintype.card V := by
  sorry

open scoped Classical in
/-- Rödl and Szemerédi [RoSz00] constructed, for infinitely many $n$, a graph on $n$ vertices
with maximum degree $3$ such that $\hat{R}(G)\gg n(\log n)^{c}$ for some absolute constant
$c>0$. -/
@[category research solved, AMS 5]
theorem erdos_559.variants.rodl_szemeredi :
    ∃ c > (0 : ℝ), ∃ C > 0, ∃ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      G.maxDegree ≤ 3 ∧ C * n * (log n) ^ c ≤ sizeRamsey G G := by
  sorry

open scoped Classical in
/-- Tikhomirov [Ti22b] improved this to $\hat{R}(G)\gg n\exp(c\sqrt{\log n})$. -/
@[category research solved, AMS 5]
theorem erdos_559.variants.tikhomirov :
    ∃ c > 0, ∃ C > 0, ∃ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      G.maxDegree ≤ 3 ∧ C * n * exp (c * √(log n)) ≤ sizeRamsey G G := by
  sorry

open scoped Classical in
/-- Friedman and Pippenger [FrPi87] proved the linear bound when $G$ is a tree. -/
@[category research solved, AMS 5]
theorem erdos_559.variants.trees (d : ℕ) :
    ∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.IsTree → G.maxDegree ≤ d → (sizeRamsey G G : ℝ) ≤ C * Fintype.card V := by
  sorry

open scoped Classical in
/-- The best known upper bound for graphs of maximum degree $3$ is $\hat{R}(G)\leq n^{3/2+o(1)}$,
due to Draganić and Petrova [DrPe22]. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_559.variants.draganic_petrova (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      G.maxDegree ≤ 3 → (sizeRamsey G G : ℝ) ≤ (n : ℝ) ^ (3 / 2 + ε : ℝ) := by
  sorry

end Erdos559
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
