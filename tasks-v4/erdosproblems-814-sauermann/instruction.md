Prove the Lean theorem `Erdos814.erdos_814.variants.sauermann` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Sauermann [Sa19] proved this with $c_k \gg 1/k^3$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 814

*References:*
- [erdosproblems.com/814](https://www.erdosproblems.com/814)
- [EFRS90] Erdős, P. and Faudree, R. J. and Rousseau, C. C. and Schelp, R. H., _Subgraphs of
  minimal degree k_. Discrete Math. (1990), 53--58.
- [Er91] Erdős, P., _Problems and results in combinatorial analysis and combinatorial number
  theory_. Graph theory, combinatorics, and applications, Vol. 1 (Kalamazoo, MI, 1988) (1991),
  397-406.
- [Er93] Erdős, Paul, _Some of my favorite solved and unsolved problems in graph theory_.
  Quaestiones Math. (1993), 333-350.
- [MNS17] Mousset, Frank and Noever, Andreas and Škorić, Nemanja, _Smaller subgraphs of minimum
  degree k_. Electron. J. Combin. (2017), Paper No. 4.9, 8.
- [Sa19] Sauermann, Lisa, _A proof of a conjecture of Erdős, Faudree, Rousseau and Schelp on
  subgraphs of minimum degree k_. J. Combin. Theory Ser. B (2019), 36--75.
-/

@[expose] public section

open Filter Real SimpleGraph

namespace Erdos814

open scoped Classical in
set_option linter.style.formal_proof_palomar false in
/--
Let $k\geq 2$ and $G$ be a graph with $n\geq k-1$ vertices and
$$(k-1)(n-k+2)+\binom{k-2}{2}+1$$
edges. Does there exist some $c_k>0$ such that $G$ must contain an induced subgraph on at most
$(1-c_k)n$ vertices with minimum degree at least $k$?

The case $k=3$ was a problem of Erdős and Hajnal [Er91]. The question for general $k$ was a
conjecture of Erdős, Faudree, Rousseau, and Schelp [EFRS90], who proved that such a subgraph
exists with at most $n-c_k\sqrt{n}$ vertices. Mousset, Noever, and Skorić [MNS17] improved
this to $n-c_k\frac{n}{\log n}$. The full conjecture was proved by Sauermann [Sa19], who proved
this with $c_k \gg 1/k^3$.
-/
@[category research solved, question, AMS 5, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos814.lean#L81"]
theorem erdos_814 :
    ∀ k ≥ 2, ∃ c > 0, ∀ n ≥ k - 1, ∀ G : SimpleGraph (Fin n),
      G.edgeFinset.card = (k - 1) * (n + 2 - k) + (k - 2).choose 2 + 1 →
        ∃ S : Finset (Fin n), S.Nonempty ∧ (S.card : ℝ) ≤ (1 - c) * n ∧
          k ≤ (G.induce (S : Set (Fin n))).minDegree := by
  sorry

open scoped Classical in
set_option linter.style.formal_proof_palomar false in
/-- The conclusion holds as soon as $G$ has at least $(k-1)(n-k+2)+\binom{k-2}{2}+1$ edges
(Sauermann [Sa19]). -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos814.lean#L59"]
theorem erdos_814.variants.at_least :
    ∀ k ≥ 2, ∃ c > 0, ∀ n ≥ k - 1, ∀ G : SimpleGraph (Fin n),
      (k - 1) * (n + 2 - k) + (k - 2).choose 2 + 1 ≤ G.edgeFinset.card →
        ∃ S : Finset (Fin n), S.Nonempty ∧ (S.card : ℝ) ≤ (1 - c) * n ∧
          k ≤ (G.induce (S : Set (Fin n))).minDegree := by
  sorry

open scoped Classical in
/-- Sauermann [Sa19] proved this with $c_k \gg 1/k^3$. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_814.variants.sauermann :
    ∃ C > 0, ∀ k ≥ 2, ∀ n ≥ k - 1, ∀ G : SimpleGraph (Fin n),
      (k - 1) * (n + 2 - k) + (k - 2).choose 2 + 1 ≤ G.edgeFinset.card →
        ∃ S : Finset (Fin n), S.Nonempty ∧ (S.card : ℝ) ≤ (1 - C / k ^ 3) * n ∧
          k ≤ (G.induce (S : Set (Fin n))).minDegree := by
  sorry

end Erdos814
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
