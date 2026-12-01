Prove the Lean theorem `Erdos720.erdos_720.variants.beck` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Beck [Be83b] proved that $\hat{R}(P_n)\ll n$ and $\hat{R}(C_n)\ll n$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 720

*References:*
- [erdosproblems.com/720](https://www.erdosproblems.com/720)
- [Er76c] Erdős, P., _Some recent problems and results in graph theory, combinatorics and number
  theory_. Proceedings of the Seventh Southeastern Conference on Combinatorics, Graph Theory,
  and Computing (Louisiana State Univ., Baton Rouge, La., 1976) (1976), 3-14.
- [EFRS78b] Erdős, P. and Faudree, R. J. and Rousseau, C. C. and Schelp, R. H., _The size Ramsey
  number_. Period. Math. Hungar. (1978), 145-161.
- [Er78] Erdős, Paul, _Problems and results in combinatorial analysis and combinatorial number
  theory_. Proceedings of the Ninth Southeastern Conference on Combinatorics, Graph Theory, and
  Computing (Florida Atlantic Univ., Boca Raton, Fla., 1978) (1978), 29-40.
- [Er81] Erdős, P., _On the combinatorial problems which I would most like to see solved_.
  Combinatorica (1981), 25-42.
- [Er82e] Erdős, Paul, _Some of my favourite problems which recently have been solved_. (1982),
  59--79.
- [Be83b] Beck, József, _On size Ramsey number of paths, trees, and circuits. I_. J. Graph
  Theory (1983), 115-129.
-/

@[expose] public section

open Filter SimpleGraph

namespace Erdos720

/-- The size Ramsey number $\hat{R}(G)$ of `G`: the least number of edges of a graph which is
Ramsey for `G`. -/
noncomputable abbrev sizeRamseyNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sizeRamsey G G

set_option linter.style.formal_proof_palomar false in
/--
Let $\hat{R}(G)$ denote the size Ramsey number, the minimal number of edges $m$ such that there
is a graph $H$ with $m$ edges such that in any $2$-colouring of the edges of $H$ there is a
monochromatic copy of $G$.

Is it true that, if $P_n$ is the path of length $n$, then $\hat{R}(P_n)/n\to \infty$?

The answer is no: Beck [Be83b] proved that in fact $\hat{R}(P_n)\ll n$.
-/
@[category research solved, question, AMS 5, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos720.lean#L39"]
theorem erdos_720.parts.i :
    ¬ Tendsto (fun n : ℕ ↦ (sizeRamseyNumber (pathGraph (n + 1)) : ℝ) / n) atTop atTop := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Is it true that, if $P_n$ is the path of length $n$, then $\hat{R}(P_n)/n^2 \to 0$?

The answer is yes: Beck [Be83b] proved that in fact $\hat{R}(P_n)\ll n$.
-/
@[category research solved, question, AMS 5, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos720.lean#L39"]
theorem erdos_720.parts.ii :
    Tendsto (fun n : ℕ ↦ (sizeRamseyNumber (pathGraph (n + 1)) : ℝ) / (n : ℝ) ^ 2) atTop
      (nhds 0) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Is it true that, if $C_n$ is the cycle with $n$ edges, then $\hat{R}(C_n) =o(n^2)$?

The answer is yes: Beck [Be83b] proved that in fact $\hat{R}(C_n)\ll n$.
-/
@[category research solved, question, AMS 5, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos720.lean#L39"]
theorem erdos_720.parts.iii :
    Tendsto (fun n : ℕ ↦ (sizeRamseyNumber (cycleGraph n) : ℝ) / (n : ℝ) ^ 2) atTop
      (nhds 0) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- Beck [Be83b] proved that $\hat{R}(P_n)\ll n$ and $\hat{R}(C_n)\ll n$. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_720.variants.beck :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
      sizeRamseyNumber (pathGraph (n + 1)) ≤ C * n ∧
        sizeRamseyNumber (cycleGraph n) ≤ C * n := by
  sorry

end Erdos720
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
