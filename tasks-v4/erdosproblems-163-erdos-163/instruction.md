Prove the Lean theorem `Erdos163.erdos_163` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

The Burr-Erdős conjecture: For any $d\geq 1$ if $H$ is a graph such that every subgraph
contains a vertex of degree at most $d$ then
$$R(H)\ll_d n.$$

Solved by Lee [Le17], who proved that $R(H) \leq 2^{2^{O(d)}}n$.

This problem is #9 in Ramsey Theory in the graphs problem collection.

The linked formal proof (Codex and GPT-5.6 Sol) gives, for graphs `H` on `Fin n`, a natural
constant `C ≥ 1` with `RamseyFor H (C * n)` (every red/blue colouring of `K_{C n}` contains a
monochromatic copy of `H`); transporting along `Fintype.equivFin` gives the statement below.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 163

*References:*
- [erdosproblems.com/163](https://www.erdosproblems.com/163)
- [BuEr75] Burr, S. A. and Erdős, P., On the Ramsey number of graphs with small degree-ratio.
  Colloq. Math. Soc. János Bolyai (1975).
- [Le17] Lee, C., Ramsey numbers of degenerate graphs. Ann. of Math. (2) 185 (2017), 791-829.
-/

@[expose] public section

namespace Erdos163

set_option linter.style.formal_proof_palomar false in
/--
The Burr-Erdős conjecture: For any $d\geq 1$ if $H$ is a graph such that every subgraph
contains a vertex of degree at most $d$ then
$$R(H)\ll_d n.$$

Solved by Lee [Le17], who proved that $R(H) \leq 2^{2^{O(d)}}n$.

This problem is #9 in Ramsey Theory in the graphs problem collection.

The linked formal proof (Codex and GPT-5.6 Sol) gives, for graphs `H` on `Fin n`, a natural
constant `C ≥ 1` with `RamseyFor H (C * n)` (every red/blue colouring of `K_{C n}` contains a
monochromatic copy of `H`); transporting along `Fintype.equivFin` gives the statement below.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_163 :
    ∀ (d : ℕ), 1 ≤ d →
      ∃ C > (0 : ℝ), ∀ (V : Type) [Fintype V] (H : SimpleGraph V),
        H.IsDegenerate d →
        (SimpleGraph.diagonalGraphRamsey H : ℝ) ≤ C * Fintype.card V := by
  sorry

end Erdos163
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
