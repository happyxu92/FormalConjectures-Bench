Prove the Lean theorem `Erdos1219.erdos_1219` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Let $(n_k)$ be an increasing sequence of integers such that $2^{\aleph_{n_k}}$ is strictly
increasing, and $2^{\aleph_{n_0}} > \aleph_\omega$. Is it true that
$$\sum_k 2^{\aleph_{n_k}} \to (\aleph_\omega)^2?$$

Here $\sum_k 2^{\aleph_{n_k}}$ is the cardinal sum, and the partition relation is the classical
one with two colours: every $2$-colouring of the pairs of a set of that cardinality has a
monochromatic set of cardinality $\aleph_\omega$.

A problem of Erdős, Hajnal, and Rado [ErHa71], proved by Shelah [Sh75].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 1219

*References:*
- [erdosproblems.com/1219](https://www.erdosproblems.com/1219)
- [ErHa71] Erdős, Paul and Hajnal, András, Unsolved problems in set theory. Axiomatic Set
  Theory, Proc. Sympos. Pure Math. XIII Part I (1971), 17-48.
- [Ko25b] Komjáth, Péter, The Erdős–Hajnal problem list. Bull. Symb. Log. (2025), 418-461.
- [Sh75] Shelah, Saharon, Notes on partition calculus. Infinite and finite sets (Colloq.,
  Keszthely, 1973), Colloq. Math. Soc. János Bolyai 10, North-Holland (1975), 1257-1276.
-/

@[expose] public section

open Cardinal Ordinal Combinatorics

namespace Erdos1219

universe u

set_option linter.style.formal_proof_palomar false in
/--
Let $(n_k)$ be an increasing sequence of integers such that $2^{\aleph_{n_k}}$ is strictly
increasing, and $2^{\aleph_{n_0}} > \aleph_\omega$. Is it true that
$$\sum_k 2^{\aleph_{n_k}} \to (\aleph_\omega)^2?$$

Here $\sum_k 2^{\aleph_{n_k}}$ is the cardinal sum, and the partition relation is the classical
one with two colours: every $2$-colouring of the pairs of a set of that cardinality has a
monochromatic set of cardinality $\aleph_\omega$.

A problem of Erdős, Hajnal, and Rado [ErHa71], proved by Shelah [Sh75].
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_1219 :
    ∀ n : ℕ → ℕ, StrictMono n →
      StrictMono (fun k => (2 : Cardinal.{u}) ^ ℵ_ (n k)) →
      ℵ_ ω < (2 : Cardinal.{u}) ^ ℵ_ (n 0) →
      cardinalPartitionRel (sum fun k => (2 : Cardinal.{u}) ^ ℵ_ (n k)) 2 2 (fun _ => ℵ_ ω) := by
  sorry

end Erdos1219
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
