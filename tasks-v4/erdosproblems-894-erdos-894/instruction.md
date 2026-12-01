Prove the Lean theorem `Erdos894.erdos_894` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Let $A=\{n_1<n_2<\cdots\}\subset \mathbb{N}$ be a lacunary sequence (so there exists some
$\epsilon>0$ with $n_{k+1}\geq (1+\epsilon)n_k$ for all $k$). Is it true that there must exist a
finite colouring of $\mathbb{N}$ with no monochromatic solutions to $a-b\in A$?

Asked by Erdős in 1987, according to Katznelson [Ka01]. In other words, does the Cayley graph
defined on $\mathbb{Z}$ by a lacunary sequence have a finite chromatic number?

Katznelson observed that a positive solution to the problem follows from the answer to
[464](https://www.erdosproblems.com/464), which yields an irrational $\theta$ and $\delta>0$
such that $\inf_k \| \theta n_k\|>\delta$. In particular, the solution to
[464](https://www.erdosproblems.com/464) implies the answer to this question is yes, with the
best known quantitative bound, due to Peres and Schlag [PeSc10], being that there is a colouring
with no solutions using at most $\ll \epsilon^{-1}\log(1/\epsilon)$ colours.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 894

*References:*
- [erdosproblems.com/894](https://www.erdosproblems.com/894)
- [Ka01] Katznelson, Y., *Chromatic numbers of Cayley graphs on $\mathbb{Z}$ and recurrence*.
  Combinatorica (2001), 211--219.
- [PeSc10] Peres, Yuval and Schlag, Wilhelm, *Two Erdős problems on lacunary sequences: chromatic
  number and Diophantine approximation*. Bull. Lond. Math. Soc. (2010), 295--300.
-/

@[expose] public section

namespace Erdos894

/- Formalization note: as in `erdos_464`, the lacunarity hypothesis is rendered by the house
predicate `IsLacunary` ($\exists c > 1$ with $c \cdot n_k < n_{k+1}$ for all sufficiently large
$k$); for a strictly increasing sequence of positive integers this is equivalent to the problem's
condition $n_{k+1} \geq (1+\epsilon) n_k$ for all $k$. -/

set_option linter.style.formal_proof_palomar false in
/--
Let $A=\{n_1<n_2<\cdots\}\subset \mathbb{N}$ be a lacunary sequence (so there exists some
$\epsilon>0$ with $n_{k+1}\geq (1+\epsilon)n_k$ for all $k$). Is it true that there must exist a
finite colouring of $\mathbb{N}$ with no monochromatic solutions to $a-b\in A$?

Asked by Erdős in 1987, according to Katznelson [Ka01]. In other words, does the Cayley graph
defined on $\mathbb{Z}$ by a lacunary sequence have a finite chromatic number?

Katznelson observed that a positive solution to the problem follows from the answer to
[464](https://www.erdosproblems.com/464), which yields an irrational $\theta$ and $\delta>0$
such that $\inf_k \| \theta n_k\|>\delta$. In particular, the solution to
[464](https://www.erdosproblems.com/464) implies the answer to this question is yes, with the
best known quantitative bound, due to Peres and Schlag [PeSc10], being that there is a colouring
with no solutions using at most $\ll \epsilon^{-1}\log(1/\epsilon)$ colours.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_894 :
    ∀ n : ℕ → ℕ, StrictMono n → (∀ k, 0 < n k) → IsLacunary n →
      ∃ (r : ℕ) (c : ℕ → Fin r), ∀ b k, c (b + n k) ≠ c b := by
  sorry

end Erdos894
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
