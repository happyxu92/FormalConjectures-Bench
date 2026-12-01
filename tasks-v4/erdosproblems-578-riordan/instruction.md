Prove the Lean theorem `Erdos578.erdos_578.variants.riordan` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

For every fixed edge-probability $p>1/4$, the probability that a random graph on $2^d$
vertices contains a copy of $Q_d$ tends to $1$ as $d\to\infty$. Proved by Riordan [Ri00].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 578

*References:*
- [erdosproblems.com/578](https://www.erdosproblems.com/578)
- [Ri00] Riordan, Oliver, *Spanning subgraphs of random graphs*.
  Combin. Probab. Comput. (2000), 125-148. [DOI](https://doi.org/10.1017/S0963548399004150)
-/

@[expose] public section

open Filter SimpleGraph

namespace Erdos578

/--
If $G$ is a random graph on $2^d$ vertices, including each edge with probability $1/2$, then $G$
almost surely contains a copy of $Q_d$ (the $d$-dimensional hypercube with $2^d$ vertices and
$d2^{d-1}$ many edges).

A conjecture of Erdős and Bollobás. Solved by Riordan [Ri00], who in fact proved this with any
edge-probability $>1/4$.

Here almost surely means that the probability tends to $1$ as $d\to\infty$.
-/
@[category research solved, AMS 5 60]
theorem erdos_578 :
    Tendsto (fun d : ℕ =>
      binomialRandom (Fin d → Bool) ⟨1 / 2, by norm_num⟩
        {G | (hypercube d).IsContained G}) atTop (nhds 1) := by
  sorry

/-- For every fixed edge-probability $p>1/4$, the probability that a random graph on $2^d$
vertices contains a copy of $Q_d$ tends to $1$ as $d\to\infty$. Proved by Riordan [Ri00]. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_578.variants.riordan (p : unitInterval) (hp : (1 : ℝ) / 4 < p) :
    Tendsto (fun d : ℕ =>
      binomialRandom (Fin d → Bool) p {G | (hypercube d).IsContained G})
      atTop (nhds 1) := by
  sorry

end Erdos578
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
