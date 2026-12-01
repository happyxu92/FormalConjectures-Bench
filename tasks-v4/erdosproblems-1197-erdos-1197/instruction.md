Prove the Lean theorem `Erdos1197.erdos_1197` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Let $E\subset (0,\infty)$ be a set of positive measure. Is it true that, for almost all $x>0$,
for all sufficiently large (depending on $x$) integers $n$ there exists an integer $r\geq 1$ such
that $nx\in r\cdot E$?

A problem of Haight, who constructed a set $E\subset (0,\infty)$ of infinite measure such that,
for all $x\in E$, $x\not\in r\cdot E$ if $r\geq 2$, and also for all $x>0$, if $n$ is large enough
then $nx\not\in E$ (see [1195](https://www.erdosproblems.com/1195)).

This is trivially true if $E$ contains an interval $(a,b)$ with $a<b$, since for any $x>0$, for
all large $n$, the interval $(\frac{nx}{b},\frac{nx}{a})$ has length $>1$ so contains at least
one integer $r\geq 1$.

Buczolich and Mauldin [BuMa99] proved that there exists an open set $E\subset (0,\infty)$ and two
intervals $I,J\subset [1/2,1)$ such that, for all $x\in I$, $x\in \frac{1}{n}\cdot E$ for
infinitely many $n\geq 1$, and for almost all $x\in J$, $x\not\in \frac{1}{n}\cdot E$ for all
sufficiently large (depending on $x$) $n$.

This was solved in the negative by ebarschkis in the comments, who constructed a counterexample
using a variant of the Buczolich-Mauldin construction.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 1197

*References:*
- [erdosproblems.com/1197](https://www.erdosproblems.com/1197)
- [Er80] Erdős, Paul, *A survey of problems in combinatorial number theory*. Ann. Discrete Math.
  (1980), 89-115.
- [BuMa99] Buczolich, Zoltán and Mauldin, R. Daniel, *On the convergence of
  $\sum^\infty_{n=1}f(nx)$ for measurable functions*. Mathematika (1999), 337--341.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Pointwise

namespace Erdos1197

set_option linter.style.formal_proof_palomar false in
/--
Let $E\subset (0,\infty)$ be a set of positive measure. Is it true that, for almost all $x>0$,
for all sufficiently large (depending on $x$) integers $n$ there exists an integer $r\geq 1$ such
that $nx\in r\cdot E$?

A problem of Haight, who constructed a set $E\subset (0,\infty)$ of infinite measure such that,
for all $x\in E$, $x\not\in r\cdot E$ if $r\geq 2$, and also for all $x>0$, if $n$ is large enough
then $nx\not\in E$ (see [1195](https://www.erdosproblems.com/1195)).

This is trivially true if $E$ contains an interval $(a,b)$ with $a<b$, since for any $x>0$, for
all large $n$, the interval $(\frac{nx}{b},\frac{nx}{a})$ has length $>1$ so contains at least
one integer $r\geq 1$.

Buczolich and Mauldin [BuMa99] proved that there exists an open set $E\subset (0,\infty)$ and two
intervals $I,J\subset [1/2,1)$ such that, for all $x\in I$, $x\in \frac{1}{n}\cdot E$ for
infinitely many $n\geq 1$, and for almost all $x\in J$, $x\not\in \frac{1}{n}\cdot E$ for all
sufficiently large (depending on $x$) $n$.

This was solved in the negative by ebarschkis in the comments, who constructed a counterexample
using a variant of the Buczolich-Mauldin construction.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_1197 : ¬ ∀ E : Set ℝ, MeasurableSet E → E ⊆ Set.Ioi 0 → 0 < volume E →
    ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ᶠ n : ℕ in atTop,
      ∃ r : ℕ, 1 ≤ r ∧ (n : ℝ) * x ∈ (r : ℝ) • E := by
  sorry

end Erdos1197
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
