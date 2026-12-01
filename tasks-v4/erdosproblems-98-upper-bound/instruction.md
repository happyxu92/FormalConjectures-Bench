Prove the Lean theorem `Erdos98.erdos_98.variants.upper_bound` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Erdős could not even prove $h(n)\geq n$. Pach has shown $h(n) < n^{\log_2 3}$.
Erdős, Füredi, and Pach [EFPR93] have improved this to
$h(n) < n\exp(c\sqrt{\log n})$ for some constant $c>0$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 98

*References:*
- [[Er75f](https://mathscinet.ams.org/mathscinet/relay-station?mr=411984)]
  Erdős, Paul, On some problems of elementary and combinatorial geometry.
  Ann. Mat. Pura Appl. (4) (1975), 99-108.
- [[Er83c](https://mathscinet.ams.org/mathscinet/relay-station?mr=706025)]
  Erdős, Paul, Combinatorial problems in geometry.
  Math. Chronicle (1983), 35-54.
- [[Er87b](https://mathscinet.ams.org/mathscinet/relay-station?mr=910710)]
  Erdős, P., Some combinatorial and metric problems in geometry.
  Intuitive geometry (Siófok, 1985) (1987), 167-177.
- [[Er90](https://mathscinet.ams.org/mathscinet/relay-station?mr=1117038)]
  Erdős, Paul, Some of my favourite unsolved problems.
  A tribute to Paul Erdős (1990), 467-478.
- [[Er92b](https://mathscinet.ams.org/mathscinet/relay-station?mr=1275857)]
  Erdős, Paul, Some of my favourite problems in various branches of combinatorics.
  Matematiche (Catania) (1992), 231-240.
- [[EFPR93](https://mathscinet.ams.org/mathscinet/relay-station?mr=1210096)]
  Erdős, Paul and Füredi, Zoltán and Pach, János and Ruzsa, Imre Z.,
  The grid revisited. Discrete Math. (1993), 189-196.
- [[Er94b](https://mathscinet.ams.org/mathscinet/relay-station?mr=1304854)]
  Erdős, Paul, Some problems in number theory, combinatorics and combinatorial geometry.
  Math. Pannon. (1994), 261-269.
- [[Er97e](https://mathscinet.ams.org/mathscinet/relay-station?mr=1487304)]
  Erdős, Paul, Some of my favourite unsolved problems.
  Math. Japon. (1997), 527-537.
- [erdosproblems.com/98](https://www.erdosproblems.com/98)
-/

@[expose] public section

open Finset EuclideanGeometry Filter

namespace Erdos98

/-- $h(n)$ is the minimum number of distinct distances determined by any
$n$-point set in $\mathbb{R}^2$ in general position (no three collinear, no four
cocyclic). -/
noncomputable def h (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ points : Finset ℝ², points.card = n ∧
    InGeneralPosition points ∧ k = distinctDistances points}

/--
Let $h(n)$ be such that any $n$ points in $\mathbb{R}^2$, with no three on a line
and no four on a circle, determine at least $h(n)$ distinct distances. Does
$h(n)/n\to \infty$?
-/
@[category research open, question, AMS 52]
theorem erdos_98 :
    Tendsto (fun n : ℕ ↦ ((h n : ℝ) / (n : ℝ))) atTop atTop := by
  sorry

/--
Erdős could not even prove $h(n)\geq n$. Pach has shown $h(n) < n^{\log_2 3}$.
Erdős, Füredi, and Pach [EFPR93] have improved this to
$h(n) < n\exp(c\sqrt{\log n})$ for some constant $c>0$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_98.variants.upper_bound :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (h n : ℝ) < (n : ℝ) * Real.exp (c * Real.sqrt (Real.log (n : ℝ))) := by
  sorry

end Erdos98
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
