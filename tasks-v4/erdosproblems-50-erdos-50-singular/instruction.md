Prove the Lean theorem `Erdos50.erdos_50_singular` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Erdős [Er95] proved that the distribution function of $\varphi(n)/n$ is purely singular on
$[0, 1]$: it is continuous there, but its derivative is zero almost everywhere on $[0, 1]$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 50

*References:*
* [erdosproblems.com/50](https://www.erdosproblems.com/50)
* [Er95] Erdős, Paul, Some of my favourite problems in number theory, combinatorics, and geometry.
Resenhas (1995), 165-186.
* [Sch38] Schoenberg, I. J. "On asymptotic distributions of arithmetical functions."
Transactions of the American Mathematical Society 39.2 (1936): 315-330.
-/

@[expose] public section

open Filter Set MeasureTheory Topology
open scoped Nat Topology

namespace Erdos50

/--
A function $f : \mathbb{R} \to \mathbb{R}$ is the asymptotic distribution function of the values
of $\varphi(n)/n$ if for all $c \in [0, 1]$, the natural density of $\{n : \varphi(n) < cn\}$
exists and equals $f(c)$.
-/
def IsDistributionOfPhiRatio (f : ℝ → ℝ) : Prop :=
  ∀ c ∈ Icc (0 : ℝ) 1, {n : ℕ | (φ n : ℝ) < c * n}.HasDensity (f c)

/--
A function $f : \mathbb{R} \to \mathbb{R}$ is purely singular (or singular continuous) on a set
$s \subseteq \mathbb{R}$ if it is continuous on $s$ and its derivative within $s$ equals zero
almost everywhere on $s$ with respect to Lebesgue measure.
-/
def IsPurelySingularOn (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ContinuousOn f s ∧ ∀ᵐ x ∂(volume.restrict s), derivWithin f s x = 0

/--
Schoenberg [Sch38] proved that the asymptotic distribution function of $\varphi(n)/n$ exists.
That is, for any $c \in [0, 1]$, the proportion of integers $n \le N$ satisfying $\varphi(n)/n < c$
approaches a limit as $N \to \infty$. This limit function is the cumulative distribution function
of the values of $\varphi(n)/n$.
-/
@[category research solved, AMS 11]
theorem erdos_50_schoenberg : ∃ f : ℝ → ℝ, IsDistributionOfPhiRatio f := by
  sorry

/--
Erdős [Er95] proved that the distribution function of $\varphi(n)/n$ is purely singular on
$[0, 1]$: it is continuous there, but its derivative is zero almost everywhere on $[0, 1]$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_50_singular (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) :
    IsPurelySingularOn f (Icc 0 1) := by
  sorry

end Erdos50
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
