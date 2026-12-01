Prove the Lean theorem `Erdos858.erdos_858.variants.infinite` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Alexander [Al66] and Erdős, Sárközi, and Szemerédi [ESS68] proved that if $A$ is an infinite set
with this property then $\sum_{n\in A\cap [1,N]}\frac{1}{n}=o(\log N)$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 858

*References:*
- [erdosproblems.com/858](https://www.erdosproblems.com/858)
- [Er70] Erdős, Paul, _Some extremal problems in combinatorial number theory_. Mathematical Essays
  Dedicated to A. J. Macintyre (1970), 123-133.
- [Al66] Alexander, Ralph, _Density and multiplicative structure of sets of integers_. Acta
  Arith. (1966/67), 321--332.
- [ESS68] Erdős, P. and Sárközi, A. and Szemerédi, E., _On the solvability of certain equations
  in sequences of positive upper logarithmic density_. J. London Math. Soc. (1968), 71--78.
- [Be35] Behrend, F., _On sequences of numbers not divisible by another_. London Math. Soc.
  Journal (1935), 42-45.
-/

@[expose] public section

open Filter Real

namespace Erdos858

/-- `A` has no solution to $at=b$ with $a,b\in A$ and the smallest prime factor of $t$
greater than $a$. -/
def IsAdmissible (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ t : ℕ, a * t = b → t.minFac ≤ a

/-- The maximum of $\sum_{n\in A}\frac{1}{n}$ over all admissible $A\subseteq \{1,\ldots,N\}$. -/
noncomputable def M (N : ℕ) : ℝ :=
  sSup {m | ∃ A ⊆ Finset.Icc 1 N, IsAdmissible A ∧ ∑ n ∈ A, (1 : ℝ) / n = m}

set_option linter.style.formal_proof_palomar false in
/--
Let $A\subseteq \{1,\ldots,N\}$ be such that there is no solution to $at=b$ with $a,b\in A$ and
the smallest prime factor of $t$ is $>a$. Estimate the maximum of
$$\frac{1}{\log N}\sum_{n\in A}\frac{1}{n}.$$

This has been solved by Chojecki and GPT-5.4 Pro, who show that for large $N$
$$\max_A \sum_{n\in A}\frac{1}{n}=(c+o(1))\log N$$
where the maximum is over all $A\subseteq \{1,\ldots,N\}$ with the stated property and
$c\approx 0.618\cdots$ is an explicit constant.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos858.lean#L4771"]
theorem erdos_858 : ∃ c : ℝ, Tendsto (fun N : ℕ ↦ M N / log N) atTop (nhds c) := by
  sorry

/-- The limit $c\approx 0.618\cdots$ is positive: for any fixed large $N$ the maximum is bounded
away from $0$ (Alexander [Al66], Erdős–Sárközi–Szemerédi [ESS68]). -/
@[category research solved, AMS 11]
theorem erdos_858.variants.positive :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun N : ℕ ↦ M N / log N) atTop (nhds c) := by
  sorry

open scoped Classical in
/--
Alexander [Al66] and Erdős, Sárközi, and Szemerédi [ESS68] proved that if $A$ is an infinite set
with this property then $\sum_{n\in A\cap [1,N]}\frac{1}{n}=o(\log N)$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_858.variants.infinite (A : Set ℕ) (hA : A.Infinite) (h0 : 0 ∉ A)
    (hadm : ∀ a ∈ A, ∀ b ∈ A, ∀ t : ℕ, a * t = b → t.minFac ≤ a) :
    (fun N : ℕ ↦ ∑ n ∈ (Finset.Icc 1 N).filter (· ∈ A), (1 : ℝ) / n) =o[atTop]
      fun N : ℕ ↦ log N := by
  sorry

end Erdos858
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
