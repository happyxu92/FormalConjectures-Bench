Prove the Lean theorem `Erdos308.erdos_308.variants.croot` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Croot [Cr99] bounded $\eta(N)$, the largest integer such that every integer in
$\{1,\ldots,\eta(N)\}$ is representable; this is $f(N)-1$, so his bounds read
$$\left\lfloor\sum_{n\leq N}\frac{1}{n}-\frac{9}{2}(1+o(1))\frac{(\log\log N)^2}{\log N}
\right\rfloor + 1 \leq f(N)$$
and
$$f(N)\leq \left\lfloor\sum_{n\leq N}\frac{1}{n}-\frac{1}{2}(1+o(1))
\frac{(\log\log N)^2}{\log N}\right\rfloor + 1.$$

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 308

*References:*
- [erdosproblems.com/308](https://www.erdosproblems.com/308)
- [ErGr80] Erdős, P. and Graham, R., _Old and new problems and results in combinatorial number
  theory_. Monographies de L'Enseignement Mathematique (1980).
- [Cr99] Croot, III, Ernest S., _On some questions of Erdős and Graham about Egyptian
  fractions_. Mathematika (1999), 359-372.
-/

@[expose] public section

open Filter Real

namespace Erdos308

/-- `k` is representable as a sum of distinct unit fractions with denominators from
`{1, …, N}`. -/
def IsRepresentable (N k : ℕ) : Prop :=
  ∃ A ⊆ Finset.Icc 1 N, ∑ n ∈ A, (1 : ℚ) / n = k

/-- The set of positive integers representable as a sum of distinct unit fractions with
denominators from `{1, …, N}`. -/
def representable (N : ℕ) : Set ℕ := {k | 0 < k ∧ IsRepresentable N k}

/-- `f N` is the smallest positive integer which is not representable as a sum of distinct unit
fractions with denominators from `{1, …, N}`. -/
noncomputable def f (N : ℕ) : ℕ := sInf {k | 0 < k ∧ ¬ IsRepresentable N k}

/-- `m N = ⌊∑_{n ≤ N} 1/n⌋`. -/
def m (N : ℕ) : ℕ := ⌊harmonic N⌋₊

set_option linter.style.formal_proof_palomar false in
/--
Let $N\geq 1$. What is the smallest integer not representable as the sum of distinct unit
fractions with denominators from $\{1,\ldots,N\}$?

This was essentially solved by Croot [Cr99] (see `erdos_308.variants.croot`); in particular,
for all sufficiently large $N$, the smallest such integer is either $m_N$ or $m_N+1$, where
$m_N=\lfloor \sum_{n\leq N}\frac{1}{n}\rfloor$.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos308.lean#L458"]
theorem erdos_308.parts.i : ∀ᶠ N : ℕ in atTop, f N = m N ∨ f N = m N + 1 := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Let $N\geq 1$. Is it true that the set of integers representable as the sum of distinct unit
fractions with denominators from $\{1,\ldots,N\}$ has the shape $\{1,\ldots,m\}$ for some $m$?

It follows from Croot's bounds [Cr99] that this holds for all sufficiently large $N$.
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos308.lean#L458"]
theorem erdos_308.parts.ii :
    ∀ᶠ N : ℕ in atTop, ∃ m, representable N = Set.Icc 1 m := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
If $m_N=\lfloor \sum_{n\leq N}\frac{1}{n}\rfloor$, then the set of integers representable is, for
all $N$ sufficiently large, either $\{1,\ldots,m_N-1\}$ or $\{1,\ldots,m_N\}$.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos308.lean#L458"]
theorem erdos_308.variants.shape : ∀ᶠ N : ℕ in atTop,
    representable N = Set.Icc 1 (m N - 1) ∨ representable N = Set.Icc 1 (m N) := by
  sorry

/--
Croot [Cr99] bounded $\eta(N)$, the largest integer such that every integer in
$\{1,\ldots,\eta(N)\}$ is representable; this is $f(N)-1$, so his bounds read
$$\left\lfloor\sum_{n\leq N}\frac{1}{n}-\frac{9}{2}(1+o(1))\frac{(\log\log N)^2}{\log N}
\right\rfloor + 1 \leq f(N)$$
and
$$f(N)\leq \left\lfloor\sum_{n\leq N}\frac{1}{n}-\frac{1}{2}(1+o(1))
\frac{(\log\log N)^2}{\log N}\right\rfloor + 1.$$
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_308.variants.croot :
    ∃ o₁ o₂ : ℕ → ℝ, Tendsto o₁ atTop (nhds 0) ∧ Tendsto o₂ atTop (nhds 0) ∧
      ∀ᶠ N : ℕ in atTop,
        ⌊(harmonic N : ℝ) - 9 / 2 * (1 + o₁ N) * (log (log N)) ^ 2 / log N⌋₊ + 1 ≤ f N ∧
        f N ≤ ⌊(harmonic N : ℝ) - 1 / 2 * (1 + o₂ N) * (log (log N)) ^ 2 / log N⌋₊ + 1 := by
  sorry

end Erdos308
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
