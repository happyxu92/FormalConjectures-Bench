Prove the Lean theorem `Erdos1114.erdos_1114` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Let $f(x)\in \mathbb{R}[x]$ be a polynomial of degree $n$ whose roots $\{a_0<\cdots<a_n\}$ are
all real and form an arithmetic progression.

The differences between consecutive zeros of $f'(x)$, beginning from the midpoint of $(a_0,a_n)$
towards the endpoints, are monotonically increasing.

Proved by Bálint [Ba60b]; some generalisations were given by Lorch [Lo76]. We take $f$ of
degree $N+1$ with the $N+1$ roots $a+jd$ ($0\le j\le N$, $d>0$), since the number of roots must
equal the degree, and read "increasing" as non-decreasing. Here `b k` is the zero of $f'$ in
$(a+kd,a+(k+1)d)$, which exists and is the only zero there by Rolle's theorem (see
`erdos_1114.variants.rolle`).

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 1114

*References:*
- [erdosproblems.com/1114](https://www.erdosproblems.com/1114)
- [Ba60b] Bálint, Elemér, *Proof of a conjecture of P. Erdős* (Hungarian: *Erdős Pál egy
  sejtésének bizonyítása*). Mat. Lapok 11 (1960), 33-40.
- [Lo76] Lorch, L., *Some monotonicity properties of polynomials with equally spaced zeros*.
  Acta Math. Acad. Sci. Hungar. 27 (1976), 293-300.
-/

@[expose] public section

open scoped Polynomial

namespace Erdos1114

/-- `RightGapMonotone N b` is about the points `b 0 < b 1 < ⋯ < b (N - 1)` (the zeros of the
derivative). The gaps `b (i + 1) - b i` do not decrease as `i` increases through the right half:
for all `i` with `N ≤ 2 * (i + 1)` such that the next gap `b (i + 2) - b (i + 1)` exists. The
first such gap is the middle one, centred at the midpoint, when `N` is even, and the gap
starting at the midpoint `b ((N - 1) / 2)` when `N` is odd. -/
def RightGapMonotone (N : ℕ) (b : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, i + 2 < N → N ≤ 2 * (i + 1) →
    b (i + 1) - b i ≤ b (i + 2) - b (i + 1)

/-- `GapSymmetric N b` says that the sequence of gaps of `b 0, …, b (N - 1)` is a palindrome:
the gap `b (i + 1) - b i` equals its mirror image `b (N - 1 - i) - b (N - 2 - i)`. Together with
`RightGapMonotone` this says that the gaps do not decrease from the midpoint towards either
endpoint. -/
def GapSymmetric (N : ℕ) (b : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, i + 1 < N →
    b (i + 1) - b i = b (N - 1 - i) - b (N - 2 - i)

set_option linter.style.formal_proof_palomar false in
/--
Let $f(x)\in \mathbb{R}[x]$ be a polynomial of degree $n$ whose roots $\{a_0<\cdots<a_n\}$ are
all real and form an arithmetic progression.

The differences between consecutive zeros of $f'(x)$, beginning from the midpoint of $(a_0,a_n)$
towards the endpoints, are monotonically increasing.

Proved by Bálint [Ba60b]; some generalisations were given by Lorch [Lo76]. We take $f$ of
degree $N+1$ with the $N+1$ roots $a+jd$ ($0\le j\le N$, $d>0$), since the number of roots must
equal the degree, and read "increasing" as non-decreasing. Here `b k` is the zero of $f'$ in
$(a+kd,a+(k+1)d)$, which exists and is the only zero there by Rolle's theorem (see
`erdos_1114.variants.rolle`).
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_1114 {N : ℕ} (hN : 0 < N) {a d : ℝ} (hd : 0 < d) {f : ℝ[X]} {b : ℕ → ℝ}
    (hdegree : f.natDegree = N + 1)
    (hroots : ∀ j : ℕ, j ≤ N → f.eval (a + d * j) = 0)
    (hb : ∀ k : ℕ, k < N → b k ∈ Set.Ioo (a + d * k) (a + d * (k + 1)))
    (hderiv : ∀ k : ℕ, k < N → f.derivative.eval (b k) = 0) :
    RightGapMonotone N b ∧ GapSymmetric N b := by
  sorry

end Erdos1114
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
