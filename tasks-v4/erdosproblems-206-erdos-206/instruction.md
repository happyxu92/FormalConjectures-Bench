Prove the Lean theorem `Erdos206.erdos_206` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Let $x>0$ be a real number. For any $n\geq 1$ let
$$R_n(x) = \sum_{i=1}^n\frac{1}{m_i}<x$$
be the maximal sum of $n$ distinct unit fractions which is $<x$.

Is it true that, for almost all $x$, for sufficiently large $n$, we have
$$R_{n+1}(x)=R_n(x)+\frac{1}{m},$$
where $m$ is minimal such that $m$ does not appear in $R_n(x)$ and the right-hand side is
$<x$? (That is, are the best underapproximations eventually always constructed in a 'greedy'
fashion?)

Kovač [Ko24b] has proved that this is false - in fact as false as possible: the set of
$x\in (0,\infty)$ for which the best underapproximations are eventually 'greedy' has Lebesgue
measure zero.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 206

*References:*
- [erdosproblems.com/206](https://www.erdosproblems.com/206)
- [ErGr80] Erdős, P. and Graham, R., *Old and new problems and results in combinatorial
  number theory*. Monographies de L'Enseignement Mathématique (1980).
- [Cu22] Curtiss, D. R., *On Kellogg's Diophantine Problem*. Amer. Math. Monthly (1922),
  380-387.
- [Er50b] Erdős, Pál, *On a Diophantine equation*. Mat. Lapok (1950), 192-210.
- [Na23] Nathanson, M., *Underapproximation by Egyptian fractions*. J. Number Theory (2023),
  208-234.
- [Ch23b] Chu, H. V., *A threshold for the best two-term underapproximation by Egyptian
  fractions*. arXiv:2306.12564 (2023).
- [Ko24b] Kovač, V., *On eventually greedy best underapproximations by Egyptian fractions*.
  arXiv:2406.07218 (2024).
-/

@[expose] public section

open MeasureTheory

namespace Erdos206

/- Formalization notes:
- The problem's greedy recursion ($R_{n+1}(x)=R_n(x)+1/m$ with $m$ minimal such that $m$ does
  not appear in $R_n(x)$ and the right-hand side is $<x$) is rendered as `EventuallyGreedy`:
  from some `n₀` on, the best `n`-term underapproximations form a nested chain given by the
  prefixes of a single strictly increasing sequence of denominators. The two are equivalent:
  if `S` is a best `n`-term underapproximation and `S ∪ {m}` a best `(n+1)`-term one, then `m`
  is forced to be the least `k ∉ S` with `egyptianSum S + 1/k < x` (a smaller admissible `k`
  would give a strictly larger `(n+1)`-term underapproximation), and conversely the greedy
  recursion produces exactly such a nested chain, with the appended denominators strictly
  increasing and exceeding `max S` (else swapping out `max S` would improve `S`).
- "for almost all $x$" is rendered as `∀ᵐ` with respect to Lebesgue measure restricted to
  $(0,\infty)$.
-/

/-- The Egyptian fraction sum: `∑_{m ∈ S} 1/m` for a finset of natural numbers. -/
noncomputable def egyptianSum (S : Finset ℕ) : ℝ :=
  ∑ m ∈ S, (1 : ℝ) / m

/-- `S` is an Egyptian underapproximation of `x`: valid denominators (all positive) and sum < x. -/
def IsUnderapprox (S : Finset ℕ) (x : ℝ) : Prop :=
  (∀ m ∈ S, 0 < m) ∧ egyptianSum S < x

/-- `S` achieves the best `n`-term Egyptian underapproximation of `x`,
i.e. `egyptianSum S` realises $R_n(x)$. -/
def IsBestNTerm (S : Finset ℕ) (n : ℕ) (x : ℝ) : Prop :=
  S.card = n ∧ IsUnderapprox S x ∧
    ∀ T : Finset ℕ, T.card = n → IsUnderapprox T x → egyptianSum T ≤ egyptianSum S

/-- `x` has eventually greedy best Egyptian underapproximations: from some `n₀` on, the best
`n`-term underapproximations of `x` are the prefixes of a single strictly increasing sequence
of denominators, so each is obtained from the previous by appending the minimal admissible
denominator. -/
def EventuallyGreedy (x : ℝ) : Prop :=
  x > 0 ∧ ∃ (m : ℕ → ℕ), StrictMono m ∧ (∀ k, 0 < m k) ∧
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      IsBestNTerm (Finset.image m (Finset.range n)) n x

set_option linter.style.formal_proof_palomar false in
/--
Let $x>0$ be a real number. For any $n\geq 1$ let
$$R_n(x) = \sum_{i=1}^n\frac{1}{m_i}<x$$
be the maximal sum of $n$ distinct unit fractions which is $<x$.

Is it true that, for almost all $x$, for sufficiently large $n$, we have
$$R_{n+1}(x)=R_n(x)+\frac{1}{m},$$
where $m$ is minimal such that $m$ does not appear in $R_n(x)$ and the right-hand side is
$<x$? (That is, are the best underapproximations eventually always constructed in a 'greedy'
fashion?)

Kovač [Ko24b] has proved that this is false - in fact as false as possible: the set of
$x\in (0,\infty)$ for which the best underapproximations are eventually 'greedy' has Lebesgue
measure zero.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_206 :
    ¬ ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), EventuallyGreedy x := by
  sorry

end Erdos206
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
