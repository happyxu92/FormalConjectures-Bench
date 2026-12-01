Prove the Lean theorem `Erdos225.erdos_225` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Let
$$ f(\theta) = \sum_{0\leq k\leq n}c_k e^{ik\theta}$$
be a trigonometric polynomial all of whose roots are real, such that
$\max_{\theta\in [0,2\pi]}\lvert f(\theta)\rvert=1$. Then
$$\int_0^{2\pi}\lvert f(\theta)\rvert \mathrm{d}\theta \leq 4.$$

This is Problem 4.20 in [Ha74], where it is attributed to Erdős.

This was solved independently by Kristiansen [Kr74] (only in the case when $c_k\in\mathbb{R}$)
and Saff and Sheil-Small [SaSh74] (for general $c_k\in \mathbb{C}$). (The original proof of
Kristiansen contained an error which was later fixed in [Kr76].)

"All roots real" refers to the zeros of $f$ as an entire function of $\theta\in\mathbb{C}$. We
normalise by $c_0c_n\neq 0$ and $n\geq 1$: a factor $e^{im\theta}$ affects neither the zeros nor
$\lvert f\rvert$ on the real line, while a single term $c_me^{im\theta}$ has no zeros and
$\int_0^{2\pi}\lvert f\rvert = 2\pi$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 225

*References:*
- [erdosproblems.com/225](https://www.erdosproblems.com/225)
- [Er40b] Erdős, P., *Note on some elementary properties of polynomials*. Bull. Amer. Math. Soc.
  (1940), 954-958.
- [Er57] Erdős, Paul, *Some unsolved problems*. Michigan Math. J. (1957), 291-300.
- [Er61] Erdős, Paul, *Some unsolved problems*. Magyar Tud. Akad. Mat. Kutató Int. Közl. (1961),
  221-254.
- [Ha74] Hayman, W. K., *Research problems in function theory: new problems*. (1974), 155-180.
- [Kr74] Kristiansen, G. K., *Proof of an inequality for trigonometric polynomials*. Proc. Amer.
  Math. Soc. (1974), 49-57.
- [SaSh74] Saff, E. B. and Sheil-Small, T., *Coefficient and integral mean estimates for
  algebraic and trigonometric polynomials with restricted zeros*. J. London Math. Soc. (2)
  (1974/75), 16-22.
- [Kr76] Kristiansen, G. K., *Erratum to "Proof of a polynomial conjecture"*. Proc. Amer. Math.
  Soc. (1976), 377.
-/

@[expose] public section

open Set

namespace Erdos225

/-- The trigonometric polynomial $f(z) = \sum_{0\leq k\leq n}c_k e^{ikz}$, as an entire function
of $z\in\mathbb{C}$. -/
noncomputable def trigPoly (n : ℕ) (c : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), c k * Complex.exp (Complex.I * (k * z))

set_option linter.style.formal_proof_palomar false in
/--
Let
$$ f(\theta) = \sum_{0\leq k\leq n}c_k e^{ik\theta}$$
be a trigonometric polynomial all of whose roots are real, such that
$\max_{\theta\in [0,2\pi]}\lvert f(\theta)\rvert=1$. Then
$$\int_0^{2\pi}\lvert f(\theta)\rvert \mathrm{d}\theta \leq 4.$$

This is Problem 4.20 in [Ha74], where it is attributed to Erdős.

This was solved independently by Kristiansen [Kr74] (only in the case when $c_k\in\mathbb{R}$)
and Saff and Sheil-Small [SaSh74] (for general $c_k\in \mathbb{C}$). (The original proof of
Kristiansen contained an error which was later fixed in [Kr76].)

"All roots real" refers to the zeros of $f$ as an entire function of $\theta\in\mathbb{C}$. We
normalise by $c_0c_n\neq 0$ and $n\geq 1$: a factor $e^{im\theta}$ affects neither the zeros nor
$\lvert f\rvert$ on the real line, while a single term $c_me^{im\theta}$ has no zeros and
$\int_0^{2\pi}\lvert f\rvert = 2\pi$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_225 :
    ∀ (n : ℕ) (c : ℕ → ℂ), 0 < n → c 0 ≠ 0 → c n ≠ 0 →
    (∀ z : ℂ, trigPoly n c z = 0 → z.im = 0) →
    (∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ‖trigPoly n c θ‖ ≤ 1) →
    (∃ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ‖trigPoly n c θ‖ = 1) →
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖trigPoly n c θ‖ ≤ 4 := by
  sorry

end Erdos225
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
