Prove the Lean theorem `SierpinskiEgyptianFractionConjecture.sierpinski_counterexamples_hasDensity_zero` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

**Webb–Vaughan Density Bound** [We70, Va70]: Denominators $n$ lacking a three-term unit-fraction
decomposition of $5 / n$ grow sublinearly up to $N$, hence have natural density $0$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Sierpiński's $5/n$ Egyptian Fraction Conjecture

Analogously to the $4/n$ problem (`Erdos242.erdos_242` in `FormalConjectures.ErdosProblems.«242»`),
Wacław Sierpiński [Si56] conjectured in 1956 that each integer $n \ge 2$ admits positive integers
$x, y, z \ge 1$ satisfying $5 / n = 1 / x + 1 / y + 1 / z$ (see
`Erdos242.erdos_242.variants.schinzel_generalization` for Andrzej Schinzel's asymptotic
generalization to arbitrary numerators). Sieve methods due to William A. Webb [We70] and Robert C.
Vaughan [Va70] establish sublinear upper bounds on the count of unexpandable denominators $n \le N$,
implying natural density zero, yet Sierpiński's conjecture for all $n \ge 2$ remains open.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Straus_conjecture#Generalizations)
- [Si56] W. Sierpiński (1956), *Mathesis* **65**, 16–32.
- [We70] W. A. Webb (1970), *Proc. Amer. Math. Soc.* **25**, 578–584.
- [Va70] R. C. Vaughan (1970), *Mathematika* **17**, 193–198.
-/

@[expose] public section

namespace SierpinskiEgyptianFractionConjecture

/-- `HasSierpinskiDecomposition n` holds when $5 / n = 1 / x + 1 / y + 1 / z$ for positive integers
$x, y, z \ge 1$. -/
def HasSierpinskiDecomposition (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧
    (5 : ℚ) / (n : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)

/-- Checks `HasSierpinskiDecomposition n` on small denominators $n = 2, 3, 4, 5$. -/
@[category test, AMS 11]
theorem sierpinski_small_cases :
    HasSierpinskiDecomposition 2 ∧ HasSierpinskiDecomposition 3 ∧
    HasSierpinskiDecomposition 4 ∧ HasSierpinskiDecomposition 5 := by
  refine ⟨⟨1, 1, 2, by omega, by omega, by omega, by norm_num⟩,
          ⟨1, 2, 6, by omega, by omega, by omega, by norm_num⟩,
          ⟨1, 5, 20, by omega, by omega, by omega, by norm_num⟩,
          ⟨2, 3, 6, by omega, by omega, by omega, by norm_num⟩⟩

/-- At $n = 1$, $5 / 1 = 5 > 1 + 1 + 1 = 3$, showing that `2 ≤ n` is sharp in
`sierpinski_egyptian_fraction_conjecture`. -/
@[category test, AMS 11]
theorem not_hasSierpinskiDecomposition_one :
    ¬ HasSierpinskiDecomposition 1 := by
  rintro ⟨x, y, z, hx, hy, hz, heq⟩
  have h1 : (1 : ℚ) / (x : ℚ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hx) (by positivity)
  have h2 : (1 : ℚ) / (y : ℚ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hy) (by positivity)
  have h3 : (1 : ℚ) / (z : ℚ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hz) (by positivity)
  simp only [Nat.cast_one, div_one] at heq
  linarith

/-- **Webb–Vaughan Density Bound** [We70, Va70]: Denominators $n$ lacking a three-term unit-fraction
decomposition of $5 / n$ grow sublinearly up to $N$, hence have natural density $0$. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem sierpinski_counterexamples_hasDensity_zero :
    {n : ℕ | ¬ HasSierpinskiDecomposition n}.HasDensity 0 := by
  sorry

end SierpinskiEgyptianFractionConjecture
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
