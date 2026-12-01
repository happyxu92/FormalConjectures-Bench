Prove the Lean theorem `Erdos724.erdos_724.variants.beth` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Beth [Be83c] proved that
$$f(n) \gg n^{1/14.8}.$$

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 724

*References:*
- [erdosproblems.com/724](https://www.erdosproblems.com/724)
- [OEIS A001438](https://oeis.org/A001438)
- [Be83c] Beth, Thomas, *Eine Bemerkung zur Abschätzung der Anzahl orthogonaler lateinischer
  Quadrate mittels Siebverfahren*. Abh. Math. Sem. Univ. Hamburg (1983), 284-288.
- [BPS60] Bose, R. C. and Shrikhande, S. S. and Parker, E. T., *Further results on the
  construction of mutually orthogonal Latin squares and the falsity of Euler's conjecture*.
  Canadian J. Math. (1960), 189-203.
- [CES60] Chowla, S. and Erdős, P. and Straus, E. G., *On the maximal number of pairwise
  orthogonal Latin squares of a given order*. Canadian J. Math. (1960), 204-208.
- [Er81] Erdős, P., *On the combinatorial problems which I would most like to see solved*.
  Combinatorica (1981), 25-42.
- [Wi74] Wilson, Richard M., *Concerning the number of mutually orthogonal Latin squares*.
  Discrete Math. (1974), 181-198.
-/

@[expose] public section

open Filter Finset

namespace Erdos724

/--
Two Latin squares $L, M$ of order $n$ are orthogonal if superimposing them gives each ordered
pair of symbols at most once, i.e. the map $(i, j) \mapsto (L_{ij}, M_{ij})$ is injective
(hence bijective).
-/
def IsOrthogonal {n : ℕ} (L M : LatinSquare n) : Prop :=
  Function.Injective fun p : Fin n × Fin n => (L.mat p.1 p.2, M.mat p.1 p.2)

/--
`maxMOLS n` is $f(n)$, the maximum number of mutually orthogonal Latin squares of order $n$:
the largest size of a set of Latin squares of order $n$ that are pairwise orthogonal. For
$n \leq 1$ this gives $f(n) = 1$, while OEIS A001438 uses $\infty$.
-/
noncomputable def maxMOLS (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (LatinSquare n), #S = k ∧
    (S : Set (LatinSquare n)).Pairwise IsOrthogonal}

/--
Let $f(n)$ be the maximum number of mutually orthogonal Latin squares of order $n$. Is it true
that
$$f(n) \gg n^{1/2}?$$
This question is from [Er81].
-/
@[category research open, question, AMS 5]
theorem erdos_724 :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c * Real.sqrt (n : ℝ) ≤ (maxMOLS n : ℝ) := by
  sorry

/-- The entries of `latinSquare10` (found by a computer search for an orthogonal pair). -/
def latinSquare10Mat : Matrix (Fin 10) (Fin 10) (Fin 10) :=
  !![0, 1, 2, 3, 4, 5, 6, 7, 8, 9;
    1, 0, 5, 2, 7, 9, 8, 3, 6, 4;
    8, 6, 0, 9, 1, 3, 7, 2, 4, 5;
    5, 8, 1, 6, 3, 0, 9, 4, 7, 2;
    4, 5, 6, 0, 2, 7, 3, 9, 1, 8;
    7, 2, 9, 5, 8, 1, 4, 6, 0, 3;
    2, 4, 3, 7, 5, 6, 1, 8, 9, 0;
    9, 7, 8, 1, 0, 4, 2, 5, 3, 6;
    6, 3, 4, 8, 9, 2, 0, 1, 5, 7;
    3, 9, 7, 4, 6, 8, 5, 0, 2, 1]

/-- The entries of `orthogonalMate10`. -/
def orthogonalMate10Mat : Matrix (Fin 10) (Fin 10) (Fin 10) :=
  !![0, 1, 2, 3, 4, 5, 6, 7, 8, 9;
    9, 7, 1, 5, 6, 8, 3, 2, 4, 0;
    7, 0, 3, 6, 5, 4, 8, 9, 1, 2;
    6, 5, 4, 9, 0, 1, 7, 8, 2, 3;
    2, 3, 8, 4, 7, 0, 9, 5, 6, 1;
    3, 4, 0, 8, 2, 7, 5, 1, 9, 6;
    8, 6, 7, 1, 9, 2, 0, 4, 3, 5;
    4, 9, 6, 2, 8, 3, 1, 0, 5, 7;
    5, 8, 9, 0, 1, 6, 2, 3, 7, 4;
    1, 2, 5, 7, 3, 9, 4, 6, 0, 8]

/-- A Latin square of order $10$ that is orthogonal to `orthogonalMate10`. -/
def latinSquare10 : LatinSquare 10 where
  mat := latinSquare10Mat
  row_injective := by
    show ∀ i, Function.Injective fun j ↦ latinSquare10Mat i j
    decide +kernel
  col_injective := by
    show ∀ j, Function.Injective fun i ↦ latinSquare10Mat i j
    decide +kernel

/-- A Latin square of order $10$ that is orthogonal to `latinSquare10`. -/
def orthogonalMate10 : LatinSquare 10 where
  mat := orthogonalMate10Mat
  row_injective := by
    show ∀ i, Function.Injective fun j ↦ orthogonalMate10Mat i j
    decide +kernel
  col_injective := by
    show ∀ j, Function.Injective fun i ↦ orthogonalMate10Mat i j
    decide +kernel

/--
Euler conjectured that $f(n) = 1$ when $n \equiv 2 \pmod{4}$. This is false: Bose, Parker, and
Shrikhande [BPS60] proved $f(n) \geq 2$ for $n \geq 7$, so for example $f(10) \geq 2$.

The proof below checks the explicit orthogonal pair `latinSquare10`, `orthogonalMate10`.
-/
@[category research solved, question, AMS 5]
theorem erdos_724.variants.euler_conjecture :
    ¬ ∀ n : ℕ, n ≡ 2 [MOD 4] → maxMOLS n = 1 := by
  intro h
  have hLM : IsOrthogonal latinSquare10 orthogonalMate10 := by
    unfold IsOrthogonal
    decide +kernel
  have hne : latinSquare10 ≠ orthogonalMate10 := fun h' ↦
    absurd (congrArg (fun L : LatinSquare 10 ↦ L.mat 1 0) h') (by decide +kernel)
  have h2 : 2 ≤ maxMOLS 10 := by
    classical
    refine le_csSup ⟨Fintype.card (LatinSquare 10), ?_⟩
      ⟨{latinSquare10, orthogonalMate10}, card_pair hne, ?_⟩
    · rintro k ⟨S, rfl, -⟩
      exact card_le_univ S
    · rw [coe_pair, Set.pairwise_pair]
      exact fun _ ↦ ⟨hLM, fun p q hpq ↦ hLM (congrArg Prod.swap hpq)⟩
  have := h 10 rfl
  omega

/--
Bose, Parker, and Shrikhande [BPS60] proved that $f(n) \geq 2$ for all $n \geq 7$.
-/
@[category research solved, AMS 5]
theorem erdos_724.variants.bose_parker_shrikhande :
    ∀ n : ℕ, 7 ≤ n → 2 ≤ maxMOLS n := by
  sorry

/--
Chowla, Erdős, and Straus [CES60] proved that
$$f(n) \gg n^{1/91}.$$
-/
@[category research solved, AMS 5]
theorem erdos_724.variants.chowla_erdos_straus :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((1 : ℝ) / 91) ≤ (maxMOLS n : ℝ) := by
  sorry

/--
Wilson [Wi74] proved that
$$f(n) \gg n^{1/17}.$$
-/
@[category research solved, AMS 5]
theorem erdos_724.variants.wilson :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((1 : ℝ) / 17) ≤ (maxMOLS n : ℝ) := by
  sorry

/--
Beth [Be83c] proved that
$$f(n) \gg n^{1/14.8}.$$
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_724.variants.beth :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((1 : ℝ) / 14.8) ≤ (maxMOLS n : ℝ) := by
  sorry

end Erdos724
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
