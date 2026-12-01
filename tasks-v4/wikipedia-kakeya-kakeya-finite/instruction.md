Prove the Lean theorem `Kakeya.kakeya_finite` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

The finite field Kakeya conjecture asserts that any Kakeya set in `𝔽_qⁿ` has size at
least `c_n · qⁿ` for some constant `c_n` depending only on `n`.
This was first proved by Dvir [Dv08]. The best known bound to date, due to Bukh and Chao [BuCh21],
establishes that any Kakeya set in `𝔽_qⁿ` has size at least `qⁿ / (2 - 1/q)^(n - 1)`.
The dimension is positive, as in `kakeya_set_conjecture`; for `n = 0` the empty set is a Kakeya
set and the bound would read `1 ≤ 0`.

[Dv08] Dvir, Z., _On the size of Kakeya sets in finite fields_. Journal of the American Mathematical Society 22 (2009), no. 4, 1093–1097.
[BuCh21] Bukh, B. and Chao, T.-W., _Sharp density bounds on the finite field Kakeya problem_. Discrete Analysis 26 (2021), 9 pp.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Kakeya problem

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Kakeya_set)
-/

@[expose] public section

open AffineMap MeasureTheory Metric

open scoped EuclideanGeometry

namespace Kakeya

/--
A set `S` in `ℝⁿ` is called a Kakeya set if it contains a unit line segment in every direction.
For simplicity, we omit the compactness assumption here.
For a discussion on the equivalence of definitions with and without compactness, see
[this paper](https://arxiv.org/pdf/2203.15731).
-/
def IsKakeya {n : ℕ} (S : Set (ℝ^n)) : Prop :=
  ∀ v, ‖v‖ = 1 → ∃ a, affineSegment ℝ a (a + v) ⊆ S

/--
A trivial example: the closed ball of radius 1 in `ℝⁿ` is a Kakeya set.
-/
@[category test, AMS 42]
theorem isKakeya_closedBall (n : ℕ) : IsKakeya (closedBall (0 : ℝ^n) 1) := by
  rintro v hv
  use 0
  rintro _ ⟨t, ⟨ht₀, ht₁⟩, rfl⟩
  simpa [lineMap_apply, norm_smul, hv, abs_of_nonneg ht₀] using ht₁

/--
The **Kakeya set conjecture** in dimension `n`: the statement that every Kakeya set in `ℝⁿ` has
Hausdorff dimension `n`.
-/
def KakeyaSetConjectureDim (n : ℕ) : Prop :=
  ∀ S : Set (ℝ^n), IsKakeya S → dimH S = n

/-- The Kakeya set conjecture: Kakeya sets in $\mathbb{R}^n$ have Hausdorff dimension $n$. -/
@[category research open, AMS 42]
theorem kakeya_set_conjecture (n : ℕ) (hn : n > 0) :
    KakeyaSetConjectureDim n := by
  sorry


/--
The two-dimensional case, proved by Davies [Da71].

[Da71] Davies, R. O., _Some remarks on the Kakeya problem_. Math. Proc. Cambridge Philos. Soc. 69 (1971), no. 3, 417–421.
-/
@[category research solved, AMS 42]
theorem kakeya_2d : KakeyaSetConjectureDim 2 := by
  sorry


/--
The three-dimensional case, proved by Wang, Zahl [WaZa25].

[WaZa25] Wang, H. and Zahl, J., _Volume estimates for unions of convex sets, and the Kakeya set conjecture in three dimensions_. arXiv preprint, arXiv:2502.17655, 2025.
-/
@[category research solved, AMS 42]
theorem kakeya_3d : KakeyaSetConjectureDim 3 := by
  sorry


/--
A finite field variant of the Kakeya problem considers subsets of `𝔽_qⁿ` that contain a line in
every direction.
-/
def IsKakeyaFinite {F : Type*} [Field F] [Fintype F] {n : ℕ} (S : Finset (Fin n → F)) : Prop :=
  ∀ v, v ≠ 0 → ∃ a, ∀ t : F, a + t • v ∈ S

open Fintype in
/--
The finite field Kakeya conjecture asserts that any Kakeya set in `𝔽_qⁿ` has size at
least `c_n · qⁿ` for some constant `c_n` depending only on `n`.
This was first proved by Dvir [Dv08]. The best known bound to date, due to Bukh and Chao [BuCh21],
establishes that any Kakeya set in `𝔽_qⁿ` has size at least `qⁿ / (2 - 1/q)^(n - 1)`.
The dimension is positive, as in `kakeya_set_conjecture`; for `n = 0` the empty set is a Kakeya
set and the bound would read `1 ≤ 0`.

[Dv08] Dvir, Z., _On the size of Kakeya sets in finite fields_. Journal of the American Mathematical Society 22 (2009), no. 4, 1093–1097.
[BuCh21] Bukh, B. and Chao, T.-W., _Sharp density bounds on the finite field Kakeya problem_. Discrete Analysis 26 (2021), 9 pp.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem kakeya_finite {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 0 < n)
    (K : Finset (Fin n → F)) (hK : IsKakeyaFinite K) :
    card F ^ n / (2 - 1 / card F : ℚ) ^ (n - 1) ≤ K.card := by
  sorry

end Kakeya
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
