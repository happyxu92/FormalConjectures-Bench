Prove the Lean theorem `Erdos210.erdos_210.parts.ii` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

How fast does $f(n)$ tend to infinity? Kelly–Moser [KeMo58] and the near-pencil
construction show that its growth is linear.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 210

*References:*
- [erdosproblems.com/210](https://www.erdosproblems.com/210)
- [Mo51] Motzkin, T. S., *The lines and planes connecting the points of a finite set*.
  Transactions of the American Mathematical Society 70 (1951), 451–464.
- [KeMo58] Kelly, L. M. and Moser, W. O. J., *On the number of ordinary lines determined by
  n points*. Canadian Journal of Mathematics 10 (1958), 210–219.
- [CsSa93] Csima, J. and Sawyer, E. T., *There exist 6n/13 ordinary points*.
  Discrete & Computational Geometry 9 (1993), 187–202.
- [GrTa13] Green, B. and Tao, T., *On sets defining few ordinary lines*.
  Discrete & Computational Geometry 50 (2013), 409–468.
-/

@[expose] public section

namespace Erdos210

open EuclideanGeometry Filter

/-- The sharp ordinary-line guarantee for noncollinear sets of $n$ points.
For $n<3$, there are no such configurations, and the infimum is $0$. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ s : Finset ℝ²,
    s.card = n ∧ ¬ Collinear ℝ (s : Set ℝ²) ∧ (ordinaryLines s).card = m}

/-- Let $f(n)$ be the sharp guarantee such that, for any $n$ points in $\mathbb R^2$,
not all on a line, there are at least $f(n)$ lines which contain exactly two points
(called ordinary lines). Does $f(n)\to\infty$?
That $f(n)\to\infty$ was proved by Motzkin [Mo51]. -/
@[category research solved, question, AMS 5 51]
theorem erdos_210.parts.i : Tendsto f atTop atTop := by
  sorry

/-- Kelly and Moser [KeMo58] proved that $f(n)\geq 3n/7$ for all $n$.
Only $n\geq3$ have noncollinear configurations. -/
@[category research solved, AMS 5 51]
theorem erdos_210.lower_bound : ∀ n : ℕ, 3 ≤ n → 3 * n ≤ 7 * f n := by
  sorry

/-- Csima and Sawyer [CsSa93] proved $f(n)\geq6n/13$ when $n\geq8$. -/
@[category research solved, AMS 5 51]
theorem erdos_210.variants.csima_sawyer : ∀ n : ℕ, 8 ≤ n → 6 * n ≤ 13 * f n := by
  sorry

/-- Green and Tao [GrTa13] proved $f(n)\geq n/2$ for sufficiently large $n$. -/
@[category research solved, AMS 5 51]
theorem erdos_210.variants.green_tao : ∀ᶠ n : ℕ in atTop, n ≤ 2 * f n := by
  sorry

/-- Green and Tao [GrTa13] proved $f(n)\geq3\lfloor n/4\rfloor$ for sufficiently
large odd $n$ [GrTa13, Theorem 2.2]. -/
@[category research solved, AMS 5 51]
theorem erdos_210.variants.green_tao_odd :
    ∀ᶠ n : ℕ in atTop, Odd n → 3 * (n / 4) ≤ f n := by
  sorry

/-- Green and Tao [GrTa13, Proposition 2.1] give configurations attaining $n/2$
ordinary lines for sufficiently large even $n$. -/
@[category research solved, AMS 5 51]
theorem erdos_210.variants.even_upper_bound :
    ∀ᶠ n : ℕ in atTop, Even n → 2 * f n ≤ n := by
  sorry

/-- Kelly and Moser [KeMo58] give a seven-point configuration with three ordinary
lines, attaining their lower bound at $n=7$. -/
@[category research solved, AMS 5 51]
theorem erdos_210.variants.seven : f 7 = 3 := by
  sorry

/-- A configuration bounds the sharp guarantee from above. -/
@[category API, AMS 5 51]
theorem f_le {n : ℕ} {s : Finset ℝ²} (hn : s.card = n)
    (hs : ¬ Collinear ℝ (s : Set ℝ²)) : f n ≤ (ordinaryLines s).card :=
  csInf_le ⟨0, fun _ _ => Nat.zero_le _⟩ ⟨s, hn, hs, rfl⟩

/-- A right triangle is noncollinear. -/
@[category API, AMS 5 51]
theorem triangle_not_collinear :
    ¬ Collinear ℝ ({!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1]} : Set ℝ²) := by
  intro h
  have heq : (!₂[(0 : ℝ), 0] : ℝ²) ≠ !₂[(1 : ℝ), 0] := by
    intro he
    have := congrArg (fun p : ℝ² => p 0) he
    norm_num at this
  have hm : (!₂[(0 : ℝ), 1] : ℝ²) ∈ line[ℝ, !₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0]] :=
    h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) heq
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
  have := congrArg (fun p : ℝ² => p 1) ht
  norm_num [AffineMap.lineMap_apply] at this

/-- Every cardinality at least three has a noncollinear configuration. -/
@[category API, AMS 5 51]
theorem exists_configuration {n : ℕ} (hn : 3 ≤ n) :
    ∃ s : Finset ℝ², s.card = n ∧ ¬ Collinear ℝ (s : Set ℝ²) := by
  classical
  let t : Finset ℝ² := {!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1]}
  have ht : t.card ≤ n := by
    calc
      t.card ≤ 3 := Finset.card_le_three
      _ ≤ n := hn
  obtain ⟨s, hts, hsn⟩ := Infinite.exists_superset_card_eq t n ht
  refine ⟨s, hsn, fun hs => triangle_not_collinear (hs.subset ?_)⟩
  intro p hp
  apply hts
  simpa [t] using hp

/-- The infimum defining $f(n)$ is attained when $n\geq3$. -/
@[category API, AMS 5 51]
theorem f_attained {n : ℕ} (hn : 3 ≤ n) :
    ∃ s : Finset ℝ², s.card = n ∧ ¬ Collinear ℝ (s : Set ℝ²) ∧
      (ordinaryLines s).card = f n := by
  obtain ⟨s, hs, hcol⟩ := exists_configuration hn
  apply csInf_mem (s := {m : ℕ | ∃ s : Finset ℝ²,
    s.card = n ∧ ¬ Collinear ℝ (s : Set ℝ²) ∧ (ordinaryLines s).card = m})
  exact ⟨(ordinaryLines s).card, s, hs, hcol, rfl⟩

/-- The infimum is exactly the largest uniform lower bound over all configurations. -/
@[category API, AMS 5 51]
theorem le_f_iff {n m : ℕ} (hn : 3 ≤ n) :
    m ≤ f n ↔ ∀ s : Finset ℝ², s.card = n → ¬ Collinear ℝ (s : Set ℝ²) →
      m ≤ (ordinaryLines s).card := by
  constructor
  · exact fun h s hs hc => h.trans (f_le hs hc)
  · intro h
    obtain ⟨s, hs, hc, hcard⟩ := f_attained hn
    simpa [hcard] using h s hs hc

/-- The Sylvester–Gallai theorem states that $f(n)\geq1$. -/
@[category research solved, AMS 5 51]
theorem erdos_210.variants.sylvester_gallai {n : ℕ} (hn : 3 ≤ n) : 1 ≤ f n := by
  apply (le_f_iff hn).mpr
  intro s _ hs
  exact (ordinaryLines_nonempty hs).card_pos

/-- The bound of Kelly–Moser implies the positive answer to the divergence question. -/
@[category API, AMS 5 51]
theorem tendsto_of_kelly_moser (h : ∀ n : ℕ, 3 ≤ n → 3 * n ≤ 7 * f n) :
    Tendsto f atTop atTop := by
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [eventually_ge_atTop (max 3 (7 * m))] with n hn
  have hbound := h n (le_trans (le_max_left _ _) hn)
  have hn' := le_trans (le_max_right _ _) hn
  omega

/-- The sufficiently-large $n/2$ bound implies divergence. -/
@[category API, AMS 5 51]
theorem tendsto_of_green_tao (h : ∀ᶠ n : ℕ in atTop, n ≤ 2 * f n) : Tendsto f atTop atTop := by
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [h, eventually_ge_atTop (2 * m)] with n hn hm
  omega

/-- Points used for a configuration with all but one point on a single line. -/
def axisPoint (i : ℕ) : ℝ² := !₂[(i : ℝ), 0]

/-- The point off that line. -/
def apex : ℝ² := !₂[(0 : ℝ), 1]

/-- The near-pencil configuration consists of $n-1$ points on the horizontal axis and an apex. -/
noncomputable def nearPencil (n : ℕ) : Finset ℝ² := by
  classical
  exact insert apex ((Finset.range (n - 1)).image axisPoint)

/-- Distinct indices give distinct axis points. -/
@[category API, AMS 5 51]
theorem axisPoint_injective : Function.Injective axisPoint := by
  intro i j h
  have := congrArg (fun p : ℝ² => p 0) h
  simpa [axisPoint] using this

/-- The apex is distinct from every axis point. -/
@[category API, AMS 5 51]
theorem apex_ne_axisPoint (i : ℕ) : apex ≠ axisPoint i := by
  intro h
  have := congrArg (fun p : ℝ² => p 1) h
  norm_num [apex, axisPoint] at this

/-- Each axis point is on the horizontal line. -/
@[category API, AMS 5 51]
theorem axisPoint_mem (i : ℕ) : axisPoint i ∈ line[ℝ, axisPoint 0, axisPoint 1] := by
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨(i : ℝ), ?_⟩
  ext j
  fin_cases j <;> simp [axisPoint, AffineMap.lineMap_apply]

/-- The near-pencil construction has the requested cardinality. -/
@[category API, AMS 5 51]
theorem nearPencil_card {n : ℕ} (hn : 1 ≤ n) : (nearPencil n).card = n := by
  classical
  have hap : apex ∉ (Finset.range (n - 1)).image axisPoint := by
    simp only [Finset.mem_image]
    rintro ⟨i, _, hi⟩
    exact apex_ne_axisPoint i hi.symm
  rw [nearPencil, Finset.card_insert_of_notMem hap, Finset.card_image_of_injective _
    axisPoint_injective, Finset.card_range]
  omega

/-- For $n\geq3$, the near-pencil construction contains a noncollinear triangle. -/
@[category API, AMS 5 51]
theorem nearPencil_not_collinear {n : ℕ} (hn : 3 ≤ n) :
    ¬ Collinear ℝ (nearPencil n : Set ℝ²) := by
  classical
  intro h
  apply triangle_not_collinear
  apply h.subset
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  have haxis (i : ℕ) (hi : i < n - 1) : axisPoint i ∈ nearPencil n := by
    simp only [nearPencil, Finset.mem_insert, Finset.mem_image]
    exact Or.inr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  rcases hp with rfl | rfl | rfl
  · simpa [axisPoint] using haxis 0 (by omega)
  · simpa [axisPoint] using haxis 1 (by omega)
  · change apex ∈ nearPencil n
    simp [nearPencil]

open scoped Classical in
/-- Every ordinary line of a near-pencil is either horizontal or joins an axis point to the apex. -/
@[category API, AMS 5 51]
theorem ordinaryLines_nearPencil_subset (n : ℕ) :
    ordinaryLines (nearPencil n) ⊆
      insert (line[ℝ, axisPoint 0, axisPoint 1])
        (((Finset.range (n - 1)).image axisPoint).image fun p => line[ℝ, apex, p]) := by
  intro L hL
  obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, _⟩ := mem_ordinaryLines.mp hL
  simp only [nearPencil, Finset.mem_insert] at ha hb
  rcases ha with rfl | ha
  · rcases hb with rfl | hb
    · exact (hab rfl).elim
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
  · rcases hb with rfl | hb
    · exact Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨a, ha, AffineSubspace.affineSpan_pair_comm⟩)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
      have heq := affineSpan_pair_eq_of_mem_of_mem_of_ne
        (axisPoint_mem i) (axisPoint_mem j) hab
      exact Finset.mem_insert.mpr (Or.inl heq)

/-- The near-pencil construction has at most $n$ ordinary lines. -/
@[category API, AMS 5 51]
theorem ordinaryLines_nearPencil_le {n : ℕ} (hn : 1 ≤ n) :
    (ordinaryLines (nearPencil n)).card ≤ n := by
  classical
  calc
    (ordinaryLines (nearPencil n)).card ≤ _ := Finset.card_le_card (ordinaryLines_nearPencil_subset n)
    _ ≤ (((Finset.range (n - 1)).image axisPoint).image
      fun p => line[ℝ, apex, p]).card + 1 := Finset.card_insert_le _ _
    _ ≤ ((Finset.range (n - 1)).image axisPoint).card + 1 :=
      Nat.add_le_add_right Finset.card_image_le 1
    _ ≤ (Finset.range (n - 1)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = n := by rw [Finset.card_range]; omega

/-- An explicit near-pencil gives the linear upper bound $f(n)\leq n$. -/
@[category research solved, AMS 5 51]
theorem erdos_210.upper_bound {n : ℕ} (hn : 3 ≤ n) : f n ≤ n :=
  (f_le (nearPencil_card (by omega)) (nearPencil_not_collinear hn)).trans
    (ordinaryLines_nearPencil_le (by omega))

/-- How fast does $f(n)$ tend to infinity? Kelly–Moser [KeMo58] and the near-pencil
construction show that its growth is linear. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_210.parts.ii :
    (fun n : ℕ => (f n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ)) := by
  sorry

end Erdos210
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
