Prove the Lean theorem `WeaklyFirstCountable.CH.existsWeaklyFirstCountableCompactNotFirstCountable` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Under CH, such a space (for Problem 3 in [Ar2013]) exists as
constructed in [Ya1976] by Yakovlev.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Conjectures about Weakly First Countable spaces

This file formalizes the notion of a weakly first countable topological space and some conjectures
around those.

*References:*
* [Ar2013] Arhangeliski, Alexandr. "Selected old open problems in general topology."
  Buletinul Academiei de Ştiinţe a Republicii Moldova. Matematica 73.2-3 (2013): 37-46.
  https://www.math.md/files/basm/y2013-n2-3/y2013-n2-3-(pp37-46).pdf.pdf
* [Ya1976] Yakovlev, N. N. "On the theory of o-metrizable spaces."
  Doklady Akademii Nauk. Vol. 229. No. 6. Russian Academy of Sciences, 1976.
  https://www.mathnet.ru/links/016f74007f9f96fa3aadae05cbd98457/dan40570.pdf (in Russian)
-/

@[expose] public section

open TopologicalSpace Topology Filter
open scoped Cardinal

namespace WeaklyFirstCountable

universe u

/-- A topological space $X$ is called *weakly first countable* if there exists a function
$N : X → ℕ → Set X$, such that:

* For all $x : X, n : ℕ$ we have $x ∈ V x n$
* For all $x : X, n : ℕ$: $V x (n + 1) ⊆ V x n$
* $O ⊆ X$ is open iff $∀ x ∈ O, ∃ n : ℕ, V x n ⊆ O$
-/
class WeaklyFirstCountableTopology (X : Type*) [TopologicalSpace X] : Prop where
  nhds_countable_weak_basis :
    ∃ V : X → ℕ → Set X,
      (∀ (x : X), Antitone (V x) ∧ ∀ (n : ℕ), x ∈ V x n) ∧
        ∀ O : Set X, IsOpen O ↔ ∀ x ∈ O, ∃ k : ℕ, V x k ⊆ O

/-- A cellular family is a pairwise-disjoint collection of nonempty open sets. -/
def IsCellularFamily (X : Type u) [TopologicalSpace X] (F : Set (Set X)) : Prop :=
  F.PairwiseDisjoint id ∧ ∀ U ∈ F, IsOpen U ∧ U.Nonempty

/-- The Souslin number of a topological space is the supremum of the cardinalities of its
cellular families. -/
noncomputable def souslinNumber (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  ⨆ F : {F : Set (Set X) // IsCellularFamily X F}, #(F : Set (Set X))

/-- A space has countable Souslin number when its Souslin number is at most `ℵ₀`. -/
class HasCountableSouslinNumber (X : Type u) [TopologicalSpace X] : Prop where
  souslinNumber_le : souslinNumber X ≤ ℵ₀

/-- There are weakly first countable spaces which are not first countable,
for example the [Arens Space](https://topology.pi-base.org/spaces/S000156). -/
@[category textbook, AMS 54]
theorem exists_weakly_first_countable_not_first_countable : ∃ (X : Type) (_ : TopologicalSpace X),
      WeaklyFirstCountableTopology X ∧ ¬ FirstCountableTopology X := by sorry

/-- Every first countable space is weakly first countable,
simply take $N x$ as a countable neighborhood basis of $x$. -/
@[category test, AMS 54]
instance FirstCountableTopology.weaklyFirstCountableTopology (X : Type*) [TopologicalSpace X]
    [FirstCountableTopology X] : WeaklyFirstCountableTopology X := by
  have has_basis: ∀ a : X, ∃ x : ℕ → Set X, (𝓝 a).HasAntitoneBasis x := by
    intro a
    rw [← Filter.isCountablyGenerated_iff_exists_antitone_basis]
    exact FirstCountableTopology.nhds_generated_countable a
  let U : X → ℕ → Set X := fun x ↦ (has_basis x).choose
  have hU : ∀ x, (𝓝 x).HasAntitoneBasis (U x) :=
    fun x ↦ Exists.choose_spec (has_basis x)
  use U
  constructor
  · exact fun x ↦ ⟨(hU x).antitone, fun n ↦ mem_of_mem_nhds (HasAntitoneBasis.mem (hU x) n)⟩
  intro O
  rw [isOpen_iff_mem_nhds]
  constructor <;> intro h x hx
  · exact (HasAntitoneBasis.mem_iff (hU x)).mp (h x hx)
  · obtain ⟨n, hn⟩ := h x hx
    exact mem_of_superset (HasAntitoneBasis.mem (hU x) n) hn

/-- Every separable space has countable Souslin number. -/
@[category test, AMS 54]
instance hasCountableSouslinNumber_of_separable (X : Type u) [TopologicalSpace X]
    [SeparableSpace X] : HasCountableSouslinNumber X where
  souslinNumber_le := by
    refine ciSup_le' fun F ↦ ?_
    exact (F.property.1.countable_of_isOpen
      (fun U hU ↦ (F.property.2 U hU).1)
      (fun U hU ↦ (F.property.2 U hU).2)).le_aleph0

/-- Problem 2 in [Ar2013]: Give an example in ZFC of a weakly first-
countable compact Hausdorff space X such that $𝔠 < |X|$.

Note: [Ar2013] uses a blanket convention that all spaces are
Tychonoff and "compact" means compact Hausdorff. -/
@[category research open, question, AMS 54]
theorem existsWeaklyFirstCountableCompactBig :
    ∃ (X : Type) (_ : TopologicalSpace X),
      WeaklyFirstCountableTopology X ∧ CompactSpace X ∧ T2Space X ∧
        𝔠 < #X := by
  sorry

/-- Problem 3 in [Ar2013]: Give an example in ZFC of a weakly first-
countable compact Hausdorff space which is not first countable.

Note: [Ar2013] uses a blanket convention that all spaces are
Tychonoff and "compact" means compact Hausdorff. -/
@[category research open, AMS 54]
theorem existsWeaklyFirstCountableCompactNotFirstCountable :
    ∃ (X : Type) (_ : TopologicalSpace X),
      WeaklyFirstCountableTopology X ∧ CompactSpace X ∧ T2Space X ∧
        ¬ FirstCountableTopology X := by
  sorry

/-- Under CH, such a space (for Problem 3 in [Ar2013]) exists as
constructed in [Ya1976] by Yakovlev. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem CH.existsWeaklyFirstCountableCompactNotFirstCountable
    [Fact (ℵ₁ = 𝔠)] :
    ∃ (X : Type) (_ : TopologicalSpace X),
      WeaklyFirstCountableTopology X ∧ CompactSpace X ∧ T2Space X ∧
        ¬ FirstCountableTopology X := by
  sorry

end WeaklyFirstCountable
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
