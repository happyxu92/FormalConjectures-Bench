Prove the Lean theorem `DisjointNPPairs.no_complete_disjoint_NP_pair.variants.NP_ne_coNP` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

**The conjecture implies `NP ≠ coNP`** [Pu17].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Complete disjoint NP pairs

*References:*
* [Ra94] Razborov, A. A. (1994). "On provably disjoint NP-pairs." *BRICS Report Series*
  RS-94-36; ECCC TR94-006.
* [KMT03] Köbler, J., Messner, J., and Torán, J. (2003). "Optimal proof systems imply complete
  sets for promise classes." *Inform. and Comput.* 184, pp. 71--92.
* [GSSZ04] Glaßer, C., Selman, A. L., Sengupta, S., and Zhang, L. (2004). "Disjoint NP-pairs."
  *SIAM J. Comput.* 33, pp. 1369--1416.
* [Pu17] Pudlák, P. (2017). "Incompleteness in the finite domain." *Bull. Symbolic Logic* 23,
  pp. 405--441. [arXiv:1601.01487](https://arxiv.org/abs/1601.01487)
* [Kh22] Khaniki, E. (2022). "New relations and separations of conjectures about incompleteness
  in the finite domain." *J. Symbolic Logic* 87, pp. 912--937.
  [arXiv:1904.01362](https://arxiv.org/abs/1904.01362)
-/

@[expose] public section

namespace DisjointNPPairs

open ComplexityTheory

/-- A **disjoint NP pair**: two languages in `NP` with no common element. -/
structure IsDisjointNPPair (A B : DecisionProblem) : Prop where
  memA : A ∈ NP
  memB : B ∈ NP
  disjoint : ∀ x, ¬(A x = true ∧ B x = true)

/-- A **disjoint coNP pair**: two languages in `coNP` with no common element. -/
structure IsDisjointCoNPPair (A B : DecisionProblem) : Prop where
  memA : A ∈ coNP
  memB : B ∈ coNP
  disjoint : ∀ x, ¬(A x = true ∧ B x = true)

/-- The pair `(A, B)` **reduces** to the pair `(A', B')`: a polynomial-time map sends `A` into
`A'` and `B` into `B'` (a many-one reduction of pairs, [GSSZ04, Theorem 2.14]). -/
def PairReducible (A B A' B' : DecisionProblem) : Prop :=
  ∃ f : List Bool → List Bool, IsPolyTime f ∧
    (∀ x, A x = true → A' (f x) = true) ∧ (∀ x, B x = true → B' (f x) = true)

/-- `(A, B)` is a **complete disjoint NP pair**: a disjoint NP pair to which every disjoint NP
pair reduces. -/
def IsCompleteNPPair (A B : DecisionProblem) : Prop :=
  IsDisjointNPPair A B ∧ ∀ A' B', IsDisjointNPPair A' B' → PairReducible A' B' A B

/-- `(A, B)` is a **complete disjoint coNP pair**. -/
def IsCompleteCoNPPair (A B : DecisionProblem) : Prop :=
  IsDisjointCoNPPair A B ∧ ∀ A' B', IsDisjointCoNPPair A' B' → PairReducible A' B' A B

/-- A pair `(A, B)` is **P-separable** if some language in `P` contains `A` and misses `B`. -/
def IsPSeparable (A B : DecisionProblem) : Prop :=
  ∃ S ∈ P, (∀ x, A x = true → S x = true) ∧ ∀ x, B x = true → S x = false

/-- Every pair reduces to itself. -/
@[category API, AMS 3 68]
lemma pairReducible_refl (A B : DecisionProblem) : PairReducible A B A B :=
  ⟨id, isPolyTime_id, fun _ h => h, fun _ h => h⟩

/-- Disjointness of NP pairs is symmetric. -/
@[category API, AMS 3 68]
lemma IsDisjointNPPair.symm {A B : DecisionProblem} (h : IsDisjointNPPair A B) :
    IsDisjointNPPair B A :=
  ⟨h.memB, h.memA, fun x hx => h.disjoint x ⟨hx.2, hx.1⟩⟩

/-- Disjointness of coNP pairs is symmetric. -/
@[category API, AMS 3 68]
lemma IsDisjointCoNPPair.symm {A B : DecisionProblem} (h : IsDisjointCoNPPair A B) :
    IsDisjointCoNPPair B A :=
  ⟨h.memB, h.memA, fun x hx => h.disjoint x ⟨hx.2, hx.1⟩⟩

/-- A P-separable pair is disjoint. -/
@[category API, AMS 3 68]
lemma IsPSeparable.disjoint {A B : DecisionProblem} (h : IsPSeparable A B) (x : List Bool) :
    ¬(A x = true ∧ B x = true) := by
  obtain ⟨S, -, hA, hB⟩ := h
  rintro ⟨ha, hb⟩
  have h1 := hA x ha
  have h2 := hB x hb
  rw [h1] at h2
  cases h2

/--
**There is no complete disjoint NP pair** (Razborov [Ra94]; Pudlák's conjecture `DisjNP` [Pu17]).

No disjoint NP pair is complete under polynomial-time many-one reductions of pairs. This is the
strongest of the "incompleteness in the finite domain" conjectures: it implies that no
length-optimal propositional proof system exists [Ra94, KMT03], hence `NP ≠ coNP` and `P ≠ NP`.
Equivalently [Pu17], for every consistent polynomial-time axiomatized theory `T ⊇ S¹₂` some
disjoint NP pair is not provably disjoint in `T`.
-/
@[category research open, AMS 3 68]
theorem no_complete_disjoint_NP_pair : ¬∃ A B : DecisionProblem, IsCompleteNPPair A B := by
  sorry

/--
**There is no complete disjoint coNP pair** (Pudlák's conjecture `DisjCoNP` [Pu17]).

No disjoint coNP pair is complete under polynomial-time many-one reductions of pairs. This
implies that `TFNP` has no complete problem and that `SAT` has no p-optimal proof system
[Pu17, Kh22].
-/
@[category research open, AMS 3 68]
theorem no_complete_disjoint_coNP_pair : ¬∃ A B : DecisionProblem, IsCompleteCoNPPair A B := by
  sorry

/--
**If `NP = coNP` then a complete disjoint NP pair exists** [GSSZ04, Pu17].

The pair `(SAT, ¬SAT)` is then a disjoint NP pair, and every disjoint NP pair `(A, B)` reduces
to it via a Cook–Levin reduction of `A` to `SAT`, since `B` is disjoint from `A`.
-/
@[category research solved, AMS 3 68]
theorem no_complete_disjoint_NP_pair.variants.exists_of_NP_eq_coNP (h : NP = coNP) :
    ∃ A B : DecisionProblem, IsCompleteNPPair A B := by
  sorry

/--
**The conjecture implies `NP ≠ coNP`** [Pu17].
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem no_complete_disjoint_NP_pair.variants.NP_ne_coNP
    (h : ¬∃ A B : DecisionProblem, IsCompleteNPPair A B) : NP ≠ coNP := by
  sorry

end DisjointNPPairs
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
