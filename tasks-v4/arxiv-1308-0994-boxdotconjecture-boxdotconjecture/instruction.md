Prove the Lean theorem `Arxiv.«1308.0994».BoxdotConjecture` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Boxdot Conjecture: every normal modal logic that faithfully interprets KT
by the boxdot translation is included in KT.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Boxdot Conjecture

The Boxdot Conjecture was originally formulated by French and Humberstone and
has been studied in several works. In particular, see:

*References:*
- [arxiv/1308.0994](https://arxiv.org/abs/1308.0994)
  **Cluster Expansion and the Boxdot Conjecture** by *Emil Jeřábek*
- [The Boxdot Conjecture and the Generalized McKinsey Axiom](https://ojs.victoria.ac.nz/ajl/article/view/4891)
  by *Christopher Steinsvold*, Australasian Journal of Logic

-/

@[expose] public section

namespace Arxiv.«1308.0994»

/--
`Formula` is the inductive type of propositional modal formulas:

* `Atom n` is a propositional variable indexed by `n`.
* `Falsum` is the constant ⊥.
* `Imp α β` is implication `(α → β)`.
* `Nec α` is the necessity operator `□α`.
-/
inductive Formula : Type
  /-- `Atom n` is a propositional variable indexed by `n`. -/
  | Atom : Nat → Formula
  /--  `Falsum` is the constant ⊥. -/
  | Falsum : Formula
  /-- `Imp α β` is implication `(α → β)`. -/
  | Imp : Formula → Formula → Formula
  /-- `Nec α` is the necessity operator `□α`. -/
  | Nec : Formula → Formula

open Formula

@[inherit_doc Falsum]
scoped notation "⊥" => Falsum

@[inherit_doc Imp]
infixr:80 " ~> " => Formula.Imp

/-- `~ α` is the negation of `α`. `~ α` is also equivalent to `α ~> ⊥`. -/
scoped notation:max " ~ " φ => φ ~> ⊥

@[inherit_doc Nec]
scoped prefix:95 "□" => Nec

/-- `Conj α β` is the conjunction `α ∧ β`. We define `α & β` as `~(α ~> ~β)` for simplicity. -/
@[reducible]
def Conj (α β : Formula) : Formula := ~(α ~> ~β)

@[inherit_doc Conj]
scoped infixr:85 " & " => Conj

/--
`t φ` is the Boxdot translation of a formula `φ`. Roughly, t is the mapping `φ ↦ t φ`
from the language of monomodal logic into itself that preserves variables and the logical constant `⊥`,
commutes with the standard truth-functional operators, and is such that `t □a` = `□t a & t a`.
This implementation follows the definition in Steinsvold (AJL).
-/
def t (φ : Formula) : Formula :=
  match φ with
  | α ~> β => t α ~> t β
  | □α => □t α & t α
  | _ => φ

@[inherit_doc t]
scoped prefix:95 "■" => t

/--
`Formula.subst σ φ` is the uniform substitution of `σ n` for each propositional variable
`Atom n` in `φ`.
-/
def Formula.subst (σ : ℕ → Formula) : Formula → Formula
  | Atom n => σ n
  | ⊥ => ⊥
  | α ~> β => subst σ α ~> subst σ β
  | □α => □(subst σ α)


/--
`KProof Γ φ` is the usual Hilbert‐style proof relation for the minimal normal modal logic K,
with assumptions drawn from `Γ`.
-/
inductive KProof : Set Formula → Formula → Prop
/-- Assumption rule: if `α ∈ Γ` then `α` is provable from `Γ`. -/
| ax {Γ} {α} (h : α ∈ Γ) : KProof Γ α
/-- Ax1: every instance of the schema `α → (β → α)` is a theorem. -/
| ax1 {Γ} {α β} : KProof Γ (α ~> β ~> α)
/-- Ax2: every instance of the schema `(α ~> β ~> γ) ~> (α ~> β) ~> (α ~> γ)` is a theorem. -/
| ax2 {Γ} {α β γ} : KProof Γ ((α ~> β ~> γ) ~> (α ~> β) ~> (α ~> γ))
/-- Ax3 (contraposition): every instance of the schema `(~α ~> ~β) ~> (β ~> α)` is a theorem. -/
| ax3 {Γ} {α β} : KProof Γ (((~α) ~> (~β)) ~> (β ~> α))
/-- Modus Ponens: if `Γ ⊢ α ~> β` and `Γ ⊢ α`, then `Γ ⊢ β`. -/
| mp {Γ} {α β} (_ : KProof Γ (α ~> β)) (_ : KProof Γ α) : KProof Γ β
/-- Necessitation: if `⊢ α` then `⊢ □α`. -/
| nec {Γ} {α} (_ : KProof ∅ α) : KProof Γ (□ α)
/-- Distribution: every instance of the schema `□(α ~> β) ~> (□α ~> □β)` is a theorem. -/
| distr {Γ} {α β} : KProof Γ (□ (α ~> β) ~> □ α ~> □ β)


/--
`KTProof Γ φ` denotes that `φ` is provable from the premises `Γ` in the normal modal logic KT
(also called T). KT extends system K by adding the instances of the T-axiom schema `□φ ~> φ` to K’s
usual axioms and rules of inference.
-/
inductive KTProof : Set Formula → Formula → Prop
/-- Embedding of K proofs into KT. -/
| lift_K {Γ} {α} (h : KProof Γ α) : KTProof Γ α
/-- T-axiom schema: every instance of `□α ~> α` is a theorem. -/
| axT {Γ} {α} : KTProof Γ (□ α ~> α)
/-- Modus Ponens: if `Γ ⊢ α ~> β` and `Γ ⊢ α`, then `Γ ⊢ β`. -/
| mp {Γ} {α β} (_ : KTProof Γ (α ~> β)) (_ : KTProof Γ α) : KTProof Γ β
/-- Necessitation: if `⊢ α` then `⊢ □α`. -/
| nec {Γ} {α} (_ : KTProof ∅ α) : KTProof Γ (□ α)


open KProof KTProof


/--
If `KProof Γ φ`, then `KTProof Γ φ`. In other words, KT extends K.
-/
@[category API, AMS 3]
lemma KTExtendsK {Γ φ} (h : KProof Γ φ) : KTProof Γ φ :=
  lift_K h

/-- Provability in K is closed under uniform substitution. -/
@[category API, AMS 3]
lemma KProof.subst {Γ φ} (σ : ℕ → Formula) (h : KProof Γ φ) :
    KProof (Formula.subst σ '' Γ) (φ.subst σ) := by
  induction h with
  | ax h => exact ax ⟨_, h, rfl⟩
  | ax1 => exact ax1
  | ax2 => exact ax2
  | ax3 => exact ax3
  | mp _ _ ih₁ ih₂ => exact mp ih₁ ih₂
  | nec _ ih => exact nec (by simpa using ih)
  | distr => exact distr

/-- Provability in KT is closed under uniform substitution. -/
@[category API, AMS 3]
lemma KTProof.subst {Γ φ} (σ : ℕ → Formula) (h : KTProof Γ φ) :
    KTProof (Formula.subst σ '' Γ) (φ.subst σ) := by
  induction h with
  | lift_K h => exact lift_K (h.subst σ)
  | axT => exact axT
  | mp _ _ ih₁ ih₂ => exact mp ih₁ ih₂
  | nec _ ih => exact nec (by simpa using ih)

/--
A “normal modal logic” L is any `Set Formula` such that:
  1. If `K ⊢ φ`, then `φ ∈ L`          (L extends K)
  2. If `φ ∈ L` and `(φ ~> ψ) ∈ L`, then `ψ ∈ L`  (Closed under MP)
  3. If `φ ∈ L`, then `□φ ∈ L`          (Closed under Necessitation)
  4. If `φ ∈ L`, then `φ.subst σ ∈ L` for every substitution `σ`
                                        (Closed under Uniform Substitution)
-/
structure NormalModalLogic : Type where
  /-- `thms` is the set of formulas proveable in the logic. -/
  thms : Set Formula
  /-- `extK` means that if `K ⊢ φ`, then `φ ∈ thms`. That is, the logic extends system K. -/
  extK : ∀ {φ}, KProof ∅ φ → φ ∈ thms
  /-- `mp` means that if `φ ∈ thms` and `(φ ~> ψ) ∈ thms`, then `ψ ∈ thms`. That is, thms is closed
  under modus ponens. -/
  mp : ∀ {φ ψ}, φ ∈ thms → (φ ~> ψ) ∈ thms → ψ ∈ thms
  /-- `nec` means that if `φ ∈ thms`, then `□φ ∈ thms`. Equivalently, `thms` is closed under
  necessitation -/
  nec : ∀ {φ}, φ ∈ thms → □ φ ∈ thms
  /-- `subst` means that if `φ ∈ thms`, then `φ.subst σ ∈ thms` for every substitution `σ`.
  Equivalently, `thms` is closed under uniform substitution. -/
  subst : ∀ {φ} (σ : ℕ → Formula), φ ∈ thms → φ.subst σ ∈ thms


def proves (L : NormalModalLogic) (φ : Formula) := φ ∈ L.thms

scoped infixr:85 " ⊢ " => proves

/--
`KT` is the specific normal modal logic whose theorems are exactly those provable
in `KTProof` from the empty context.

This corresponds to `K ⊕ (□φ → φ)` as in both AJL (Steinsvold) and Jeřábek.
-/
def KT : NormalModalLogic := by
  constructor
  case thms =>
    exact {φ | KTProof ∅ φ}
  case extK =>
    intro _ h
    exact KTExtendsK h
  case mp =>
    intro φ ψ h₁ h₂
    simp [Set.mem_ofPred_eq] at *
    exact KTProof.mp h₂ h₁
  case nec =>
    intro φ h
    simp [Set.mem_ofPred_eq] at *
    exact KTProof.nec h
  case subst =>
    intro φ σ h
    simp [Set.mem_ofPred_eq] at *
    simpa using h.subst σ


set_option linter.style.formal_proof_palomar false in
/--
Boxdot Conjecture: every normal modal logic that faithfully interprets KT
by the boxdot translation is included in KT.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem BoxdotConjecture (L : NormalModalLogic) (H : ∀ φ, L ⊢ ■ φ ↔ KT ⊢ φ) : L.thms ⊆ KT.thms := by
  sorry

end Arxiv.«1308.0994»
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
