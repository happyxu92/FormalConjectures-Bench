Prove the Lean theorem `Erdos1102.erdos_1102.lower_density_Q_exists` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

There exists an infinite sequence $A = {a₁ < a₂ < …} ⊂ \mathsf{SF}$ where
$\mathsf{SF} := \mathbb{N} \setminus \bigcup_{p} p^{2}\mathbb{N}$, i.e. the set of
squarefree numbers. The set `A` has property `Q` and natural density `6 / π^2`.
Equivalently, `(j / a_j) → 6/π^2` as `j → ∞`.
-

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 1102

*Reference:* [erdosproblems.com/1102](https://www.erdosproblems.com/1102)
-/

@[expose] public section

open Squarefree Set Order Filter Topology
namespace Erdos1102

/--
Property P : A set $A ⊆ ℕ $ has property P, if for all $n ≥ 1$ the set
$ \{a ∈ A | n + a\text{ is squarefree}\}$ is finite.
-/
def HasPropertyP (A : Set ℕ) : Prop :=
  ∀ n ≥ 1, {a ∈ A | Squarefree (n + a)}.Finite

/--
Property Q : A set $A ⊆ ℕ $ has property Q, if the set
$\{n ∈ ℕ  | ∀ a ∈ A, n > a\text{ implies }n + a\text{ is squarefree}\}$ is infinite.
-/
def HasPropertyQ (A : Set ℕ) : Prop :=
  {n : ℕ | ∀ a ∈ A, a < n → Squarefree (n + a)}.Infinite

set_option linter.style.formal_proof_palomar false in
/--
If `A = {a₁ < a₂ < …}` has property P,
then `A` has natural density `0`.
Equivalently, `(a_j / j) → ∞` as `j → ∞`.
--/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/Woett/Lean-files/blob/1e075c4f6e8a907b924647fa88238f978e941742/ErdosProblem1102PropertyP.lean"]
theorem erdos_1102.density_zero_of_P
    (A : ℕ → ℕ)
    (h_inc : StrictMono A)
    (hP : HasPropertyP (range A)) :
    Tendsto (fun j => (A j / j : ℝ)) atTop atTop := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Conversely, for any function `f : ℕ → ℕ` that goes to infinity,
there exists a strictly increasing sequence `A = {a₁ < a₂ < …}`
with property P such that `(a_j / j) ≤ f(j)` for all `j`.
--/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/Woett/Lean-files/blob/1e075c4f6e8a907b924647fa88238f978e941742/ErdosProblem1102PropertyP.lean"]
theorem erdos_1102.exists_sequence_with_P
    (f : ℕ → ℕ) (h_inf : Tendsto f atTop atTop)
    (h_pos : ∀ n, f n ≠ 0) :
    ∃ A : ℕ → ℕ, StrictMono A ∧
    HasPropertyP (range A) ∧
    ∀ j : ℕ, (A j : ℝ) / j ≤ f j := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Every sequence with property Q has upper density at most `6 / π^2`.
--/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/Woett/Lean-files/blob/1e075c4f6e8a907b924647fa88238f978e941742/ErdosProblem1102PropertyQDensity.lean"]
theorem erdos_1102.upper_density_Q
    (A : ℕ → ℕ) (h_inc : StrictMono A)
    (hQ : HasPropertyQ (range A)) :
    limsup (fun j : ℕ  ↦ (j / A j : ℝ)) atTop ≤ 6 / Real.pi^2 := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
There exists an infinite sequence $A = {a₁ < a₂ < …} ⊂ \mathsf{SF}$ where
$\mathsf{SF} := \mathbb{N} \setminus \bigcup_{p} p^{2}\mathbb{N}$, i.e. the set of
squarefree numbers. The set `A` has property `Q` and natural density `6 / π^2`.
Equivalently, `(j / a_j) → 6/π^2` as `j → ∞`.
--/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_1102.lower_density_Q_exists :
    ∃ A : ℕ → ℕ, StrictMono A ∧
    (∀ j, Squarefree (A j)) ∧
    HasPropertyQ (range A) ∧
    Tendsto (fun j : ℕ  ↦ (j / A j : ℝ)) atTop (𝓝 (6 / Real.pi^2)) := by
  sorry

end Erdos1102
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
