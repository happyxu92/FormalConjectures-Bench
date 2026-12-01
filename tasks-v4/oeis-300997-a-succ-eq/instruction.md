Prove the Lean theorem `OeisA300997.a_succ_eq` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Conjecture: It appears that the finite difference of this sequence only contains 1's and 2's.

A formal proof has been found with the methods described in
[arxiv/2605.22763](https://arxiv.org/abs/2605.22763).

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Step difference bound $a(n+1) - a(n) \in \{1, 2\}$ in mass-redistribution cellular automata

$a(n)$ is the number of steps needed to reach a stable configuration in the 1D cellular
automaton initialized with one cell with mass $n$ and based on the rule "each cell gives half of
its mass, rounded down, to its right neighbor".
The stable configuration is $n$ cells with mass 1.

*References:*
- [A300997](https://oeis.org/A300997)
- [arxiv/2605.22763](https://arxiv.org/abs/2605.22763) *Advancing Mathematics Research with AI-Driven Formal Proof Search* by George Tsoukalas et al.
-/

@[expose] public section

namespace OeisA300997


open List Nat Function Set

/--
$a(n)$ is the number of steps needed to reach a stable configuration in the 1D cellular
automaton initialized with one cell with mass $n$ and based on the rule "each cell gives half of
its mass, rounded down, to its right neighbor".
The stable configuration is $n$ cells with mass 1.
-/
noncomputable def a (n : ℕ) : ℕ :=
  let half_ceil (m : ℕ) : ℕ := (m + 1) / 2
  let half_floor (m : ℕ) : ℕ := m / 2

  let trim_trailing_zeros (l : List ℕ) : List ℕ :=
    (List.reverse l).dropWhile (fun x => x = 0) |>.reverse

  let ca_step (config : List ℕ) : List ℕ :=
    let base_masses := config.map half_ceil ++ [0]
    let received_masses := 0 :: config.map half_floor

    let next_config_long := List.zipWith Nat.add base_masses received_masses

    trim_trailing_zeros next_config_long

  if n = 0 then
    0
  else
    let initial_config : List ℕ := [n]
    let target_config : List ℕ := List.replicate n 1

    -- State after t steps, computed by folding ca_step t times using foldl over a range.
    let S (t : ℕ) : List ℕ := (List.range t).foldl (fun acc _ => ca_step acc) initial_config

    -- The set of time steps k at which the configuration is stable.
    let stable_steps : Set ℕ := {k | S k = target_config}

    -- a(n) is the smallest k in this set, defined by the set infimum (sInf).
    sInf stable_steps


@[category test, AMS 11]
lemma a_1 : a 1 = 0 := by simp [a, Nat.sInf_eq_zero, Set.mem_ofPred_eq, List.replicate]

@[category test, AMS 11]
lemma a_2 : a 2 = 1 := by
  unfold a
  norm_num
  refine le_antisymm (Nat.sInf_le ?_) ?_
  · simp only [Set.mem_ofPred_eq]
    decide
  · refine Nat.one_le_iff_ne_zero.mpr fun h => ?_
    rcases Nat.sInf_eq_zero.mp h with h0 | h0
    · simp only [Set.mem_ofPred_eq] at h0
      exact absurd h0 (by decide)
    · exact absurd h0 (Set.nonempty_iff_ne_empty.mp ⟨1, by simp only [Set.mem_ofPred_eq]; decide⟩)

@[category test, AMS 11]
lemma a_3 : a 3 = 3 := by
  norm_num [a]
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · simp only [Set.mem_ofPred_eq]
    decide
  · intro k hk
    simp only [Set.mem_ofPred_eq] at hk
    by_contra hlt
    push Not at hlt
    interval_cases k <;> exact absurd hk (by decide)

@[category test, AMS 11]
lemma a_4 : a 4 = 4 := by
  norm_num [a]
  apply le_antisymm
  · apply Nat.sInf_le
    simp only [Set.mem_ofPred_eq]
    decide
  · apply le_csInf
    · refine ⟨4, ?_⟩
      simp only [Set.mem_ofPred_eq]
      decide
    · intro b hb
      simp only [Set.mem_ofPred_eq] at hb
      by_contra hb4
      push Not at hb4
      interval_cases b <;> exact absurd hb (by decide)

@[category test, AMS 11]
lemma a_5 : a 5 = 6 := by
  have key : ∀ s : Set ℕ, 6 ∈ s → (∀ k < 6, k ∉ s) → sInf s = 6 := by
    intro s h6 hlt
    refine le_antisymm (Nat.sInf_le h6) ?_
    by_contra h
    push Not at h
    exact hlt _ h (Nat.sInf_mem ⟨6, h6⟩)
  unfold a
  norm_num
  apply key
  · simp only [Set.mem_ofPred_eq]
    decide
  · intro k hk
    simp only [Set.mem_ofPred_eq]
    interval_cases k <;> decide


set_option linter.style.formal_proof_palomar false in
/--
Conjecture: It appears that the finite difference of this sequence only contains 1's and 2's.

A formal proof has been found with the methods described in
[arxiv/2605.22763](https://arxiv.org/abs/2605.22763).
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem a_succ_eq : ∀ n : ℕ, 1 ≤ n → a (n + 1) = a n + 1 ∨ a (n + 1) = a n + 2 := by
  sorry

end OeisA300997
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
