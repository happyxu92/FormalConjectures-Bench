Prove the Lean theorem `SnakeInBox.coil_upper_bound` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

For $n \geq 2$, an upper bound on the maximal length of the longest coil in a box is given by
$$
1 + 2^{n-1}\frac{6n}{6n + \frac{1}{6\sqrt{6}}n^{\frac 1 2} - 7}
$$
(see [Ze97]). The case $n = 1$ is excluded since the right-hand side is negative there.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Snake in the box

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Snake-in-the-box)
- [Hypercube](https://en.wikipedia.org/wiki/Hypercube_graph)
- [xkcd](https://xkcd.com/3125/)
- [DK67] L. Danzer and V. Klee, *Lengths of snakes in boxes*, Journal of Combinatorial Theory 2
  (1967), 258–265.
- [Ze97] G. Zémor, *An upper bound on the size of the snake-in-the-box*, Combinatorica 17
  (1997), 287–298.
-/

@[expose] public section

universe u

namespace SnakeInBox

open SimpleGraph symmDiff

/--
A graph on the power set of `Fin n`, where two sets are adjacent if they differ by a single element.
-/
def Hypercube (n : ℕ) : SimpleGraph (Finset (Fin n)) := fromRel fun a b => (a ∆ b).card = 1

/--
A subgraph `G'` is a 'snake' of length `k` in graph `G` if it is an induced path of length `k`.
-/
def IsSnakeInGraphOfLength {V : Type u} [DecidableEq V] (G : SimpleGraph V) (G' : Subgraph G)
    (k : ℕ) : Prop :=
  G'.IsInduced ∧ ∃ u v : V, ∃ (P : G.Walk u v), P.IsPath ∧ G' = P.toSubgraph ∧ P.length = k

/--
The length of the longest induced path (or 'snake') in a graph `G`.
-/
noncomputable def LongestSnakeInGraph {V : Type u} [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ (S : Subgraph G), IsSnakeInGraphOfLength G S k}

/--
The length of the longest snake for the `Hypercube n` graph.
-/
noncomputable def LongestSnakeInTheBox (n : ℕ) : ℕ := LongestSnakeInGraph <| Hypercube n

/--
A subgraph `G'` is a 'coil' of length `k` in graph `G` if it is an induced cycle of length `k`.
-/
def IsCoilInGraphOfLength {V : Type u} [DecidableEq V] (G : SimpleGraph V) (G' : Subgraph G)
    (k : ℕ) : Prop :=
  G'.IsInduced ∧ ∃ u : V, ∃ (P : G.Walk u u), P.IsCycle ∧ G' = P.toSubgraph ∧ P.length = k

/--
The length of the longest induced cycle (or 'coil') in a graph `G`.
-/
noncomputable def LongestCoilInGraph {V : Type u} [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ (S : Subgraph G), IsCoilInGraphOfLength G S k}

/--
The length of the longest coil for the `Hypercube n` graph.
-/
noncomputable def LongestCoilInTheBox (n : ℕ) : ℕ := LongestCoilInGraph <| Hypercube n

/--
The longest snake in the $0$-dimensional cube, i.e. the cube consisting of one point, is zero,
since there only is one induced path and it is of length zero.
-/
@[category test, AMS 5]
theorem snake_zero_zero : LongestSnakeInTheBox 0 = 0 := by
  simp_rw [LongestSnakeInTheBox, LongestSnakeInGraph, IsSnakeInGraphOfLength, Hypercube]
  convert! csSup_singleton 0
  ext n
  refine ⟨fun ⟨S, ⟨h_induced, ⟨u, ⟨v, ⟨P, ⟨hPath, hSupport, hLength⟩⟩⟩⟩⟩⟩ ↦ ?_, ?_⟩
  · have hu := Finset.eq_empty_of_isEmpty u
    have hv := Finset.eq_empty_of_isEmpty v
    subst hu hv
    simp_all [Walk.Nil.length_eq_zero]
  · rintro rfl
    use ⊤, by simp, ∅, ∅, .nil
    simp [Subgraph.ext_iff, funext_iff]

/--
The longest coil in the $0$-dimensional cube is zero, since it contains no cycles.
-/
@[category test, AMS 5]
theorem coil_zero_zero : LongestCoilInTheBox 0 = 0 := by
  simp_rw [LongestCoilInTheBox, LongestCoilInGraph, IsCoilInGraphOfLength, Hypercube]
  convert! csSup_empty
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro S _ u P hCycle _ _
  cases P with
  | nil => exact hCycle.ne_nil rfl
  | @cons _ v _ h =>
    have hu := Finset.eq_empty_of_isEmpty u
    have hv := Finset.eq_empty_of_isEmpty v
    subst hu hv
    exact h.ne rfl

open List

/--
The maximum length for the snake-in-the-box problem is known for dimensions zero through eight;
it is $0, 1, 2, 4, 7, 13, 26, 50, 98$.
-/
@[category research solved, AMS 5]
theorem snake_small_dimensions :
    map LongestSnakeInTheBox (range 9) = [0, 1, 2, 4, 7, 13, 26, 50, 98] := by
  sorry

/--
The maximum length for the coil-in-the-box problem is known for dimensions zero through eight;
it is $0, 0, 4, 6, 8, 14, 26, 48, 96$.
-/
@[category research solved, AMS 5]
theorem coil_small_dimensions :
    map LongestCoilInTheBox (range 9) = [0, 0, 4, 6, 8, 14, 26, 48, 96] := by
  sorry

def snake_dim_nine.answer : ℕ := sorry

/--
For dimension $9$, the length of the longest snake in the box is not known.
This is currently the smallest dimension where this question is open.
-/
@[category research open, question value, AMS 5]
theorem snake_dim_nine : LongestSnakeInTheBox 9 = snake_dim_nine.answer := by
  sorry

/--
The best length found so far for dimension nine is 190.
-/
@[category research solved, AMS 5]
theorem snake_dim_nine_lower_bound : 190 ≤ LongestSnakeInTheBox 9 := by
  sorry

-- TODO(firsching): add more known bounds and open conjecture for a few small dimensions

/--
For $n \geq 1$, an upper bound on the length of the longest snake in a box is $2^{n-1}$
(see [DK67, Theorem B]).
-/
@[category research solved, AMS 5]
theorem snake_upper_bound (n : ℕ) (hn : 1 ≤ n) : LongestSnakeInTheBox n ≤ 2 ^ (n - 1) := by
  sorry

/--
For $n \geq 2$, an upper bound on the maximal length of the longest coil in a box is given by
$$
1 + 2^{n-1}\frac{6n}{6n + \frac{1}{6\sqrt{6}}n^{\frac 1 2} - 7}
$$
(see [Ze97]). The case $n = 1$ is excluded since the right-hand side is negative there.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem coil_upper_bound (n : ℕ) (hn : 2 ≤ n) : LongestCoilInTheBox n
    ≤ (1 : ℝ) + 2 ^ (n - 1) * (6 * n) / (6 * n + (1 / (6 * √6) * √n) - 7) := by
  sorry

end SnakeInBox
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
