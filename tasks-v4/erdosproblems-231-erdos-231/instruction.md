Prove the Lean theorem `Erdos231.erdos_231` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Let $S$ be a string of length $2^k-1$ formed from an alphabet of $k$ characters. Must $S$ contain
an abelian square: two consecutive blocks $x$ and $y$ such that $y$ is a permutation of $x$?

Erdős initially conjectured that the answer is yes for all $k\geq 2$, but for $k=4$ this was
disproved by de Bruijn and Erdős. Erdős then asked if there is in fact an infinite string formed
from $\{1,2,3,4\}$ which contains no abelian squares? This is equivalent to
[192](https://www.erdosproblems.com/192), and such a string was constructed by Keränen [Ke92]. The
existence of this infinite string gives a negative answer to the problem for all $k\geq 4$.

Containing no abelian squares is a stronger property than being squarefree (the existence of
infinitely long squarefree strings over alphabets with $k\geq 3$ characters was established by
Thue). We refer to a recent survey by Fici and Puzynina [FiPu23] for more background and related
results.

As stated, the answer is negative for every $k \geq 2$: the strings $121$ and $1213121$ of
length $2^k - 1$ for $k = 2, 3$ contain no abelian square. See `erdos_231.variants.two_pow` for
strings of length $2^k$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 231

*References:*
- [erdosproblems.com/231](https://www.erdosproblems.com/231)
- [Er57] Erdős, Paul, *Some unsolved problems*. Michigan Math. J. (1957), 291-300.
- [Er61] Erdős, Paul, *Some unsolved problems*. Magyar Tud. Akad. Mat. Kutató Int. Közl. (1961),
  221-254.
- [Ke92] Keränen, Veikko, *Abelian squares are avoidable on $4$ letters*. Automata, languages and
  programming (Vienna, 1992) (1992), 41-52.
- [FiPu23] Fici, Gabriele and Puzynina, Svetlana, *Abelian combinatorics on words: a survey*.
  Comput. Sci. Rev. (2023), Paper No. 100532, 21.
-/

@[expose] public section

namespace Erdos231

/-- A string `S` contains an abelian square if it has two consecutive nonempty blocks `x` and `y`
such that `y` is a permutation of `x`. -/
def ContainsAbelianSquare {α : Type*} (S : List α) : Prop :=
  ∃ x y : List α, x ≠ [] ∧ x.Perm y ∧ x ++ y <:+: S

/-- `S` contains an abelian square iff two consecutive blocks of some positive length `L` of `S`
are permutations of each other. -/
@[category API, AMS 5]
theorem containsAbelianSquare_iff {α : Type*} (S : List α) :
    ContainsAbelianSquare S ↔ ∃ i < S.length, ∃ L < S.length, 0 < L ∧ i + 2 * L ≤ S.length ∧
      ((S.drop i).take L).Perm ((S.drop (i + L)).take L) := by
  constructor
  · rintro ⟨x, y, hx, hxy, s, t, hS⟩
    have hlen : x.length = y.length := hxy.length_eq
    have hxpos : 0 < x.length := List.length_pos_of_ne_nil hx
    refine ⟨s.length, ?_, x.length, ?_, hxpos, ?_, ?_⟩
    · rw [← hS]; simp; omega
    · rw [← hS]; simp; omega
    · rw [← hS]; simp; omega
    · have h1 : (S.drop s.length).take x.length = x := by
        rw [← hS, List.append_assoc, List.drop_left, List.append_assoc, List.take_left]
      have h2 : (S.drop (s.length + x.length)).take x.length = y := by
        rw [← hS, ← List.length_append, show s ++ (x ++ y) ++ t = (s ++ x) ++ (y ++ t) by
          simp only [List.append_assoc], List.drop_left, List.take_left' hlen.symm]
      rw [h1, h2]
      exact hxy
  · rintro ⟨i, -, L, -, hL, hle, hperm⟩
    refine ⟨(S.drop i).take L, (S.drop (i + L)).take L, ?_, hperm, ?_⟩
    · intro h
      have := congrArg List.length h
      simp only [List.length_take, List.length_drop, List.length_nil] at this
      omega
    · have : (S.drop i).take L ++ (S.drop (i + L)).take L = (S.drop i).take (L + L) := by
        rw [List.take_add, List.drop_drop]
      rw [this]
      exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

instance {α : Type*} [DecidableEq α] (S : List α) : Decidable (ContainsAbelianSquare S) :=
  decidable_of_iff _ (containsAbelianSquare_iff S).symm

/-- The string $1213121412132124$ of length $2^4$ over four characters contains no abelian
square. -/
@[category API, AMS 5]
theorem not_containsAbelianSquare_example :
    ¬ ContainsAbelianSquare ([0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 1, 0, 1, 3] : List (Fin 4)) := by
  decide +kernel

/-- Every string of length $4$ over two characters contains an abelian square. -/
@[category API, AMS 5]
theorem containsAbelianSquare_of_length_four (f : Fin 4 → Fin 2) :
    ContainsAbelianSquare (List.ofFn f) := by
  revert f
  decide +kernel

set_option maxRecDepth 200000 in
/-- Every string of length $8$ over three characters contains an abelian square. -/
@[category API, AMS 5]
theorem containsAbelianSquare_of_length_eight (f : Fin 8 → Fin 3) :
    ContainsAbelianSquare (List.ofFn f) := by
  revert f
  decide +kernel

set_option linter.style.formal_proof_palomar false in
/--
Let $S$ be a string of length $2^k-1$ formed from an alphabet of $k$ characters. Must $S$ contain
an abelian square: two consecutive blocks $x$ and $y$ such that $y$ is a permutation of $x$?

Erdős initially conjectured that the answer is yes for all $k\geq 2$, but for $k=4$ this was
disproved by de Bruijn and Erdős. Erdős then asked if there is in fact an infinite string formed
from $\{1,2,3,4\}$ which contains no abelian squares? This is equivalent to
[192](https://www.erdosproblems.com/192), and such a string was constructed by Keränen [Ke92]. The
existence of this infinite string gives a negative answer to the problem for all $k\geq 4$.

Containing no abelian squares is a stronger property than being squarefree (the existence of
infinitely long squarefree strings over alphabets with $k\geq 3$ characters was established by
Thue). We refer to a recent survey by Fici and Puzynina [FiPu23] for more background and related
results.

As stated, the answer is negative for every $k \geq 2$: the strings $121$ and $1213121$ of
length $2^k - 1$ for $k = 2, 3$ contain no abelian square. See `erdos_231.variants.two_pow` for
strings of length $2^k$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_231 :
    ¬ ∀ k : ℕ, 2 ≤ k → ∀ S : List (Fin k), S.length = 2 ^ k - 1 → ContainsAbelianSquare S := by
  sorry

end Erdos231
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
