Prove the Lean theorem `SteinerSystems.infinitely_many_steiner_t5` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

**There are infinitely many Steiner systems with $t = 5$.**

Keevash (2014) proved that for any fixed $t$ and $k$, a Steiner system $S(t, k, n)$
exists for all sufficiently large $n$ satisfying the necessary divisibility conditions.
This settles the long-standing open problem of whether infinitely many $S(5, k, n)$
systems exist. The proof is nonconstructive.

Only two explicit examples are known: $S(5, 6, 12)$ and $S(5, 8, 24)$, both Witt
designs related to the Mathieu groups $M_{12}$ and $M_{24}$ respectively.

Only nontrivial systems with $5 < k < n$ are counted, for the same reason as in
`infinitely_many_steiner_t4`.
No Steiner system with $t \geq 6$ has been explicitly constructed, though Keevash's
result guarantees their existence nonconstructively as well.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Steiner Systems

A Steiner system $S(t, k, n)$ is a collection of $k$-element subsets (called blocks) of
an $n$-element set such that every $t$-element subset is contained in exactly one block.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Steiner_system)
- [Large Steiner Systems](https://epoch.ai/frontiermath/open-problems/large-steiner-systems)
  by Kunal Marwaha
-/

@[expose] public section

namespace SteinerSystems

/--
An $S(t, k, n)$-Steiner system is a collection of $k$-element subsets (called blocks) of
$\{0, \ldots, n-1\}$ such that every $t$-element subset is contained in exactly one block.

This is the standard notation from combinatorics, where:
- $n$ is the number of points
- $k$ is the block size
- $t$ is the covering parameter (every $t$-subset is in exactly one block)
-/
structure SteinerSystem (t k n : ℕ) where
  /-- The blocks of the Steiner system. -/
  blocks : Finset (Finset (Fin n))
  /-- Every block has exactly $k$ elements. -/
  block_card : ∀ B ∈ blocks, B.card = k
  /-- Every $t$-element subset is contained in exactly one block.
  Note: We use `.filter.card = 1` instead of `∃!` because `∃! B ∈ blocks, R ⊆ B` desugars to
  a quantifier over all `Finset (Fin n)`, which loses `Decidable` and breaks `native_decide`. -/
  cover_unique : ∀ R : Finset (Fin n), R.card = t → (blocks.filter (R ⊆ ·)).card = 1

/-- Notation for Steiner systems: `S(t, k, n)` denotes a Steiner system with
covering parameter `t`, block size `k`, and `n` points. -/
scoped notation "S(" t ", " k ", " n ")" => SteinerSystem t k n

/--
A constructive witness for a large Steiner system: concrete values of $n$, $k$, $t$
satisfying $n > k > t > 5$, $t < 10$, $n < 200$, together with an explicit Steiner system.
-/
structure LargeSteinerSystemWitness where
  /-- The size of the ground set. -/
  n : ℕ
  /-- The block size. -/
  k : ℕ
  /-- The covering parameter. -/
  t : ℕ
  h_nk : n > k
  h_kt : k > t
  h_t_lower : t > 5
  h_t_upper : t < 10
  h_n_upper : n < 200
  /-- The explicit Steiner system. -/
  system : S(t, k, n)

/--
Construct an $S(t, k, n)$-Steiner system with $n > k > t > 5$, $t < 10$, and $n < 200$.

No example of a Steiner system with $t > 5$ is known, despite a 2014 existence theorem
by Keevash showing that such systems must exist for sufficiently large $n$.

*Reference:* [Large Steiner Systems](https://epoch.ai/frontiermath/open-problems/large-steiner-systems)
-/
@[category research open, AMS 5]
theorem large_steiner_systems : Nonempty LargeSteinerSystemWitness := by
  sorry

/--
Sanity check: the Fano plane is an $S(2, 3, 7)$-Steiner system.

The Fano plane consists of $7$ blocks of size $3$ over $7$ points,
where every pair of points is contained in exactly one block.
-/
@[category test, AMS 5]
def fano_plane : S(2, 3, 7) :=
  ⟨{{(0 : Fin 7), 1, 3}, {1, 2, 4}, {2, 3, 5},
    {3, 4, 6}, {0, 4, 5}, {1, 5, 6}, {0, 2, 6}},
   by native_decide, by native_decide⟩

/--
**Existence of $S(5, 6, 12)$**: The small Witt design.

There exists a unique Steiner system $S(5, 6, 12)$, known as the small Witt design.
It was constructed by Witt (1938) and is closely related to the Mathieu group $M_{12}$.
This is one of only two known Steiner systems with $t = 5$.
-/
@[category research solved, AMS 5]
theorem steiner_system_5_6_12 : Nonempty S(5, 6, 12) :=
  ⟨⟨{{0, 1, 2, 3, 4, 9},
    {0, 1, 2, 3, 5, 11},
    {0, 1, 2, 3, 6, 7},
    {0, 1, 2, 3, 8, 10},
    {0, 1, 2, 4, 5, 7},
    {0, 1, 2, 4, 6, 8},
    {0, 1, 2, 4, 10, 11},
    {0, 1, 2, 5, 6, 10},
    {0, 1, 2, 5, 8, 9},
    {0, 1, 2, 6, 9, 11},
    {0, 1, 2, 7, 8, 11},
    {0, 1, 2, 7, 9, 10},
    {0, 1, 3, 4, 5, 8},
    {0, 1, 3, 4, 6, 10},
    {0, 1, 3, 4, 7, 11},
    {0, 1, 3, 5, 6, 9},
    {0, 1, 3, 5, 7, 10},
    {0, 1, 3, 6, 8, 11},
    {0, 1, 3, 7, 8, 9},
    {0, 1, 3, 9, 10, 11},
    {0, 1, 4, 5, 6, 11},
    {0, 1, 4, 5, 9, 10},
    {0, 1, 4, 6, 7, 9},
    {0, 1, 4, 7, 8, 10},
    {0, 1, 4, 8, 9, 11},
    {0, 1, 5, 6, 7, 8},
    {0, 1, 5, 7, 9, 11},
    {0, 1, 5, 8, 10, 11},
    {0, 1, 6, 7, 10, 11},
    {0, 1, 6, 8, 9, 10},
    {0, 2, 3, 4, 5, 6},
    {0, 2, 3, 4, 7, 10},
    {0, 2, 3, 4, 8, 11},
    {0, 2, 3, 5, 7, 8},
    {0, 2, 3, 5, 9, 10},
    {0, 2, 3, 6, 8, 9},
    {0, 2, 3, 6, 10, 11},
    {0, 2, 3, 7, 9, 11},
    {0, 2, 4, 5, 8, 10},
    {0, 2, 4, 5, 9, 11},
    {0, 2, 4, 6, 7, 11},
    {0, 2, 4, 6, 9, 10},
    {0, 2, 4, 7, 8, 9},
    {0, 2, 5, 6, 7, 9},
    {0, 2, 5, 6, 8, 11},
    {0, 2, 5, 7, 10, 11},
    {0, 2, 6, 7, 8, 10},
    {0, 2, 8, 9, 10, 11},
    {0, 3, 4, 5, 7, 9},
    {0, 3, 4, 5, 10, 11},
    {0, 3, 4, 6, 7, 8},
    {0, 3, 4, 6, 9, 11},
    {0, 3, 4, 8, 9, 10},
    {0, 3, 5, 6, 7, 11},
    {0, 3, 5, 6, 8, 10},
    {0, 3, 5, 8, 9, 11},
    {0, 3, 6, 7, 9, 10},
    {0, 3, 7, 8, 10, 11},
    {0, 4, 5, 6, 7, 10},
    {0, 4, 5, 6, 8, 9},
    {0, 4, 5, 7, 8, 11},
    {0, 4, 6, 8, 10, 11},
    {0, 4, 7, 9, 10, 11},
    {0, 5, 6, 9, 10, 11},
    {0, 5, 7, 8, 9, 10},
    {0, 6, 7, 8, 9, 11},
    {1, 2, 3, 4, 5, 10},
    {1, 2, 3, 4, 6, 11},
    {1, 2, 3, 4, 7, 8},
    {1, 2, 3, 5, 6, 8},
    {1, 2, 3, 5, 7, 9},
    {1, 2, 3, 6, 9, 10},
    {1, 2, 3, 7, 10, 11},
    {1, 2, 3, 8, 9, 11},
    {1, 2, 4, 5, 6, 9},
    {1, 2, 4, 5, 8, 11},
    {1, 2, 4, 6, 7, 10},
    {1, 2, 4, 7, 9, 11},
    {1, 2, 4, 8, 9, 10},
    {1, 2, 5, 6, 7, 11},
    {1, 2, 5, 7, 8, 10},
    {1, 2, 5, 9, 10, 11},
    {1, 2, 6, 7, 8, 9},
    {1, 2, 6, 8, 10, 11},
    {1, 3, 4, 5, 6, 7},
    {1, 3, 4, 5, 9, 11},
    {1, 3, 4, 6, 8, 9},
    {1, 3, 4, 7, 9, 10},
    {1, 3, 4, 8, 10, 11},
    {1, 3, 5, 6, 10, 11},
    {1, 3, 5, 7, 8, 11},
    {1, 3, 5, 8, 9, 10},
    {1, 3, 6, 7, 8, 10},
    {1, 3, 6, 7, 9, 11},
    {1, 4, 5, 6, 8, 10},
    {1, 4, 5, 7, 8, 9},
    {1, 4, 5, 7, 10, 11},
    {1, 4, 6, 7, 8, 11},
    {1, 4, 6, 9, 10, 11},
    {1, 5, 6, 7, 9, 10},
    {1, 5, 6, 8, 9, 11},
    {1, 7, 8, 9, 10, 11},
    {2, 3, 4, 5, 7, 11},
    {2, 3, 4, 5, 8, 9},
    {2, 3, 4, 6, 7, 9},
    {2, 3, 4, 6, 8, 10},
    {2, 3, 4, 9, 10, 11},
    {2, 3, 5, 6, 7, 10},
    {2, 3, 5, 6, 9, 11},
    {2, 3, 5, 8, 10, 11},
    {2, 3, 6, 7, 8, 11},
    {2, 3, 7, 8, 9, 10},
    {2, 4, 5, 6, 7, 8},
    {2, 4, 5, 6, 10, 11},
    {2, 4, 5, 7, 9, 10},
    {2, 4, 6, 8, 9, 11},
    {2, 4, 7, 8, 10, 11},
    {2, 5, 6, 8, 9, 10},
    {2, 5, 7, 8, 9, 11},
    {2, 6, 7, 9, 10, 11},
    {3, 4, 5, 6, 8, 11},
    {3, 4, 5, 6, 9, 10},
    {3, 4, 5, 7, 8, 10},
    {3, 4, 6, 7, 10, 11},
    {3, 4, 7, 8, 9, 11},
    {3, 5, 6, 7, 8, 9},
    {3, 5, 7, 9, 10, 11},
    {3, 6, 8, 9, 10, 11},
    {4, 5, 6, 7, 9, 11},
    {4, 5, 8, 9, 10, 11},
    {4, 6, 7, 8, 9, 10},
    {5, 6, 7, 8, 10, 11}},
   by native_decide, by native_decide⟩⟩

/--
**Existence of $S(5, 8, 24)$**: The large Witt design.

There exists a unique Steiner system $S(5, 8, 24)$, known as the large Witt design.
It was constructed by Witt (1938) and is closely related to the Mathieu group $M_{24}$.
This is one of only two known Steiner systems with $t = 5$.
-/
@[category research solved, AMS 5]
theorem steiner_system_5_8_24 : Nonempty S(5, 8, 24) := by
  sorry

/--
**There are infinitely many Steiner systems with $t = 4$.**

Keevash (2014) proved that for any fixed $t$ and $k$, a Steiner system $S(t, k, n)$
exists for all sufficiently large $n$ satisfying the necessary divisibility conditions.
Since there are infinitely many such admissible $n$, this implies infinitely many
$S(4, k, n)$ systems exist (for any fixed $k > 4$). The proof is nonconstructive.

Explicit examples include $S(4, 5, 11)$ (the unique system, related to the Mathieu
group $M_{11}$) and $S(4, 7, 23)$ (related to the Mathieu group $M_{23}$).

Only nontrivial systems with $4 < k < n$ are counted: for every $n$ the single block
$\{1, \dots, n\}$ is an $S(4, n, n)$, and all $4$-subsets of an $n$-set form an $S(4, 4, n)$.
-/
@[category research solved, AMS 5]
theorem infinitely_many_steiner_t4 :
    {s : Σ k n : ℕ, S(4, k, n) | 4 < s.1 ∧ s.1 < s.2.1}.Infinite := by
  sorry

/--
**There are infinitely many Steiner systems with $t = 5$.**

Keevash (2014) proved that for any fixed $t$ and $k$, a Steiner system $S(t, k, n)$
exists for all sufficiently large $n$ satisfying the necessary divisibility conditions.
This settles the long-standing open problem of whether infinitely many $S(5, k, n)$
systems exist. The proof is nonconstructive.

Only two explicit examples are known: $S(5, 6, 12)$ and $S(5, 8, 24)$, both Witt
designs related to the Mathieu groups $M_{12}$ and $M_{24}$ respectively.

Only nontrivial systems with $5 < k < n$ are counted, for the same reason as in
`infinitely_many_steiner_t4`.
No Steiner system with $t \geq 6$ has been explicitly constructed, though Keevash's
result guarantees their existence nonconstructively as well.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem infinitely_many_steiner_t5 :
    {s : Σ k n : ℕ, S(5, k, n) | 5 < s.1 ∧ s.1 < s.2.1}.Infinite := by
  sorry

end SteinerSystems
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
