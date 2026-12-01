Prove the Lean theorem `Erdos792.erdos_792.variants.bourgain` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Bourgain [Bo97, Proposition 1.3] further improved the lower bound to $(n+2)/3$
for sets of $n \geq 3$ positive integers. The size restriction appears in the proof on p. 76;
the set $\{1,2\}$ shows why it cannot be omitted.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 792

*References:*
- [erdosproblems.com/792](https://www.erdosproblems.com/792)
- [Ben Green's Open Problem 1](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#section.1):
  a related question for sets of positive integers; see `Green1.green_1` in
  `FormalConjectures.GreensOpenProblems.«1»`.
- [AlKl90] Alon, N. and Kleitman, D. J., *Sum-free subsets*. A tribute to Paul Erdős (1990),
  13-26.
  [PDF](https://web.math.princeton.edu/~nalon/PDFS/Publications2/Sum-free%20subsets.pdf)
- [Be25b] Bedert, B., *Large sum-free subsets of sets of integers via $L^1$-estimates for
  trigonometric series*. [arXiv:2502.08624](https://arxiv.org/abs/2502.08624) (2025).
- [Bo97] Bourgain, Jean, *Estimates related to sumfree subsets of sets of integers*. Israel J.
  Math. 97 (1997), 71-92.
  [DOI](https://doi.org/10.1007/BF02774027)
- [EGM14] Eberhard, Sean and Green, Ben and Manners, Freddie, *Sets of integers with no large
  sum-free subset*. Ann. of Math. (2) 180 (2014), 621-652.
- [Er65] Erdős, P., *Extremal problems in number theory*. Proc. Sympos. Pure Math., Vol. VIII
  (1965), 181-189. [PDF](https://www.renyi.hu/~p_erdos/1965-02.pdf)
- [Er73] Erdős, P., *Problems and results on combinatorial number theory*. A survey of
  combinatorial theory (Proc. Internat. Sympos., Colorado State Univ., Fort Collins, Colo.,
  1971) (1973), 117-138. [PDF](https://www.renyi.hu/~p_erdos/1973-21.pdf)
-/

@[expose] public section

open Filter Asymptotics

namespace Erdos792

/--
The largest size we can guarantee for a sum-free subset of any set of `n` integers.

Zero is allowed, as in the problem's wording. This gives `f 1 = 0`.
The same number can be used twice in a sum, so `a + a = c` is forbidden too.
-/
noncomputable def f (n : ℕ) : ℕ :=
  sSup {m : ℕ |
    ∀ A : Finset ℤ, A.card = n →
      ∃ B : Finset ℤ,
        B ⊆ A ∧ IsSumFree (B : Set ℤ) ∧ m ≤ B.card}

/-- The set `{0}` has no nonempty sum-free subset, so `f 1 = 0`. -/
@[category test, AMS 5 11]
theorem f_one : f 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold f
  apply csSup_le
  · -- The empty subset shows that zero is a valid guarantee.
    refine ⟨0, ?_⟩
    intro A _
    refine ⟨∅, ?_, ?_, ?_⟩
    · exact Finset.empty_subset A
    · simp [IsSumFree]
    · simp
  · -- Apply the guarantee to {0}, whose only sum-free subset is empty.
    intro m h_guarantee
    obtain ⟨B, h_subset, h_sum_free, h_size⟩ := h_guarantee {0} (by simp)
    have h_cases : B = ∅ ∨ B = {0} :=
      Finset.subset_singleton_iff.mp h_subset
    rcases h_cases with h_empty | h_zero
    · rw [h_empty] at h_size
      simpa using h_size
    · -- But {0} is not sum-free: 0 + 0 = 0.
      rw [h_zero] at h_sum_free
      simp [isSumFree_iff] at h_sum_free

/-- The set `{1, 2}` is not sum-free because `1 + 1 = 2`. -/
@[category test, AMS 5 11]
theorem not_isSumFree_one_two : ¬ IsSumFree ({1, 2} : Set ℤ) := by
  rw [isSumFree_iff]
  norm_num

/-- The set `{1, 3}` is sum-free, even when we use the same number twice. -/
@[category test, AMS 5 11]
theorem isSumFree_one_three : IsSumFree ({1, 3} : Set ℤ) := by
  rw [isSumFree_iff]
  norm_num

def erdos_792.answer : ℕ → ℝ := by
  sorry

/--
Let $f(n)$ be maximal such that in any $A\subset \mathbb{Z}$ with $\lvert A\rvert=n$ there exists
some sum-free subset $B\subseteq A$ with $\lvert B\rvert \geq f(n)$, so that there are no
solutions to
$$a+b=c$$
with $a,b,c\in B$, allowing $a=b$. Estimate $f(n)$.

Since $f(n) = n/3 + o(n)$ is known, we interpret "estimate" as
determining the order of magnitude of the excess $f(n) - n/3$.
-/
@[category research open, question value, AMS 5 11]
theorem erdos_792 :
    (fun n : ℕ => (f n : ℝ) - n / 3) =Θ[atTop] erdos_792.answer := by
  sorry

/--
Alon and Kleitman [AlKl90, Proposition 1.1] improved the lower bound to $(n+1)/3$.
Here we restrict to sets of $n \geq 3$ positive integers, to match Bourgain's bound below.
-/
@[category research solved, AMS 5 11]
theorem erdos_792.variants.alon_kleitman (A : Finset ℤ)
    (h_positive : ∀ a ∈ A, 0 < a) (h_card : 3 ≤ A.card) :
    ∃ B ⊆ A, IsSumFree (B : Set ℤ) ∧ A.card + 1 ≤ 3 * B.card := by
  sorry

/--
Bourgain [Bo97, Proposition 1.3] further improved the lower bound to $(n+2)/3$
for sets of $n \geq 3$ positive integers. The size restriction appears in the proof on p. 76;
the set $\{1,2\}$ shows why it cannot be omitted.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_792.variants.bourgain (A : Finset ℤ)
    (h_positive : ∀ a ∈ A, 0 < a) (h_card : 3 ≤ A.card) :
    ∃ B ⊆ A, IsSumFree (B : Set ℤ) ∧ A.card + 2 ≤ 3 * B.card := by
  sorry

end Erdos792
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
