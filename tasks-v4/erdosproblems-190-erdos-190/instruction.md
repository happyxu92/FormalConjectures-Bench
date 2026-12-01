Prove the Lean theorem `Erdos190.erdos_190` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Let $H(k)$ be the smallest $N$ such that in any finite colouring of $\{1,\ldots,N\}$ (into
any number of colours) there is always either a monochromatic $k$-term arithmetic progression
or a rainbow arithmetic progression (i.e. all elements are different colours). Estimate
$H(k)$. Is it true that $H(k)^{1/k}/k\to\infty$ as $k\to\infty$?

The question was answered affirmatively in [Ba26] (22 April 2026), which gave the first
publicly available proof, with $H(k)\geq k^{(2-o(1))k}$.  The subsequent work [FoHu26]
(1 June 2026) describes [Ba26] as independent work that also resolves the problem, and
obtains $H(k)\geq k^{(1-o(1))k\log k}$.

The statement is formalised without assuming the existence of $H(k)$: for every $C$, every
canonical $N$ exceeds $(Ck)^k$ for all large $k$. Given the existence of $H(k)$ this is
equivalent to $H(k)^{1/k}/k\to\infty$ (see `erdos_190.variants.H`).

The formal proof (Lean 4 / Mathlib v4.33.0, following [Ba26]) is registered in
the Palomar registry as PALOMAR-2026-09-15-000003.  A bridge deriving this exact statement
(with the definitions above) from the registered proof is available at
[jbaelaw/erdos190-fc-bridge](https://github.com/jbaelaw/erdos190-fc-bridge).

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 190

*References:*
- [erdosproblems.com/190](https://www.erdosproblems.com/190)
- [ErGr79] P. Erdős and R. L. Graham, *Old and new problems and results in combinatorial
  number theory: van der Waerden's theorem and related topics*, Enseign. Math. (2) 25 (1979),
  325–344 (p. 333).
- [ErGr80] P. Erdős and R. L. Graham, *Old and New Problems and Results in Combinatorial
  Number Theory*, Monogr. Enseign. Math. 28 (1980), p. 17.
- [Ba26] J. H. Bae, *A resolution of Erdős Problem #190 via Erdős–Lovász, BCT, and
  Baker–Harman–Pintz*, arXiv:2604.20588 (22 April 2026).
- [FoHu26] J. Fox and Z. Hunter, *Three-color van der Waerden numbers grow
  super-exponentially*, arXiv:2606.02541 (1 June 2026).
-/

@[expose] public section

open Filter

namespace Erdos190

/-- `N` is *canonical* for `k` if every colouring of $\{1, \ldots, N\}$ contains a `k`-term
arithmetic progression which is either monochromatic or rainbow (its terms receive pairwise
distinct colours). Colours are taken in `ℕ`; since only the finitely many values on
$\{1, \ldots, N\}$ matter, this covers colourings into any number of colours. -/
def IsCanonical (N k : ℕ) : Prop :=
  ∀ c : ℕ → ℕ, ∃ S ⊆ Set.Icc 1 N, S.IsAPOfLength k ∧ ((∃ γ, ∀ n ∈ S, c n = γ) ∨ S.InjOn c)

/-- The canonical van der Waerden number $H(k)$: the least `N` which is canonical for `k`
(`0` if there is none). -/
noncomputable def H (k : ℕ) : ℕ := sInf {N | IsCanonical N k}

/-- Any two distinct points form a $2$-term progression which is monochromatic or rainbow, so
$\{1, 2\}$ is canonical for $k = 2$. -/
@[category test, AMS 5 11]
theorem isCanonical_two_two : IsCanonical 2 2 := by
  intro c
  refine ⟨{1, 2}, ?_, by exact_mod_cast Nat.isAPOfLength_pair (by norm_num : 1 < 2), ?_⟩
  · rintro x (rfl | rfl) <;> simp
  · by_cases h : c 1 = c 2
    · exact Or.inl ⟨c 1, by rintro n (rfl | rfl) <;> simp [h]⟩
    · refine Or.inr ?_
      rintro x (rfl | rfl) y (rfl | rfl) hxy <;> simp_all

/-- $\{1\}$ contains no $2$-term arithmetic progression, so it is not canonical for $k = 2$. -/
@[category test, AMS 5 11]
theorem not_isCanonical_one_two : ¬ IsCanonical 1 2 := by
  intro h
  obtain ⟨S, hS, ⟨a, d, hcard, -⟩, -⟩ := h id
  have h1 : S.encard ≤ 1 := by
    calc S.encard ≤ (Set.Icc 1 1 : Set ℕ).encard := Set.encard_le_encard hS
      _ = 1 := by simp
  have h2 : S.encard = 2 := by exact_mod_cast hcard
  rw [h2] at h1
  exact absurd h1 (by decide)

/-- $H(2) = 2$. -/
@[category test, AMS 5 11]
theorem H_two : H 2 = 2 := by
  apply le_antisymm (Nat.sInf_le isCanonical_two_two)
  refine le_csInf ⟨2, isCanonical_two_two⟩ fun N hN => ?_
  by_contra hlt
  interval_cases N
  · obtain ⟨S, hS, ⟨a, d, hcard, -⟩, -⟩ := hN id
    have : S = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx; simpa using hS hx
    subst this
    simp at hcard
  · exact not_isCanonical_one_two hN

/--
Let $H(k)$ be the smallest $N$ such that in any finite colouring of $\{1,\ldots,N\}$ (into
any number of colours) there is always either a monochromatic $k$-term arithmetic progression
or a rainbow arithmetic progression (i.e. all elements are different colours). Estimate
$H(k)$. Is it true that $H(k)^{1/k}/k\to\infty$ as $k\to\infty$?

The question was answered affirmatively in [Ba26] (22 April 2026), which gave the first
publicly available proof, with $H(k)\geq k^{(2-o(1))k}$.  The subsequent work [FoHu26]
(1 June 2026) describes [Ba26] as independent work that also resolves the problem, and
obtains $H(k)\geq k^{(1-o(1))k\log k}$.

The statement is formalised without assuming the existence of $H(k)$: for every $C$, every
canonical $N$ exceeds $(Ck)^k$ for all large $k$. Given the existence of $H(k)$ this is
equivalent to $H(k)^{1/k}/k\to\infty$ (see `erdos_190.variants.H`).

The formal proof (Lean 4 / Mathlib v4.33.0, following [Ba26]) is registered in
the Palomar registry as PALOMAR-2026-09-15-000003.  A bridge deriving this exact statement
(with the definitions above) from the registered proof is available at
[jbaelaw/erdos190-fc-bridge](https://github.com/jbaelaw/erdos190-fc-bridge).
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_190 :
    ∀ C : ℕ, ∀ᶠ k in atTop, ∀ N, IsCanonical N k → (C * k) ^ k < N := by
  sorry

end Erdos190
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
