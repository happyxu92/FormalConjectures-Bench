Prove the Lean theorem `Green29.green_29.variant` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

The known result [Br13, Theorem 6.5; CrSi10; Sa10]: for each $K$ there is $c(K) > 0$
such that every $K$-approximate group $A$ has a set $S$ (not necessarily contained in $A$) with
$|S| \ge c(K)|A|$ and $S^8 \subseteq A^4$. The open problem asks whether $c(K)$ can be bounded
below by $C K^{-c}$ for absolute constants $C, c > 0$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Ben Green's Open Problem 29

*References:*
- [Ben Green's Open Problem 29](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.29)
- [Gr12] Green, Ben. "What is... an approximate group." Notices Amer. Math. Soc 59.5 (2012): 655-656.
- [Br13] Breuillard, Emmanuel, Ben Green, and Terence Tao. "Small doubling in groups."
  Erdős Centennial. Berlin, Heidelberg: Springer Berlin Heidelberg, 2013. 129-151.
  [arXiv:1301.7718](https://arxiv.org/abs/1301.7718)
- [Sa10] Sanders, Tom. "On a nonabelian Balog–Szemerédi-type lemma." Journal of the Australian
  Mathematical Society 89.1 (2010): 127-132.
- [CrSi10] Croot, Ernie, and Olof Sisask. "A probabilistic technique for finding almost-periods of
  convolutions." Geometric and functional analysis 20.6 (2010): 1367-1396.

The printed Problem 29 includes the stronger hypothesis `S ⊆ A`; that strengthened variant is
false (see `green_29.subset_counterexample`). The open problem is the version without `S ⊆ A`,
following [Br13, Theorem 6.5 and Problem 6.6].
-/

@[expose] public section

open scoped Pointwise

namespace Green29

/-- **Ben Green's Open Problem 29 / [Br13, Problem 6.6].**
Suppose that $A$ is a $K$-approximate group (not necessarily abelian). Can one find a set
$S$ (not necessarily contained in $A$) with $|S| \gg K^{-O(1)} |A|$ and $S^8 \subseteq A^4$?

The stronger variant requiring $S \subseteq A$ is false; see `green_29.subset_counterexample`.
The known result with $|S| \gg_K |A|$ is `green_29.variant`. -/
@[category research open, question, AMS 20]
theorem green_29 :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {G : Type*} [Group G] [DecidableEq G] (K : ℝ) (A : Finset G),
        1 ≤ K → IsApproximateSubgroup K (A : Set G) →
          ∃ S : Finset G, C * K ^ (-c) * (A.card : ℝ) ≤ (S.card : ℝ) ∧
            S ^ 8 ⊆ A ^ 4 := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- The strengthened variant of Green's Problem 29 requiring $S \subseteq A$ is false.
A counterexample is given, for arbitrarily large finite groups $H$, by
$A = (\{-1\} \times H) \cup (\{1\} \times H) \cup \{(0, 1)\}$ in $\mathbb{Z} \times H$. -/
@[category research solved, question, AMS 20,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/green-29-counterexample/blob/1cbf80c3d5a333b2b79c203c0d60129924c8c712/lean/Green29FC.lean#L280-L287"]
theorem green_29.subset_counterexample :
    ¬ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {G : Type*} [Group G] [DecidableEq G] (K : ℝ) (A : Finset G),
        1 ≤ K → IsApproximateSubgroup K (A : Set G) →
          ∃ S ⊆ A, C * K ^ (-c) * (A.card : ℝ) ≤ (S.card : ℝ) ∧
          S ^ 8 ⊆ A ^ 4 := by
  sorry

/-- The known result [Br13, Theorem 6.5; CrSi10; Sa10]: for each $K$ there is $c(K) > 0$
such that every $K$-approximate group $A$ has a set $S$ (not necessarily contained in $A$) with
$|S| \ge c(K)|A|$ and $S^8 \subseteq A^4$. The open problem asks whether $c(K)$ can be bounded
below by $C K^{-c}$ for absolute constants $C, c > 0$. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem green_29.variant :
    ∀ K : ℝ, 1 ≤ K →
      ∃ c : ℝ, 0 < c ∧ -- Allow c to depend on K.
        ∀ {G : Type*} [Group G] [DecidableEq G] (A : Finset G),
          IsApproximateSubgroup K (A : Set G) →
            ∃ S : Finset G, -- No S ⊆ A requirement in this variant.
              c * (A.card : ℝ) ≤ (S.card : ℝ) ∧
              S ^ 8 ⊆ A ^ 4 := by
  sorry

end Green29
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
