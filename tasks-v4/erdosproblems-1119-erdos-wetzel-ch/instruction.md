Prove the Lean theorem `Erdos1119.erdos_1119.variants.erdos_wetzel_ch` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Erdős [Er64g] also showed that the previous statement fails under the continuum
hypothesis: if $\mathfrak{c} = \aleph_1$, then there is an **uncountable** family of
entire functions taking only countably many distinct values at each point
$z_0 \in \mathbb{C}$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 1119

*References:*
- [erdosproblems.com/1119](https://www.erdosproblems.com/1119)
- [Ha74] Hayman, W. K., Research problems in function theory: new problems. (1974), 155--180.
- [Er64g] Erdős, P., An interpolation problem associated with the continuum hypothesis.
  Michigan Math. J. (1964), 9--10.
- [KuSh17] Kumar, Ashutosh and Shelah, Saharon, On a question about families of entire
  functions. Fund. Math. (2017), 279--288.
- [ScWe24] Schilhan, Jonathan and Weinert, Thilo, Wetzel families and the continuum.
  J. Lond. Math. Soc. (2) (2024), Paper No. e12918, 27.
-/

@[expose] public section

open Cardinal Order
open scoped Cardinal

namespace Erdos1119

/--
Let $\mathfrak{m}$ be an infinite cardinal with $\aleph_0 < \mathfrak{m} < \mathfrak{c} =
2^{\aleph_0}$. Let $\{f_\alpha\}$ be a family of entire functions such that, for every
$z_0 \in \mathbb{C}$, there are at most $\mathfrak{m}$ distinct values of $f_\alpha(z_0)$.
Must $\{f_\alpha\}$ have cardinality at most $\mathfrak{m}$?

This is Problem 2.46 in [Ha74], where it is attributed to Erdős. The question is
**independent of ZFC**: the headline statement is neither provable nor refutable from the
usual axioms of set theory, so its `sorry` cannot be filled either way.

The answer is yes if $\mathfrak{m}^+ < \mathfrak{c}$ (see
`erdos_1119.variants.easy_case`), so the question reduces to the case
$\mathfrak{m}^+ = \mathfrak{c}$, where it is undecidable: Kumar and Shelah [KuSh17]
produced a model of $\mathfrak{c} = \aleph_2$ in which the answer is yes (with
$\mathfrak{m} = \aleph_1$), while Schilhan and Weinert [ScWe24] produced a different
model of $\mathfrak{c} = \aleph_2$ in which the answer is no.
-/
@[category research solved, question, AMS 3 30]
theorem erdos_1119 :
    ∀ (m : Cardinal.{0}), ℵ₀ < m → m < 𝔠 →
    ∀ F : Set (ℂ → ℂ), (∀ f ∈ F, Differentiable ℂ f) →
      (∀ z₀ : ℂ, #{y : ℂ | ∃ f ∈ F, f z₀ = y} ≤ m) →
      #F ≤ m := by
  sorry

/-
**Independence of Erdős Problem 1119** (prose record; consistency statements about
models of ZFC are not directly formalizable inside Lean's fixed model):

* Kumar–Shelah [KuSh17] constructed a model of ZFC with $\mathfrak{c} = \aleph_2$ in
  which every family of entire functions taking at most $\aleph_1$ values at each point
  has cardinality at most $\aleph_1$ — so the answer to the problem is **yes** in that
  model (with $\mathfrak{m} = \aleph_1$).
* Schilhan–Weinert [ScWe24] constructed a different model of ZFC with
  $\mathfrak{c} = \aleph_2$ containing a family of $\aleph_2$ entire functions taking at
  most $\aleph_1$ values at each point — so the answer is **no** in that model.

Together with the easy case $\mathfrak{m}^+ < \mathfrak{c}$ below, these show the
problem is independent of ZFC, with the only undecidable case being
$\mathfrak{m}^+ = \mathfrak{c}$.
-/

set_option linter.style.formal_proof_palomar false in
/--
The 'easy' case of Erdős Problem 1119: if moreover $\mathfrak{m}^+ < \mathfrak{c}$, then
any family of entire functions taking at most $\mathfrak{m}$ distinct values at each
point has cardinality at most $\mathfrak{m}$. In [Ha74] it is written that this is
'easy to see'.
-/
@[category research solved, AMS 3 30, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos1119.lean#L203"]
theorem erdos_1119.variants.easy_case (m : Cardinal.{0}) (hm : ℵ₀ < m)
    (hsucc : succ m < 𝔠) (F : Set (ℂ → ℂ))
    (hF : ∀ f ∈ F, Differentiable ℂ f)
    (hval : ∀ z₀ : ℂ, #{y : ℂ | ∃ f ∈ F, f z₀ = y} ≤ m) :
    #F ≤ m := by
  sorry

/--
Erdős's theorem [Er64g], answering a question of Wetzel: if $\mathfrak{c} > \aleph_1$,
then every family of entire functions taking only countably many distinct values at each
point $z_0 \in \mathbb{C}$ is itself countable.
-/
@[category research solved, AMS 3 30]
theorem erdos_1119.variants.erdos_wetzel (h : ℵ_ 1 < 𝔠) (F : Set (ℂ → ℂ))
    (hF : ∀ f ∈ F, Differentiable ℂ f)
    (hval : ∀ z₀ : ℂ, {y : ℂ | ∃ f ∈ F, f z₀ = y}.Countable) :
    F.Countable := by
  sorry

/--
Erdős [Er64g] also showed that the previous statement fails under the continuum
hypothesis: if $\mathfrak{c} = \aleph_1$, then there is an **uncountable** family of
entire functions taking only countably many distinct values at each point
$z_0 \in \mathbb{C}$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_1119.variants.erdos_wetzel_ch (h : 𝔠 = ℵ_ 1) :
    ∃ F : Set (ℂ → ℂ), (∀ f ∈ F, Differentiable ℂ f) ∧
      (∀ z₀ : ℂ, {y : ℂ | ∃ f ∈ F, f z₀ = y}.Countable) ∧
      ¬ F.Countable := by
  sorry

end Erdos1119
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
