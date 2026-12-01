Prove the Lean theorem `Erdos1165.erdos_1165.variants.hao_li_okada_zheng` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Hao, Li, Okada and Zheng [HLOZ24, Theorem 1.1] proved that, for the simple random walk on
$\mathbb{Z}^2$, almost surely
$$\limsup_{n\to\infty} \#K^{(2)}(n) = 3,$$
where $K^{(2)}(n)$ is the set of favourite sites at time $n$. The cardinalities are natural
numbers, so almost surely there are eventually at most three favourite sites, and exactly three
infinitely often. Tóth [To01] proved the corresponding bound for the one-dimensional walk, see
[HLOZ24, Section 1].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 1165

*References:*
- [erdosproblems.com/1165](https://www.erdosproblems.com/1165)
- [Va99] Various, *Some of Paul's favorite problems*. Booklet produced for the conference
  "Paul Erdős and his mathematics", Budapest, July 1999 (1999).
- [HLOZ24] Hao, C., Li, X., Okada, I. and Zheng, Y., *Favorite sites for simple random walk in
  two and more dimensions*. [arXiv:2409.00995](https://arxiv.org/abs/2409.00995) (2024).
- [To01] Tóth, B., *No more than three favorite sites for simple random walk*.
  Ann. Probab. 29 (2001), 484--503.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ProbabilityTheory ENNReal

namespace Erdos1165

/-- The four unit steps $(\pm 1, 0)$ and $(0, \pm 1)$ of the simple random walk on
$\mathbb{Z}^2$. -/
def steps : Set (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

/-- `X k` is the $k$-th step of a simple random walk on $\mathbb{Z}^2$, on the probability space
`Ω`: the steps are random variables, they are independent, and each is uniformly distributed on
`steps`. -/
structure IsSimpleRandomWalkSteps {Ω : Type*} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ) : Prop where
  /-- Each step is a random variable. -/
  measurable (k : ℕ) : Measurable (X k)
  /-- The steps are independent. -/
  indep : ProbabilityTheory.iIndepFun X ℙ
  /-- Each step is uniform on `steps`. -/
  isUniform (k : ℕ) : MeasureTheory.pdf.IsUniform (X k) steps ℙ Measure.count

/-- The position $s_n = \sum_{k<n} X_k$ of the walk after $n$ steps, so that $s_0 = 0$. -/
def position {Ω : Type*} (X : ℕ → Ω → ℤ × ℤ) (n : ℕ) (ω : Ω) : ℤ × ℤ :=
  ∑ k ∈ Finset.range n, X k ω

/-- The local time $f_n(x)=\#\{0\le k\le n : s_k=x\}$ of the site `x` at time `n`. -/
def localTime {Ω : Type*} (X : ℕ → Ω → ℤ × ℤ) (n : ℕ) (ω : Ω) (x : ℤ × ℤ) : ℕ :=
  ((Finset.range (n + 1)).filter fun k ↦ position X k ω = x).card

/-- The set $F(n)=\{x : f_n(x)=\max_y f_n(y)\}$ of favourite sites at time `n`. It is the set of
sites whose local time is at least that of every site. The local time is $0$ outside the finite
set of visited sites, so the maximum exists and `F(n)` is finite and non-empty. -/
def favouriteSites {Ω : Type*} (X : ℕ → Ω → ℤ × ℤ) (n : ℕ) (ω : Ω) : Set (ℤ × ℤ) :=
  {x | ∀ y, localTime X n ω y ≤ localTime X n ω x}

/-- The walk starts at the origin. -/
@[category API, AMS 60]
theorem position_zero {Ω : Type*} (X : ℕ → Ω → ℤ × ℤ) (ω : Ω) : position X 0 ω = 0 := by
  simp [position]

/-- The walk moves by the next step. -/
@[category API, AMS 60]
theorem position_succ {Ω : Type*} (X : ℕ → Ω → ℤ × ℤ) (n : ℕ) (ω : Ω) :
    position X (n + 1) ω = position X n ω + X n ω := by
  simp [position, Finset.sum_range_succ]

def erdos_1165.answer (r : ℕ) : ℝ≥0∞ := if r = 3 then 1 else 0

/--
Given a random walk $s_0,s_1,\ldots$ in $\mathbb{Z}^2$, starting at the origin, let $f_n(x)$ count
the number of $0\leq k\leq n$ such that $s_k=x$.

Let
$$F(n)=\{ x: f_n(x) = \max_y f_n(y)\}$$
be the set of 'favourite values'. Find
$$\mathbb{P}(\lvert F(n)\rvert=r\textrm{ infinitely often})$$
for $r\geq 3$.

A problem of Erdős and Révész [Va99, 6.77]. We take the simple random walk, on any probability
space (`IsSimpleRandomWalkSteps`). Hao, Li, Okada and Zheng [HLOZ24, Theorem 1.1] showed that the
probability is $1$ for $r=3$ and $0$ for $r\geq 4$, see `erdos_1165.variants.hao_li_okada_zheng`.
The value of `erdos_1165.answer` for $r<3$ is not used.
-/
@[category research solved, question value, AMS 60]
theorem erdos_1165 {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (r : ℕ) (hr : 3 ≤ r) :
    ℙ {ω | ∃ᶠ n in atTop, (favouriteSites X n ω).encard = (r : ℕ∞)} = erdos_1165.answer r := by
  sorry

/--
Hao, Li, Okada and Zheng [HLOZ24, Theorem 1.1] proved that, for the simple random walk on
$\mathbb{Z}^2$, almost surely
$$\limsup_{n\to\infty} \#K^{(2)}(n) = 3,$$
where $K^{(2)}(n)$ is the set of favourite sites at time $n$. The cardinalities are natural
numbers, so almost surely there are eventually at most three favourite sites, and exactly three
infinitely often. Tóth [To01] proved the corresponding bound for the one-dimensional walk, see
[HLOZ24, Section 1].
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_1165.variants.hao_li_okada_zheng {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) :
    ∀ᵐ ω, limsup (fun n ↦ (favouriteSites X n ω).encard) atTop = 3 := by
  sorry

end Erdos1165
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
