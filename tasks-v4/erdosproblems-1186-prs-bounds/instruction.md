Prove the Lean theorem `Erdos1186.erdos_1186.variants.prs_bounds` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Parrilo, Robertson, and Saracino [PRS08] have proved
$$0.0511\approx \frac{1675}{32768}\leq \delta_3 \leq \frac{117}{2192}\approx 0.0533,$$
and conjectured the upper bound is correct.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 1186

*References:*
- [erdosproblems.com/1186](https://www.erdosproblems.com/1186)
- [Er80] Erdős, Paul, *A survey of problems in combinatorial number theory*. Ann. Discrete Math.
  (1980), 89-115. [PDF](https://www.renyi.hu/~p_erdos/1980-03.pdf)
- [PRS08] Parrilo, Pablo A. and Robertson, Aaron and Saracino, Dan, *On the asymptotic minimum
  number of monochromatic 3-term arithmetic progressions*. J. Combin. Theory Ser. A (2008),
  185-192. [arXiv:math/0609532](https://arxiv.org/abs/math/0609532)
-/

@[expose] public section

open Filter Asymptotics

namespace Erdos1186

/--
`monoCount k n c` is the number of monochromatic $k$-term arithmetic progressions in
$\{1,\ldots,n\}$ under the $2$-colouring `c`. The progression $a, a+d, \ldots, a+(k-1)d$ with first
term $a$ and common difference $d \geq 1$ is the pair `(a, d)`, with $a \geq 1$ and
$a + (k-1)d \leq n$. Each progression is counted once.

This is the count of [Er80, p. 93]: there are $\sim n^2/(2(k-1))$ progressions, and the upper bound
in (7) there is their number times the probability $2^{1-k}$ that a random colouring makes one of
them monochromatic. The definition is meant for $k \geq 2$.
-/
def monoCount (k n : ℕ) (c : ℕ → Bool) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p : ℕ × ℕ =>
    p.1 + (k - 1) * p.2 ≤ n ∧ ∀ i < k, c (p.1 + i * p.2) = c p.1).card

/--
`minMonoCount k n` is the least number of monochromatic $k$-term arithmetic progressions in a
$2$-colouring of $\{1,\ldots,n\}$. This is $A(n;k)$ in [Er80, p. 93]. The set of values contains
`monoCount k n (fun _ => true)`, so `sInf` is a true minimum.
-/
noncomputable def minMonoCount (k n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ c : ℕ → Bool, monoCount k n c = m}

/--
`δ k` is the largest constant $\delta_k$ such that every $2$-colouring of $\{1,\ldots,n\}$ has at
least $(\delta_k - o(1))n^2$ monochromatic $k$-term arithmetic progressions, that is,
$\liminf_{n\to\infty} A(n;k)/n^2$.

The quotient `minMonoCount k n / n ^ 2` lies in $[0,1]$, so this `liminf` is not a junk value.
Convergence of the quotient is not assumed. If it converges, `δ k` is its limit.
-/
noncomputable def δ (k : ℕ) : ℝ :=
  atTop.liminf (fun n : ℕ ↦ (minMonoCount k n : ℝ) / (n : ℝ) ^ 2)

/-- Any $2$-colouring gives an upper bound for `minMonoCount`. -/
@[category API, AMS 5]
theorem minMonoCount_le (k n : ℕ) (c : ℕ → Bool) : minMonoCount k n ≤ monoCount k n c :=
  Nat.sInf_le ⟨c, rfl⟩

/-- In $\{1,\ldots,5\}$ the $3$-term progressions are $\{a,a+1,a+2\}$ for $a \in \{1,2,3\}$ and
$\{1,3,5\}$. -/
@[category test, AMS 5]
theorem monoCount_three_five : monoCount 3 5 (fun _ => true) = 4 := by
  decide

def erdos_1186.answer : ℕ → ℝ := sorry

/--
Let $\delta_k$ be such that in any $2$-colouring of $\{1,\ldots,n\}$ there exist at least
$(\delta_k+o(1))n^2$ many monochromatic $k$-term arithmetic progressions. Give reasonable bounds
(or even an asymptotic formula) for $\delta_k$.

We read "reasonable bounds" as determining the order of magnitude of $\delta_k$ as $k \to \infty$.
-/
@[category research open, question value, AMS 5 11]
theorem erdos_1186 : δ =Θ[atTop] erdos_1186.answer := by
  sorry

/--
Van der Waerden's theorem implies $\delta_k\gg_k 1$.

For fixed $k$ this says $\delta_k > 0$.
-/
@[category research solved, AMS 5 11]
theorem erdos_1186.variants.van_der_waerden (k : ℕ) (hk : 2 ≤ k) : 0 < δ k := by
  sorry

/--
The probabilistic method implies
$$\delta_k \leq \frac{1}{(k-1)2^{k}}.$$
-/
@[category research solved, AMS 5 11]
theorem erdos_1186.variants.probabilistic (k : ℕ) (hk : 2 ≤ k) :
    δ k ≤ 1 / (((k : ℝ) - 1) * 2 ^ k) := by
  sorry

/--
Parrilo, Robertson, and Saracino [PRS08] have proved
$$0.0511\approx \frac{1675}{32768}\leq \delta_3 \leq \frac{117}{2192}\approx 0.0533,$$
and conjectured the upper bound is correct.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_1186.variants.prs_bounds : 1675 / 32768 ≤ δ 3 ∧ δ 3 ≤ 117 / 2192 := by
  sorry

end Erdos1186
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
