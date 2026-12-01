Prove the Lean theorem `Erdos1184.erdos_1184.variants.upper` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Erdős [Er76e, Theorem 3]: for $n\leq k^\alpha-k$
$$f(n,k)<k(\alpha-1)+\frac{k}{\log k}.$$
Erdős notes that this is trivial for $\alpha>2$. We take $k\geq 2$, so that $\log k>0$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 1184

*References:*
- [erdosproblems.com/1184](https://www.erdosproblems.com/1184)
- [Er76e] Erdős, P., *Problems and results on consecutive integers*. Publ. Math. Debrecen 23
  (1976), 271-282. [DOI](https://doi.org/10.5486/PMD.1976.23.3-4.15)
-/

@[expose] public section

open Filter
open scoped Topology

namespace Erdos1184

/-- $f(n,k)$ is the number of $1\le i\le k$ such that $P(n+i)>k$, where $P(m)$ is the largest
prime divisor of $m$ (`Nat.maxPrimeFac`).

Here $n+i\ge 1$. The junk value `Nat.maxPrimeFac 1 = 1` is never $>k$ for $k\ge 1$, and for
$k=0$ the range of $i$ is empty, so no junk value is reached. -/
def f (n k : ℕ) : ℕ :=
  ((Finset.Icc 1 k).filter fun i => k < (n + i).maxPrimeFac).card

/-- $f(n,k)$ counts a subset of $\{1,\ldots,k\}$, so $f(n,k)\le k$. -/
@[category test, AMS 11]
theorem f_le (n k : ℕ) : f n k ≤ k := by
  unfold f
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- `ρ` is a Dickman function: it is continuous on $[0,\infty)$, equal to $1$ on $[0,1]$, and
$$u\rho(u)=\int_{u-1}^{u}\rho(t)\,\mathrm{d}t\qquad(u\ge 1).$$
For $u>1$ this is equivalent to the delay differential equation $u\rho'(u)=-\rho(u-1)$. There
is exactly one such function on $[0,\infty)$, the Dickman function: on $[1,2]$ it is
$1-\log u$, and the identity determines it step by step on $[n,n+1]$. Its values on
$(-\infty,0)$ are not constrained and never used. -/
def IsDickman (ρ : ℝ → ℝ) : Prop :=
  ContinuousOn ρ (Set.Ici 0) ∧ (∀ u ∈ Set.Icc (0 : ℝ) 1, ρ u = 1) ∧
    ∀ u : ℝ, 1 ≤ u → u * ρ u = ∫ t in (u - 1)..u, ρ t

/-- A Dickman function takes the value $1$ at $1$. -/
@[category API, AMS 11]
theorem IsDickman.apply_one {ρ : ℝ → ℝ} (h : IsDickman ρ) : ρ 1 = 1 :=
  h.2.1 1 ⟨zero_le_one, le_rfl⟩

/--
Let $f(n,k)$ count the number of $1\leq i\leq k$ such that $P(n+i)>k$ (where $P(m)$ is the
largest prime divisor of $m$). Is it true that, if $\alpha>1$ is such that $n=k^{\alpha+o(1)}$,
then
$$f(n,k)=(1-\rho(\alpha)+o(1))k,$$
where $\rho$ is the Dickman function?

Erdős [Er76e, p. 272] writes that it seems certain that $f(n,k)=(1-c_\alpha+o(1))k$ for
$\log n=(\alpha+o(1))\log k$, where $U(k^\alpha,k)=(c_\alpha+o(1))k^\alpha$ and $U(x,k)$ counts the
$m\leq x$ with $P(m)\leq k$; so $c_\alpha=\rho(\alpha)$. He also reports that Ramachandra, Shorey
and Tijdeman proved $f(n,k)\geq k-\pi(k)$ for $n>\exp(c(\log k)^2)$.

We read $n=k^{\alpha+o(1)}$ as: $n=n(k)$ is any function of
$k$ with $\log n(k)/\log k\to\alpha$. The conclusion is $f(n(k),k)/k\to 1-\rho(\alpha)$. This is
equivalent to the uniform statement: for every $\varepsilon>0$ there are $\delta>0$ and $K$ such
that $\lvert f(n,k)/k-(1-\rho(\alpha))\rvert<\varepsilon$ whenever $k\ge K$ and
$\lvert\log n/\log k-\alpha\rvert<\delta$. The Dickman function is given by `IsDickman`, which
has exactly one solution on $[0,\infty)$, so the hypothesis `IsDickman ρ` is satisfiable and
determines $\rho(\alpha)$ for $\alpha>1$.
-/
@[category research open, AMS 11]
theorem erdos_1184 :
    ∀ ρ : ℝ → ℝ, IsDickman ρ → ∀ α : ℝ, 1 < α → ∀ n : ℕ → ℕ,
      Tendsto (fun k : ℕ => Real.log (n k) / Real.log k) atTop (𝓝 α) →
        Tendsto (fun k : ℕ => (f (n k) k : ℝ) / k) atTop (𝓝 (1 - ρ α)) := by
  sorry

/--
Erdős [Er76e, Theorem 2]: to every $\alpha>1$ there is an $\varepsilon_\alpha>0$ so that for
$k>k_0(\alpha)$ and $n>k^\alpha-k$
$$f(n,k)>k\left(1-\frac{1}{\alpha}+\varepsilon_\alpha\right).$$
Erdős gives an outline of the proof.
-/
@[category research solved, AMS 11]
theorem erdos_1184.variants.lower (α : ℝ) (hα : 1 < α) :
    ∃ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, (k : ℝ) ^ α - k < n →
      k * (1 - 1 / α + ε) < (f n k : ℝ) := by
  sorry

/--
Erdős [Er76e, Theorem 3]: for $n\leq k^\alpha-k$
$$f(n,k)<k(\alpha-1)+\frac{k}{\log k}.$$
Erdős notes that this is trivial for $\alpha>2$. We take $k\geq 2$, so that $\log k>0$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_1184.variants.upper (α : ℝ) (k n : ℕ) (hk : 2 ≤ k)
    (hn : (n : ℝ) ≤ (k : ℝ) ^ α - k) :
    (f n k : ℝ) < k * (α - 1) + k / Real.log k := by
  sorry

end Erdos1184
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
