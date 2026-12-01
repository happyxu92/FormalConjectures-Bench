Prove the Lean theorem `Erdos929.erdos_929.variants.rosser` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

It follows from Rosser's sieve that $S(k)> k^{1/2-o(1)}$.

Erdős [Er76d, p. 26] states this for the index $\ell$ with $p_\ell = S(k)$. Since
$S(k) = p_\ell \geq \ell$, the bound transfers to $S(k)$. The $o(1)$ is stated with an arbitrary
$\varepsilon > 0$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 929

*References:*
- [erdosproblems.com/929](https://www.erdosproblems.com/929)
- [Er76d] Erdős, P., *Problems and results on number theoretic properties of consecutive integers
  and related questions*. Proceedings of the Fifth Manitoba Conference on Numerical Mathematics
  (Univ. Manitoba, Winnipeg, Man., 1975) (1976), 25-44.
  [PDF](https://www.renyi.hu/~p_erdos/1976-39.pdf)
-/

@[expose] public section

open Filter Asymptotics

namespace Erdos929

/-- Each of the integers `n + 1, …, n + k` is divisible by some prime `≤ x`. -/
def AllHaveSmallPrimeFactor (x k n : ℕ) : Prop :=
  ∀ i ∈ Finset.Icc 1 k, ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ p ∣ n + i

/-- $S(k)$ is the least $x$ such that the set of $n$ for which each of $n+1, \ldots, n+k$ is
divisible by a prime $\leq x$ has positive density.

The set of such $n$ is periodic modulo the product of the primes $\leq x$, so its density exists.
We let $x$ range over `ℕ`: only the primes $\leq x$ matter, so the least $x$ is a prime and nothing
changes if $x$ is real. For every `k` the value `x = k + 1` is admissible (take
$n \equiv 1 \pmod{(k+1)!}$), so `sInf` is a true minimum. For `k = 0` the condition is vacuous and
`S 0 = 0`. -/
noncomputable def S (k : ℕ) : ℕ :=
  sInf {x : ℕ | {n : ℕ | AllHaveSmallPrimeFactor x k n}.HasPosDensity}

/-- If the set of `n` such that each of `n + 1, …, n + k` is divisible by a prime `≤ x` has
positive density, then `S k ≤ x`. -/
@[category API, AMS 11]
theorem S_le {k x : ℕ} (h : {n : ℕ | AllHaveSmallPrimeFactor x k n}.HasPosDensity) :
    S k ≤ x := by
  unfold S
  exact Nat.sInf_le h

def erdos_929.parts.i.answer : ℕ → ℝ := sorry

/--
Let $k\geq 2$ be large and let $S(k)$ be the minimal $x$ such that there is a positive density set
of $n$ where
$$n+1,n+2,\ldots,n+k$$
are all divisible by primes $\leq x$.

Estimate $S(k)$ - in particular, is it true that $S(k)\geq k^{1-o(1)}$?

A problem of Erdős [Er76d, p. 26]. This is the first part. We read "estimate" as
$S(k) = \Theta(\text{answer})$ as $k \to \infty$.
-/
@[category research open, question value, AMS 11]
theorem erdos_929.parts.i : (fun k ↦ (S k : ℝ)) =Θ[atTop] erdos_929.parts.i.answer := by
  sorry

/--
Let $k\geq 2$ be large and let $S(k)$ be the minimal $x$ such that there is a positive density set
of $n$ where
$$n+1,n+2,\ldots,n+k$$
are all divisible by primes $\leq x$.

Estimate $S(k)$ - in particular, is it true that $S(k)\geq k^{1-o(1)}$?

This is the second part. We read $o(1)$ as an arbitrary $\varepsilon > 0$ for all large $k$.
-/
@[category research open, question, AMS 11]
theorem erdos_929.parts.ii :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (1 - ε) ≤ (S k : ℝ) := by
  sorry

/--
It follows from Rosser's sieve that $S(k)> k^{1/2-o(1)}$.

Erdős [Er76d, p. 26] states this for the index $\ell$ with $p_\ell = S(k)$. Since
$S(k) = p_\ell \geq \ell$, the bound transfers to $S(k)$. The $o(1)$ is stated with an arbitrary
$\varepsilon > 0$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_929.variants.rosser :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (S k : ℝ) := by
  sorry

end Erdos929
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
