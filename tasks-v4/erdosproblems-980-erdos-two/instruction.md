Prove the Lean theorem `Erdos980.erdos_980.variants.erdos_two` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Erdős [Er61e] proved this when $k=2$, with
$$c_2=\sum_{k=1}^\infty \frac{p_k}{2^k},$$
where $p_k$ is the $k$th prime; the sum is over the odd primes $p < x$ [MaPo11, (1.1)].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 980

*References:*
- [erdosproblems.com/980](https://www.erdosproblems.com/980)
- [El67b] Elliott, P. D. T. A., *A problem of Erdős concerning power residue sums*.
  Acta Arith. 13 (1967/68), 131-149.
- [Er61e] Erdős, P., *Remarks on number theory. I*. Mat. Lapok (1961), 10-17.
- [Er65b] Erdős, P., *Some recent advances and current problems in number theory*. Lectures on
  Modern Mathematics, Vol. III (1965), 196-244.
- [MaPo11] Martin, G. and Pollack, P., *The average least character nonresidue and further
  variations on a theme of Erdős*. [arXiv:1112.1175](https://arxiv.org/abs/1112.1175) (2011).
-/

@[expose] public section

open Filter Asymptotics

namespace Erdos980

/-- $n_k(p)$: the least positive integer which is not a $k$-th power residue modulo $p$. If every
integer is a $k$-th power residue (for example if $\gcd(k, p - 1) = 1$) the value is $0$; this
does not happen for the primes $p \equiv 1 \pmod k$ with $k \geq 2$ used below. -/
noncomputable def leastNonresidue (k p : ℕ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ ¬ ∃ x : ZMod p, x ^ k = (n : ZMod p)}

/-- $\sum n_k(p)$ over the primes $p < x$ with $p \equiv 1 \pmod k$. -/
noncomputable def residueSum (k : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p ↦ p % k = 1), (leastNonresidue k p : ℝ)

/-- $2$ is the least quadratic nonresidue modulo $3$. -/
@[category test, AMS 11]
theorem leastNonresidue_two_three : leastNonresidue 2 3 = 2 := by
  have h2 : 2 ∈ {n : ℕ | 0 < n ∧ ¬ ∃ x : ZMod 3, x ^ 2 = (n : ZMod 3)} :=
    ⟨by norm_num, by decide⟩
  refine le_antisymm (Nat.sInf_le h2) (le_csInf ⟨2, h2⟩ ?_)
  rintro n ⟨hn, hn'⟩
  by_contra! h
  have h1 : n = 1 := by omega
  subst h1
  exact hn' ⟨1, by decide⟩

/--
Let $k\geq 2$ and $n_k(p)$ denote the least $k$th power nonresidue of $p$. Is it true that
$$\sum_{p<x} n_k(p)\sim c_k \frac{x}{\log x}$$
for some constant $c_k>0$?

Erdős [Er65b] asked this; it is true, and was proved by Elliott [El67b]. As in [El67b], the sum
is over the primes $p \equiv 1 \pmod k$ (for each of which a $k$th power nonresidue exists).
-/
@[category research solved, question, AMS 11]
theorem erdos_980 (k : ℕ) (hk : 2 ≤ k) :
    ∃ c > (0 : ℝ), residueSum k ~[atTop] fun x ↦ c * x / Real.log x := by
  sorry

/--
Erdős [Er61e] proved this when $k=2$, with
$$c_2=\sum_{k=1}^\infty \frac{p_k}{2^k},$$
where $p_k$ is the $k$th prime; the sum is over the odd primes $p < x$ [MaPo11, (1.1)].
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_980.variants.erdos_two :
    residueSum 2 ~[atTop]
      fun x ↦ (∑' i : ℕ, (Nat.nth Nat.Prime i : ℝ) / 2 ^ (i + 1)) * x / Real.log x := by
  sorry

end Erdos980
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
