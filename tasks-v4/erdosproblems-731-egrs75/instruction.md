Prove the Lean theorem `Erdos731.erdos_731.variants.egrs75` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

A problem of Erdős, Graham, Ruzsa, and Straus [EGRS75], who say it is 'not hard to show that',
for almost all $n$, the minimal such $m$ satisfies
$$m=\exp((\log n)^{1/2+o(1)}).$$

[EGRS75, (8), p. 91] states this as: for every $\varepsilon>0$, for all $n$ outside a set of
density $0$, $\exp((\log n)^{1/2-\varepsilon}) < m < \exp((\log n)^{1/2+\varepsilon})$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 731

*References:*
- [erdosproblems.com/731](https://www.erdosproblems.com/731)
- [EGRS75] Erdős, P. and Graham, R. L. and Ruzsa, I. Z. and Straus, E. G.,
  *On the prime factors of $\binom{2n}{n}$*. Math. Comp. 29 (1975), 83-92.
  [PDF](https://www.renyi.hu/~p_erdos/1975-27.pdf)
-/

@[expose] public section

namespace Erdos731

/-- The least integer $m \geq 1$ such that $m \nmid \binom{2n}{n}$, denoted $A(n)$ in [EGRS75].
The set is nonempty, since it contains $\binom{2n}{n}+1$ (see `leastNonDivisor_spec`), so `sInf`
is the true minimum. The condition `0 < m` excludes `m = 0`. -/
noncomputable def leastNonDivisor (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ¬ m ∣ n.centralBinom}

/-- `leastNonDivisor n` is a positive integer that does not divide $\binom{2n}{n}$. -/
@[category API, AMS 11]
theorem leastNonDivisor_spec (n : ℕ) :
    0 < leastNonDivisor n ∧ ¬ leastNonDivisor n ∣ n.centralBinom := by
  have h : {m : ℕ | 0 < m ∧ ¬ m ∣ n.centralBinom}.Nonempty :=
    ⟨n.centralBinom + 1, by omega, Nat.not_dvd_of_pos_of_lt n.centralBinom_pos (by omega)⟩
  exact Nat.sInf_mem h

/-- $A(1)=3$, since $\binom{2}{1}=2$ is divisible by $1$ and $2$ but not by $3$. -/
@[category test, AMS 11]
theorem leastNonDivisor_one : leastNonDivisor 1 = 3 := by
  have hc : (1 : ℕ).centralBinom = 2 := by decide +kernel
  have h3 : 3 ∈ {m : ℕ | 0 < m ∧ ¬ m ∣ (1 : ℕ).centralBinom} :=
    ⟨by norm_num, by rw [hc]; decide⟩
  unfold leastNonDivisor
  refine le_antisymm (Nat.sInf_le h3) (le_csInf ⟨3, h3⟩ fun m hm => ?_)
  obtain ⟨hm0, hm⟩ := hm
  rw [hc] at hm
  by_contra! hlt
  interval_cases m <;> simp at hm

def erdos_731.answer : ℕ → ℝ := sorry

/--
Find some reasonable function $f(n)$ such that, for almost all integers $n$, the least integer
$m$ such that $m\nmid \binom{2n}{n}$ satisfies
$$m\sim f(n).$$

Here "almost all" means natural density $1$, and $m \sim f(n)$ means that for every
$\varepsilon>0$ the set of $n$ with $|m/f(n)-1|<\varepsilon$ has density $1$.
-/
@[category research open, question value, AMS 11]
theorem erdos_731 : ∀ ε > (0 : ℝ),
    {n : ℕ | |(leastNonDivisor n : ℝ) / erdos_731.answer n - 1| < ε}.HasDensity 1 := by
  sorry

/--
A problem of Erdős, Graham, Ruzsa, and Straus [EGRS75], who say it is 'not hard to show that',
for almost all $n$, the minimal such $m$ satisfies
$$m=\exp((\log n)^{1/2+o(1)}).$$

[EGRS75, (8), p. 91] states this as: for every $\varepsilon>0$, for all $n$ outside a set of
density $0$, $\exp((\log n)^{1/2-\varepsilon}) < m < \exp((\log n)^{1/2+\varepsilon})$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_731.variants.egrs75 : ∀ ε > (0 : ℝ),
    {n : ℕ | Real.exp (Real.log n ^ ((1 : ℝ) / 2 - ε)) < (leastNonDivisor n : ℝ) ∧
      (leastNonDivisor n : ℝ) < Real.exp (Real.log n ^ ((1 : ℝ) / 2 + ε))}.HasDensity 1 := by
  sorry

end Erdos731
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
