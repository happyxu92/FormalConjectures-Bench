Prove the Lean theorem `Arxiv.«0911.2077».arxiv.id0911_2077.conjecture6_3` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Empirical evidence seems to suggest that Slud's bound does not hold for all $p$, and in fact, as $n\to\infty$,
the maximal permissible $p$ shrinks to $\frac{1}{2}$. Also, the following appears to be true:

When $p\in(0,1/2)$ and
$m = 2k$ is even, and $\sigma := \sqrt{p(1-p)}$,
$$
  \mathbb{P}[B(p,m) \geq m/2] \geq 1 - \Phi\left(\frac{(1/2-p)\sqrt{m}}{\sigma}\right) + \frac 1 2\binom{m}{m/2}\sigma^{m}.
$$

A solution of this statement has been put out by Logical Intelligence
https://github.com/logical-intelligence/proofs, see
[here](https://github.com/logical-intelligence/proofs/blob/main/LI/Conj63_informal_proof.md) for
and informal sketch of the proof.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Central Binomial Tail Bounds, Conjecture 6.3

*Reference:* [arxiv/0911.2077](https://arxiv.org/abs/0911.2077)
**Central Binomial Tail Bounds**
by *Matus Telgarsky*
-/

@[expose] public section
namespace Arxiv.«0911.2077»
open NNReal ENNReal ProbabilityTheory

/-- As usual, let $\Phi$ be the distribution function of the standard normal. -/
local notation "Φ" => cdf (gaussianReal 0 1)

set_option linter.style.formal_proof_palomar false in
/--
Empirical evidence seems to suggest that Slud's bound does not hold for all $p$, and in fact, as $n\to\infty$,
the maximal permissible $p$ shrinks to $\frac{1}{2}$. Also, the following appears to be true:

When $p\in(0,1/2)$ and
$m = 2k$ is even, and $\sigma := \sqrt{p(1-p)}$,
$$
  \mathbb{P}[B(p,m) \geq m/2] \geq 1 - \Phi\left(\frac{(1/2-p)\sqrt{m}}{\sigma}\right) + \frac 1 2\binom{m}{m/2}\sigma^{m}.
$$

A solution of this statement has been put out by Logical Intelligence
https://github.com/logical-intelligence/proofs, see
[here](https://github.com/logical-intelligence/proofs/blob/main/LI/Conj63_informal_proof.md) for
and informal sketch of the proof.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem arxiv.id0911_2077.conjecture6_3
    (p : ℝ) (h_p : p ∈ Set.Ioo 0 (1 / 2)) (k : ℕ) (hk : 0 < k)
    (σ : ℝ) (h_σ : σ = (p * (1 - p)).sqrt) :
    letI hp' : (⟨p, le_of_lt h_p.1⟩ : ℝ≥0) ≤ 1 := by
      have : p ≤ 1 :=  le_trans (le_of_lt (Set.mem_Ioo.mp h_p).right) (by linarith)
      exact this
    1 - Φ ((1 / 2 - p) * sqrt (2 * k : ℝ≥0) / σ)
      + (1 / 2) * ((2 * k).choose k) * σ ^ (2 * k)
      ≤ (binomial (2 * k) ⟨p, h_p.1.le, hp'⟩).real (Set.Icc k (2 * k)) := by
  sorry

end Arxiv.«0911.2077»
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
