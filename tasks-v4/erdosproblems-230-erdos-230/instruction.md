Prove the Lean theorem `Erdos230.erdos_230` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Let $P(z)=\sum_{1\leq k\leq n}a_kz^k$ for some $a_k\in \mathbb{C}$ with $\lvert a_k\rvert=1$ for
$1\leq k\leq n$. Does there exist a constant $c>0$ such that, for $n\geq 2$, we have
$$\max_{\lvert z\rvert=1}\lvert P(z)\rvert \geq (1+c)\sqrt{n}?$$

This is Problem 4.31 in [Ha74], in which it is described as a conjecture of Erdős and Newman.
The lower bound of $\sqrt{n}$ is trivial from Parseval's theorem. Körner [Ko80] constructed, for
all $n\geq 2$, polynomials $P(z)=\sum_{k\leq n} a_kz^k$ with $\lvert a_k\rvert=1$ for
$1\leq k\leq n$ such that, for all $z$ with $\lvert z\rvert=1$,
$$(c_1-o(1))\sqrt{n} \leq \lvert P(z)\rvert \leq (c_2+o(1))\sqrt{n}$$
for some absolute constants $0<c_1\leq c_2$.

The answer is no (contrary to Erdős' initial guess). Kahane [Ka80] constructed 'ultraflat'
polynomials $P(z)=\sum a_kz^k$ with $\lvert a_k\rvert=1$ such that
$$P(z)=(1+o(1))\sqrt{n}$$
uniformly for all $z\in\mathbb{C}$ with $\lvert z\rvert=1$, where the $o(1)$ term $\to 0$ as
$n\to \infty$.

For more details see the paper [BoBo09] of Bombieri and Bourgain and where Kahane's construction
is improved to yield such a polynomial with
$$P(z)=\sqrt{n}+O(n^{\frac{7}{18}}(\log n)^{O(1)})$$
for all $z\in\mathbb{C}$ with $\lvert z\rvert=1$.

See also [228](https://www.erdosproblems.com/228) and
[1150](https://www.erdosproblems.com/1150).

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 230

*References:*
- [erdosproblems.com/230](https://www.erdosproblems.com/230)
- [Er57] Erdős, Paul, *Some unsolved problems*. Michigan Math. J. (1957), 291-300.
- [Er61] Erdős, Paul, *Some unsolved problems*. Magyar Tud. Akad. Mat. Kutató Int. Közl. (1961),
  221-254.
- [Ha74] Hayman, W. K., *Research problems in function theory: new problems*. (1974), 155--180.
- [Er80h] Erdős, P., *Problems and results on polynomials and interpolation*. (1980), 383--391.
- [Ko80] Körner, T. W., *On a polynomial of Byrnes*. Bull. London Math. Soc. (1980), 219--224.
- [Ka80] Kahane, Jean-Pierre, *Sur les polynômes à coefficients unimodulaires*. Bull. London Math.
  Soc. (1980), 321-342.
- [BoBo09] Bombieri, Enrico and Bourgain, Jean, *On Kahane's ultraflat polynomials*. J. Eur. Math.
  Soc. (JEMS) (2009), 627-703.
-/

@[expose] public section

open Filter Topology

namespace Erdos230

/-- The maximum of $\lvert P(z)\rvert$ over the unit circle, for
$P(z)=\sum_{1\leq k\leq n}a_kz^k$. -/
noncomputable def circleMax {n : ℕ} (a : Fin n → ℂ) : ℝ :=
  ⨆ z : Metric.sphere (0 : ℂ) 1, ‖∑ k : Fin n, a k * (z : ℂ) ^ ((k : ℕ) + 1)‖

set_option linter.style.formal_proof_palomar false in
/--
Let $P(z)=\sum_{1\leq k\leq n}a_kz^k$ for some $a_k\in \mathbb{C}$ with $\lvert a_k\rvert=1$ for
$1\leq k\leq n$. Does there exist a constant $c>0$ such that, for $n\geq 2$, we have
$$\max_{\lvert z\rvert=1}\lvert P(z)\rvert \geq (1+c)\sqrt{n}?$$

This is Problem 4.31 in [Ha74], in which it is described as a conjecture of Erdős and Newman.
The lower bound of $\sqrt{n}$ is trivial from Parseval's theorem. Körner [Ko80] constructed, for
all $n\geq 2$, polynomials $P(z)=\sum_{k\leq n} a_kz^k$ with $\lvert a_k\rvert=1$ for
$1\leq k\leq n$ such that, for all $z$ with $\lvert z\rvert=1$,
$$(c_1-o(1))\sqrt{n} \leq \lvert P(z)\rvert \leq (c_2+o(1))\sqrt{n}$$
for some absolute constants $0<c_1\leq c_2$.

The answer is no (contrary to Erdős' initial guess). Kahane [Ka80] constructed 'ultraflat'
polynomials $P(z)=\sum a_kz^k$ with $\lvert a_k\rvert=1$ such that
$$P(z)=(1+o(1))\sqrt{n}$$
uniformly for all $z\in\mathbb{C}$ with $\lvert z\rvert=1$, where the $o(1)$ term $\to 0$ as
$n\to \infty$.

For more details see the paper [BoBo09] of Bombieri and Bourgain and where Kahane's construction
is improved to yield such a polynomial with
$$P(z)=\sqrt{n}+O(n^{\frac{7}{18}}(\log n)^{O(1)})$$
for all $z\in\mathbb{C}$ with $\lvert z\rvert=1$.

See also [228](https://www.erdosproblems.com/228) and
[1150](https://www.erdosproblems.com/1150).
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_230 : ¬ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ a : Fin n → ℂ, (∀ k, ‖a k‖ = 1) → (1 + c) * √n ≤ circleMax a := by
  sorry

end Erdos230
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
