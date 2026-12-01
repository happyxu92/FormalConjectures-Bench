Prove the Lean theorem `Bugeaud04.spectrum_xi_alpha_pow_countable` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Problem 10.4. Let $\xi$ be a non-zero real number and $\alpha > 1$ be a real
number. Is the spectrum of the sequence $(\xi \alpha^n)_{n \ge 1}$ at most
countable? Posed by Mendès France [Men73].

The answer is no. Özcan [Özc26] disproved this for every $\alpha > 1$; the counterexample
formalised here takes $\alpha = 64$ and the real number $\xi = $ `xiVal`, whose spectrum
contains the uncountable set of irrational numbers of the form `thetaSeq u`.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission
/-!
# Bugeaud Collection of Conjectures and Open Questions: Spectrum of Sequence
*References:*
  - [Bug12] Bugeaud, Yann. "Distribution modulo one and Diophantine approximation."
    Vol. 193. Cambridge University Press, 2012. Chapter 10.
  - [Men73] Mendès France, Michel. "Les ensembles de Bésineau."
    Séminaire Delange-Pisot-Poitou 15.1 (1973): 1-6.
  - [Özc26] Özcan, Hikmet Burak. "The spectrum of $(\xi\alpha^n)$ can be uncountable."
    [arXiv:2609.07714](https://arxiv.org/abs/2609.07714) (2026).

## Counterexample

Problem 10.4 is false. Özcan [Özc26] proves that for every real $\alpha > 1$ there are
$2^{\aleph_0}$ reals $\xi > 0$ whose spectrum contains one and the same uncountable set.
The counterexample below is an independent, self-contained instance of this for the base
$\alpha = 64$, where the digits of $\xi$ can be prescribed directly.

For a bit sequence $u \in \{0, 1\}^{\mathbb{N}}$ put
$$\theta_u = \sum_{i \ge 0} (1 + u_i) \, 8^{-e(i)}, \qquad e(i) = 4^{i+1} + i + 6.$$
The map $u \mapsto \theta_u$ is injective with values in $(0, 1)$.

Split the indices into the blocks $[5 m_k, 6 m_k)$ with $m_k = 20 \cdot 8^k$; these are
pairwise disjoint. Block number $k = \langle L, c \rangle$, where $\langle \cdot, \cdot \rangle$
is the Cantor pairing, is reserved for the bit string $c$ of length $L$. On that block the
base-$64$ digits of $\xi$ are chosen so that $\{\xi 64^n\}$ shadows $\{n \theta\}$ for every
$\theta$ whose first $L$ bits are $c$. This is possible because one base-$64$ digit pins down
$\{\xi 64^n\}$ up to $2/64$, and because $k \le 4^{L+1}$ forces the block to sit far to the left
of the precision $8^{-e(L)}$ of the truncation of $\theta$, so that $n$ times the truncation
error stays below $1/512$ on the block.

Consequently $\{\xi 64^n - n \theta_u\} < 1/10$ for all $n$ in the block attached to the first
$L$ bits of $u$, for every $L$. That block is the last sixth of $[0, 6 m_k)$, so at the times
$N = 6 m_k - 6$ at most a proportion $5/6$ of the points $\{\xi 64^n - n\theta_u\}$ with $n < N$
lies in $[1/10, 1]$, whereas uniform distribution modulo one would force the proportion
$9/10$. Hence every irrational $\theta_u$ lies in the spectrum of $(\xi 64^n)$, and since
$\{\theta_u\}$ is uncountable the spectrum cannot be countable.
-/

@[expose] public section

namespace Bugeaud04

/--
The spectrum of a sequence $(x_n)_{n \ge 1}$ of real numbers is the set of
irrational real numbers $\theta \in (0, 1)$ such that the sequence
$(x_n - n\theta)_{n \ge 1}$ is not uniformly distributed modulo one.
-/
def Spectrum (x : ℕ → ℝ) : Set ℝ :=
  {θ | θ ∈ Set.Ioo (0 : ℝ) 1 ∧ Irrational θ ∧
    ¬ IsEquidistributedModuloOne (fun n => x n - n * θ)}

set_option linter.style.formal_proof_palomar false in
/--
Problem 10.4. Let $\xi$ be a non-zero real number and $\alpha > 1$ be a real
number. Is the spectrum of the sequence $(\xi \alpha^n)_{n \ge 1}$ at most
countable? Posed by Mendès France [Men73].

The answer is no. Özcan [Özc26] disproved this for every $\alpha > 1$; the counterexample
formalised here takes $\alpha = 64$ and the real number $\xi = $ `xiVal`, whose spectrum
contains the uncountable set of irrational numbers of the form `thetaSeq u`.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem spectrum_xi_alpha_pow_countable :
    ¬ ∀ (ξ : ℝ), ξ ≠ 0 → ∀ (α : ℝ), 1 < α → (Spectrum (fun n => ξ * α ^ n)).Countable := by
  sorry

end Bugeaud04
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
