Prove the Lean theorem `Erdos402.erdos_402.variants.szegedy_zaharescu_weak` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Proved for all sufficiently large sets (including the sharper version which
characterises the case of equality) independently by Szegedy [Sz86] and
Zaharescu [Za87]. The following is taken from [Sz86].

There exists an effectively computable $n_0$ with the following properties:
(i) if $n \ge n_0$ and $a_1, a_2, \dots, a_n$ are distinct natural numbers then
$\max_{i, j} \frac{a_i}{(a_i, a_j)} \ge n$.
(ii) If equality holds then the system $\{a_1, a_2, \dots, a_n\}$ is either of the
type $\{k, 2k, \dots, nk\}$ or of the type
$\left\{\frac{k}{1}, \frac{k}{2}, \dots, \frac{k}{n}\right\}$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 402

*Reference:* [erdosproblems.com/402](https://www.erdosproblems.com/402)
-/

@[expose] public section

open Filter

namespace Erdos402

/-- Prove that, for any finite set $A\subset\mathbb{N}$, there exist $a, b\in A$ such
that
$$
  \gcd(a, b)\leq a/|A|.
$$ -/
@[category research solved, AMS 11]
theorem erdos_402 (A : Finset ℕ) (h₁ : 0 ∉ A) (h₂ : A.Nonempty) : ∃ᵉ (a ∈ A) (b ∈ A),
    a.gcd b ≤ (a / A.card : ℚ) := by
  sorry

/-- A conjecture of Graham [Gr70], who also conjectured that (assuming $A$ itself
has no common divisor) the only cases where equality is achieved are when
$A = \{1, \dots, n\}$ or $A = \{L/1, \dots, L/n\}$ (where $L = \operatorname{lcm}(1, \dots, n)$) or
$A = \{2, 3, 4, 6\}$.
Note: The source [BaSo96] mentioned on the Erdős page makes it clear what
quantifiers to use for "where equality is achieved". See Theorem 1.1 there.

TODO(firsching): Consider if we should have the other direction here as well or
an iff statement.
-/
@[category research solved, AMS 11]
theorem erdos_402.variants.equality (A : Finset ℕ) (h₁ : 0 ∉ A) (h₂ : A.Nonempty)
    (h₃ : A.gcd id = 1)
    (h : ∀ᵉ (a ∈ A) (b ∈ A), (a / A.card : ℚ) ≤ a.gcd b) :
    A = Finset.Icc 1 A.card ∨
    A = (Finset.Icc 1 A.card).image ((Finset.Icc 1 A.card).lcm id / ·) ∨
    A = {2, 3, 4, 6} := by
  sorry

/-- Proved for all sufficiently large sets (including the sharper version which
characterises the case of equality) independently by Szegedy [Sz86] and
Zaharescu [Za87]. The following is taken from [Sz86].

There exists an effectively computable $n_0$ with the following properties:
(i) if $n \ge n_0$ and $a_1, a_2, \dots, a_n$ are distinct natural numbers then
$\max_{i, j} \frac{a_i}{(a_i, a_j)} \ge n$.
(ii) If equality holds then the system $\{a_1, a_2, \dots, a_n\}$ is either of the
type $\{k, 2k, \dots, nk\}$ or of the type
$\left\{\frac{k}{1}, \frac{k}{2}, \dots, \frac{k}{n}\right\}$. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_402.variants.szegedy_zaharescu_weak : ∀ᶠ n in atTop,
    ∀ (A : Finset ℕ), A.card = n → 0 ∉ A →
      (n ≤ (A ×ˢ A).sup (fun x => x.1 / x.1.gcd x.2)) ∧
      (n = (A ×ˢ A).sup (fun x => x.1 / x.1.gcd x.2) ↔
        ∃ k > 0, A = (Finset.Icc 1 n).image (k * ·) ∨
          A = (Finset.Icc 1 n).image (k * (Finset.Icc 1 n).lcm id / ·)) := by
  sorry

end Erdos402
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
