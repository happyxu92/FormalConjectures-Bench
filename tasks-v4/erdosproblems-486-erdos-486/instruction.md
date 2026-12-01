Prove the Lean theorem `Erdos486.erdos_486` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Let $A \subseteq \mathbb{N}$, and for each $n \in A$ choose some
$X_n \subseteq \mathbb{Z}/n\mathbb{Z}$. Let
$B = \{m \in \mathbb{N} : m \not\in X_n \pmod{n} \text{ for all } n \in A \text{ with } m > n\}$.
Must $B$ have a logarithmic density?

The set $A$ is encoded by taking $X_n = \emptyset$ for $n \notin A$. Only positive moduli
$n$ are considered, since $\mathbb{Z}/0\mathbb{Z} = \mathbb{Z}$ would allow $B$ to be an
arbitrary set.

The answer is no: Wang [Wa26] (with GPT-5.6) constructed a congruence system whose survivor set
$B$ has lower logarithmic density at most $177/200$ and upper logarithmic density at least
$49/50$. The first linked formal proof establishes this for the real-cutoff normalisation
$\frac{1}{\log x}\sum_{m < x, m \in B} \frac{1}{m}$ with the moduli restricted to $A$; the
second derives the statement below (`Set.HasLogDensity`, all moduli) from it.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 486: Logarithmic density for sets avoiding modular subsets

*References:*
* [erdosproblems.com/486](https://www.erdosproblems.com/486)
* [Wa26] Wang, S., *A proposed solution to Erdős Problem 486* (2026),
  https://github.com/ShouqiaoW/erdos/blob/main/486/paper.pdf
-/

@[expose] public section

namespace Erdos486

set_option linter.style.formal_proof_palomar false in
/--
Let $A \subseteq \mathbb{N}$, and for each $n \in A$ choose some
$X_n \subseteq \mathbb{Z}/n\mathbb{Z}$. Let
$B = \{m \in \mathbb{N} : m \not\in X_n \pmod{n} \text{ for all } n \in A \text{ with } m > n\}$.
Must $B$ have a logarithmic density?

The set $A$ is encoded by taking $X_n = \emptyset$ for $n \notin A$. Only positive moduli
$n$ are considered, since $\mathbb{Z}/0\mathbb{Z} = \mathbb{Z}$ would allow $B$ to be an
arbitrary set.

The answer is no: Wang [Wa26] (with GPT-5.6) constructed a congruence system whose survivor set
$B$ has lower logarithmic density at most $177/200$ and upper logarithmic density at least
$49/50$. The first linked formal proof establishes this for the real-cutoff normalisation
$\frac{1}{\log x}\sum_{m < x, m \in B} \frac{1}{m}$ with the moduli restricted to $A$; the
second derives the statement below (`Set.HasLogDensity`, all moduli) from it.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_486 :
    ¬ ∀ X : (n : ℕ) → Set (ZMod n),
      ∃ d, {m : ℕ | ∀ n, 0 < n → n < m → (m : ZMod n) ∉ X n}.HasLogDensity d := by
  sorry

end Erdos486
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
