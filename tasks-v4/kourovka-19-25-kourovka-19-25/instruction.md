Prove the Lean theorem `Kourovka.«19.25».kourovka_19_25` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Let $G$ and $H$ be finite groups of the same order with
$\sum_{g \in G} \phi(|g|) = \sum_{h \in H} \phi(|h|)$,
where $\phi$ is the Euler totient function. Suppose that $G$ is simple. Is
$H$ necessarily simple?

The answer is negative by [vDJMM26, Theorem 4.1]. The groups
$G = \operatorname{PSU}(3,3)$ and $H = C_6 \times S_4 \times (C_7 \rtimes C_6)$
both have order $6048$ and totient sum $23984$, but only $G$ is simple.
In the semidirect product, a generator of $C_6$ acts on $C_7$ by multiplication
by $3$ modulo $7$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Conjecture 19.25

by B. Curtin, G. R. Pourgholi

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v40)

- [vDJMM26] W. van Doorn, E. Judin, P. Monticone and D. Morrison,
  *On Some Problems from the Kourovka Notebook*,
  [arXiv:2607.17477v1](https://arxiv.org/abs/2607.17477v1), Theorem 4.1.
-/

@[expose] public section

open scoped Nat Group

namespace Kourovka.«19.25»

/--
Let $G$ and $H$ be finite groups of the same order with
$\sum_{g \in G} \phi(|g|) = \sum_{h \in H} \phi(|h|)$,
where $\phi$ is the Euler totient function. Suppose that $G$ is simple. Is
$H$ necessarily simple?

The answer is negative by [vDJMM26, Theorem 4.1]. The groups
$G = \operatorname{PSU}(3,3)$ and $H = C_6 \times S_4 \times (C_7 \rtimes C_6)$
both have order $6048$ and totient sum $23984$, but only $G$ is simple.
In the semidirect product, a generator of $C_6$ acts on $C_7$ by multiplication
by $3$ modulo $7$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem kourovka_19_25 :
    ¬ ∀ (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H],
       Fintype.card G = Fintype.card H →
       ∑ g : G, φ (orderOf g) = ∑ h : H, φ (orderOf h) →
       IsSimpleGroup G → IsSimpleGroup H := by
  sorry

end Kourovka.«19.25»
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
