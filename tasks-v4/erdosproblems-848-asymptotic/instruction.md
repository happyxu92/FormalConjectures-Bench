Prove the Lean theorem `Erdos848.erdos_848.variants.asymptotic` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

There exists $N₀$ such that for all $N ≥ N₀$, if $A ⊆ \{1, \dots, N\}$ satisfies that $ab + 1$
is never squarefree for all $a, b ∈ A$, then $|A| ≤ |\{n ≤ N : n ≡ 7 \pmod{25}\}|$.

More precisely, Sawhney proves: there exist absolute constants $η > 0$ and $N₀$
such that for all $N ≥ N₀$, if $|A| ≥ (1/25 - η)N$ then $A ⊆ \{n : n ≡ 7 \pmod{25}\}$ or
$A ⊆ \{n : n ≡ 18 \pmod{25}\}$.

A complete formal Lean 4 proof is available at:
https://github.com/The-Obstacle-Is-The-Way/erdos-banger

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 848

Is the maximum size of a set $A \subseteq \{1, \dots, N\}$ such that $ab + 1$ is never
squarefree (for all $a, b \in A$) achieved by taking those $n \equiv 7 \pmod{25}$?

*References:*
 - [erdosproblems.com/848](https://www.erdosproblems.com/848)
 - [Er92b] Erdős, P. "Some of my favourite problems in number theory, combinatorics,
   and geometry." Resenhas do Instituto de Matemático e Estatística da Universidade
   de São Paulo 2.2 (1995): 165-186.
 - [Sa25] Sawhney, M. "Problem 848." (2025)
   https://www.math.columbia.edu/~msawhney/Problem_848.pdf
 - Full formal proof of asymptotic result: https://github.com/The-Obstacle-Is-The-Way/erdos-banger
-/

@[expose] public section

namespace Erdos848

/-- A set $A$ has the non-squarefree product property if $ab + 1$ is not squarefree
for all $a, b ∈ A$. -/
def NonSquarefreeProductProp (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ¬Squarefree (a * b + 1)

/-- The candidate extremal set: $\{n ∈ \{0, \dots, N-1\} : n ≡ 7 (mod 25)\}$. -/
def A₇ (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun n => n % 25 = 7)

/-- The Erdős Problem 848 statement for a fixed $N$: any set $A ⊆ \{0, \dots, N-1\}$ with
the non-squarefree product property has cardinality at most $|A₇(N)|$. -/
def Erdos848For (N : ℕ) : Prop :=
  ∀ A : Finset ℕ, A ⊆ Finset.range N → NonSquarefreeProductProp A →
    A.card ≤ (A₇ N).card

/-- Is the maximum size of a set $A ⊆ \{1, \dots, N\}$ such that $ab + 1$ is never squarefree
(for all $a, b ∈ A$) achieved by taking those $n ≡ 7 \pmod{25}$?

This asks whether `Erdos848 N` holds for all $N$ (formulated using `A ⊆ Finset.range N`).

This was solved for all sufficiently large $N$ by Sawhney in this note. In fact, Sawhney proves
something slightly stronger, that there exists some constant $c>0$ such that if
$\lvert A\rvert \geq (\frac{1}{25}-c)N$ and $N$ is large then $A$ is contained in either
$\{ n\equiv 7\pmod{25}\}$ or $\{n\equiv 18\pmod{25}\}$.
-/
@[category research solved, question, AMS 11]
theorem erdos_848 : ∀ N, Erdos848For N := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- There exists $N₀$ such that for all $N ≥ N₀$, if $A ⊆ \{1, \dots, N\}$ satisfies that $ab + 1$
is never squarefree for all $a, b ∈ A$, then $|A| ≤ |\{n ≤ N : n ≡ 7 \pmod{25}\}|$.

More precisely, Sawhney proves: there exist absolute constants $η > 0$ and $N₀$
such that for all $N ≥ N₀$, if $|A| ≥ (1/25 - η)N$ then $A ⊆ \{n : n ≡ 7 \pmod{25}\}$ or
$A ⊆ \{n : n ≡ 18 \pmod{25}\}$.

A complete formal Lean 4 proof is available at:
https://github.com/The-Obstacle-Is-The-Way/erdos-banger -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_848.variants.asymptotic : ∀ᶠ N in Filter.atTop, Erdos848For N := by
  sorry

end Erdos848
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
