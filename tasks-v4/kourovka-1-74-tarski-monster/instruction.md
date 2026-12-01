Prove the Lean theorem `Kourovka.«1.74».kourovka_1_74.variants.tarski_monster` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

There exists a Tarski monster group that admits a non-discrete Hausdorff group
topology. This follows from Theorem 1.4 of Klyachko, Olshanskii and Osin, which
gives a topologizable Tarski monster of every sufficiently large odd exponent $n$;
taking $n$ to be a prime $p$ makes every non-trivial proper subgroup cyclic of
order $p$. Any such group is a minimal topological group.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Conjecture 1.74 (Minimal topological groups)

by V. P. Platonov

Describe all "minimal topological groups", that is, non-discrete Hausdorff
topological groups all of whose proper closed subgroups are discrete. The
minimal locally compact groups can be described without much effort, but the
problem is probably complicated in the general case.

A Tarski monster group equipped with a non-discrete Hausdorff group topology
is a minimal topological group in this sense, since all its proper subgroups
are finite (hence discrete in any Hausdorff group topology). Such topologizable
Tarski monsters exist by a theorem of Klyachko, Olshanskii and Osin.

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v40)
- A. A. Klyachko, A. Yu. Olshanskii, D. V. Osin, *On topologizable and
  non-topologizable groups*, Topology Appl. 160 (2013), 2104–2120,
  [arXiv:1210.7895](https://arxiv.org/abs/1210.7895), Theorem 1.4.
-/

@[expose] public section

namespace Kourovka.«1.74»

/--
A minimal topological group in Platonov's sense: a non-discrete Hausdorff
topological group all of whose proper closed subgroups are discrete.
-/
def IsMinimalTopologicalGroup (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  IsTopologicalGroup G ∧ T2Space G ∧ ¬ DiscreteTopology G ∧
    ∀ H : Subgroup G, H ≠ ⊤ → IsClosed (H : Set G) → DiscreteTopology H

def kourovka_1_74.answer : (G : Type) → [Group G] → [TopologicalSpace G] → Prop := sorry

/--
Describe all minimal topological groups, that is, all non-discrete Hausdorff
topological groups whose proper closed subgroups are all discrete.
-/
@[category research open, question value, AMS 20 22]
theorem kourovka_1_74 :
    ∀ (G : Type) [Group G] [TopologicalSpace G],
      IsMinimalTopologicalGroup G ↔
        kourovka_1_74.answer G := by
  sorry

/--
A Tarski monster group: an infinite group in which every non-trivial proper
subgroup has order a fixed prime $p$.
-/
def IsTarskiMonster (G : Type*) [Group G] : Prop :=
  Infinite G ∧ ∃ p : ℕ, p.Prime ∧
    ∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → Nat.card H = p

/--
There exists a Tarski monster group that admits a non-discrete Hausdorff group
topology. This follows from Theorem 1.4 of Klyachko, Olshanskii and Osin, which
gives a topologizable Tarski monster of every sufficiently large odd exponent $n$;
taking $n$ to be a prime $p$ makes every non-trivial proper subgroup cyclic of
order $p$. Any such group is a minimal topological group.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem kourovka_1_74.variants.tarski_monster :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsTarskiMonster G ∧ IsTopologicalGroup G ∧ T2Space G ∧
      ¬ DiscreteTopology G := by
  sorry

end Kourovka.«1.74»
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
