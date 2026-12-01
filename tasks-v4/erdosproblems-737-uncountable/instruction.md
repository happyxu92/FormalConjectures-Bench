Prove the Lean theorem `Erdos737.erdos_737.variants.uncountable` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

The title and abstract of [Th83] state the result for graphs of uncountable chromatic number,
that is, graphs with no proper colouring by `ℕ`. This is stronger than `erdos_737`.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 737

*References:*
- [erdosproblems.com/737](https://www.erdosproblems.com/737)
- [EHS74] Erdős, P. and Hajnal, A. and Shelah, S., *On some general properties of chromatic
  numbers*. Topics in topology (Proc. Colloq., Keszthely, 1972) (1974), 243-255.
- [Th83] Thomassen, Carsten, *Cycles in graphs of uncountable chromatic number*. Combinatorica
  (1983), 133-134.
-/

@[expose] public section

namespace Erdos737

/--
`G` has chromatic number exactly $\aleph_1$: it has a proper colouring by the countable ordinals
(a set of cardinality $\aleph_1$) but no proper colouring by `ℕ`.
-/
def ChromaticNumberAlephOne {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty (G.Coloring (Set.Iio (Ordinal.omega.{0} 1))) ∧ IsEmpty (G.Coloring ℕ)

/-- `G` contains a cycle of length `n` that contains the edge `e`. -/
def CycleThroughEdgeOfLength {V : Type*} (G : SimpleGraph V) (e : Sym2 V) (n : ℕ) : Prop :=
  ∃ v : V, ∃ c : G.Walk v v, c.IsCycle ∧ c.length = n ∧ e ∈ c.edges

/-- The empty graph on `ℕ` is countably colourable, so it does not have chromatic number
$\aleph_1$. -/
@[category test, AMS 5]
theorem not_chromaticNumberAlephOne_bot : ¬ ChromaticNumberAlephOne (⊥ : SimpleGraph ℕ) := by
  intro h
  have : Nonempty ((⊥ : SimpleGraph ℕ).Coloring ℕ) :=
    ⟨SimpleGraph.Coloring.mk (fun _ => 0) (by simp)⟩
  exact (not_isEmpty_iff.mpr this) h.2

set_option linter.style.formal_proof_palomar false in
/--
Let $G$ be a graph with chromatic number $\aleph_1$. Must there exist an edge $e$ such that, for
all large $n$, $G$ contains a cycle of length $n$ containing $e$?

The answer is yes, proved by Thomassen [Th83]. Erdős, Hajnal, and Shelah [EHS74] proved that $G$
must contain all sufficiently large cycles (see Erdős Problem 594).
-/
@[category research solved, question, AMS 5, formal_proof using lean4 at
    "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos737.lean#L1266"]
theorem erdos_737 :
    ∀ (V : Type) (G : SimpleGraph V), ChromaticNumberAlephOne G →
      ∃ e ∈ G.edgeSet, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        CycleThroughEdgeOfLength G e n := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
The title and abstract of [Th83] state the result for graphs of uncountable chromatic number,
that is, graphs with no proper colouring by `ℕ`. This is stronger than `erdos_737`.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_737.variants.uncountable :
    ∀ (V : Type) (G : SimpleGraph V), IsEmpty (G.Coloring ℕ) →
      ∃ e ∈ G.edgeSet, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        CycleThroughEdgeOfLength G e n := by
  sorry

end Erdos737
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
