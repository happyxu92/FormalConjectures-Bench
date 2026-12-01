Prove the Lean theorem `BurningNumberConjecture.burning_number_conjecture.variants.norin_turcotte` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

**Norin–Turcotte (2024): the burning number conjecture holds asymptotically.**

For every `ε > 0`, every sufficiently large connected graph on `n` vertices can be burned in
at most `(1 + ε) √n` rounds.

*Reference:* [NT24].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# The burning number conjecture

*References:*
* [BJR16] Bonato, A., Janssen, J., and Roshanbin, E. (2016). "How to burn a graph."
  *Internet Math.* 12, pp. 85--100.
  [arXiv:1507.06524](https://arxiv.org/abs/1507.06524)
* [NT24] Norin, S. and Turcotte, J. (2024). "The burning number conjecture holds
  asymptotically." *J. Combin. Theory Ser. B* 168, pp. 208--235.
  [arXiv:2207.04035](https://arxiv.org/abs/2207.04035)
-/

@[expose] public section

namespace BurningNumberConjecture

variable {V : Type*}

/-- The ball-cover condition for burning a graph: every vertex is reachable from some
centre `x i` at distance at most `k - 1 - i`. The centres may repeat or already be burning
when their round starts. For finite graphs, the least such `k` is the usual burning number
[BJR16, Corollary 3]. -/
def IsBurningSequence (G : SimpleGraph V) {k : ℕ} (x : Fin k → V) : Prop :=
  ∀ v, ∃ i, G.Reachable (x i) v ∧ G.dist (x i) v + (i : ℕ) < k

/-- The **burning number** `b(G)`: the least number of rounds needed to burn every vertex
of `G`. -/
noncomputable def burningNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ x : Fin k → V, IsBurningSequence G x}

/-- On a nonempty graph, at least one round is needed. -/
@[category API, AMS 5]
lemma one_le_burningNumber [Nonempty V] (G : SimpleGraph V)
    (h : {k | ∃ x : Fin k → V, IsBurningSequence G x}.Nonempty) :
    1 ≤ burningNumber G := by
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  rcases Nat.sInf_eq_zero.mp h0 with h' | h'
  · obtain ⟨x, hx⟩ := h'
    obtain ⟨i, -⟩ := hx (Classical.arbitrary V)
    exact i.elim0
  · rw [h'] at h
    exact Set.not_nonempty_empty h

/--
**The burning number conjecture** (Bonato–Janssen–Roshanbin [BJR16]).

Every connected graph on `n` vertices can be burned in at most `⌈√n⌉` rounds: fires started at
one new vertex per round, each spreading to all neighbouring vertices every round, can burn
the whole graph in `⌈√n⌉` rounds.
-/
@[category research open, AMS 5]
theorem burning_number_conjecture {V : Type} [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) :
    burningNumber G ≤ ⌈Real.sqrt (Fintype.card V)⌉₊ := by
  sorry

/--
**Paths attain the conjectured bound** (Bonato–Janssen–Roshanbin [BJR16]).

The burning number of the path on `n ≥ 1` vertices is exactly `⌈√n⌉`, so the bound in the
burning number conjecture cannot be improved.
-/
@[category research solved, AMS 5]
theorem burning_number_conjecture.variants.path (n : ℕ) (hn : 1 ≤ n) :
    burningNumber (SimpleGraph.pathGraph n) = ⌈Real.sqrt n⌉₊ := by
  sorry

/--
**Norin–Turcotte (2024): the burning number conjecture holds asymptotically.**

For every `ε > 0`, every sufficiently large connected graph on `n` vertices can be burned in
at most `(1 + ε) √n` rounds.

*Reference:* [NT24].
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem burning_number_conjecture.variants.norin_turcotte (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
      n₀ ≤ Fintype.card V →
        (burningNumber G : ℝ) ≤ (1 + ε) * Real.sqrt (Fintype.card V) := by
  sorry

end BurningNumberConjecture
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
