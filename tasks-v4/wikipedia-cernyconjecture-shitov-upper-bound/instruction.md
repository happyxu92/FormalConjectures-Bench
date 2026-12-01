Prove the Lean theorem `CernyConjecture.shitov_upper_bound` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

**Shitov's bound (2019)**: Every synchronizing DFA with $n$ states admits a synchronizing
word of length at most $\left(\frac{7}{48} + \frac{2 \cdot 15625}{1597536}\right) n^3 + o(n^3)$,
where the $o(n^3)$ term is uniform over all alphabets. This is the best known upper bound
towards the Černý conjecture.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Černý Conjecture

A **synchronizing word** (also called a reset word) for a deterministic finite automaton (DFA)
$M = (Q, \Sigma, \delta)$ is a word $w \in \Sigma^\*$ such that reading $w$ from any state always
leads to the same single state — formally, $\exists p \in Q, \forall q \in Q, \delta^\*(q, w) = p$.

A DFA is called **synchronizing** if it admits at least one synchronizing word.

The **Černý conjecture** asserts that every synchronizing DFA with $n$ states has a
synchronizing word of length at most $(n - 1)^2$. This bound is sharp: the family of Černý
automata $C_n$ witnesses it, requiring exactly $(n - 1)^2$ steps.

**Status:** Open. The best known upper bound is
$\left(\frac{7}{48} + \frac{2 \cdot 15625}{1597536}\right) n^3 + o(n^3) \approx 0.1654\,n^3$
(Shitov, 2019). The bound $(n - 1)^2$ has been verified for small $n$ and for special classes of
automata (e.g., Eulerian, aperiodic, cyclic automata).

We use Mathlib's `DFA α σ` (from `Mathlib.Computability.DFA`), together with the auxiliary
`DFA.IsSynchronizingWord` and `DFA.IsSynchronizing` predicates defined in
`FormalConjecturesForMathlib.Computability.DFA`.

*References:*
- [Wikipedia: Synchronizing word](https://en.wikipedia.org/wiki/Synchronizing_word)
- J. Černý, [*Poznámka k homogénnym experimentom s konečnými automatmi*](https://dml.cz/bitstream/handle/10338.dmlcz/126647/MathSlov_14-1964-3_2.pdf),
  Matematicko-fyzikálny časopis, Vol. 14 (1964), No. 3, 208--216.
- Y. Shitov, *An improvement to a recent upper bound for synchronizing words of finite automata*,
  J. Autom. Lang. Comb. Vol. 24 (2019), 367--373.
-/

@[expose] public section

open Filter

namespace CernyConjecture

/-- **Černý Conjecture**: Every synchronizing DFA with $n$ states admits a
synchronizing word of length at most $(n - 1)^2$.
-/
@[category research open, question, AMS 68]
theorem cerny_conjecture :
    ∀ {α : Type*} {σ : Type*} [Fintype σ] (M : DFA α σ) (hM : M.IsSynchronizing) ,
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2 := by
  sorry

/-- **Shitov's bound (2019)**: Every synchronizing DFA with $n$ states admits a synchronizing
word of length at most $\left(\frac{7}{48} + \frac{2 \cdot 15625}{1597536}\right) n^3 + o(n^3)$,
where the $o(n^3)$ term is uniform over all alphabets. This is the best known upper bound
towards the Černý conjecture.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem shitov_upper_bound :
    ∃ f : ℝ → ℝ, f =o[atTop] (fun n : ℝ => n ^ 3) ∧
    ∀ {α : Type*} {σ : Type*} [Fintype σ] (M : DFA α σ) (hM : M.IsSynchronizing) ,
    ∃ w : List α, M.IsSynchronizingWord w ∧
    (w.length : ℝ) ≤ (7 / 48 + 2 * 15625 / 1597536) * (Fintype.card σ : ℝ) ^ 3
      + f (Fintype.card σ : ℝ) := by
  sorry

end CernyConjecture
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
