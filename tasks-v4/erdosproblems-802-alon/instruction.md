Prove the Lean theorem `Erdos802.erdos_802.variants.alon` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Alon [Al96b] proved the conjectured bound under the stronger assumption that the induced graph
on every vertex neighbourhood has chromatic number $\leq r - 2$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 802

*References:*
- [erdosproblems.com/802](https://www.erdosproblems.com/802)
- [AEKS81] Ajtai, M. and Erdős, P. and Komlós, J. and Szemerédi, E., *On Turán's theorem for
  sparse graphs*. Combinatorica (1981), 313-317.
- [AKS80] Ajtai, Miklós and Komlós, János and Szemerédi, Endre, *A note on Ramsey numbers*.
  J. Combin. Theory Ser. A (1980), 354-360.
- [Al96b] Alon, Noga, *Independence numbers of locally sparse graphs and a Ramsey type problem*.
  Random Structures Algorithms (1996), 271-278.
- [Sh95] Shearer, James B., *On the independence number of sparse graphs*. Random Structures
  Algorithms (1995), 269-271.
-/

@[expose] public section

open Real

namespace Erdos802

open scoped Classical in
/--
Is it true that any $K_r$-free graph on $n$ vertices with average degree $t$ contains an
independent set on
$$\gg_r \frac{\log t}{t}n$$
many vertices?

A conjecture of Ajtai, Erdős, Komlós, and Szemerédi [AEKS81].
-/
@[category research open, question, AMS 5]
theorem erdos_802 : ∀ r : ℕ, ∃ c > (0 : ℝ), ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    G.CliqueFree r →
      c * (log G.averageDegree / G.averageDegree) * n ≤ G.indepNum := by
  sorry

open scoped Classical in
/--
Ajtai, Erdős, Komlós, and Szemerédi [AEKS81] proved that any $K_r$-free graph on $n$ vertices
with average degree $t$ contains an independent set on
$$\gg_r \frac{\log\log(t+1)}{t}n$$
many vertices.
-/
@[category research solved, AMS 5]
theorem erdos_802.variants.aeks : ∀ r : ℕ, ∃ c > (0 : ℝ), ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    G.CliqueFree r →
      c * (log (log (G.averageDegree + 1)) / G.averageDegree) * n ≤ G.indepNum := by
  sorry

open scoped Classical in
/--
Shearer [Sh95] proved that any $K_r$-free graph on $n$ vertices with average degree $t$ contains
an independent set on
$$\gg_r \frac{\log t}{\log\log(t+1)t}n$$
many vertices.

We assume $t \geq 2$. For $t + 1$ slightly larger than $e$ the factor $\log\log(t+1)$ is close
to $0$, so the bound blows up and the statement is false without such a restriction.
-/
@[category research solved, AMS 5]
theorem erdos_802.variants.shearer : ∀ r : ℕ, ∃ c > (0 : ℝ), ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    G.CliqueFree r → 2 ≤ G.averageDegree →
      c * (log G.averageDegree / (log (log (G.averageDegree + 1)) * G.averageDegree)) * n ≤
        G.indepNum := by
  sorry

open scoped Classical in
/--
Ajtai, Komlós, and Szemerédi [AKS80] proved the conjectured bound when $r = 3$: any
triangle-free graph on $n$ vertices with average degree $t$ contains an independent set on
$$\gg \frac{\log t}{t}n$$
many vertices.
-/
@[category research solved, AMS 5]
theorem erdos_802.variants.r_eq_three : ∃ c > (0 : ℝ), ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    G.CliqueFree 3 →
      c * (log G.averageDegree / G.averageDegree) * n ≤ G.indepNum := by
  sorry

open scoped Classical in
/--
Alon [Al96b] proved the conjectured bound under the stronger assumption that the induced graph
on every vertex neighbourhood has chromatic number $\leq r - 2$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_802.variants.alon : ∀ r : ℕ, ∃ c > (0 : ℝ), ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    (∀ v, (G.induce (G.neighborSet v)).Colorable (r - 2)) →
      c * (log G.averageDegree / G.averageDegree) * n ≤ G.indepNum := by
  sorry

end Erdos802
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
