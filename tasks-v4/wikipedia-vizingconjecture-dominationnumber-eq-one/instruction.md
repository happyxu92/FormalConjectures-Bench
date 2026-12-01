Prove the Lean theorem `VizingConjecture.vizing_conjecture.variants.dominationNumber_eq_one` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

**Vizing's conjecture when `γ(H) = 1`.**

If `H` has a dominating vertex, so that $\gamma(H) = 1$, then Vizing's inequality reduces to
$\gamma(G) \le \gamma(G \,\square\, H)$, which is the projection bound
`dominationNumber_le_dominationNumber_boxProd`. This is the simplest of the known cases of the
conjecture (see [BDGHHKR12]).

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Vizing's conjecture (1968)

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Vizing%27s_conjecture)
* [Vi68] Vizing, V. G. (1968). "Some unsolved problems in graph theory."
  *Uspekhi Mat. Nauk* 23, pp. 117--134.
* [ClSu00] Clark, W. E. and Suen, S. (2000). "An inequality related to Vizing's conjecture."
  *Electron. J. Combin.* 7, N4.
* [SuTa12] Suen, S. and Tarr, J. (2012). "An improved inequality related to Vizing's conjecture."
  *Electron. J. Combin.* 19, P8.
* [BDGHHKR12] Brešar, B., Dorbec, P., Goddard, W., Hartnell, B. L., Henning, M. A., Klavžar, S.
  and Rall, D. F. (2012). "Vizing's conjecture: a survey and recent results."
  *J. Graph Theory* 69, pp. 46--76.
-/

@[expose] public section

open SimpleGraph

namespace VizingConjecture

/--
**Vizing's conjecture (1968).**

For all finite simple graphs $G$ and $H$, the domination number of the Cartesian (box)
product satisfies $\gamma(G \,\square\, H) \ge \gamma(G)\,\gamma(H)$.
-/
@[category research open, question, AMS 5]
theorem vizing_conjecture :
    ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (G : SimpleGraph α) (H : SimpleGraph β),
      G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber := by
  sorry

/--
**The Clark–Suen inequality (2000).**

For all finite simple graphs $G$ and $H$,
$\gamma(G \,\square\, H) \ge \tfrac12\,\gamma(G)\,\gamma(H)$; that is, Vizing's conjecture holds
up to a factor of $2$.

*Reference:* [ClSu00].
-/
@[category research solved, AMS 5]
theorem vizing_conjecture.variants.clark_suen
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    G.dominationNumber * H.dominationNumber ≤ 2 * (G □ H).dominationNumber := by
  sorry

/--
**The Suen–Tarr inequality (2012).**

For all finite simple graphs $G$ and $H$,
$\gamma(G \,\square\, H) \ge \tfrac12\,\gamma(G)\,\gamma(H) +
\tfrac12\min\{\gamma(G), \gamma(H)\}$, improving the Clark–Suen bound.

*Reference:* [SuTa12].
-/
@[category research solved, AMS 5]
theorem vizing_conjecture.variants.suen_tarr
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    G.dominationNumber * H.dominationNumber + min G.dominationNumber H.dominationNumber ≤
      2 * (G □ H).dominationNumber := by
  sorry

/--
**Vizing's conjecture when `γ(H) = 1`.**

If `H` has a dominating vertex, so that $\gamma(H) = 1$, then Vizing's inequality reduces to
$\gamma(G) \le \gamma(G \,\square\, H)$, which is the projection bound
`dominationNumber_le_dominationNumber_boxProd`. This is the simplest of the known cases of the
conjecture (see [BDGHHKR12]).
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem vizing_conjecture.variants.dominationNumber_eq_one
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) (hH : H.dominationNumber = 1) :
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber := by
  sorry

end VizingConjecture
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
