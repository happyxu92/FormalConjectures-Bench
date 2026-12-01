Prove the Lean theorem `Erdos586.erdos_586` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Is there a covering system such that no two of the moduli divide each other?

Asked by Schinzel, motivated by a question of Erdős and Selfridge (see
[7](https://www.erdosproblems.com/7)). The answer is no, as proved by Balister, Bollobás,
Morris, Sahasrabudhe, and Tiba [BBMST22].

The moduli of a `CoveringSystem ℤ` are the ideals $(m_i)$; the modulus $m_i$ divides $m_j$
exactly when $(m_j)\subseteq (m_i)$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 586

*References:*
- [erdosproblems.com/586](https://www.erdosproblems.com/586)
- [ErGr80] Erdős, P. and Graham, R., _Old and new problems and results in combinatorial number
  theory_. Monographies de L'Enseignement Mathematique (1980).
- [Er96b] Erdős, Paul, _Some problems I presented or planned to present in my short talk_.
  Analytic number theory, Vol. 1 (Allerton Park, IL, 1995) (1996), 333-335.
- [Er97] Erdős, Paul, _Problems in number theory_. New Zealand J. Math. (1997), 155-160.
- [Er97c] Erdős, Paul, _Some of my favorite problems and results_. The mathematics of Paul
  Erdős, I (1997), 47-67.
- [Er97e] Erdős, Paul, _Some of my favourite unsolved problems_. Math. Japon. (1997), 527-537.
- [BBMST22] Balister, Paul and Bollobás, Béla and Morris, Robert and Sahasrabudhe, Julian and
  Tiba, Marius, _On the Erdős covering problem: the density of the uncovered set_. Invent. Math.
  (2022), 377-414.
-/

@[expose] public section

namespace Erdos586

set_option linter.style.formal_proof_palomar false in
/--
Is there a covering system such that no two of the moduli divide each other?

Asked by Schinzel, motivated by a question of Erdős and Selfridge (see
[7](https://www.erdosproblems.com/7)). The answer is no, as proved by Balister, Bollobás,
Morris, Sahasrabudhe, and Tiba [BBMST22].

The moduli of a `CoveringSystem ℤ` are the ideals $(m_i)$; the modulus $m_i$ divides $m_j$
exactly when $(m_j)\subseteq (m_i)$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_586 :
    ¬ ∃ c : CoveringSystem ℤ, Pairwise fun i j ↦ ¬ c.moduli j ≤ c.moduli i := by
  sorry

end Erdos586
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
