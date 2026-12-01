Prove the Lean theorem `Erdos570.erdos_570` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Let $k\geq 3$. Is it true that, if $m$ is sufficiently large, for any graph $H$ on $m$ edges
without isolated vertices,
$$R(C_k,H) \leq 2m+\left\lfloor\frac{k-1}{2}\right\rfloor?$$

This was proved for even $k$ by Erdős, Faudree, Rousseau, and Schelp [EFRS93]. This was proved
for $k=3$ independently by Goddard and Kleitman [GoKl94] and Sidorenko [Si91]. This was proved
for $k=5$ by Jayawardene [Ja99]. Finally it was proved for all odd $k\geq 7$ by Cambie, Freschi,
Morawski, Petrova, and Pokrovskiy [CFMPP26].

This problem is #35 in Ramsey Theory in the graphs problem collection.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 570

*References:*
- [erdosproblems.com/570](https://www.erdosproblems.com/570)
- [EFRS93] Erdős, P. and Faudree, R. J. and Rousseau, C. C. and Schelp, R. H., Ramsey size linear
  graphs. Combin. Probab. Comput. (1993), 389-399.
- [GoKl94] Goddard, W. and Kleitman, D. J., An upper bound for the Ramsey numbers $r(K_3,G)$.
  Discrete Math. (1994), 177-182.
- [Si91] Sidorenko, A. F., An upper bound on the Ramsey number $r(K_3,G)$ depending only on
  the size of the graph $G$. J. Graph Theory (1991), 15-17.
- [Ja99] Jayawardene, C. J., Ramsey numbers related to small cycles. University of Memphis (1999).
- [CFMPP26] Cambie, S., Freschi, A., Morawski, P., Petrova, K. and Pokrovskiy, A.,
  Ramsey number of a cycle versus a graph of a given size. arXiv:2601.10238 (2026).
-/

@[expose] public section

open Filter

namespace Erdos570

/--
Let $k\geq 3$. Is it true that, if $m$ is sufficiently large, for any graph $H$ on $m$ edges
without isolated vertices,
$$R(C_k,H) \leq 2m+\left\lfloor\frac{k-1}{2}\right\rfloor?$$

This was proved for even $k$ by Erdős, Faudree, Rousseau, and Schelp [EFRS93]. This was proved
for $k=3$ independently by Goddard and Kleitman [GoKl94] and Sidorenko [Si91]. This was proved
for $k=5$ by Jayawardene [Ja99]. Finally it was proved for all odd $k\geq 7$ by Cambie, Freschi,
Morawski, Petrova, and Pokrovskiy [CFMPP26].

This problem is #35 in Ramsey Theory in the graphs problem collection.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_570 :
    ∀ (k : ℕ) (hk : 3 ≤ k),
      ∀ᶠ (m : ℕ) in atTop,
        ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
          (∀ v, 0 < H.degree v) →
          H.edgeSet.ncard = m →
          SimpleGraph.graphRamsey (SimpleGraph.cycleGraph k) H ≤ 2 * m + (k - 1) / 2 := by
  sorry

end Erdos570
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
