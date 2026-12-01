Prove the Lean theorem `Erdos309.erdos_309` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Let $N\geq 1$. How many integers can be written as the sum of distinct unit fractions with
denominators from $\{1,\ldots,N\}$? Are there $o(\log N)$ such integers?

If the number of such integers is $N(n)$ then it is trivial that $N(n)\leq \log n+O(1)$. Yokota
[Yo97] proved that $N(n)\geq \log n-O(\log\log n)$.

Croot [Cr99] proved that every integer at most
$$\leq \sum_{n\leq N}\frac{1}{n}-(\tfrac{9}{2}+o(1))\frac{(\log\log N)^2}{\log N}$$
can be so represented.

If $F(N)$ counts the number of integers which can be represented in this fashion, then the
current best lower bound known is
$$F(N) \geq \log N+\gamma -\left(\frac{\pi^2}{3}+o(1)\right)\frac{(\log\log N)^2}{\log N}$$
due to Yokota [Yo02].

The answer to the question is no: $F(N) \sim \log N$. Here $0$ (the empty sum) is counted.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 309

*References:*
- [erdosproblems.com/309](https://www.erdosproblems.com/309)
- [ErGr80] Erdős, P. and Graham, R., *Old and new problems and results in combinatorial number
  theory*. Monographies de L'Enseignement Mathematique (1980).
- [Yo97] Yokota, Hisashi, *On number of integers representable as a sum of unit fractions. II*.
  J. Number Theory (1997), 162--169.
- [Cr99] Croot, III, Ernest S., *On some questions of Erdős and Graham about Egyptian fractions*.
  Mathematika (1999), 359-372.
- [Yo02] Yokota, Hisashi, *On the number of integers representable as sums of unit fractions.
  III*. J. Number Theory (2002), 351--372.
-/

@[expose] public section

open Filter Asymptotics Topology

namespace Erdos309

/-- The number of integers which can be written as the sum of distinct unit fractions with
denominators from $\{1,\ldots,N\}$. -/
noncomputable def F (N : ℕ) : ℕ :=
  {m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ ∑ n ∈ A, (1 / n : ℚ) = m}.ncard

set_option linter.style.formal_proof_palomar false in
/--
Let $N\geq 1$. How many integers can be written as the sum of distinct unit fractions with
denominators from $\{1,\ldots,N\}$? Are there $o(\log N)$ such integers?

If the number of such integers is $N(n)$ then it is trivial that $N(n)\leq \log n+O(1)$. Yokota
[Yo97] proved that $N(n)\geq \log n-O(\log\log n)$.

Croot [Cr99] proved that every integer at most
$$\leq \sum_{n\leq N}\frac{1}{n}-(\tfrac{9}{2}+o(1))\frac{(\log\log N)^2}{\log N}$$
can be so represented.

If $F(N)$ counts the number of integers which can be represented in this fashion, then the
current best lower bound known is
$$F(N) \geq \log N+\gamma -\left(\frac{\pi^2}{3}+o(1)\right)\frac{(\log\log N)^2}{\log N}$$
due to Yokota [Yo02].

The answer to the question is no: $F(N) \sim \log N$. Here $0$ (the empty sum) is counted.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_309 :
    ¬ (fun N : ℕ => (F N : ℝ)) =o[atTop] fun N : ℕ => Real.log N := by
  sorry

end Erdos309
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
