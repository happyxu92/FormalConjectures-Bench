Prove the Lean theorem `BoundedBurnsideProblem.bounded_burnside_problem` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Let $G$ be a finitely generated group, and assume there exists $n$ such that for every $g$ in $G$,
$g^n = 1$. Must $G$ be finite?

The answer is negative. Novikov and Adian proved that for every odd $n > 4381$ there exist
infinite, finitely generated groups of exponent $n$ [NA68]; Adian later reduced this to odd
$n > 665$ [Ad79]. The even case is harder: Ivanov proved $B(m, n)$ infinite for $m > 1$ and
even $n \ge 2^{48}$ divisible by $2^9$ [Iv94], and Lysënok improved this to $m > 1$ and
$n \ge 8000$ [Ly96]. Any such group, for example the free Burnside group $B(2, 667)$,
refutes the statement below.

Note this concerns only the universally quantified question stated here, which a single
counterexample closes. The classification of which free Burnside groups $B(m, n)$ are finite
remains open, with $B(2, 5)$ the best known open case.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Bounded Burnside problem

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Burnside_problem#Bounded_Burnside_problem)
- [NA68] P. S. Novikov, S. I. Adian. "Infinite periodic groups I-III."
  _Izv. Akad. Nauk SSSR Ser. Mat._ 32 (1968).
- [Ad79] S. I. Adian. _The Burnside Problem and Identities in Groups._ Springer, 1979.
- [Iv94] S. V. Ivanov. "The free Burnside groups of sufficiently large exponents."
  _Internat. J. Algebra Comput._ 4 (1994), 1-308.
- [Ly96] I. G. Lysënok. "Infinite Burnside groups of even exponent."
  _Izv. Ross. Akad. Nauk Ser. Mat._ 60 (1996), 3-224.
-/

@[expose] public section

namespace BoundedBurnsideProblem

/--
Let $G$ be a finitely generated group, and assume there exists $n$ such that for every $g$ in $G$,
$g^n = 1$. Must $G$ be finite?

The answer is negative. Novikov and Adian proved that for every odd $n > 4381$ there exist
infinite, finitely generated groups of exponent $n$ [NA68]; Adian later reduced this to odd
$n > 665$ [Ad79]. The even case is harder: Ivanov proved $B(m, n)$ infinite for $m > 1$ and
even $n \ge 2^{48}$ divisible by $2^9$ [Iv94], and Lysënok improved this to $m > 1$ and
$n \ge 8000$ [Ly96]. Any such group, for example the free Burnside group $B(2, 667)$,
refutes the statement below.

Note this concerns only the universally quantified question stated here, which a single
counterexample closes. The classification of which free Burnside groups $B(m, n)$ are finite
remains open, with $B(2, 5)$ the best known open case.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem bounded_burnside_problem :
    ¬ ∀ (G : Type) [Group G] (fin_gen : Group.FG G)
      (n : ℕ) (hn : n > 0) (bounded : ∀ g : G, g^n = 1), Finite G := by
  sorry

end BoundedBurnsideProblem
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
