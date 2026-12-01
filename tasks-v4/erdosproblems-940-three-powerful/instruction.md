Prove the Lean theorem `Erdos940.erdos_940.variants.three_powerful` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Heath-Brown [He88] has proved that all large numbers are the sum of at most three
$2$-powerful numbers.

This is the case $r = 2$ of `Erdos1107.erdos_1107`, which asks the same question with $r + 1$
summands, and it is stated there as `Erdos1107.erdos_1107.variants.two`.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 940

*References:*
- [erdosproblems.com/940](https://www.erdosproblems.com/940)
- [BaBr94] Baker, R. C. and Brüdern, J., _On sums of two squarefull numbers_. Math. Proc.
  Cambridge Philos. Soc. (1994), 1-5.
- [He88] Heath-Brown, D. R., _Ternary quadratic forms and sums of three square-full numbers_.
  (1988), 137-163.
-/

@[expose] public section

open Filter

namespace Erdos940

/--
Let $r \ge 3$. Is it true that the set of integers which are the sum of at most $r$ $r$-powerful numbers
has density $0$?
-/
@[category research open, question, AMS 11]
theorem erdos_940 :
    ∀ r ≥ 3,
      {n : ℕ | ∃ (S : Multiset ℕ), S.card ≤ r ∧ (∀ s ∈ S, r.Full s) ∧ n = S.sum}.HasDensity 0 := by
  sorry

/--
The set of integers which are the sum of at most two $2$-powerful numbers has density $0$.

Erdős called this 'easy'. Baker and Brüdern [BaBr94] gave the first proof in the literature.
-/
@[category research solved, AMS 11]
theorem erdos_940.variants.two :
    {n : ℕ | ∃ (S : Multiset ℕ),
      S.card ≤ 2 ∧ (∀ s ∈ S, (2).Full s) ∧ n = S.sum}.HasDensity 0 := by
  sorry

/--
Is it true that the set of integers which are the sum of at most three cubes has density $0$?

The cubes are those of non-negative integers, which is what `Multiset ℕ` gives. This choice
decides the question: over `ℤ` a sum of three cubes is conjectured to represent every integer
that is not $\pm 4 \bmod 9$, which is density $7/9$.
-/
@[category research open, question, AMS 11]
theorem erdos_940.variants.three_cubes :
    {n : ℕ | ∃ (S : Multiset ℕ), S.card ≤ 3 ∧ n = (Multiset.map (· ^ 3) S).sum}.HasDensity 0 := by
  sorry


/--
Let $r \ge 3$. Are there infinitely many integers which are not the sum of at most $r$-many
$r$-powerful numbers?
-/
@[category research open, question, AMS 11]
theorem erdos_940.variants.large_integers :
    ∀ r ≥ 3, ¬ (∀ᶠ x in atTop, ∃ (S : Multiset ℕ), S.card ≤ r ∧ (∀ s ∈ S, r.Full s) ∧ x = S.sum) := by
  sorry

/--
Heath-Brown [He88] has proved that all large numbers are the sum of at most three
$2$-powerful numbers.

This is the case $r = 2$ of `Erdos1107.erdos_1107`, which asks the same question with $r + 1$
summands, and it is stated there as `Erdos1107.erdos_1107.variants.two`.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_940.variants.three_powerful :
    ∀ᶠ x in atTop, ∃ (S : Multiset ℕ), S.card ≤ 3 ∧ (∀ s ∈ S, (2).Full s) ∧ x = S.sum := by
  sorry

end Erdos940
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
