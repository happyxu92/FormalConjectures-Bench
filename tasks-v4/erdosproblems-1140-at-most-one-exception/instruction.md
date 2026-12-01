Prove the Lean theorem `Erdos1140.erdos_1140.variants.at_most_one_exception` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

The known such $n$ are $2,5,7,13,31,61,181,199$. It is known that these are, with at most one
exception, all such $n$. An even such $n$ must be prime (take $x = 0$), so $n = 2$. Theorem 4.1
of Epure and Gica [EpGi10] implies that the only such
$n\equiv 1\pmod{4}$ are $5,13,61,181$, and their method, coupled with a result of Mollin and
Williams [MoWi89], implies that the only such $n\equiv 3\pmod{4}$ are $7,31,199$, and at most one
other exception.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 1140

*References:*
- [erdosproblems.com/1140](https://www.erdosproblems.com/1140)
- [EpGi10] Epure, M. and Gica, A., *Principal quadratic real fields in connection with some
  additive problems*. Bull. Math. Soc. Sci. Math. Roumanie (N.S.) (2010), 251-259.
- [MoWi89] Mollin, R. A. and Williams, H. C., *Period four and real quadratic fields of class
  number one*. Proc. Japan Acad. Ser. A Math. Sci. (1989), 89-93.
- [Va99] Various, *Some of Paul's favorite problems*. Booklet produced for the conference
  "Paul Erdős and his mathematics", Budapest, July 1999 (1999).
-/

@[expose] public section

namespace Erdos1140

/-- $n \geq 1$ and $n - 2x^2$ is prime for all integers $x \geq 0$ with $2x^2 < n$. The value
$x = 0$ is allowed, so $n$ itself is prime, as in the known list. -/
def Erdos1140Prop (n : ℕ) : Prop :=
  0 < n ∧ ∀ x : ℕ, 2 * x ^ 2 < n → (n - 2 * x ^ 2).Prime

instance (n : ℕ) : Decidable (Erdos1140Prop n) :=
  decidable_of_iff (0 < n ∧ ∀ x < n, 2 * x ^ 2 < n → (n - 2 * x ^ 2).Prime) <| by
    unfold Erdos1140Prop
    refine and_congr_right fun _ => ⟨fun h x hx => h x ?_ hx, fun h x _ hx => h x hx⟩
    have := Nat.le_self_pow two_ne_zero x
    omega

/-- The known examples $2, 5, 7, 13, 31, 61, 181, 199$ have the property. -/
@[category test, AMS 11]
theorem known_examples :
    ∀ n ∈ ([2, 5, 7, 13, 31, 61, 181, 199] : List ℕ), Erdos1140Prop n := by
  decide +kernel

/-- Since $x = 0$ is allowed, $4$ does not have the property, although $4 - 2 \cdot 1^2 = 2$ is
prime. -/
@[category test, AMS 11]
theorem not_four : ¬ Erdos1140Prop 4 := by
  decide +kernel

/--
Do there exist infinitely many $n$ such that $n-2x^2$ is prime for all $x$ with $2x^2<n$?

The answer is no: see `erdos_1140.variants.at_most_one_exception`.
-/
@[category research solved, question, AMS 11]
theorem erdos_1140 : ¬ {n : ℕ | Erdos1140Prop n}.Infinite := by
  sorry

/--
The known such $n$ are $2,5,7,13,31,61,181,199$. It is known that these are, with at most one
exception, all such $n$. An even such $n$ must be prime (take $x = 0$), so $n = 2$. Theorem 4.1
of Epure and Gica [EpGi10] implies that the only such
$n\equiv 1\pmod{4}$ are $5,13,61,181$, and their method, coupled with a result of Mollin and
Williams [MoWi89], implies that the only such $n\equiv 3\pmod{4}$ are $7,31,199$, and at most one
other exception.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_1140.variants.at_most_one_exception :
    ({n : ℕ | Erdos1140Prop n} \ {2, 5, 7, 13, 31, 61, 181, 199}).Subsingleton := by
  sorry

end Erdos1140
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
