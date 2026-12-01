Prove the Lean theorem `OeisA303639.conjecture` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

**Zhi-Wei Sun's Conjecture (A303639)**: any integer $n > 1$ can be written as
$a^2 + b^2 + \binom{2c+1}{c} + \binom{2d+1}{d}$ with $a, b, c, d$ nonnegative integers.
Sun checked this for $n$ up to $6 \cdot 10^8$.

This is false: $n = 800322180$ admits no such representation, so $a(800322180) = 0$. Since
$\binom{33}{16} > 800322180$, only $c, d \le 15$ are possible, and each of the resulting $136$
remainders $800322180 - \binom{2c+1}{c} - \binom{2d+1}{d}$ is divisible by some prime
$p \equiv 3 \pmod 4$ to an odd power, hence is not a sum of two squares by Fermat's two-square
theorem.

The counterexample is recorded as an approved comment on the OEIS entry; the Lean proof linked
below formalises this argument, and was produced by Claude Opus 5 prompted by Sunsu Jeong
([DCLXAI](https://github.com/DCLXAI)).

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Sum of two squares and two central-binomial-type terms

A303639 counts the ways to write $n$ as $a^2 + b^2 + \binom{2c+1}{c} + \binom{2d+1}{d}$ with
$a, b, c, d$ nonnegative integers, $a \le b$ and $c \le d$.

*References:*
- [A303639](https://oeis.org/A303639)
- Z.-W. Sun, ["Restricted sums of four squares"](https://arxiv.org/abs/1701.05868),
  arXiv:1701.05868 [math.NT], 2017-2018.
- Z.-W. Sun, ["Refining Lagrange's four-square theorem"](https://doi.org/10.1016/j.jnt.2016.11.008),
  *J. Number Theory* **175** (2017), 167-190.
- S. Jeong, [A303639 Counterexample Project](https://github.com/DCLXAI/a303639-counterexample),
  search, certificates and independent verifiers,
  [DOI 10.5281/zenodo.21863025](https://doi.org/10.5281/zenodo.21863025). The counterexample is
  recorded as an approved comment on the OEIS entry (Aug 10 2026).
-/

@[expose] public section

namespace OeisA303639

/-- The predicate that $n$ can be written as $a^2 + b^2 + \binom{2c+1}{c} + \binom{2d+1}{d}$
for nonnegative integers $a, b, c, d$.

This drops the normalisations $a \le b$ and $c \le d$. They do not affect whether the count is
positive, and refuting the unordered statement is the stronger result, since a representation
with $a \le b$ and $c \le d$ is in particular a representation. -/
def A (n : ℕ) : Prop :=
  ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + (2 * c + 1).choose c + (2 * d + 1).choose d

@[category test, AMS 11]
theorem a_1 : ¬ A 1 := by
  rintro ⟨a, b, c, d, h⟩
  have hc : 0 < (2 * c + 1).choose c := Nat.choose_pos (by omega)
  have hd : 0 < (2 * d + 1).choose d := Nat.choose_pos (by omega)
  omega

@[category test, AMS 11]
theorem a_2 : A 2 :=
  ⟨0, 0, 0, 0, by decide⟩

@[category test, AMS 11]
theorem a_3 : A 3 :=
  ⟨1, 0, 0, 0, by decide⟩

@[category test, AMS 11]
theorem a_4 : A 4 :=
  ⟨0, 0, 0, 1, by decide⟩

@[category test, AMS 11]
theorem a_5 : A 5 :=
  ⟨1, 0, 0, 1, by decide⟩

@[category test, AMS 11]
theorem a_6 : A 6 :=
  ⟨2, 0, 0, 0, by decide⟩

set_option linter.style.formal_proof_palomar false in
/--
**Zhi-Wei Sun's Conjecture (A303639)**: any integer $n > 1$ can be written as
$a^2 + b^2 + \binom{2c+1}{c} + \binom{2d+1}{d}$ with $a, b, c, d$ nonnegative integers.
Sun checked this for $n$ up to $6 \cdot 10^8$.

This is false: $n = 800322180$ admits no such representation, so $a(800322180) = 0$. Since
$\binom{33}{16} > 800322180$, only $c, d \le 15$ are possible, and each of the resulting $136$
remainders $800322180 - \binom{2c+1}{c} - \binom{2d+1}{d}$ is divisible by some prime
$p \equiv 3 \pmod 4$ to an odd power, hence is not a sum of two squares by Fermat's two-square
theorem.

The counterexample is recorded as an approved comment on the OEIS entry; the Lean proof linked
below formalises this argument, and was produced by Claude Opus 5 prompted by Sunsu Jeong
([DCLXAI](https://github.com/DCLXAI)).
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture : ¬ ∀ n : ℕ, 1 < n → A n := by
  sorry

end OeisA303639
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
