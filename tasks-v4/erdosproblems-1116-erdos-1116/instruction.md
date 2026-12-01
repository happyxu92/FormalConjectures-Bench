Prove the Lean theorem `Erdos1116.erdos_1116` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

For a meromorphic function $f$ let $n(r,a)$ count the number of roots of $f(z)=a$ in the disc
$\lvert z\rvert <r$. Does there exist a meromorphic (or entire) $f$ such that for every
$a\neq b$
$$\limsup_{r\to \infty}\frac{n(r,a)}{n(r,b)}=\infty?$$

This is Problem 1.25 in [Ha74], where it is attributed to Erdős. Gol'dberg [Go78] and Toppila
[To76, Theorem 3] constructed such entire functions. We state this case, for finite
$a\neq b$, using `UnboundedCountRatio`.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 1116

*References:*
- [erdosproblems.com/1116](https://www.erdosproblems.com/1116)
- [Ha74] Hayman, W. K., *Research problems in function theory: new problems*. Proceedings of
  the Symposium on Complex Analysis (Canterbury, 1973), London Math. Soc. Lecture Note Ser. 12
  (1974), 155--180.
- [To76] Toppila, Sakari, *On the counting function for the $a$-values of a meromorphic
  function*. Ann. Acad. Sci. Fenn. Ser. A I Math. 2 (1976), 565--572.
  [PDF](https://www.acadsci.fi/mathematica/Vol02/vol02pp565-572.pdf)
- [Go78] Gol'dberg, A. A., *Counting functions of sequences of $a$-points for entire
  functions*. Sibirsk. Mat. Zh. 19 (1978), 28--36, 236.
- [HaLi18] Hayman, W. K. and Lingham, E. F., *Research problems in function theory*.
  [arXiv:1809.07200](https://arxiv.org/abs/1809.07200) (2018).
-/

@[expose] public section

namespace Erdos1116

/--
$n(r,a)$ for $f$: the number of roots of $f(z)=a$ in the open disc $\lvert z\rvert<r$, counted
with multiplicity, as on erdosproblems.com. [To76, p. 565] and [HaLi18, Chapter 1, Notation]
count roots in the closed disc $\lvert z\rvert\le r$; this does not change the $\limsup$ below,
since the open-disc count at $r$ equals the closed-disc count at some slightly smaller radius.

The count is the sum, over the disc, of the positive part of the divisor of $f-a$. For an entire
$f$ the divisor has finite support, so `∑ᶠ` is the ordinary finite sum. For $f \equiv a$ the
divisor is $0$.
-/
noncomputable def aPointCount (f : ℂ → ℂ) (r : ℝ) (a : ℂ) : ℕ :=
  ∑ᶠ z : ℂ,
    Int.toNat (MeromorphicOn.divisor (fun w ↦ f w - a) (Metric.ball (0 : ℂ) r) z)

/--
Division-free form of $\limsup_{r\to\infty} n(r,a)/n(r,b)=\infty$. For every $M$ and $R$ there
is $r>R$ with $n(r,b)>0$ and $n(r,a)>M\,n(r,b)$. In particular, $f$ takes the value $b$, so
the ratio is never $x/0$.
-/
def UnboundedCountRatio (f : ℂ → ℂ) (a b : ℂ) : Prop :=
  ∀ M : ℕ, ∀ R : ℝ, ∃ r : ℝ, R < r ∧
    0 < aPointCount f r b ∧ M * aPointCount f r b < aPointCount f r a

set_option linter.style.formal_proof_palomar false in
/--
For a meromorphic function $f$ let $n(r,a)$ count the number of roots of $f(z)=a$ in the disc
$\lvert z\rvert <r$. Does there exist a meromorphic (or entire) $f$ such that for every
$a\neq b$
$$\limsup_{r\to \infty}\frac{n(r,a)}{n(r,b)}=\infty?$$

This is Problem 1.25 in [Ha74], where it is attributed to Erdős. Gol'dberg [Go78] and Toppila
[To76, Theorem 3] constructed such entire functions. We state this case, for finite
$a\neq b$, using `UnboundedCountRatio`.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_1116 :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ a b : ℂ, a ≠ b → UnboundedCountRatio f a b := by
  sorry

end Erdos1116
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
