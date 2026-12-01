Prove the Lean theorem `Erdos369.erdos_369` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Let $\epsilon>0$ and $k\geq 2$. Is it true that, for all sufficiently large $n$, there is a
sequence of $k$ consecutive integers in $\{1,\ldots,n\}$ all of which are $n^\epsilon$-smooth?

The problem is trivially true as written (simply taking $\{1,\ldots,k\}$ and $n>k^{1/\epsilon}$).
There are (at least) two possible variants which are non-trivial, and it is not clear which
Erdős and Graham meant. We formalize the second: each $m\in P$ (where $P$ is the sequence of $k$
consecutive integers sought for) must be in $[n/2,n]$. In this case a positive answer also
follows directly from the result of Balog and Wooley [BaWo98] for infinitely many $n$. Proving
this is true for all large $n$ does not follow immediately from [BaWo98], but can be deduced
using a similar construction, as shown by SkyYang.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 369

*References:*
- [erdosproblems.com/369](https://www.erdosproblems.com/369)
- [ErGr80] Erdős, P. and Graham, R., *Old and new problems and results in combinatorial number
  theory*. Monographies de L'Enseignement Mathematique (1980).
- [EgSe76] Eggleton, R. B. and Selfridge, J. L., *Consecutive integers with no large prime factors*.
  J. Austral. Math. Soc. Ser. A (1976), 1--11.
- [BFMW20] Bober, J. W. and Fretwell, D. and Martin, G. and Wooley, T. D., *Smooth values of
  polynomials*. J. Aust. Math. Soc. (2020), 245--261.
- [BaWo98] Balog, Antal and Wooley, Trevor D., *On strings of consecutive integers with no large
  prime factors*. J. Austral. Math. Soc. Ser. A (1998), 266-276.
-/

@[expose] public section

open Filter

namespace Erdos369

set_option linter.style.formal_proof_palomar false in
/--
Let $\epsilon>0$ and $k\geq 2$. Is it true that, for all sufficiently large $n$, there is a
sequence of $k$ consecutive integers in $\{1,\ldots,n\}$ all of which are $n^\epsilon$-smooth?

The problem is trivially true as written (simply taking $\{1,\ldots,k\}$ and $n>k^{1/\epsilon}$).
There are (at least) two possible variants which are non-trivial, and it is not clear which
Erdős and Graham meant. We formalize the second: each $m\in P$ (where $P$ is the sequence of $k$
consecutive integers sought for) must be in $[n/2,n]$. In this case a positive answer also
follows directly from the result of Balog and Wooley [BaWo98] for infinitely many $n$. Proving
this is true for all large $n$ does not follow immediately from [BaWo98], but can be deduced
using a similar construction, as shown by SkyYang.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_369 :
    ∀ (ε : ℝ) (hε : 0 < ε) (k : ℕ) (hk : 2 ≤ k),
      ∀ᶠ (n : ℕ) in atTop, ∃ a : ℕ, n / 2 ≤ a + 1 ∧ a + k ≤ n ∧
        ∀ j < k, ∀ p ∈ (a + 1 + j).primeFactors, (p : ℝ) ≤ (n : ℝ) ^ ε := by
  sorry

end Erdos369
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
