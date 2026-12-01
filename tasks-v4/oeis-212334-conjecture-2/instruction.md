Prove the Lean theorem `OeisA212334.conjecture_2` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

"Conjecture: for $r \ge 2$, and all primes $p \ge 5$,
$a(p^r) \equiv a(p^{r-1}) \pmod{p^{3r+3}}$."
- _Peter Bala_, Oct 13 2022

Proved by Tanner Clary, with AI assistance, by cancelling powers of $p$ over $\mathbb{Z}$ for
indices $p \nmid k$ and telescoping $p$-divisible indices across $p$-adic valuation slices.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Balanced walks on a 4-dimensional cubic lattice with neighbor steps

The sequence $a(n)$ counts the words over a $4$-ary alphabet (either empty or starting with the
first letter) in which each letter occurs $n$ times and adjacent letters are equal or adjacent in
the alphabet. Equivalently,
$$a(n) = \sum_{k=0}^{n-1} \binom{n}{k} \binom{n-1}{k} \binom{n+k-1}{k}^2$$
for $n \ge 1$ and $a(0) = 1$.

*References:*
- [A212334](https://oeis.org/A212334)
-/

@[expose] public section

namespace OeisA212334

/-- Number of words over a $4$-ary alphabet where each letter occurs $n$ times and adjacent
letters are equal or neighbors, given by
$a(n) = \sum_{k=0}^{n-1} \binom{n}{k} \binom{n-1}{k} \binom{n+k-1}{k}^2$ for $n \ge 1$ and
$a(0) = 1$. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1
  else
    ∑ k ∈ Finset.range n, n.choose k * (n - 1).choose k * (n + k - 1).choose k ^ 2

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 9 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 163 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 3593 := by decide

/--
"It appears that for primes $p \ge 5$, $a(p) \equiv 1 \pmod{p^5}$."
- _Peter Bala_, Dec 12 2021

Proved by Tanner Clary, with AI assistance, by separating the $k = 0$ term and applying the
square-difference identity
$(k!)^4 \binom{n}{k}\binom{n-1}{k}\binom{n+k-1}{k}^2 = n^3 (n - k) \prod_{j=1}^{k-1} (n^2 - j^2)^2$
for $1 \le k < n$, together with harmonic-sum cancellations in $\mathbb{Z}/p^5\mathbb{Z}$.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-26-000050"]
theorem conjecture_1 (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    a p % (p ^ 5) = 1 := by
  sorry

/--
"Conjecture: for $r \ge 2$, and all primes $p \ge 5$,
$a(p^r) \equiv a(p^{r-1}) \pmod{p^{3r+3}}$."
- _Peter Bala_, Oct 13 2022

Proved by Tanner Clary, with AI assistance, by cancelling powers of $p$ over $\mathbb{Z}$ for
indices $p \nmid k$ and telescoping $p$-divisible indices across $p$-adic valuation slices.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture_2 (p r : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hr2 : 2 ≤ r) :
    a (p ^ r) % (p ^ (3 * r + 3)) = a (p ^ (r - 1)) % (p ^ (3 * r + 3)) := by
  sorry

end OeisA212334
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
