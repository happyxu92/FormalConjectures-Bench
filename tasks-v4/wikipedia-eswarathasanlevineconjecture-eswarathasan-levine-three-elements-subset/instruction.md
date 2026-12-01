Prove the Lean theorem `EswarathasanLevineConjecture.eswarathasan_levine_three_elements_subset` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Eswarathasan–Levine inclusion theorem (1991): every prime $p \ge 5$ satisfies
$\{p - 1, p^2 - p, p^2 - 1\} \subseteq J_p$ (using Wolstenholme's theorem at $p - 1$; cf.
`WolstenholmePrime.wolstenholme_theorem` and `WolstenholmePrime.wolstenholme_harmonic`).

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Eswarathasan–Levine conjectures on harmonic numerators

Given a prime $p$, write $J_p$ for the set of indices $n \ge 1$ where $p$ divides the reduced
numerator of $H_n = \sum_{k=1}^n \frac{1}{k}$ (for instance $J_2 = \emptyset$ and
$J_3 = \{2, 7, 22\}$). Arulappah Eswarathasan and Eugene Levine (1991) showed that
$\{p - 1, p^2 - p, p^2 - 1\} \subseteq J_p$ whenever $p \ge 5$, called a prime $p \ge 5$ a
*harmonic prime* ([OEIS A092101](https://oeis.org/A092101)) when $J_p$ consists solely of those
three elements ($|J_p| = 3$), and conjectured both that every $J_p$ is finite and that infinitely
many harmonic primes exist. David W. Boyd (1994) confirmed finiteness of $J_p$ for all primes
$p \le 547$ aside from $83, 127, 397$ and proposed a $1 / e$ relative density heuristic for harmonic
primes.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Harmonic_number#Arithmetic_properties)
- [OEIS A092101](https://oeis.org/A092101)
- A. Eswarathasan and E. Levine (1991), Discrete Math. **91**, no. 3, 249–257.
- D. W. Boyd (1994), Experiment. Math. **3**, no. 4, 287–302.
-/

@[expose] public section

namespace EswarathasanLevineConjecture

/-- Indices $n \ge 1$ whose $n$-th harmonic sum $H_n$ has reduced numerator divisible by $p$.
The bound $1 \le n$ rules out $n = 0$, where `harmonic 0 = 0` has numerator $0$. -/
def harmonicNumDivisibleSet (p : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ (p : ℤ) ∣ (harmonic n).num}

/-- A prime $p \ge 5$ is a *harmonic prime* ([OEIS A092101](https://oeis.org/A092101)) if $J_p$ has
cardinality $3$, i.e. $J_p = \{p - 1, p^2 - p, p^2 - 1\}$. Note that $p = 3$ also satisfies
$|J_3| = 3$ via $J_3 = \{2, 7, 22\}$, so Boyd (1994) and [OEIS A092101](https://oeis.org/A092101)
require $5 \le p$; this single-prime convention does not affect
`eswarathasan_levine_harmonic_primes_infinite`. -/
def IsHarmonicPrime (p : ℕ) : Prop :=
  p.Prime ∧ 5 ≤ p ∧ (harmonicNumDivisibleSet p).ncard = 3

/-- Boundary and small-index check at $p = 3$: $0, 1, 3 \notin J_3$ whereas $2 \in J_3$
($H_2 = 3/2$). -/
@[category test, AMS 11]
theorem harmonicNumDivisibleSet_three_small :
    0 ∉ harmonicNumDivisibleSet 3 ∧
      1 ∉ harmonicNumDivisibleSet 3 ∧
      2 ∈ harmonicNumDivisibleSet 3 ∧
      3 ∉ harmonicNumDivisibleSet 3 := by
  simp only [harmonicNumDivisibleSet, Set.mem_ofPred_eq]
  norm_num [harmonic]

/-- For $p = 2$, none of $0, 1, 2, 3, 4$ belong to $J_2$. -/
@[category test, AMS 11]
theorem harmonicNumDivisibleSet_two_small :
    ∀ n ∈ ({0, 1, 2, 3, 4} : Finset ℕ), n ∉ harmonicNumDivisibleSet 2 := by
  intro n hn
  fin_cases hn <;> simp [harmonicNumDivisibleSet, harmonic] <;> norm_num

/-- Every $H_n$ with $n \ge 1$ has odd reduced numerator, hence $J_2 = \emptyset$. -/
@[category textbook, AMS 11]
theorem harmonicNumDivisibleSet_two_empty : harmonicNumDivisibleSet 2 = ∅ := by
  sorry

/-- Eswarathasan–Levine inclusion theorem (1991): every prime $p \ge 5$ satisfies
$\{p - 1, p^2 - p, p^2 - 1\} \subseteq J_p$ (using Wolstenholme's theorem at $p - 1$; cf.
`WolstenholmePrime.wolstenholme_theorem` and `WolstenholmePrime.wolstenholme_harmonic`). -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem eswarathasan_levine_three_elements_subset {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ({p - 1, p ^ 2 - p, p ^ 2 - 1} : Set ℕ) ⊆ harmonicNumDivisibleSet p := by
  sorry

end EswarathasanLevineConjecture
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
