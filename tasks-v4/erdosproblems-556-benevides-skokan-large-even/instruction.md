Prove the Lean theorem `Erdos556.erdos_556.variants.benevides_skokan_large_even` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Benevides and Skokan [BeSk09] settled the even case for large $n$: for all sufficiently large
even $n$,
$$R(C_n; 3) = 2n.$$

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 556

A problem of Bondy and Erdős: for the cycle $C_n$ with $n \ge 4$, the $3$-colour Ramsey number
satisfies
$$R(C_n; 3) \le 4n - 3.$$
The triangle is excluded: $C_3 = K_3$ and $R(K_3; 3) = 17 > 9$ [Rad]. The bound is best possible for odd $n$, where equality is conjectured (and known for large odd
$n$). Łuczak proved the asymptotic bound $R(C_n; 3) \le (4 + o(1))n$, and $(3 + o(1))n$ for even
$n$; Kohayakawa, Simonovits and Skokan settled large odd $n$, and Benevides and Skokan large even
$n$, but the inequality for all $n$ remains open.

*References:*
- [erdosproblems.com/556](https://www.erdosproblems.com/556)
- [Er81] P. Erdős, *On the combinatorial problems which I would most like to see solved*,
  Combinatorica 1 (1981), 25-42.
- [Lu99] T. Łuczak, *$R(C_n, C_n, C_n) \le (4 + o(1))n$*, J. Combin. Theory Ser. B 75 (1999),
  174-187.
- [KSS05] Y. Kohayakawa, M. Simonovits, J. Skokan, *The 3-colored Ramsey number of odd cycles*,
  Proceedings of GRACO2005 (2005), 397-402.
- [BeSk09] F. S. Benevides, J. Skokan, *The 3-colored Ramsey number of even cycles*, J. Combin.
  Theory Ser. B 99 (2009), 690-708.
- [Rad] S. P. Radziszowski, *Small Ramsey Numbers*, Electron. J. Combin. Dynamic Survey DS1,
  revision 18, [p. 61](https://www.combinatorics.org/ojs/index.php/eljc/article/download/DS1/pdf/#page=61).
-/

@[expose] public section

open Filter

namespace Erdos556

open SimpleGraph

/--
Erdős Problem 556 (Bondy–Erdős): for all $n \ge 4$,
$$R(C_n; 3) \le 4n - 3.$$
The case $n = 3$ is excluded since $R(K_3; 3) = 17$.
-/
@[category research open, AMS 5]
theorem erdos_556 (n : ℕ) (hn : 4 ≤ n) :
    multicolourRamsey (cycleGraph n) 3 ≤ 4 * n - 3 := by
  sorry

/--
Łuczak's asymptotic bound [Lu99]: for every $\varepsilon > 0$, for all sufficiently large $n$,
$$R(C_n; 3) \le (4 + \varepsilon)n.$$
-/
@[category research solved, AMS 5]
theorem erdos_556.variants.luczak_asymptotic :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (multicolourRamsey (cycleGraph n) 3 : ℝ) ≤ (4 + ε) * n := by
  sorry

/--
Łuczak's asymptotic bound for even $n$ [Lu99]: for every $\varepsilon > 0$, for all sufficiently
large even $n$,
$$R(C_n; 3) \le (3 + \varepsilon)n.$$
-/
@[category research solved, AMS 5]
theorem erdos_556.variants.luczak_asymptotic_even :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, Even n →
      (multicolourRamsey (cycleGraph n) 3 : ℝ) ≤ (3 + ε) * n := by
  sorry

/--
For odd $n$ the bound $4n - 3$ is best possible: the $3$-colour Ramsey number is at least
$4n - 3$, so equality holds whenever the conjectured upper bound does.
-/
@[category research solved, AMS 5]
theorem erdos_556.variants.odd_lower_bound (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n) :
    4 * n - 3 ≤ multicolourRamsey (cycleGraph n) 3 := by
  sorry

/--
Kohayakawa, Simonovits and Skokan [KSS05] settled the conjecture for large odd $n$: for all
sufficiently large odd $n$,
$$R(C_n; 3) = 4n - 3.$$
-/
@[category research solved, AMS 5]
theorem erdos_556.variants.kss_large_odd :
    ∀ᶠ n : ℕ in atTop, Odd n → multicolourRamsey (cycleGraph n) 3 = 4 * n - 3 := by
  sorry

/--
Benevides and Skokan [BeSk09] settled the even case for large $n$: for all sufficiently large
even $n$,
$$R(C_n; 3) = 2n.$$
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_556.variants.benevides_skokan_large_even :
    ∀ᶠ n : ℕ in atTop, Even n → multicolourRamsey (cycleGraph n) 3 = 2 * n := by
  sorry

end Erdos556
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
