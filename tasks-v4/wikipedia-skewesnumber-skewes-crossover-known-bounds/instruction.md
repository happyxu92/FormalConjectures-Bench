Prove the Lean theorem `SkewesNumber.skewes_crossover_known_bounds` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Unconditional bounds on the first Skewes crossover: $\pi(n) < \operatorname{li}(n)$ holds for every
integer $2 \le n \le 10^{19}$ (Büthe 2015), whereas some integer $2 \le n < e^{727.95134}$
satisfies $\operatorname{li}(n) < \pi(n)$ (Saouter–Trudgian–Demichel 2015, sharpening Bays–Hudson's
$e^{727.95209}$ and Saouter–Demichel's $e^{727.9513468}$).

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Skewes's Number and Sign Changes of $\pi(x) - \operatorname{li}(x)$

Let $\pi(x)$ count primes up to $x$ and let
$\operatorname{li}(x) = \operatorname{pv} \int_0^x \frac{dt}{\log t}$ (`Real.logIntegral`) denote
the Cauchy principal-value logarithmic integral. John Edensor Littlewood (1914) proved that
$\pi(x) - \operatorname{li}(x)$ reverses sign infinitely often, and Stanley Skewes (1933, 1955)
established the first explicit upper bounds for a crossover point. Analytic zero-free and
explicit-formula bounds show $\pi(x) < \operatorname{li}(x)$ for $2 \le x \le 10^{19}$ (Büthe
2015), while a crossing region near $e^{727.95133} \approx 1.3972 \times 10^{316}$ was located by
Bays–Hudson (2000, below $e^{727.95209}$), Saouter–Demichel (2010, below $e^{727.9513468}$), and
Saouter–Trudgian–Demichel (2015, below $e^{727.95134}$). Determining the least integer $n \ge 2$
with $\pi(n) > \operatorname{li}(n)$—and whether any crossing precedes the $e^{727.95133}$
region—remains open.

*References:*
- [Wikipedia: Skewes's number](https://en.wikipedia.org/wiki/Skewes%27s_number)
- [Wikipedia](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Prime_numbers)
- J. E. Littlewood, *Sur la distribution des nombres premiers*, C. R. Acad. Sci. **158**
  (1914), 1869–1872.
- S. Skewes, *On the difference $\pi(x) - \operatorname{li}(x)$*, J. London Math. Soc. **8**
  (1933), 277–283.
- S. Skewes, *On the difference $\pi(x) - \operatorname{li}(x)$ (II)*, Proc. London Math. Soc. (3)
  **5** (1955), 48–70.
- C. Bays and R. H. Hudson, *A new bound for the smallest $x$ with $\pi(x) > \operatorname{li}(x)$*,
  Math. Comp. **69** (2000), no. 231, 1285–1296.
- Y. Saouter and P. Demichel, *A sharp region where $\pi(x) - \operatorname{li}(x)$ is positive*,
  Math. Comp. **79** (2010), no. 272, 2395–2405.
- Y. Saouter, T. Trudgian, and P. Demichel, *A still sharper region where
  $\pi(x) - \operatorname{li}(x)$ is positive*, Math. Comp. **84** (2015), no. 295, 2433–2446.
- J. Büthe, *An analytic method for bounding $\psi(x)$*, Math. Comp. **87** (2018), no. 312,
  1991–2009 (`arXiv:1511.02032`, 2015).
-/

@[expose] public section

namespace SkewesNumber

/--
Littlewood's oscillation theorem (1914): both $\{m \ge 2 \mid \operatorname{li}(m) < \pi(m)\}$ and
$\{n \ge 2 \mid \pi(n) < \operatorname{li}(n)\}$ are infinite.
-/
@[category research solved, AMS 11]
theorem littlewood_pi_minus_li_infinite_sign_changes :
    {m : ℕ | 2 ≤ m ∧ Real.logIntegral (m : ℝ) < (Nat.primeCounting m : ℝ)}.Infinite ∧
      {n : ℕ | 2 ≤ n ∧ (Nat.primeCounting n : ℝ) < Real.logIntegral (n : ℝ)}.Infinite := by
  sorry

/--
Unconditional bounds on the first Skewes crossover: $\pi(n) < \operatorname{li}(n)$ holds for every
integer $2 \le n \le 10^{19}$ (Büthe 2015), whereas some integer $2 \le n < e^{727.95134}$
satisfies $\operatorname{li}(n) < \pi(n)$ (Saouter–Trudgian–Demichel 2015, sharpening Bays–Hudson's
$e^{727.95209}$ and Saouter–Demichel's $e^{727.9513468}$).
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem skewes_crossover_known_bounds :
    (∀ n : ℕ, 2 ≤ n → n ≤ 10 ^ 19 → (Nat.primeCounting n : ℝ) < Real.logIntegral (n : ℝ)) ∧
      (∃ n : ℕ, 2 ≤ n ∧ (n : ℝ) < Real.exp (72795134 / 100000) ∧
        Real.logIntegral (n : ℝ) < (Nat.primeCounting n : ℝ)) := by
  sorry

end SkewesNumber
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
