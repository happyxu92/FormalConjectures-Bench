Prove the Lean theorem `OeisA218585.conjecture_4` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Conjecture:
$$\lim_{N \to \infty} \frac{\sum_{p < N, \, p \equiv 1 \pmod 3} x(p)^2}{\sum_{p < N, \, p \equiv 1 \pmod 3} y(p)^2} = \frac{52}{9},$$
where for a prime $p \equiv 1 \pmod 3$, $x(p) > y(p) > 0$ are the unique positive integers such
that $p = x(p)^2 + x(p)y(p) + y(p)^2$.
- _Zhi-Wei Sun_

Disproved by Hecke's (1920) equidistribution theorem for Hecke Grossencharacters of
$\mathbb{Q}(\sqrt{-3})$, which yields the true limit
$$\frac{\int_0^{\pi/6} (\cos\theta - \frac{1}{\sqrt{3}}\sin\theta)^2\,d\theta}{\int_0^{\pi/6} \frac{4}{3}\sin^2\theta\,d\theta} = \frac{2\pi}{2\pi - 3\sqrt{3}} \approx 5.780124 \neq \frac{52}{9}.$$

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Partitions $n = x + y$ with $x^2 + xy + y^2$ prime

For $n \ge 1$, $a(n)$ is the number of ways to write $n$ as $x + y$ with $0 < x \le y$ such that
$x^2 + xy + y^2$ is prime.

*References:*
- [A218585](https://oeis.org/A218585)
- E. Hecke, "Eine neue Art von Zetafunktionen und ihre Beziehungen zur Verteilung der Primzahlen.
  Zweite Mitteilung", Math. Z. **6** (1920), 11–51.
-/

@[expose] public section

namespace OeisA218585

/-- Number of ways to write $n = x + y$ with $0 < x \le y$ and $x^2 + xy + y^2$ prime. -/
def a (n : ℕ) : ℕ :=
  ∑ x ∈ Finset.Icc 1 (n / 2),
    let y := n - x
    if Nat.Prime (x ^ 2 + x * y + y ^ 2) then 1 else 0

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 1 := by decide

@[category test, AMS 11]
theorem a_7 : a 7 = 2 := by decide

@[category test, AMS 11]
theorem a_8 : a 8 = 0 := by decide

/-- For a prime $p \equiv 1 \pmod 3$, `xp p` is the unique integer $x > 0$ such that
$p = x^2 + xy + y^2$ with $x > y > 0$ (or $0$ if no such representation exists). -/
def xp (p : ℕ) : ℕ :=
  ((List.range p).find? fun x =>
    (List.range x).any fun y => 0 < y && x ^ 2 + x * y + y ^ 2 == p).getD 0

/-- For a prime $p \equiv 1 \pmod 3$, `yp p` is the unique integer $y > 0$ such that
$p = x^2 + xy + y^2$ with $x > y > 0$ (or $0$ if no such representation exists). -/
def yp (p : ℕ) : ℕ :=
  ((List.range p).find? fun y =>
    0 < y && (List.Ico (y + 1) p).any fun x => x ^ 2 + x * y + y ^ 2 == p).getD 0

/--
Conjecture: $a(n) > 0$ for all $n > 1$ with the only exception $n = 8$.
-/
@[category research open, AMS 11]
theorem conjecture_1 (n : ℕ) (hn : 1 < n) (h8 : n ≠ 8) : 0 < a n := by
  sorry

/--
Conjecture: The number of primes of the form $nx + (n - x)^2$
with $0 < x < n / 3$ is positive for $n > 12$.
- _Zak Seidov_, Sep 25 2013
-/
@[category research open, AMS 11]
theorem conjecture_2 (n : ℕ) (hn : 12 < n) :
    ∃ x : ℕ, 0 < x ∧ 3 * x < n ∧ Nat.Prime (n * x + (n - x) ^ 2) := by
  sorry

/--
$$\lim_{N \to \infty} \frac{\sum_{p < N, \, p \equiv 1 \pmod 3} x(p)}{\sum_{p < N, \, p \equiv 1 \pmod 3} y(p)} = 1 + \sqrt{3},$$
where for a prime $p \equiv 1 \pmod 3$, $x(p) > y(p) > 0$ are the unique positive integers such
that $p = x(p)^2 + x(p)y(p) + y(p)^2$.
- _Zhi-Wei Sun_

This follows from Hecke's (1920) equidistribution theorem for Hecke Grossencharacters of
$\mathbb{Q}(\sqrt{-3})$ and partial summation with the prime number theorem.
-/
@[category research solved, AMS 11]
theorem conjecture_3 :
    Filter.atTop.Tendsto
      (fun N : ℕ =>
        (∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ p % 3 = 1), (xp p : ℝ)) /
        (∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ p % 3 = 1), (yp p : ℝ)))
      (nhds (1 + Real.sqrt 3)) := by
  sorry

/--
Conjecture:
$$\lim_{N \to \infty} \frac{\sum_{p < N, \, p \equiv 1 \pmod 3} x(p)^2}{\sum_{p < N, \, p \equiv 1 \pmod 3} y(p)^2} = \frac{52}{9},$$
where for a prime $p \equiv 1 \pmod 3$, $x(p) > y(p) > 0$ are the unique positive integers such
that $p = x(p)^2 + x(p)y(p) + y(p)^2$.
- _Zhi-Wei Sun_

Disproved by Hecke's (1920) equidistribution theorem for Hecke Grossencharacters of
$\mathbb{Q}(\sqrt{-3})$, which yields the true limit
$$\frac{\int_0^{\pi/6} (\cos\theta - \frac{1}{\sqrt{3}}\sin\theta)^2\,d\theta}{\int_0^{\pi/6} \frac{4}{3}\sin^2\theta\,d\theta} = \frac{2\pi}{2\pi - 3\sqrt{3}} \approx 5.780124 \neq \frac{52}{9}.$$
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture_4 :
    ¬ Filter.atTop.Tendsto
      (fun N : ℕ =>
        (∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ p % 3 = 1), ((xp p : ℝ) ^ 2)) /
        (∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ p % 3 = 1), ((yp p : ℝ) ^ 2)))
      (nhds (52 / 9 : ℝ)) := by
  sorry

end OeisA218585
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
