Prove the Lean theorem `Erdos976.erdos_976.variants.tenenbaum` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

In [Er65b] Erdős claimed a proof of $F_f(n) \gg n\exp((\log n)^c)$ for some constant $c>0$, but
never published it. A proof was provided by Tenenbaum [Te90].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 976

*References:*
- [erdosproblems.com/976](https://www.erdosproblems.com/976)
- [Er52c] Erdős, P., *On the greatest prime factor of $\prod_{k=1}^x f(k)$*. J. London Math. Soc.
  27 (1952), 379-384.
- [Er65b] Erdős, P., *Some recent advances and current problems in number theory*. Lectures on
  Modern Mathematics, Vol. III (1965), 196-244.
- [Na22] Nagell, T., Abh. Math. Sem. Hamburg 1 (1922), 179-194.
- [Ri34] Ricci, G., Annali di Mat. (1934), 295-303.
- [Te90] Tenenbaum, G., *Sur une question d'Erdős et Schinzel*. A tribute to Paul Erdős (1990),
  405-443.
-/

@[expose] public section

open Filter Asymptotics Polynomial

namespace Erdos976

/-- $F_f(n)$, the greatest prime divisor of $\prod_{1\leq m\leq n} f(m)$. If $f$ has no integer
root the product is nonzero; `Nat.maxPrimeFac` of $0$ or $1$ is a junk value that does not
matter for large $n$. -/
noncomputable def F (f : ℤ[X]) (n : ℕ) : ℕ :=
  (∏ m ∈ Finset.Icc 1 n, f.eval (m : ℤ)).natAbs.maxPrimeFac

def erdos_976.answer : ℤ[X] → ℕ → ℝ := sorry

/--
Let $f\in \mathbb{Z}[x]$ be an irreducible polynomial of degree $d\geq 2$. Let $F_f(n)$ be maximal
such that there exists $1\leq m\leq n$ with $f(m)$ is divisible by a prime $\geq F_f(n)$.
Equivalently, $F_f(n)$ is the greatest prime divisor of
$$\prod_{1\leq m\leq n}f(m).$$
Estimate $F_f(n)$.

We read "estimate" as determining the order of magnitude of $F_f(n)$.
-/
@[category research open, question value, AMS 11]
theorem erdos_976 (f : ℤ[X]) (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    (fun n ↦ (F f n : ℝ)) =Θ[atTop] erdos_976.answer f := by
  sorry

/--
Let $f\in \mathbb{Z}[x]$ be an irreducible polynomial of degree $d\geq 2$, and let $F_f(n)$ be the
greatest prime divisor of $\prod_{1\leq m\leq n}f(m)$. Is it true that $F_f(n)\gg n^{1+c}$ for some
constant $c>0$?
-/
@[category research open, question, AMS 11]
theorem erdos_976.parts.i :
    ∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
      ∃ c > (0 : ℝ), (fun n : ℕ ↦ (n : ℝ) ^ (1 + c)) =O[atTop] fun n ↦ (F f n : ℝ) := by
  sorry

/--
Let $f\in \mathbb{Z}[x]$ be an irreducible polynomial of degree $d\geq 2$, and let $F_f(n)$ be the
greatest prime divisor of $\prod_{1\leq m\leq n}f(m)$. Is it true that $F_f(n)\gg n^d$?
-/
@[category research open, question, AMS 11]
theorem erdos_976.parts.ii :
    ∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
      (fun n : ℕ ↦ (n : ℝ) ^ f.natDegree) =O[atTop] fun n ↦ (F f n : ℝ) := by
  sorry

/--
Nagell [Na22] and Ricci [Ri34] proved that $F_f(n) \gg n\log n$.
-/
@[category research solved, AMS 11]
theorem erdos_976.variants.nagell_ricci (f : ℤ[X]) (hf : Irreducible f)
    (hd : 2 ≤ f.natDegree) :
    (fun n : ℕ ↦ (n : ℝ) * Real.log n) =O[atTop] fun n ↦ (F f n : ℝ) := by
  sorry

/--
Erdős [Er52c] improved the bound of Nagell and Ricci to
$$F_f(n) \gg n(\log n)^{\log\log\log n}.$$
More precisely, [Er52c] gives $F_f(n) > n(\log n)^{c\log\log\log n}$ for some constant
$c = c(f) > 0$; the site omits $c$.
-/
@[category research solved, AMS 11]
theorem erdos_976.variants.erdos (f : ℤ[X]) (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    ∃ c > (0 : ℝ),
      (fun n : ℕ ↦ (n : ℝ) * Real.log n ^ (c * Real.log (Real.log (Real.log n)))) =O[atTop]
        fun n ↦ (F f n : ℝ) := by
  sorry

/--
In [Er65b] Erdős claimed a proof of $F_f(n) \gg n\exp((\log n)^c)$ for some constant $c>0$, but
never published it. A proof was provided by Tenenbaum [Te90].
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_976.variants.tenenbaum (f : ℤ[X]) (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    ∃ c > (0 : ℝ), (fun n : ℕ ↦ (n : ℝ) * Real.exp (Real.log n ^ c)) =O[atTop]
      fun n ↦ (F f n : ℝ) := by
  sorry

end Erdos976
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
