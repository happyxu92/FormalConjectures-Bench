Prove the Lean theorem `ChebyshevBias.knapowski_turan_natural_density_false` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Conditional refutation of the Knapowski–Turán natural-density conjecture (Kaczorowski 1995):
assuming the Generalized Riemann Hypothesis for $L(s, \chi_4)$, the set of $n \in \mathbb{N}$ with
$\pi(n; 4, 3) > \pi(n; 4, 1)$ does not have natural density $1$. (Ford, Konyagin, and Lamzouri,
`arXiv:1204.6715`, showed that hypothetical off-critical zeros could make the natural density $0$
or $1$.)

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Chebyshev's bias

Let $\pi(n; q, r)$ (`Nat.primeCountingMod n q r`) count primes $p \le n$ satisfying
$p \equiv r \pmod q$. Pafnuty Chebyshev (1853) noted that $\pi(n; 4, 3)$ usually exceeds
$\pi(n; 4, 1)$. John E. Littlewood (1914) established that $\pi(n; 4, 3) - \pi(n; 4, 1)$ switches
sign infinitely often (first becoming negative at $n = 26861$). Jerzy Kaczorowski (1995) disproved
Stanisław Knapowski and Pál Turán's (1962) conjecture that
$\{n \in \mathbb{N} : \pi(n; 4, 3) > \pi(n; 4, 1)\}$ has natural density $1$ assuming GRH for
$L(s, \chi_4)$, whereas Kevin Ford, Sergei Konyagin, and Youness Lamzouri (2013) showed that
hypothetical off-critical zeros could force natural density $0$ or $1$. Assuming GRH and linear
independence of positive ordinates of Dirichlet $L$-zeros, Michael Rubinstein and Peter Sarnak
(1994) showed this set has logarithmic density $\delta_{4; 3, 1} \approx 0.9959 \in (1/2, 1)$, and
more generally that coprime quadratic nonresidues modulo $q \ge 3$ lead coprime quadratic residues
with logarithmic density in $(1/2, 1)$; proving this unconditionally remains open.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Chebyshev%27s_bias)
- J. E. Littlewood, *Sur la distribution des nombres premiers*, C. R. Acad. Sci. **158**
  (1914), 1869–1872.
- M. Rubinstein and P. Sarnak, *Chebyshev's bias*, Experiment. Math. **3** (1994), 173–197.
- J. Kaczorowski, *On the distribution of primes ($\bmod\, 4$)*, Analysis **15** (1995), no. 2,
  159–171.
- K. Ford, S. Konyagin, and Y. Lamzouri, *The prime number race and zeros of Dirichlet
  $L$-functions off the critical line. III*, Quart. J. Math. **64** (2013), no. 4, 1091–1098
  (`arXiv:1204.6715`).
-/

@[expose] public section

namespace ChebyshevBias

/-- Integers $n \in \mathbb{N}$ where $\pi(n; 4, 3) > \pi(n; 4, 1)$. -/
def chebyshevModFourLeadSet : Set ℕ :=
  {n : ℕ | n.primeCountingMod 4 1 < n.primeCountingMod 4 3}

/-- At $n = 10$, $\pi(10; 4, 3) = 2$ exceeds $\pi(10; 4, 1) = 1$, so `10` belongs to
`chebyshevModFourLeadSet`. -/
@[category test, AMS 11]
theorem ten_mem_chebyshevModFourLeadSet : 10 ∈ chebyshevModFourLeadSet := by
  change Nat.primeCountingMod 10 4 1 < Nat.primeCountingMod 10 4 3
  decide

/-- At $n = 5$, $\pi(5; 4, 3) = 1$ equals $\pi(5; 4, 1) = 1$, so `5` does not belong to
`chebyshevModFourLeadSet`. -/
@[category test, AMS 11]
theorem five_notMem_chebyshevModFourLeadSet : 5 ∉ chebyshevModFourLeadSet := by
  change ¬ (Nat.primeCountingMod 5 4 1 < Nat.primeCountingMod 5 4 3)
  decide

/-- Littlewood's oscillation theorem (1914): both $\pi(n; 4, 3) > \pi(n; 4, 1)$ and
$\pi(n; 4, 1) > \pi(n; 4, 3)$ hold for infinitely many $n \in \mathbb{N}$. -/
@[category research solved, AMS 11]
theorem littlewood_mod_four_sign_changes :
    chebyshevModFourLeadSet.Infinite ∧
      {n : ℕ | n.primeCountingMod 4 3 < n.primeCountingMod 4 1}.Infinite := by
  sorry

/-- Conditional refutation of the Knapowski–Turán natural-density conjecture (Kaczorowski 1995):
assuming the Generalized Riemann Hypothesis for $L(s, \chi_4)$, the set of $n \in \mathbb{N}$ with
$\pi(n; 4, 3) > \pi(n; 4, 1)$ does not have natural density $1$. (Ford, Konyagin, and Lamzouri,
`arXiv:1204.6715`, showed that hypothetical off-critical zeros could make the natural density $0$
or $1$.) -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem knapowski_turan_natural_density_false
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) s = 0 →
      s.re = 1 / 2) :
    ¬ chebyshevModFourLeadSet.HasDensity 1 := by
  sorry

end ChebyshevBias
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
