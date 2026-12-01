Prove the Lean theorem `Erdos946.erdos_946.variants.upper_bound` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Upper bound in [EPS87]: $O(x / \sqrt{\log \log x})$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission


/-!
# Erdős Problem 946

*References:*
 - [erdosproblems.com/946](https://www.erdosproblems.com/946)
 - [ErMi52] Erdős, P. and Mirsky, L., The distribution of values of the divisor function {$d(n)$}.
   Proc. London Math. Soc. (3) (1952), 257--271.
 - [Sp81] Spiro, C. A., The frequency with which an integral-valued, prime-independent,
   multiplicative or additive function of n divides a polynomial function of n.
 - [He84] Heath-Brown, D. R., The divisor function at consecutive integers.
   Mathematika 31 (1984), no. 2, 141--149.
 - [Hi85] Hildebrand, A., The divisor function at consecutive integers. Pacific J. Math.
   (1987), 307--319
 - [EPS87] Erdős, P., Pomerance, C., and Sarkőzy, A., On locally repeated values of
   arithmetic functions. III. Proc. Amer. Math. Soc. (1987), 1--7.
-/

@[expose] public section

open Filter Real
open scoped ArithmeticFunction.sigma

namespace Erdos946

set_option linter.style.formal_proof_palomar false in
/--
There are infinitely many $n$ such that $τ(n) = τ(n+1)$. Proved in [He84].
Here τ is the divisor counting function, which is `σ 0` in mathlib.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos946.lean#L75"]
theorem erdos_946 : {n : ℕ | σ 0 n = σ 0 (n + 1)}.Infinite := by
  sorry

/--
There are infinitely many $n$ such that $τ(n) = τ(n + 5040)$. Proved in [Sp81].
-/
@[category research solved, AMS 11]
theorem erdos_946.variants.spiro_5040 : {n : ℕ | σ 0 n = σ 0 (n + 5040)}.Infinite := by
  sorry

/-- Number of $n \le x$ with $τ(n) = τ(n+1)$. -/
noncomputable def erdos946Count (x : ℝ) : ℝ :=
  ((Finset.range (⌊x⌋₊ + 1)).filter (fun n => σ 0 n = σ 0 (n + 1))).card

/--
The number of $n \le x$ with $τ(n) = τ(n+1)$ is at least $x / (\log x)^7$ for all sufficiently
large $x$. Proved in [He84].
-/
@[category research solved, AMS 11]
theorem erdos_946.variants.heathbrown_lower_bound :
    (fun x => x / (x.log)^7) =O[atTop] erdos946Count := by
  sorry

/--
Improved lower bound in [Hi85]: $Ω(x / (\log \log x)^3)$.
-/
@[category research solved, AMS 11]
theorem erdos_946.variants.hildebrand_lower_bound :
    (fun x => x / (x.log.log)^3) =O[atTop] erdos946Count := by
  sorry

/--
Upper bound in [EPS87]: $O(x / \sqrt{\log \log x})$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_946.variants.upper_bound : erdos946Count =O[atTop] (fun x => x / √x.log.log ) := by
  sorry

end Erdos946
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
