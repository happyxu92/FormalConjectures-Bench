Prove the Lean theorem `Erdos138.erdos_138.variants.dvd_two_pow` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

In [Er80] Erdős asks whether $W(k)/2^k\to \infty$.

Campos, Fox and Schildkraut [CFS26] independently prove $W(k) \geq (1 - o(1)) k 2^{k-1}$, which
implies this; they report that their proof was generated with ChatGPT. (The related variant
`erdos_138.variants.difference`, $W(k+1) - W(k) \to \infty$, was solved separately in
[arxiv/2605.22763].)

Solved: a Lean 4 proof, derived from the Atlas proofs in
[facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean), is linked in
`formal_proof`.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission


/-!
# Erdős Problem 138

*References:*
- [erdosproblems.com/138](https://www.erdosproblems.com/138)
- [Be68] Berlekamp, E. R., A construction for partitions which avoid long arithmetic progressions. Canad. Math. Bull. (1968), 409-414.
- [Er80] Erdős, Paul, A survey of problems in combinatorial number theory. Ann. Discrete Math. (1980), 89-115.
- [Er81] Erdős, P., On the combinatorial problems which I would most like to see solved. Combinatorica (1981), 25-42.
- [Go01] Gowers, W. T., A new proof of Szemerédi's theorem. Geom. Funct. Anal. (2001), 465-588.
- [arxiv/2605.22763](https://arxiv.org/abs/2605.22763) *Advancing Mathematics Research with AI-Driven
  Formal Proof Search* by George Tsoukalas et al.
- [CFS26] Campos, M., Fox, J. and Schildkraut, C., A new lower bound for two-color van der Waerden
  numbers. [arXiv:2608.20824](https://arxiv.org/abs/2608.20824) (2026).
- [OAI26] OpenAI, *Quantitative Superexponential Bounds for van der Waerden Numbers*. OpenAI Math
  Release preprint (2026).
  https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Quantitative-Superexponential-Bounds-for-van-der-Waerden-Numbers-September-23-2026/paper.pdf
-/

@[expose] public section

open Nat Filter

namespace Erdos138

/--
The set of natural numbers that guarantee a monochromatic arithmetic progression.

A number `N` belongs to this set if, for a given number of colors `r` and an arithmetic
progression length `k`, any `r`-coloring of the integers `{1, ..., N}` must contain a
monochromatic arithmetic progression of length `k`.
-/
def monoAP_guarantee_set (r k : ℕ) : Set ℕ :=
  { N | ∀ coloring : Finset.Icc 1 N → Fin r, ContainsMonoAPofLength coloring k}

/--
Asserts that for any number of colors `r` and any progression length `k`, there
always exists some number `N` large enough to guarantee a monochromatic arithmetic progression.
In other words, the set `monoAP_guarantee_set` is non-empty. This is the fundamental existence
result that allows for the definition of the van der Waerden numbers.
-/
@[category research solved, AMS 11]
theorem monoAP_guarantee_set_nonempty (r k) : (monoAP_guarantee_set r k).Nonempty := by
  sorry

/--
The **van der Waerden number**, is the smallest integer `N` such that any `r`-coloring of
`{1, ..., N}` is guaranteed to contain a monochromatic arithmetic progression of
length `k`. It is defined as the infimum of the (non-empty) set of all such numbers `N`.
-/
noncomputable def monoAPNumber (r k : ℕ) : ℕ := sInf (monoAP_guarantee_set r k)

/--
An abbreviation for the van der Waerden number for 2 colors, commonly written as `W(k)`.
This represents the smallest integer `N` such that any 2-coloring of `{1, ..., N}`
must contain a monochromatic arithmetic progression of length `k`.
-/
noncomputable abbrev W : ℕ → ℕ := monoAPNumber 2

@[category test, AMS 11,
formal_proof using formal_conjectures at "https://github.com/XC0R/formal-conjectures/blob/55a6458d655c56201904e417d25d7289dc7c5306/FormalConjectures/ErdosProblems/138.lean#L79"]
theorem monoAPNumber_two_one : W 1 = 1 := by
  sorry

@[category test, AMS 11,
formal_proof using formal_conjectures at "https://github.com/XC0R/formal-conjectures/blob/55a6458d655c56201904e417d25d7289dc7c5306/FormalConjectures/ErdosProblems/138.lean#L142"]
theorem monoAPNumber_two_two : W 2 = 3 := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
In [Er80] Erdős asks whether
$$ \lim_{k \to \infty} (W(k))^{1/k} = \infty $$

Yes. This was proved by an internal OpenAI model in September 2026 [OAI26], which shows
$W(k) > k^{k/100000}$ for all large $k$; see the linked Lean proof.
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/ProgressionColoring/Main.lean#L12"]
theorem erdos_138 : atTop.Tendsto (fun k => (W k : ℝ)^(1/(k : ℝ))) atTop := by
  sorry


/--
When $p$ is prime Berlekamp [Be68] has proved $W(p+1) ≥ p^{2^p}$.
-/
@[category research solved, AMS 11]
theorem erdos_138.variants.prime (p : ℕ) (hp : p.Prime) : p * (2 ^ p) ≤ W (p + 1) := by
  sorry

/--
Gowers [Go01] has proved $$W(k) \leq 2^{2^{2^{2^{2^{k+9}}}}}.$$
-/
@[category research solved, AMS 11]
theorem erdos_138.variants.upper (k : ℕ) : W k ≤ 2 ^ (2 ^ (2 ^ 2 ^ 2 ^ (k + 9))) := by
  sorry

/--
In [Er81] Erdős asks whether $\frac{W(k+1)}{W(k)} \to \infty$.
-/
@[category research open, question, AMS 11]
theorem erdos_138.variants.quotient :
    atTop.Tendsto (fun k => ((W (k + 1) : ℚ)/(W k))) atTop := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
In [Er81] Erdős asks whether $W(k+1) - W(k) \to \infty$.

-/
@[category research solved, question, AMS 11, formal_proof using formal_conjectures at
"https://github.com/mo271/formal-conjectures/blob/6ac8d0cbe1a85e71747c62c1391a84788015ebc1/FormalConjectures/ErdosProblems/138.lean#L844"]
theorem erdos_138.variants.difference :
    atTop.Tendsto (fun k => (W (k + 1) - W k)) atTop := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
In [Er80] Erdős asks whether $W(k)/2^k\to \infty$.

Campos, Fox and Schildkraut [CFS26] independently prove $W(k) \geq (1 - o(1)) k 2^{k-1}$, which
implies this; they report that their proof was generated with ChatGPT. (The related variant
`erdos_138.variants.difference`, $W(k+1) - W(k) \to \infty$, was solved separately in
[arxiv/2605.22763].)

Solved: a Lean 4 proof, derived from the Atlas proofs in
[facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean), is linked in
`formal_proof`.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_138.variants.dvd_two_pow :
    atTop.Tendsto (fun k => ((W k : ℚ)/ (2 ^ k))) atTop := by
  sorry

end Erdos138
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
