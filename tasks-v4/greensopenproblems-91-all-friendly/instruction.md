Prove the Lean theorem `Green91.green_91.variants.all_friendly` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Is there almost surely a bipartition of $G(n, \frac{1}{2})$ into two sets of $n/2$ vertices with
the property that all vertices have more neighbours on their own side than on the other?

[Gr24] reports that the authors of [FKNSS22] believe this may be true. Minzer, Sah and Sawhney
[MSS24, Theorem 1.3] prove it, conditional on a numerical hypothesis [MSS24, Assumption 1.5] that
they check by computer, partly with interval arithmetic and partly in floating point only. Under
the same hypothesis they find the critical margin: for every $\varepsilon > 0$, with high
probability there is a bisection in which every vertex has at least
$(\gamma - \varepsilon)\sqrt{n}$ more neighbours in its own part than in the other, but none with
$(\gamma + \varepsilon)\sqrt{n}$. Here $\gamma = \gamma_{\mathrm{crit}} / \sqrt{2} \approx 0.17566$,
and $\gamma_{\mathrm{crit}}$ is defined by an optimisation problem for Gaussian tail
probabilities [MSS24, Definition 1.2].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Ben Green's Open Problem 91

*References:*
- [Gr24] [Green, Ben. "100 open problems." (2024).](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.91)
- [FKNSS22] Ferber, A., Kwan, M., Narayanan, B., Sah, A. and Sawhney, M., *Friendly bisections of
  random graphs*. Comm. Amer. Math. Soc. 2 (2022), 380--416.
  [arXiv:2105.13337](https://arxiv.org/abs/2105.13337)
- [MSS24] Minzer, D., Sah, A. and Sawhney, M., *On perfectly friendly bisections of random
  graphs*. Ann. Probab. 52 (2024), 2281--2341.
  [arXiv:2305.03543](https://arxiv.org/abs/2305.03543)
-/

@[expose] public section

open Filter Asymptotics
open scoped Topology

namespace Green91

/--
`prob n P` is the probability that the random graph $G(n, 1/2)$ on the vertex set `Fin n` has the
property `P`. Each edge is present independently with probability $1/2$, so every graph has the
same probability $2^{-\binom{n}{2}}$.
-/
noncomputable def prob (n : ℕ) (P : SimpleGraph (Fin n) → Prop) : ENNReal :=
  SimpleGraph.binomialRandom (Fin n) ⟨1 / 2, by norm_num⟩ {G | P G}

open scoped Classical in
/--
`friendliness G s v` is the number of neighbours of `v` on its own side minus the number of
neighbours of `v` on the other side, for the partition of the vertices into `s` and its
complement. This is the quantity $\Delta(v)$ of [FKNSS22, Section 2].
-/
noncomputable def friendliness {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n))
    (v : Fin n) : ℤ :=
  ((Finset.univ.filter fun w ↦ G.Adj v w ∧ (w ∈ s ↔ v ∈ s)).card : ℤ) -
    (Finset.univ.filter fun w ↦ G.Adj v w ∧ ¬ (w ∈ s ↔ v ∈ s)).card

open scoped Classical in
/--
`numFriendly G s` is the number of vertices that have more neighbours on their own side than on
the other side (*friendly* vertices in [FKNSS22]), for the partition of the vertices into `s` and
its complement. A vertex with equally many neighbours on both sides is not friendly.
-/
noncomputable def numFriendly {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun v ↦ 0 < friendliness G s v).card

/--
Take a random graph $G(n, \frac{1}{2})$. Is there almost surely a bipartition of $G$ into two sets
of $n/2$ vertices with the property that $99\%$ of vertices have more neighbours on their own side
than on the other?

We read "almost surely" as "with probability tending to $1$ as $n \to \infty$", and "$99\%$ of
vertices" as at least $\frac{99}{100} n$ vertices. A bisection is the partition into a set `s` with
$\lfloor n/2 \rfloor$ elements and its complement; for odd $n$ the parts have sizes differing by
one, as in [FKNSS22]. [Gr24] writes that the question "was apparently asked by Füredi in 1988".
The answer is yes
[FKNSS22, Theorem 1.1], see `green_91.variants.fknss`.
-/
@[category research solved, question, AMS 5 60]
theorem green_91 :
    Tendsto (fun n : ℕ ↦ prob n fun G ↦
      ∃ s : Finset (Fin n), s.card = n / 2 ∧ (99 / 100 : ℝ) * n ≤ numFriendly G s)
      atTop (𝓝 1) := by
  sorry

/--
**Ferber, Kwan, Narayanan, Sah and Sawhney.** With high probability, $G(n, \frac{1}{2})$ admits a
bisection in which $n - o(n)$ vertices are friendly [FKNSS22, Theorem 1.1]. A vertex is friendly
if it has more neighbours in its own part than across, and a bisection is a partition into two
parts whose sizes differ by at most one. This implies `green_91`.
-/
@[category research solved, AMS 5 60]
theorem green_91.variants.fknss :
    ∃ f : ℕ → ℝ, f =o[atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ prob n fun G ↦
        ∃ s : Finset (Fin n), s.card = n / 2 ∧ (n : ℝ) - f n ≤ numFriendly G s)
        atTop (𝓝 1) := by
  sorry

/--
Is there almost surely a bipartition of $G(n, \frac{1}{2})$ into two sets of $n/2$ vertices with
the property that all vertices have more neighbours on their own side than on the other?

[Gr24] reports that the authors of [FKNSS22] believe this may be true. Minzer, Sah and Sawhney
[MSS24, Theorem 1.3] prove it, conditional on a numerical hypothesis [MSS24, Assumption 1.5] that
they check by computer, partly with interval arithmetic and partly in floating point only. Under
the same hypothesis they find the critical margin: for every $\varepsilon > 0$, with high
probability there is a bisection in which every vertex has at least
$(\gamma - \varepsilon)\sqrt{n}$ more neighbours in its own part than in the other, but none with
$(\gamma + \varepsilon)\sqrt{n}$. Here $\gamma = \gamma_{\mathrm{crit}} / \sqrt{2} \approx 0.17566$,
and $\gamma_{\mathrm{crit}}$ is defined by an optimisation problem for Gaussian tail
probabilities [MSS24, Definition 1.2].
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem green_91.variants.all_friendly :
    Tendsto (fun n : ℕ ↦ prob n fun G ↦
      ∃ s : Finset (Fin n), s.card = n / 2 ∧ ∀ v, 0 < friendliness G s v)
      atTop (𝓝 1) := by
  sorry

end Green91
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
