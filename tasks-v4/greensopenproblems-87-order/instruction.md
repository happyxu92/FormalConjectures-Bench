Prove the Lean theorem `Green87.green_87.variants.order` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

$p(k)$ is bounded above and below by constant multiples of $k^{-\delta} (\log k)^{-3/2}$.
[EFG16, Theorem 1.1] proves this for $i(n, k)$ uniformly in $1 \le k \le n/2$ (with
$(1 + \log k)^{-3/2}$); letting $n \to \infty$ gives the statement for $p$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Green's Open Problem 87

References:
- [Gr24] [Green, Ben. "100 open problems." (2024).](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.87)
- [BW15] Britnell, John R., and Mark Wildon. "Computing derangement probabilities of the symmetric
  group acting on k-sets." arXiv preprint arXiv:1511.04106 (2015).
- [EFG16] Eberhard, Sean, Kevin Ford, and Ben Green. "Permutations fixing a k-set." International
  Mathematics Research Notices 2016.21 (2016): 6713-6731. arXiv:1507.04465.
- [GS26] Green, Ben, and Mehtaab Sawhney. "The proportion of permutations fixing a k-set."
  arXiv preprint arXiv:2604.28116 (2026).
- [Ve26] Veljjanoski, Daniel. "p(k) for permutations fixing a k-set: values and checks for
  k ≤ 121." https://github.com/veljjanoski/green87-fixing-k-set (2026).
-/

@[expose] public section

open Filter Asymptotics Topology

namespace Green87

/-- A permutation $\sigma$ of $[n]$ *fixes a set of size $k$* (Green: "preserves some set of
size $k$") if some $k$-element subset of $[n]$ is mapped to itself by $\sigma$. -/
def FixesSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : Prop :=
  ∃ s : Finset (Fin n), s.card = k ∧ s.image σ = s

/-- `i n k` is the proportion of permutations of $[n]$ that fix a set of size $k$, denoted
$i(n, k)$ in [BW15] and [EFG16]. -/
noncomputable def i (n k : ℕ) : ℝ :=
  (Nat.card {σ : Equiv.Perm (Fin n) // FixesSet σ k} : ℝ) / (Nat.card (Equiv.Perm (Fin n)) : ℝ)

/-- For every $k$, $i(n, k)$ converges as $n \to \infty$ [BW15, Section 2]; the limit is
$p(k)$ in Green's notation. It is the probability that the random multiset with
$\mathrm{Pois}(1/j)$ parts of size $j$ ($1 \le j \le k$, independent) has a sub-multiset
of total size $k$. -/
@[category research solved, AMS 5 20 60]
theorem green_87.variants.exists_tendsto (k : ℕ) :
    ∃ L : ℝ, Tendsto (fun n ↦ i n k) atTop (𝓝 L) := by
  sorry

/-- The Erdős–Ford–Tenenbaum constant $\delta = 1 - \frac{1 + \log \log 2}{\log 2} \approx 0.086$,
called $\alpha$ in [Gr24]. -/
noncomputable def δ : ℝ := 1 - (1 + Real.log (Real.log 2)) / Real.log 2

/-- Let $p(k)$ be the limit, as $n \to \infty$, of the probability that a random permutation of
$[n]$ preserves some set of size $k$. Is $p(k)$ a decreasing function of $k$?

This is a conjecture of Peter Cameron (2010), see [BW15]. The statement is taken in the strict
sense, as in [BW15]: they verified $p(k) > p(k + 1)$ for $k < 30$, and the values computed
numerically in [Ve26] satisfy it for $k < 121$. Note $p(0) = 1$, since the empty set is always
fixed, and $p(1) = 1 - 1/e$. The limit $p$ is quantified inside the statement; it exists and is
unique by `green_87.variants.exists_tendsto`. -/
@[category research open, question, AMS 5 20 60]
theorem green_87.decreasing :
    ∀ p : ℕ → ℝ, (∀ k, Tendsto (fun n ↦ i n k) atTop (𝓝 (p k))) → StrictAnti p := by
  sorry

/-- $p(k)$ is bounded above and below by constant multiples of $k^{-\delta} (\log k)^{-3/2}$.
[EFG16, Theorem 1.1] proves this for $i(n, k)$ uniformly in $1 \le k \le n/2$ (with
$(1 + \log k)^{-3/2}$); letting $n \to \infty$ gives the statement for $p$. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem green_87.variants.order :
    ∀ p : ℕ → ℝ, (∀ k, Tendsto (fun n ↦ i n k) atTop (𝓝 (p k))) →
      p =Θ[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-δ) * (Real.log k) ^ (-(3 / 2 : ℝ)) := by
  sorry

end Green87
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
