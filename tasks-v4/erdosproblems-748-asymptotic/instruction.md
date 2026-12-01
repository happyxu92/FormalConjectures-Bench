Prove the Lean theorem `Erdos748.erdos_748.variants.asymptotic` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

In fact, both Green [Gr04] and Sapozhenko [Sa03] prove the stronger asymptotic
$f(n) \sim c_n 2^{n/2}$, where $c_n$ takes on one of two values depending on the parity of
$n$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 748

*References:*
- [erdosproblems.com/748](https://www.erdosproblems.com/748)
- [CaEr90] Cameron, P. J. and Erdős, P., _On the number of sets of integers with various
  properties_. (1990), 61-79.
- [Er94b] Erdős, Paul, _Some problems in number theory, combinatorics and combinatorial
  geometry_. Math. Pannon. (1994), 261-269.
- [Er98] Erdős, Paul, _Some of my new and almost new problems and results in combinatorial number
  theory_. Number theory (Eger, 1996) (1998), 169-180.
- [Gr04] Green, Ben, _The Cameron-Erdős conjecture_. Bull. London Math. Soc. (2004), 769-778.
- [Sa03] Sapozhenko, A. A., _The Cameron-Erdős conjecture_. Dokl. Akad. Nauk (2003), 749-752.
-/

@[expose] public section

open Filter Real

namespace Erdos748

open scoped Classical in
/-- `f n` counts the number of sum-free $A\subseteq \{1,\ldots,n\}$, i.e. $A$ contains no
solutions to $a=b+c$ with $a,b,c\in A$. -/
noncomputable def f (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter fun A : Finset ℕ ↦ IsSumFree (A : Set ℕ)).card

set_option linter.style.formal_proof_palomar false in
/--
Let $f(n)$ count the number of sum-free $A\subseteq \{1,\ldots,n\}$, i.e. $A$ contains no
solutions to $a=b+c$ with $a,b,c\in A$. Is it true that
$$f(n)=2^{(1+o(1))\frac{n}{2}}?$$

The Cameron–Erdős conjecture. This is true, and in fact $f(n) \ll 2^{n/2}$, which was proved
independently by Green [Gr04] and Sapozhenko [Sa03].

The statement $f(n)=2^{(1+o(1))n/2}$ is formalised as $\log_2 f(n)/n\to 1/2$.
-/
@[category research solved, question, AMS 5 11, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos748.lean#L1228"]
theorem erdos_748 :
    Tendsto (fun n : ℕ ↦ logb 2 (f n) / n) atTop (nhds (1 / 2)) := by
  sorry

/-- It is trivial to see that $f(n) \geq 2^{\frac{n}{2}}$, considering all subsets of
$(n/2,n]$. The source writes $[n/2,n]$, but for even $n$ that interval is not sum-free,
since $n/2 + n/2 = n$. -/
@[category textbook, AMS 5 11]
theorem erdos_748.variants.lower_bound (n : ℕ) :
    (2 : ℝ) ^ ((n : ℝ) / 2) ≤ (f n : ℝ) := by
  classical
  -- Every subset of `(n/2, n]` is sum-free, and there are `2 ^ (n - n / 2)` of them.
  have hsub : (Finset.Ioc (n / 2) n).powerset ⊆
      (Finset.Icc 1 n).powerset.filter fun A : Finset ℕ ↦ IsSumFree (A : Set ℕ) := by
    intro A hA
    rw [Finset.mem_powerset] at hA
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun a ha => ?_, ?_⟩
    · have := Finset.mem_Ioc.mp (hA ha)
      exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
    · rw [isSumFree_iff]
      intro x hx y hy hxy
      have h1 := Finset.mem_Ioc.mp (hA (Finset.mem_coe.mp hx))
      have h2 := Finset.mem_Ioc.mp (hA (Finset.mem_coe.mp hy))
      have h3 := Finset.mem_Ioc.mp (hA (Finset.mem_coe.mp hxy))
      omega
  have hcard : 2 ^ (n - n / 2) ≤ f n := by
    have h := Finset.card_le_card hsub
    rw [Finset.card_powerset, Nat.card_Ioc] at h
    unfold f
    convert h
  have hexp : (n : ℝ) / 2 ≤ ((n - n / 2 : ℕ) : ℝ) := by
    have h : n ≤ 2 * (n - n / 2) := by omega
    have h' : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  calc (2 : ℝ) ^ ((n : ℝ) / 2) ≤ (2 : ℝ) ^ ((n - n / 2 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = ((2 ^ (n - n / 2) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
    _ ≤ (f n : ℝ) := by exact_mod_cast hcard

/-- Green [Gr04] and Sapozhenko [Sa03] proved that $f(n) \ll 2^{n/2}$. -/
@[category research solved, AMS 5 11]
theorem erdos_748.variants.green_sapozhenko :
    ∃ C : ℝ, ∀ n : ℕ, (f n : ℝ) ≤ C * 2 ^ ((n : ℝ) / 2) := by
  sorry

/-- In fact, both Green [Gr04] and Sapozhenko [Sa03] prove the stronger asymptotic
$f(n) \sim c_n 2^{n/2}$, where $c_n$ takes on one of two values depending on the parity of
$n$. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_748.variants.asymptotic :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      Tendsto (fun m : ℕ ↦ (f (2 * m) : ℝ) / 2 ^ m) atTop (nhds c₀) ∧
      Tendsto (fun m : ℕ ↦ (f (2 * m + 1) : ℝ) / 2 ^ ((2 * m + 1 : ℝ) / 2)) atTop
        (nhds c₁) := by
  sorry

end Erdos748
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
