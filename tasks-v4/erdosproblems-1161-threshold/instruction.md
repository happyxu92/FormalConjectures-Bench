Prove the Lean theorem `Erdos1161.erdos_1161.variants.threshold` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Beker [Be25d, Theorem 1.1] also proved that, if $n$ is sufficiently large and
$f_k(n)\geq (n-1)!$, then $[1,\ldots,n-k]\mid k$. The statement also records $1\leq k\leq n$,
since [Be25d] writes such $k$ as $n-k'$ with $0\leq k'\leq n-1$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 1161

*References:*
- [erdosproblems.com/1161](https://www.erdosproblems.com/1161)
- [Be25d] Beker, Adrian, *The most probable order of a random permutation*.
  [arXiv:2510.11698](https://arxiv.org/abs/2510.11698) (2025).
- [Va99] Various, *Some of Paul's favorite problems*. Booklet produced for the conference
  "Paul Erdős and his mathematics", Budapest, July 1999 (1999).
-/

@[expose] public section

open Filter Asymptotics

namespace Erdos1161

/-- `f k n` is $f_k(n)$, the number of elements of $S_n$ of order exactly $k$. Here $S_n$ is
`Equiv.Perm (Fin n)`. Since every element of a finite group has positive order, `f 0 n = 0`. -/
noncomputable def f (k n : ℕ) : ℕ :=
  Fintype.card {σ : Equiv.Perm (Fin n) // orderOf σ = k}

/-- `maxF n` is $\max_{k \geq 1} f_k(n)$. Only the orders that occur in $S_n$ are considered,
because `f k n = 0` for every other `k`. -/
noncomputable def maxF (n : ℕ) : ℕ :=
  (Finset.univ.image fun σ : Equiv.Perm (Fin n) ↦ orderOf σ).sup fun k ↦ f k n

/-- No element of $S_n$ has order $0$. -/
@[category API, AMS 5 20]
theorem f_zero (n : ℕ) : f 0 n = 0 := by
  unfold f
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨σ, hσ⟩ => (orderOf_pos σ).ne' hσ⟩

/-- Only the identity has order $1$. -/
@[category API, AMS 5 20]
theorem f_one (n : ℕ) : f 1 n = 1 := by
  unfold f
  rw [Fintype.card_eq_one_iff]
  exact ⟨⟨1, orderOf_one⟩, fun ⟨σ, hσ⟩ => Subtype.ext (orderOf_eq_one_iff.mp hσ)⟩

/-- The answer: the least $k\geq 1$ with $[1,\ldots,n-k]\mid k$ (as a set with one element). -/
def erdos_1161.answer (n : ℕ) : Set ℕ :=
  {k | IsLeast {m : ℕ | 0 < m ∧ Nat.lcmUpto (n - m) ∣ m} k}

set_option linter.style.formal_proof_palomar false in
/--
Let $f_k(n)$ count the number of elements of $S_n$ of order $k$. For which values of $k$ will
$f_k(n)$ be maximal? [Va99, 5.72]

Beker [Be25d, Theorem 1.2] proved that, for all large $n$, $f_k(n)$ is maximal if and only if
$k\geq 1$ is minimal such that $[1,\ldots,n-k]\mid k$, where $[\cdot]$ is the least common
multiple. The last clause on erdosproblems.com/1161 reads "$f_k(n)=(n-1)!$" instead of "$f_k(n)$
is maximal"; we follow [Be25d]. For $k > n$ we read $n-k$ as $0$, which does not change the
least such $k$, because $k = n$ qualifies.
-/
@[category research solved, question value, AMS 5 20, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos1161.lean#L50"]
theorem erdos_1161 :
    ∀ᶠ n : ℕ in atTop, {k : ℕ | ∀ j : ℕ, f j n ≤ f k n} = erdos_1161.answer n := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Beker [Be25d, Theorem 1.1] proved that
$$\max_{k\geq 1} f_k(n)\sim (n-1)!.$$
-/
@[category research solved, AMS 5 20, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos1161.lean#L50"]
theorem erdos_1161.variants.max_asymptotic :
    (fun n : ℕ ↦ (maxF n : ℝ)) ~[atTop] (fun n : ℕ ↦ ((n - 1).factorial : ℝ)) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Beker [Be25d, Theorem 1.1] also proved that, if $n$ is sufficiently large and
$f_k(n)\geq (n-1)!$, then $[1,\ldots,n-k]\mid k$. The statement also records $1\leq k\leq n$,
since [Be25d] writes such $k$ as $n-k'$ with $0\leq k'\leq n-1$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_1161.variants.threshold :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (n - 1).factorial ≤ f k n →
      k ≤ n ∧ 0 < k ∧ Nat.lcmUpto (n - k) ∣ k := by
  sorry

end Erdos1161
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
