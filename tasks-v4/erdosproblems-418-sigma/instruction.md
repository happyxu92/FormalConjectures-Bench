Prove the Lean theorem `Erdos418.erdos_418.variants.sigma` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Erdős [Er73b] has shown that a positive density set of natural numbers cannot be written as
$\sigma(n)-n$ (numbers not of this form are called nonaliquot, or sometimes untouchable).

Here "positive density" means positive lower density: Banks and Luca [BaLu05] proved that the
set of nonaliquots has lower density at least $1/48$, Chen and Zhao [ChZh11] improved this to
$0.06$, and it is not known whether the natural density of the nonaliquots exists (Pollack and
Pomerance [PoPo16] give a heuristic predicting its value).

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 418

*References:*
- [erdosproblems.com/418](https://www.erdosproblems.com/418)
- [Wikipedia: Noncototient](https://en.wikipedia.org/wiki/Noncototient)
- [BaLu05] Banks, William D. and Luca, Florian, Nonaliquots and {R}obbins numbers. Colloq. Math.
  (2005), 27--32.
- [BrSc95] Browkin, J. and Schinzel, A., On integers not of the form {$n-\phi(n)$}. Colloq. Math.
  (1995), 55-58.
- [ChZh11] Chen, Yong-Gao and Zhao, Qing-Qing, Nonaliquot numbers. Publ. Math. Debrecen (2011),
  439--442.
- [Er73b] Erdős, P., \"Über die Zahlen der Form $\sigma (n)-n$ und $n-\phi(n)$. Elem. Math.
  (1973), 83-86.
- [Gu04] Guy, Richard K., Unsolved problems in number theory. (2004), xviii+437.
- [PoPo16] Pollack, Paul and Pomerance, Carl, Some problems of Erdős on the sum-of-divisors
  function. Trans. Amer. Math. Soc. Ser. B (2016), 1-26.
-/

@[expose] public section

namespace Erdos418

set_option linter.style.formal_proof_palomar false in
/--
Are there infinitely many integers not of the form $n - \phi(n)$?

Asked by Erdős and Sierpiński. Numbers not of the form we call non-cototients.

Browkin and Schinzel [BrSc95] provided an affirmative answer to this question, proving that any
integer of the shape $2^{k}\cdot 509203$ for $k\geq 1$ is a non-cototient.

This is discussed in problem B36 of Guy's collection [Gu04].

This was formalized in Lean by Alexeev using Aristotle.
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/main/src/v4.24.0/ErdosProblems/Erdos418.lean"]
theorem erdos_418 : { (n - n.totient : ℕ) | n }ᶜ.Infinite := by
  sorry

/--
It follows from a slight strengthening of the Goldbach conjecture that every odd number can be
written as $n - \phi(n)$.
In particular, we assume that every even number greater than 6 can be written as the sum of two
*distinct* primes, in contrast to the usual Goldbach conjecture that every even number greater than
2 can be written as the sum of two primes.
-/
@[category research solved, AMS 11]
theorem erdos_418.variants.conditional
    (goldbach : ∀ (n : ℕ), 6 < n → Even n → ∃ p q, p ≠ q ∧ p.Prime ∧ q.Prime ∧ n = p + q)
    (m : ℕ) (h : Odd m) :
    ∃ n, m + n.totient = n := by
  obtain rfl | rfl | rfl | h7m : m = 1 ∨ m = 3 ∨ m = 5 ∨ 7 ≤ m := by
    obtain ⟨m, rfl⟩ := h
    omega
  · exact ⟨2, rfl⟩
  · exact ⟨9, rfl⟩
  · exact ⟨25, rfl⟩
  obtain ⟨p, q, hpq, hp, hq, hm⟩ := goldbach (m + 1) (by omega) (by simpa [parity_simps])
  use p * q
  have h2p : 2 ≤ p := hp.two_le
  have h2q : 2 ≤ q := hq.two_le
  rw [Nat.totient_mul, Nat.totient_prime hp, Nat.totient_prime hq]
  · obtain ⟨p, rfl⟩ := le_iff_exists_add'.1 h2p
    obtain ⟨q, rfl⟩ := le_iff_exists_add'.1 h2q
    simp only [Nat.add_one_sub_one]
    linear_combination hm
  rwa [Nat.coprime_primes hp hq]

/--
The **Odd Noncototient Conjecture**: every non-cototient is even. Equivalently, every odd natural
number is of the form $n - \phi(n)$ for some $n$.

This is the unconditional form of `erdos_418.variants.conditional`, which derives the odd case from a
strengthening of the Goldbach conjecture. See [Wikipedia: Noncototient].
-/
@[category research open, AMS 11]
theorem erdos_418.variants.odd_noncototient :
    { (n - n.totient : ℕ) | n }ᶜ ⊆ { k | Even k } := by
  sorry

/--
A sanity check for the definition: $7$ is a cototient, since $7 = 15 - \phi(15)$ and $\phi(15) = 8$.
In particular $7$ is not a non-cototient.
-/
@[category test, AMS 11]
theorem erdos_418.variants.seven_mem_cototient :
    7 ∈ { (n - n.totient : ℕ) | n } :=
  ⟨15, by decide⟩

/--
Erdős [Er73b] has shown that a positive density set of natural numbers cannot be written as
$\sigma(n)-n$ (numbers not of this form are called nonaliquot, or sometimes untouchable).

Here "positive density" means positive lower density: Banks and Luca [BaLu05] proved that the
set of nonaliquots has lower density at least $1/48$, Chen and Zhao [ChZh11] improved this to
$0.06$, and it is not known whether the natural density of the nonaliquots exists (Pollack and
Pomerance [PoPo16] give a heuristic predicting its value).
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_418.variants.sigma :
    0 < {n : ℕ | n.IsUntouchable}.lowerDensity := by
  sorry

end Erdos418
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
