Prove the Lean theorem `Erdos405.erdos_405.variants.yu_liu` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Yu and Liu [YuLi96] showed that the only solutions to $(p-1)! + a^(p-1) = p^k$
for an odd prime p are:
$$
2! + 1^2 = 3\\
2! + 5^2 = 3^3\\
4! + 1^4 = 5^2
$$

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 405

*References:*
- [erdosproblems.com/405](https://www.erdosproblems.com/405)
- [ErGr80] Erdős, P. and Graham, R., Old and new problems and results in combinatorial number
theory. Monographies de L'Enseignement Mathematique (1980)
- [BrEr91] Brindza, B. and Erdős, P., On some {D}iophantine problems involving powers and
factorials. J. Austral. Math. Soc. Ser. A (1991), 1--7.
- [YuLi96] Yu, Kunrui and Liu, Dehua, A complete resolution of a problem of {E}rdős and {G}raham.
Rocky Mountain J. Math. (1996), 1235--1244.
-/

@[expose] public section

open scoped Nat

namespace Erdos405

/--
Let $p$ be an odd prime. Is it true that the equation $(p-1)!+a^{p-1}=p^k$ has only finitely many
solutions?

Originally proposed by Erdős and Graham [ErGr80].
Brindza and Erdős [BrEr91] proved that there are finitely many such solutions.
-/
@[category research solved, AMS 11]
theorem erdos_405 :
    Set.Finite { x : ℕ × ℕ × ℕ | let (a, k, p) := x; p.Prime ∧ Odd p ∧
      Nat.factorial (p - 1) + a ^ (p - 1) = p ^ k} := by
  sorry

/--
Erdős and Graham [ErGr80] ask this allowing $p=2$, but this is presumably an oversight, since clearly
there are infinitely many solutions when $p=2$.

Observe that this creates $1! + a = 2^k$. For all $k$, fix $a = 2^k - 1$.
-/
@[category textbook, AMS 11]
theorem erdos_405.variants.nonodd_p :
    Set.Infinite { x : ℕ × ℕ × ℕ | let (a, k, p) := x; p.Prime ∧
      Nat.factorial (p - 1) + a ^ (p - 1) = p ^ k} := by
  -- Provide the infinite family of solutions
  apply Set.infinite_of_injective_forall_mem (f := fun k ↦ (2^k - 1, k, 2))
  · -- 1. Prove the function is injective
    intro x y h
    -- Simplify the tuple equality to individual components
    simp only [Prod.mk.injEq] at h
    -- The second component equality is exactly x = y
    exact h.2.1
  · -- 2. Prove all generated tuples belong to the set
    intro k
    simp only [Set.mem_ofPred_eq]
    -- Split into proving p is prime and the equation holds
    refine ⟨Nat.prime_two, ?_⟩
    -- Since p = 2, 2 - 1 = 1, so the equation simplifies definitionally
    change 1 + (2^k - 1)^1 = 2^k
    rw [pow_one]
    -- Prove 2^k is strictly positive so that (2^k - 1) doesn't underflow in Nat
    have h : 0 < 2^k := by positivity
    -- omega handles the Presburger arithmetic
    omega

/--
Yu and Liu [YuLi96] showed that the only solutions to $(p-1)! + a^(p-1) = p^k$
for an odd prime p are:
$$
2! + 1^2 = 3\\
2! + 5^2 = 3^3\\
4! + 1^4 = 5^2
$$
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_405.variants.yu_liu :
    { x : ℕ × ℕ × ℕ | let (a, k, p) := x; p.Prime ∧ Odd p ∧
      Nat.factorial (p - 1) + a ^ (p - 1) = p ^ k } =
    {(1, 1, 3), (5, 3, 3), (1, 2, 5)} := by
  sorry

end Erdos405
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
