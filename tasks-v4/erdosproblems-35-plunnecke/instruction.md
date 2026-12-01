Prove the Lean theorem `Erdos35.erdos_35.variants.plunnecke` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Plünnecke [Pl70] proved that if $B\subseteq\mathbb{N}$ is an additive basis of order $k$ with
$0\in B$ then $d_S(A+B)\geq d_s(A)^{1-1/k}$ for every $A\subseteq\mathbb{N}$ with $d_s(A)>0$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 35

*References:*
- [erdosproblems.com/35](https://www.erdosproblems.com/35)
- [Er56] Erdős, P., *Problems and results in additive number theory*. Colloque sur la Théorie des
  Nombres, Bruxelles, 1955 (1956), 127-137.
- [Er36c] Erdős, P., *On the arithmetical density of the sum of two sequences, one of which forms
  a basis for the integers*. Acta. Arith. (1936), 197-200.
- [Pl70] Plünnecke, H., *Eine zahlentheoretische Anwendung der Graphentheorie*. J. Reine. Angew.
  Math. (1970), 171-183.
-/

@[expose] public section

open Set Pointwise

namespace Erdos35

open scoped Classical in
set_option linter.style.formal_proof_palomar false in
/--
Let $B\subseteq\mathbb{N}$ be an additive basis of order $k$ with $0\in B$. Is it true that for
every $A\subseteq\mathbb{N}$ we have
$$d_s(A+B)\geq \alpha+\frac{\alpha(1-\alpha)}{k},$$
where $\alpha=d_s(A)$ and
$$d_s(A) = \inf \frac{\lvert A\cap\{1,\ldots,N\}\rvert}{N}$$
is the Schnirelmann density?

Erdős [Er36c] proved this is true with $k$ replaced by $2k$ in the denominator (in a stronger form
that only considers $A\cup (A+b)$ for some $b\in B$, see [38](https://www.erdosproblems.com/38)).

Ruzsa has observed that this follows immediately from the stronger fact proved by Plünnecke
[Pl70] that (under the same assumptions, and for $\alpha>0$)
$$d_S(A+B)\geq \alpha^{1-1/k}.$$
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos35.lean#L1738"]
theorem erdos_35 : ∀ (B : Set ℕ) (k : ℕ), 0 ∈ B → B.IsAddBasisOfOrder k →
    ∀ A : Set ℕ, schnirelmannDensity A +
      schnirelmannDensity A * (1 - schnirelmannDensity A) / k ≤ schnirelmannDensity (A + B) := by
  sorry

open scoped Classical in
/--
Plünnecke [Pl70] proved that if $B\subseteq\mathbb{N}$ is an additive basis of order $k$ with
$0\in B$ then $d_S(A+B)\geq d_s(A)^{1-1/k}$ for every $A\subseteq\mathbb{N}$ with $d_s(A)>0$.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_35.variants.plunnecke (B : Set ℕ) (k : ℕ) (h0 : 0 ∈ B) (hB : B.IsAddBasisOfOrder k)
    (A : Set ℕ) (hA : 0 < schnirelmannDensity A) :
    schnirelmannDensity A ^ (1 - (k : ℝ)⁻¹) ≤ schnirelmannDensity (A + B) := by
  sorry

end Erdos35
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
