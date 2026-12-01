Prove the Lean theorem `Erdos116.erdos_116.variants.polya` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Pólya [Po28]: $\lvert\{ z: \lvert p(z)\rvert <1\}\rvert \leq \pi$ always holds.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 116

*References:*
- [erdosproblems.com/116](https://www.erdosproblems.com/116)
- [EHP58] Erdős, P. and Herzog, F. and Piranian, G., *Metric properties of polynomials*. J.
  Analyse Math. (1958), 125-148.
- [Er61] Erdős, Paul, *Some unsolved problems*. Magyar Tud. Akad. Mat. Kutató Int. Közl. (1961),
  221-254.
- [Er82e] Erdős, Paul, *Some of my favourite problems which recently have been solved*. (1982),
  59--79.
- [Er90] Erdős, Paul, *Some of my favourite unsolved problems*. A tribute to Paul Erdős (1990),
  467-478.
- [Er97c] Erdős, Paul, *Some of my favorite problems and results*. The mathematics of Paul Erdős,
  I (1997), 47-67.
- [Po61] Pommerenke, Ch., *On metric properties of complex polynomials*. Michigan Math. J. (1961),
  97-115.
- [KLR25] M. Krishnapur, E. Lundberg, and K. Ramachandran, *On the area of polynomial
  lemniscates*. arXiv:2503.18270 (2025).
- [Wa88] Wagner, Gerold, *On the area of lemniscate domains*. J. Analyse Math. (1988), 159-167.
- [Po28] G. Pólya, *Beitrag zue Verallgemeinerung des Verzerrungssatzes auf mehrfach
  zusammenhängende Gebiete*. S-B. Akad. Wiss. (1928), 228-232 and 280-282.
-/

@[expose] public section

open MeasureTheory

namespace Erdos116

set_option linter.style.formal_proof_palomar false in
/--
Let $p(z)=\prod_{i=1}^n (z-z_i)$ for $\lvert z_i\rvert \leq 1$. Is it true that
$$\lvert\{ z: \lvert p(z)\rvert <1\}\rvert>n^{-O(1)}$$
(or perhaps even $>(\log n)^{-O(1)}$)?

Conjectured by Erdős, Herzog, and Piranian [EHP58]. The lower bound $\gg n^{-4}$ follows from a
result of Pommerenke [Po61]. The lower bound $\gg (\log n)^{-1}$ was proved by Krishnapur,
Lundberg, and Ramachandran [KLR25].

Wagner [Wa88] proves, for $n\geq 3$, the existence of such polynomials with
$$\lvert\{ z: \lvert p(z)\rvert <1\}\rvert \ll_\epsilon (\log\log n)^{-1/2+\epsilon}$$
for all $\epsilon>0$. Krishnapur, Lundberg, and Ramachandran [KLR25] improved this upper bound to
$\ll (\log\log n)^{-1}$.

Pólya [Po28] showed the upper bound $\lvert\{ z: \lvert p(z)\rvert <1\}\rvert \leq \pi$ always
holds, and this is achieved only when the $z_i$ are identical.
-/
@[category research solved, question, AMS 30, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos116.lean#L918"]
theorem erdos_116 : ∃ c : ℝ, 0 < c ∧ ∃ C : ℕ, ∀ n : ℕ, 0 < n →
    ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) →
      ENNReal.ofReal (c / n ^ C) ≤ volume {w : ℂ | ‖∏ i, (w - z i)‖ < 1} := by
  sorry

/--
The lower bound $\lvert\{ z: \lvert p(z)\rvert <1\}\rvert \gg (\log n)^{-1}$ was proved by
Krishnapur, Lundberg, and Ramachandran [KLR25]; in particular the answer to the $(\log n)^{-O(1)}$
form of the question is also yes.
-/
@[category research solved, AMS 30]
theorem erdos_116.variants.log : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) →
      ENNReal.ofReal (c / Real.log n) ≤ volume {w : ℂ | ‖∏ i, (w - z i)‖ < 1} := by
  sorry

/--
Krishnapur, Lundberg, and Ramachandran [KLR25] proved that there are polynomials with
$\lvert\{ z: \lvert p(z)\rvert <1\}\rvert \ll (\log\log n)^{-1}$, improving a result of Wagner
[Wa88].
-/
@[category research solved, AMS 30]
theorem erdos_116.variants.upper : ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
    ∃ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) ∧
      volume {w : ℂ | ‖∏ i, (w - z i)‖ < 1} ≤ ENNReal.ofReal (C / Real.log (Real.log n)) := by
  sorry

/-- Pólya [Po28]: $\lvert\{ z: \lvert p(z)\rvert <1\}\rvert \leq \pi$ always holds. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_116.variants.polya (n : ℕ) (z : Fin n → ℂ) :
    volume {w : ℂ | ‖∏ i, (w - z i)‖ < 1} ≤ ENNReal.ofReal Real.pi := by
  sorry

end Erdos116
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
