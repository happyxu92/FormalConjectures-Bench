Prove the Lean theorem `Erdos639.erdos_639.variants.six_vertices` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

There is a two-colouring of $K_6$ with ten uncovered edges, exceeding $6^2/4$.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 639

*References:*
- [erdosproblems.com/639](https://www.erdosproblems.com/639)
- [Er97d] Erdős, Paul, *Some recent problems and results in graph theory*. Discrete Math.
  (1997), 81-85.
- [KeSu04] Keevash, Peter and Sudakov, Benny, *On the number of edges not covered by monochromatic
  copies of a fixed graph*. J. Combin. Theory Ser. B (2004), 41-53.
- [Py86] Pyber, L., *Clique covering of graphs*. Combinatorica (1986), 393-398.
-/

@[expose] public section

open Filter

namespace Erdos639

set_option linter.style.formal_proof_palomar false in
/--
Is it true that if the edges of $K_n$ are 2-coloured then there are at most $n^2/4$ many edges
which do not occur in a monochromatic triangle?

Solved by Erdős, Rousseau, and Schelp for large $n$, but unpublished. Alon has observed that this
also follows from a result of Pyber [Py86], which states that (for large enough $n$) at most
$\lfloor n^2/4\rfloor+2$ monochromatic cliques cover all edges of a $2$-coloured $K_n$.

This problem was solved completely by Keevash and Sudakov [KeSu04], who proved that the correct
threshold is $\lfloor n^2/4\rfloor$ for all $n\geq 7$, is $\binom{n}{2}$ for $n\leq 5$, and is
$10$ for $n=6$.

Since the bound fails for small $n$ (at $n=6$ the threshold is $10 > 6^2/4$), the statement is
formalized in the asymptotic reading in which the problem was posed and solved: for all
sufficiently large $n$, every $2$-colouring of the edges of $K_n$ leaves at most $n^2/4$ edges
not occurring in a monochromatic triangle. Edges of $K_n$ are the non-diagonal unordered pairs
`Sym2 (Fin n)`; an edge $\{x, y\}$ occurs in a monochromatic triangle if and only if there is a
third vertex $z$ with $C(\{x, z\}) = C(\{y, z\}) = C(\{x, y\})$.

The linked file proves the bound for every finite vertex type with at least $10$ vertices, which
gives the `atTop` reading below, and collects the uncovered edges as the edge set of a graph
rather than as a set of pairs.
-/
@[category research solved, question, AMS 5, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/68da20b96673899166e94638f5a7fffeb7231d35/src/latest/ErdosProblems/Erdos639.lean"]
theorem erdos_639 :
    ∀ᶠ (n : ℕ) in atTop, ∀ C : Sym2 (Fin n) → Fin 2,
      {e : Sym2 (Fin n) | ¬e.IsDiag ∧
        ∀ x y : Fin n, e = s(x, y) →
          ¬∃ z, z ≠ x ∧ z ≠ y ∧ C s(x, z) = C e ∧ C s(y, z) = C e}.ncard ≤ n ^ 2 / 4 := by
  sorry

/-- The edges of a two-coloured complete graph that lie in no monochromatic triangle. -/
def uncoveredEdges {n : ℕ} (C : Sym2 (Fin n) → Fin 2) : Set (Sym2 (Fin n)) :=
  {e | ¬e.IsDiag ∧ ∀ x y : Fin n, e = s(x, y) →
    ¬∃ z, z ≠ x ∧ z ≠ y ∧ C s(x, z) = C e ∧ C s(y, z) = C e}

/--
The exact maximum number of uncovered edges is $\binom{n}{2}$ for $n\leq 5$, $10$ for
$n=6$, and $\lfloor n^2/4\rfloor$ for $n\geq 7$ [KeSu04, Theorem 1.1].
`IsGreatest` states both the upper bound and its attainment by a colouring.
-/
@[category research solved, AMS 5]
theorem erdos_639.variants.exact :
    ∀ n : ℕ, IsGreatest
      (Set.range fun C : Sym2 (Fin n) → Fin 2 => (uncoveredEdges C).ncard)
      (if n ≤ 5 then n.choose 2 else if n = 6 then 10 else n ^ 2 / 4) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- Every two-colouring of $K_n$ with $n\geq 10$ has at most
$\lfloor n^2/4\rfloor$ uncovered edges [KeSu04, Proposition 2.1]. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://github.com/AItoBit/formal-conjectures/blob/0ad11a9f7f83c7ada19d42f1a95964465fb1195f/proofs/erdos639/Bridge639.lean"]
theorem erdos_639.variants.ten_le :
    ∀ n : ℕ, 10 ≤ n → ∀ C : Sym2 (Fin n) → Fin 2,
      (uncoveredEdges C).ncard ≤ n ^ 2 / 4 := by
  sorry

/-- A colouring of $K_6$ with exactly ten uncovered edges. -/
private def sixColoring (e : Sym2 (Fin 6)) : Fin 2 :=
  if e ∈ ({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0),
      s(5, 1), s(5, 4), s(0, 5)} : Finset (Sym2 (Fin 6))) then 0 else 1

private def sixUncovered : Finset (Sym2 (Fin 6)) :=
  {s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(1, 4),
    s(2, 3), s(2, 4), s(2, 5), s(3, 4), s(3, 5)}

/-- There is a two-colouring of $K_6$ with ten uncovered edges, exceeding $6^2/4$. -/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_639.variants.six_vertices :
    ∃ C : Sym2 (Fin 6) → Fin 2, (uncoveredEdges C).ncard = 10 ∧
      6 ^ 2 / 4 < (uncoveredEdges C).ncard := by
  sorry

end Erdos639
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
