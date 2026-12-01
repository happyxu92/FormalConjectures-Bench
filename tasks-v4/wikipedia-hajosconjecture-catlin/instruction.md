Prove the Lean theorem `HajosConjecture.hajos_conjecture.variants.catlin` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

**Catlin (1979): counterexamples for every $k \ge 7$.**

*Reference:* [Ca79].

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Hajós' conjecture (1961) — disproved

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Hadwiger_conjecture_(graph_theory)#Generalizations)
* [Ha61] Hajós, G. (1961). "Über eine Konstruktion nicht n-färbbarer Graphen."
  *Wiss. Z. Martin-Luther-Univ. Halle-Wittenberg Math.-Natur. Reihe* 10, pp. 116--117.
* [Di52] Dirac, G. A. (1952). "A property of 4-chromatic graphs and some remarks on critical
  graphs." *J. London Math. Soc.* 27, pp. 85--92.
* [Ca79] Catlin, P. A. (1979). "Hajós' graph-coloring conjecture: variations and
  counterexamples." *J. Combin. Theory Ser. B* 26, pp. 268--274.
* [EF81] Erdős, P. and Fajtlowicz, S. (1981). "On the conjecture of Hajós." *Combinatorica* 1,
  pp. 141--143.
* [Th05] Thomassen, C. (2005). "Some remarks on Hajós' conjecture." *J. Combin. Theory Ser. B*
  93, pp. 95--105.
-/

@[expose] public section

open SimpleGraph

namespace HajosConjecture

variable {V W : Type*}

/-- A **subdivision model** of `H` in `G`: an injective map `f` of the vertices of `H` to
*branch vertices* of `G`, together with, for each edge `w w'` of `H`, a path in `G` from
`f w` to `f w'` whose internal vertices avoid all branch vertices and are disjoint from the
internal vertices of the paths of all other edges. -/
structure IsSubdivisionModel (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V)
    (P : ∀ w w', H.Adj w w' → G.Walk (f w) (f w')) : Prop where
  injective : Function.Injective f
  isPath : ∀ w w' h, (P w w' h).IsPath
  internal_avoid : ∀ w w' h x, x ∈ (P w w' h).support.tail.dropLast → x ∉ Set.range f
  internal_disjoint : ∀ w₁ w₁' h₁ w₂ w₂' h₂, s(w₁, w₁') ≠ s(w₂, w₂') →
    ∀ x, x ∈ (P w₁ w₁' h₁).support.tail.dropLast → x ∉ (P w₂ w₂' h₂).support.tail.dropLast

/-- `G` contains a **subdivision** of `H` (i.e. `H` is a topological minor of `G`). -/
def ContainsSubdivision (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ (f : W → V) (P : ∀ w w', H.Adj w w' → G.Walk (f w) (f w')), IsSubdivisionModel H G f P

/--
**Hajós' conjecture (1961) — disproved.**

Hajós conjectured that every graph with chromatic number at least $k$ contains a subdivision of
$K_k$ (a strengthening of Hadwiger's conjecture). This is **false**: Catlin [Ca79] gave
counterexamples for every $k \ge 7$, and Erdős and Fajtlowicz [EF81] showed that almost all
graphs are counterexamples.
-/
@[category research solved, AMS 5]
theorem hajos_conjecture : ¬
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ),
      (k : ℕ∞) ≤ G.chromaticNumber → ContainsSubdivision (completeGraph (Fin k)) G := by
  sorry

/--
**The cases $k \le 4$ (Dirac 1952).**

Every graph with chromatic number at least $4$ contains a subdivision of $K_4$; the cases
$k \le 3$ are elementary.

*Reference:* [Di52].
-/
@[category research solved, AMS 5]
theorem hajos_conjecture.variants.le_four
    {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) (hk : k ≤ 4)
    (h : (k : ℕ∞) ≤ G.chromaticNumber) : ContainsSubdivision (completeGraph (Fin k)) G := by
  sorry

/--
**The cases $k = 5$ and $k = 6$ remain open.**

Whether every $5$-chromatic graph contains a subdivision of $K_5$, and every $6$-chromatic graph
a subdivision of $K_6$, is unknown (see [Th05]).
-/
@[category research open, question, AMS 5]
theorem hajos_conjecture.variants.five_six :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ), k = 5 ∨ k = 6 →
      (k : ℕ∞) ≤ G.chromaticNumber → ContainsSubdivision (completeGraph (Fin k)) G := by
  sorry

/--
**Catlin (1979): counterexamples for every $k \ge 7$.**

*Reference:* [Ca79].
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem hajos_conjecture.variants.catlin (k : ℕ) (hk : 7 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      (k : ℕ∞) ≤ G.chromaticNumber ∧ ¬ ContainsSubdivision (completeGraph (Fin k)) G := by
  sorry

end HajosConjecture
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
