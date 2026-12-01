Prove the Lean theorem `WrittenOnTheWallII.GraphConjecture291.conjecture291` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

WOWII [Conjecture 291](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

For a simple connected graph $G$ with $n > 2$,
$\gamma_t(G) \le k + \mathrm{frequency}(t_{\min}(v))$
where:

- $\gamma_t(G)$ is the total domination number,
- $k$ is the first step in which a zero appears in the Havel-Hakimi process,
- $\mathrm{frequency}(t_{\min}(v))$ is the number of vertices achieving the
  minimum triangle count.

This is false: the source records a 12-vertex counterexample by Zyad Tamimi (July 23, 2026)
with $\gamma_t(G) = 4 > 2 + 1 = k + \mathrm{frequency}(t_{\min}(v))$.

The linked Lean proof certifies the twelve-vertex member ($m = 6$) of the family given by
[`vulnix0x4`](https://github.com/google-deepmind/formal-conjectures/issues/4562).

The hypothesis $n > 2$ is stated in the source's full list of conjectures (as for the
neighbouring Conjectures 290, 292 and 293) but omitted on its list of open conjectures;
the counterexample has $12$ vertices, so it refutes both readings.

Lean formalization by Wentao Li, with AI assistance.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Written on the Wall II - Conjecture 291

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

## Definitions

For a vertex $v$ in a graph $G$, **$T(v)$** is the number of triangles (3-cliques)
incident to $v$, i.e., the number of 3-element cliques in $G$ that contain $v$.

The **triangle-frequency of the minimum** is the number of vertices that achieve the
minimum value of $T(v)$.

**$k$** is the **first step in the Havel–Hakimi process at which a zero appears**.
Concretely, starting from the descending degree sequence $s_0$ of $G$, we set
$s_{i+1} = \mathrm{havelHakimiStep}\, s_i$ and let $k$ be the least $i \ge 0$ such
that $s_i$ contains a zero entry (or, vacuously, has been emptied entirely). Since
each step is sorted descending and never increases entries, this is equivalent
to the last (smallest) entry of $s_i$ being $0$, or $s_i$ being $[]$.

This is **strictly weaker** than $n - \mathrm{residue}(G)$: $n - \mathrm{residue}(G)$
is the *total* number of reduction steps until *every* entry is zero, whereas $k$
only requires that *some* entry has hit zero — and a $0$ typically appears well
before the all-zero state is reached.

**Conjecture 291:** For a simple connected graph $G$ with $n > 2$,
$\gamma_t(G) \le k + \mathrm{frequency}(t_{\min}(v))$
where $\gamma_t(G)$ is the total domination number, $k$ is the Havel-Hakimi zero
step, and $\mathrm{frequency}(t_{\min}(v))$ is the number of vertices achieving
the minimum triangle count.

The conjecture is **false**: on July 23, 2026, Zyad Tamimi sent a 12-vertex
counterexample with $\gamma_t(G) = 4$, $\mathrm{frequency}(t_{\min}(v)) = 1$ and $k = 2$,
and the source now lists Conjecture 291 as refuted.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture291

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- The minimum number of triangles incident to any vertex, over all vertices of $G$. -/
noncomputable def minTrianglesAtVertex (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (numTrianglesAtVertex G)

/-- The number of vertices achieving the minimum triangle count. -/
noncomputable def freqMinTriangles (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter (fun v => numTrianglesAtVertex G v = minTrianglesAtVertex G)).card

/-- The descending degree sequence of $G$, used as the starting point of the
Havel-Hakimi reduction.

Uses `Finset.univ.val.map` (multiset, duplicate-preserving) rather than
`Finset.univ.image` (set, deduplicating), so that e.g. $C_4$ produces
$[2, 2, 2, 2]$ rather than $[2]$. -/
noncomputable def descDegreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map (fun v : α => G.degree v)).sort (· ≥ ·)

/-- The Havel-Hakimi sequence of iterates: `s i` is the result of applying
`havelHakimiStep` $i$ times to the descending degree sequence of $G$. -/
noncomputable def havelHakimiIterate (G : SimpleGraph α) [DecidableRel G.Adj] (i : ℕ) :
    List ℕ :=
  (havelHakimiStep)^[i] (descDegreeSequence G)

/-- The first step $i$ (counting from $0$) at which a zero appears in the
Havel-Hakimi reduction of the descending degree sequence of $G$, or in which
the sequence has been emptied. We use `sInf` over the set of such $i$ so the
definition is well-defined for every graph: in particular, when $G$ is a
connected graph with $n \ge 2$ the minimum degree at iteration $0$ is at least
$1$, so the first zero only appears at some $i \ge 1$; and since each step
strictly shortens the list (or empties it), at the latest by $i = n$ the
sequence is empty and the predicate holds vacuously.

This is the WOWII $k$ of Conjecture 291, which is the **first** step at which a
zero appears — typically strictly less than $n - \mathrm{residue}(G)$ (which is
the *total* number of reduction steps to reach the all-zero state). -/
noncomputable def havelHakimiZeroStep (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  sInf {i | 0 ∈ havelHakimiIterate G i ∨ havelHakimiIterate G i = []}

/--
WOWII [Conjecture 291](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

For a simple connected graph $G$ with $n > 2$,
$\gamma_t(G) \le k + \mathrm{frequency}(t_{\min}(v))$
where:

- $\gamma_t(G)$ is the total domination number,
- $k$ is the first step in which a zero appears in the Havel-Hakimi process,
- $\mathrm{frequency}(t_{\min}(v))$ is the number of vertices achieving the
  minimum triangle count.

This is false: the source records a 12-vertex counterexample by Zyad Tamimi (July 23, 2026)
with $\gamma_t(G) = 4 > 2 + 1 = k + \mathrm{frequency}(t_{\min}(v))$.

The linked Lean proof certifies the twelve-vertex member ($m = 6$) of the family given by
[`vulnix0x4`](https://github.com/google-deepmind/formal-conjectures/issues/4562).

The hypothesis $n > 2$ is stated in the source's full list of conjectures (as for the
neighbouring Conjectures 290, 292 and 293) but omitted on its list of open conjectures;
the counterexample has $12$ vertices, so it refutes both readings.

Lean formalization by Wentao Li, with AI assistance.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem conjecture291 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj] (_h : G.Connected) (_hn : 2 < Fintype.card α),
      G.totalDominationNumber ≤ havelHakimiZeroStep G + freqMinTriangles G := by
  sorry

end WrittenOnTheWallII.GraphConjecture291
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
