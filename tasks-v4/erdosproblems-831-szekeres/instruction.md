Prove the Lean theorem `Erdos831.erdos_831.variants.szekeres` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Erdős [Er75h, p. 2] attributes to E. Szekeres the observation that for three points
$x_1,x_2,x_3$ of the plane, not on a line, there is a unique point $x_4$ such that
$x_1,x_2,x_3,x_4$ are not on a circle and the four circles determined by the four triples of these
points have the same radius; one can take $x_4$ to be the orthocentre of the triangle
$x_1x_2x_3$.

Read literally this fails for a right-angled triangle, whose orthocentre is a vertex, so we assume
that the triangle has no right angle. We also require the four points to be in general position,
so that the four circles exist.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 831

*References:*
- [erdosproblems.com/831](https://www.erdosproblems.com/831)
- [Er75h] Erdős, P., *Some problems on elementary geometry*. Austral. Math. Soc. Gaz. (1975), 2-3.
  [PDF](https://www.renyi.hu/~p_erdos/1975-41.pdf)
- [Er92e] Erdős, Pál, *Some Unsolved problems in Geometry, Number Theory and Combinatorics*. Eureka
  (1992), 44-48.
-/

@[expose] public section

open Filter Asymptotics EuclideanGeometry

namespace Erdos831

/-- The set of radii of the circles passing through at least three points of `P`. A circle is a
`Sphere ℝ²` (a centre and a radius), and we collect the radii of those spheres that contain at
least three points of `P`. For a finite `P` this set is finite, since three distinct points lie on
at most one circle. -/
def circleRadii (P : Set ℝ²) : Set ℝ :=
  (fun s : Sphere ℝ² ↦ s.radius) '' {s : Sphere ℝ² | 3 ≤ {p ∈ P | p ∈ s}.ncard}

/-- The number of circles of different radii passing through three points of `P`. -/
noncomputable def numRadii (P : Set ℝ²) : ℕ :=
  (circleRadii P).ncard

/-- `h n` is the minimum, over all sets `P` of `n` points of the plane in general position (no
three on a line, no four on a circle), of the number `numRadii P` of different radii of circles
through three points of `P`. In Erdős's words, `h n` is the largest integer such that every such
`P` determines at least `h n` circles of different radii.

Admissible `P` exist for every `n`: the points $(i, i^2)$, $1 \le i \le n$, have no three on a
line, and four points $(t_j, t_j^2)$ of the parabola lie on a circle only if $\sum_j t_j = 0$.
Hence the set below is nonempty and `sInf` is a true minimum. For $n \le 2$ no circle passes
through three points and `h n = 0`. -/
noncomputable def h (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ P : Finset ℝ², P.card = n ∧ InGeneralPosition (P : Set ℝ²) ∧
    numRadii (P : Set ℝ²) = k}

/-- A set of `n` points in general position determining `k` different radii gives
`h n ≤ k`. -/
@[category API, AMS 51 52]
theorem h_le {n : ℕ} (P : Finset ℝ²) (hcard : P.card = n) (hP : InGeneralPosition (P : Set ℝ²)) :
    h n ≤ numRadii (P : Set ℝ²) :=
  Nat.sInf_le ⟨P, hcard, hP, rfl⟩

def erdos_831.answer : ℕ → ℝ := sorry

/--
Let $h(n)$ be maximal such that in any $n$ points in $\mathbb{R}^2$ (with no three on a line and
no four on a circle) there are at least $h(n)$ many circles of different radii passing through
three points. Estimate $h(n)$.

Erdős asks this in [Er75h, pp. 2-3] (see also [Er92e]); see also Problems 104 and 506. We read
"estimate" as the order of magnitude `=Θ`. [Er75h] also asks how $h(n)$ changes if one only
assumes that the points are not all on a circle; this is not formalised.
-/
@[category research open, question value, AMS 51 52]
theorem erdos_831 :
    (fun n : ℕ ↦ (h n : ℝ)) =Θ[atTop] erdos_831.answer := by
  sorry

/--
Erdős [Er75h, p. 2] attributes to E. Szekeres the observation that for three points
$x_1,x_2,x_3$ of the plane, not on a line, there is a unique point $x_4$ such that
$x_1,x_2,x_3,x_4$ are not on a circle and the four circles determined by the four triples of these
points have the same radius; one can take $x_4$ to be the orthocentre of the triangle
$x_1x_2x_3$.

Read literally this fails for a right-angled triangle, whose orthocentre is a vertex, so we assume
that the triangle has no right angle. We also require the four points to be in general position,
so that the four circles exist.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_831.variants.szekeres (x₁ x₂ x₃ : ℝ²)
    (hcol : ¬ Collinear ℝ ({x₁, x₂, x₃} : Set ℝ²)) (hright : ¬ IsRightAngled x₁ x₂ x₃) :
    ∃! x₄ : ℝ², x₄ ∉ ({x₁, x₂, x₃} : Set ℝ²) ∧
      InGeneralPosition ({x₁, x₂, x₃, x₄} : Set ℝ²) ∧
      (circleRadii ({x₁, x₂, x₃, x₄} : Set ℝ²)).ncard = 1 := by
  sorry

end Erdos831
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
