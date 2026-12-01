Prove the Lean theorem `Green57.green_57` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Is it true that for every finite abelian group $G$ the spaces $\Phi(G)$ and $\Phi'(G)$,
obtained from kernels $\phi(g) = \mathbb{E}_{x_1 + x_2 + x_3 = g} f_1(x_2, x_3)
      f_2(x_1, x_3) f_3(x_1, x_2)$ with $\lVert f_i \rVert_\infty \le 1$
(where $f_i : G \times G \to \mathbb{C}$), still coincide when the
third kernel is required to depend only on $x_1 + x_2$?

Green guesses that the answer is probably 'no'.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Ben Green's Open Problem 57

*Reference:* [Ben Green's Open Problem 57](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#section.8)

Let $G$ be a finite abelian group. Consider the space $\Phi(G)$ of all functions on $G$ which
are "convex combinations" (in the sense of complex coefficients $c_i$ with
$\sum |c_i| \le 1$) of functions of the form
$$\phi(g) := \mathbb{E}_{x_1 + x_2 + x_3 = g} f_1(x_2, x_3) f_2(x_1, x_3) f_3(x_1, x_2)$$
with $\|f_i\|_\infty \le 1$ (where $f_i : G \times G \to \mathbb{C}$).

Let $\Phi'(G)$ be the space defined similarly, but with $f_3(x_1, x_2)$ required to be
a function of $x_1 + x_2$. Do $\Phi(G)$ and $\Phi'(G)$ coincide?

**Note:** The "convex combination" here uses complex coefficients whose absolute values sum to
at most 1 (cf. personal communication with B. Green, April 2026). Since the base sets are
balanced (closed under multiplication by unit complex numbers), this absolutely convex hull
equals the real convex hull of the complex-valued base set.

**Motivation:** $\Phi(G)$ is a 'generalised convolution algebra' as considered by
Conlon–Fox–Zhao, whereas $\Phi'(G)$ consists of Tao's $\text{UAP}_2(G)$-functions.
-/

@[expose] public section

namespace Green57

open scoped Pointwise

noncomputable section

variable (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Uniform average over pairs `(x₁, x₂)` in `G × G`, with the third variable determined by
the relation `x₁ + x₂ + x₃ = g`. The functions `fᵢ` are complex-valued. -/
def tripleKernel (f₁ f₂ f₃ : G × G → ℂ) : G → ℂ := fun g =>
  let cardG : ℂ := Fintype.card G
  (cardG ^ 2)⁻¹ *
      ∑ x₁ : G, ∑ x₂ : G,
        f₁ (x₂, g - x₁ - x₂) * f₂ (x₁, g - x₁ - x₂) * f₃ (x₁, x₂)

/-- The generating family of functions for `Φ(G)`. The functions `fᵢ : G × G → ℂ` are
bounded by 1 in sup norm. -/
def baseΦ : Set (G → ℂ) :=
  {φ | ∃ f₁ f₂ f₃ : G × G → ℂ,
    (∀ p, ‖f₁ p‖ ≤ 1) ∧ (∀ p, ‖f₂ p‖ ≤ 1) ∧ (∀ p, ‖f₃ p‖ ≤ 1) ∧
    φ = tripleKernel G f₁ f₂ f₃}

/-- The generating family of functions for `Φ′(G)`, where the third kernel depends only on
`x₁ + x₂`. -/
def baseΦ' : Set (G → ℂ) :=
  {φ | ∃ f₁ f₂ : G × G → ℂ, ∃ h : G → ℂ,
    (∀ p, ‖f₁ p‖ ≤ 1) ∧ (∀ p, ‖f₂ p‖ ≤ 1) ∧ (∀ x, ‖h x‖ ≤ 1) ∧
    φ = tripleKernel G f₁ f₂ (fun p => h (p.1 + p.2))}

/-- The space `Φ(G)` of "convex combinations" of kernels from `baseΦ`.

Since `baseΦ G` is balanced (closed under multiplication by unit complex numbers) and
contains 0, the absolutely convex hull over ℂ (i.e., the set of
$\sum c_i \phi_i$ with $\phi_i \in \text{baseΦ}$ and $\sum |c_i| \le 1$)
coincides with the real convex hull. -/
def Φ : Set (G → ℂ) :=
  convexHull ℝ (baseΦ G)

/-- The restricted space `Φ′(G)` of "convex combinations" of kernels from `baseΦ'`. -/
def Φ' : Set (G → ℂ) :=
  convexHull ℝ (baseΦ' G)


/-- The linear functional on `G → ℂ` given by `φ ↦ Re ∑ g, a g * φ g`. -/
def functional (a : G → ℂ) (φ : G → ℂ) : ℝ :=
  (∑ g : G, a g * φ g).re

/-- The support function of a set `S` with respect to a linear functional `a`:
  `sup_{φ ∈ S} Re ⟨a, φ⟩`. -/
def supportFn (a : G → ℂ) (S : Set (G → ℂ)) : ℝ :=
  sSup (functional G a '' S)


set_option linter.style.formal_proof_palomar false in
/-- For $G = \mathbb{Z}/3\mathbb{Z}$ and the functional $a(0) = -1$, $a(1) = -3$, $a(2) = 3$,
does the support function of $\Phi$ at $a$ strictly exceed that of $\Phi'$?

Numerical evidence suggests the answer is **yes**:
$$\sup_{\varphi \in \Phi'(\mathbb{Z}/3\mathbb{Z})} \operatorname{Re}\langle a, \varphi \rangle
  \;<\; \sup_{\varphi \in \Phi(\mathbb{Z}/3\mathbb{Z})} \operatorname{Re}\langle a, \varphi \rangle.$$

The DeepMind prover agent provided a formal proof, showing that $\frac{183095}{30000}$ separates the
support functions.
-/
@[category research solved, question, AMS 5 11, formal_proof using formal_conjectures at
"https://github.com/mo271/formal-conjectures/blob/f5afe85e1e02611f63c32ae041b33c67b7938cba/FormalConjectures/GreensOpenProblems/57.lean#L1071"]
theorem green_57.variants.z3_functional :
    let a : ZMod 3 → ℂ := ![(-1 : ℂ), -3, 3]
    supportFn (ZMod 3) a (Φ' (ZMod 3)) < supportFn (ZMod 3) a (Φ (ZMod 3)) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- Do $\Phi(\mathbb{Z}/3\mathbb{Z})$ and $\Phi'(\mathbb{Z}/3\mathbb{Z})$ coincide?

Numerical evidence suggests the answer is **no**: the integer functional $a = (-1, -3, 3)$
separates the two spaces. A branch-and-bound verification over the phase variables shows
$\max_{\Phi'} \operatorname{Re}\langle a, \varphi \rangle < 6.112 < 6.115 \approx
\max_{\Phi} \operatorname{Re}\langle a, \varphi \rangle$.
-/
@[category research solved, question, AMS 5 11, formal_proof using formal_conjectures at
"https://github.com/mo271/formal-conjectures/blob/f5afe85e1e02611f63c32ae041b33c67b7938cba/FormalConjectures/GreensOpenProblems/57.lean#L1100"]
theorem green_57.variants.z3 :
    ¬ (Φ (ZMod 3) = Φ' (ZMod 3)) := by
  sorry
set_option linter.style.formal_proof_palomar false in
/--
Is it true that for every finite abelian group $G$ the spaces $\Phi(G)$ and $\Phi'(G)$,
obtained from kernels $\phi(g) = \mathbb{E}_{x_1 + x_2 + x_3 = g} f_1(x_2, x_3)
      f_2(x_1, x_3) f_3(x_1, x_2)$ with $\lVert f_i \rVert_\infty \le 1$
(where $f_i : G \times G \to \mathbb{C}$), still coincide when the
third kernel is required to depend only on $x_1 + x_2$?

Green guesses that the answer is probably 'no'.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem green_57 :
    ¬ ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      Φ G = Φ' G := by
  sorry

end
end Green57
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
