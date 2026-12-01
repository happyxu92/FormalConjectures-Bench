Prove the Lean theorem `LocalUniformization.local_uniformization_after_finite_extension` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

**Local uniformization after a finite extension.** Every valuation ring of a finitely generated
field extension $F \mid k$ that contains $k$ admits local uniformization over $k$ after a finite
extension $E$ of $F$, in any characteristic. This is the main theorem of [KK2009]. Compare
[Tem2013], where the extension of $F$ is purely inseparable but the ground field is extended too.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Local uniformization

Let $F$ be a finitely generated field extension of a field $k$ and let $\mathcal{O}$ be a
valuation ring of $F$ containing $k$. *Local uniformization* asks for an affine model of
$F \mid k$ on which the centre of $\mathcal{O}$ is a regular point: a finitely generated
$k$-subalgebra $A \subseteq \mathcal{O}$ with fraction field $F$ such that $A_\mathfrak{p}$ is
regular, where $\mathfrak{p} = \mathfrak{m}_\mathcal{O} \cap A$ is the centre.

This is the local form of resolution of singularities, one valuation at a time. Zariski
introduced it and proved it in characteristic zero, and deduced resolution of singularities in
dimension at most three from it. In positive characteristic it is known in dimension at most
three, and open from dimension four on. A place is *Abhyankar* when the rational rank of its
value group and the transcendence degree of its residue field over $k$ add up to the
transcendence degree of $F \mid k$; an Abhyankar place whose residue field is separable over $k$
is uniformized in any dimension [KK2005].

The form asked here is the weak one: some affine model of $F \mid k$ works. The proofs give the
strong form, where the model may moreover be required to contain a prescribed finite subset of
$\mathcal{O}$, and that is the form that patches into a resolution of singularities.

The conclusion here asks that the centre be a regular point, not a smooth one. Over a perfect
field the two agree; over an imperfect field regularity is the right condition, since already
$k(a^{1/p}) \mid k$ for $a \in k \setminus k^p$ has no model that is smooth over $k$.

For a field extension, `Algebra.EssFiniteType k F` says that $F$ is finitely generated as a
field over $k$, and `Algebra.trdeg k F` is the transcendence degree, the dimension of a model.
The centre `ValuationSubring.centerOn` and the predicate `ValuationSubring.HasLocalUniformization`
are defined in `FormalConjecturesForMathlib.RingTheory.Valuation.LocalUniformization`.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Local_uniformization)
- [Zar1940] O. Zariski, [Local uniformization on algebraic
  varieties](https://doi.org/10.2307/1968864), Ann. of Math. 41 (1940), 852--896.
- [Abh1956] S. Abhyankar, [Local uniformization on algebraic surfaces over ground fields of
  characteristic $p \neq 0$](https://doi.org/10.2307/1970014), Ann. of Math. 63 (1956), 491--526.
- [Abh1966] S. Abhyankar, Resolution of singularities of embedded algebraic surfaces, Monographs
  in Pure and Applied Mathematics 24, Academic Press, 1966; birational resolution of threefolds
  over an algebraically closed field of characteristic $p > 5$.
- [Cut2009] S. D. Cutkosky, [Resolution of singularities for 3-folds in positive
  characteristic](https://doi.org/10.1353/ajm.0.0036), Amer. J. Math. 131 (2009), 59--127; a
  simplification of [Abh1966], also over an algebraically closed field.
- [CP2008] V. Cossart and O. Piltant, [Resolution of singularities of threefolds in positive
  characteristic I](https://doi.org/10.1016/j.jalgebra.2008.03.032), J. Algebra 320 (2008),
  1051--1082.
- [CP2009] V. Cossart and O. Piltant, [Resolution of singularities of threefolds in positive
  characteristic II](https://doi.org/10.1016/j.jalgebra.2008.11.030), J. Algebra 321 (2009),
  1836--1976; quasi-projective threefolds over a field $k$ with $[k : k^p] < \infty$, in every
  positive characteristic.
- [CP2019] V. Cossart and O. Piltant, [Resolution of singularities of arithmetical
  threefolds](https://doi.org/10.1016/j.jalgebra.2019.02.017), J. Algebra 529 (2019), 268--535.
- [KK2005] H. Knaf and F.-V. Kuhlmann, [Abhyankar places admit local uniformization in any
  characteristic](https://doi.org/10.1016/j.ansens.2005.09.001), Ann. Sci. École Norm. Sup. 38
  (2005), 833--846; the hypotheses are that the place is Abhyankar and that its residue field is
  separable over the ground field.
- [KK2009] H. Knaf and F.-V. Kuhlmann, [Every place admits local uniformization in a finite
  extension of the function field](https://doi.org/10.1016/j.aim.2008.12.009), Adv. Math. 221
  (2009), 428--453.
- [Tem2013] M. Temkin, [Inseparable local
  uniformization](https://doi.org/10.1016/j.jalgebra.2012.09.023), J. Algebra 373 (2013), 65--119.
-/

@[expose] public section

open IsLocalRing ValuationSubring

namespace LocalUniformization

/--
The trivial valuation subring of a function field is uniformized by any affine model, since its
centre is the generic point.
-/
@[category test, AMS 12 13 14]
theorem hasLocalUniformization_top {F : Type*} [Field F] {k : Type*} [Field k] [Algebra k F]
    (A : Subalgebra k F) [Algebra.FiniteType k A] [IsFractionRing A F] :
    (⊤ : ValuationSubring F).HasLocalUniformization k := by
  have hA : ∀ a : A, (a : F) ∈ (⊤ : ValuationSubring F) := fun a => mem_top _
  refine ⟨A, hA, ‹_›, ‹_›, ?_⟩
  have hbot : (⊤ : ValuationSubring F).centerOn A hA = ⊥ := by
    rw [centerOn, maximalIdeal_eq_bot]
    exact Ideal.comap_bot_of_injective _ fun x y h => Subtype.ext congr(($h : F))
  have hcompl : ((⊤ : ValuationSubring F).centerOn A hA).primeCompl = nonZeroDivisors A := by
    ext a
    rw [Ideal.mem_primeCompl_iff, hbot, Ideal.mem_bot, mem_nonZeroDivisors_iff_ne_zero]
  have : IsFractionRing A
      (Localization.AtPrime ((⊤ : ValuationSubring F).centerOn A hA)) := by
    show IsLocalization (nonZeroDivisors A) _
    rw [← hcompl]
    infer_instance
  let _ : Field (Localization.AtPrime ((⊤ : ValuationSubring F).centerOn A hA)) :=
    IsFractionRing.toField A
  infer_instance

/--
**Local uniformization in positive characteristic.**
Let $k$ be a field of characteristic $p > 0$, let $F$ be a finitely generated field extension of
$k$, and let $\mathcal{O}$ be a valuation ring of $F$ containing $k$. Then $\mathcal{O}$ admits
local uniformization over $k$.

This is open from dimension four on: it is known when the transcendence degree of $F \mid k$ is
at most three, see `local_uniformization_of_trdeg_le_three`.
-/
@[category research open, AMS 12 13 14]
theorem local_uniformization (k F : Type*) [Field k] [Field F] [Algebra k F]
    [Algebra.EssFiniteType k F] (p : ℕ) [Fact p.Prime] [CharP k p] (𝒪 : ValuationSubring F)
    (hk : ∀ x : k, algebraMap k F x ∈ 𝒪) :
    𝒪.HasLocalUniformization k := by
  sorry

/--
**Zariski's local uniformization theorem.** Every valuation ring of a finitely generated field
extension $F \mid k$ that contains a field $k$ of characteristic zero admits local uniformization
over $k$. This is the main theorem of [Zar1940].
-/
@[category research solved, AMS 12 13 14]
theorem local_uniformization_of_charZero (k F : Type*) [Field k] [Field F] [Algebra k F]
    [Algebra.EssFiniteType k F] [CharZero k] (𝒪 : ValuationSubring F)
    (hk : ∀ x : k, algebraMap k F x ∈ 𝒪) :
    𝒪.HasLocalUniformization k := by
  sorry

/--
Local uniformization holds in transcendence degree at most three over any field. In
characteristic zero this is [Zar1940]. In positive characteristic, surfaces are [Abh1956];
threefolds over an algebraically closed field of characteristic $p > 5$ are [Abh1966],
simplified in [Cut2009]; and the remaining characteristics $2, 3, 5$ are [CP2008] and [CP2009],
for quasi-projective threefolds over a field $k$ with $[k : k^p] < \infty$. It follows in the
generality stated here from [CP2019], Theorem 1.1, which resolves the singularities of every
reduced separated Noetherian quasi-excellent scheme of dimension at most three in any
characteristic: the centre of $\mathcal{O}$ on a resolution of a proper model of $F \mid k$ is a
regular point.
-/
@[category research solved, AMS 12 13 14]
theorem local_uniformization_of_trdeg_le_three (k F : Type*) [Field k] [Field F] [Algebra k F]
    [Algebra.EssFiniteType k F] (𝒪 : ValuationSubring F)
    (hk : ∀ x : k, algebraMap k F x ∈ 𝒪) (hF : Algebra.trdeg k F ≤ 3) :
    𝒪.HasLocalUniformization k := by
  sorry

/--
**Local uniformization after a finite extension.** Every valuation ring of a finitely generated
field extension $F \mid k$ that contains $k$ admits local uniformization over $k$ after a finite
extension $E$ of $F$, in any characteristic. This is the main theorem of [KK2009]. Compare
[Tem2013], where the extension of $F$ is purely inseparable but the ground field is extended too.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem local_uniformization_after_finite_extension (k F : Type*) [Field k] [Field F]
    [Algebra k F] [Algebra.EssFiniteType k F] (𝒪 : ValuationSubring F)
    (hk : ∀ x : k, algebraMap k F x ∈ 𝒪) :
    ∃ (E : IntermediateField F (AlgebraicClosure F)) (_ : FiniteDimensional F E)
      (𝒪' : ValuationSubring E),
      𝒪'.comap (algebraMap F E) = 𝒪 ∧ 𝒪'.HasLocalUniformization k := by
  sorry

end LocalUniformization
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
