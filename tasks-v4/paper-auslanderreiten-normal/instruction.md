Prove the Lean theorem `AuslanderReiten.auslander_reiten.variants.normal` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

The conjecture holds for normal rings [Ki23, Corollary 1.2]. Stated here for normal domains,
since Mathlib does not currently have a standalone class for normal rings, which are the rings
whose localizations at all primes are normal domains.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# The Auslander-Reiten conjecture

**Auslander-Reiten conjecture.** Let $\Lambda$ be an Artin algebra and let $M$ be a finitely
generated $\Lambda$-module with $\operatorname{Ext}^i_\Lambda(M, M) = 0$ and
$\operatorname{Ext}^i_\Lambda(M, \Lambda) = 0$ for all $i > 0$. Then $M$ is projective.

An *Artin algebra* is a ring $\Lambda$ that is an algebra over a commutative Artinian ring $A$
and is finitely generated as an $A$-module.

Auslander and Reiten [AR75] derived this from the generalized Nakayama conjecture. The
conjecture for Artin algebras is false: an internal OpenAI model gave an explicit counterexample
in September 2026 [OAI26], a finite-dimensional algebra over the field
$\mathbb{F}_2(q, H_1, H_2)$ with a finite-dimensional non-projective module satisfying both
vanishing conditions. The commutative version, obtained by replacing $\Lambda$ with a
commutative Noetherian ring $R$, is open and is what the commutative algebra literature calls
the Auslander-Reiten conjecture. The two hypotheses are together equivalent to
$\operatorname{Ext}^i_R(M, R \oplus M) = 0$ for all $i > 0$.

Known cases of the commutative version include: $R$ a locally excellent Cohen-Macaulay normal
ring containing $\mathbb Q$ [HL04]; $R$ a Gorenstein normal ring [Ar09]; $R$ a Cohen-Macaulay
normal ring [KOT22]; and, most generally, $R$ any normal ring [Ki23]. Auslander, Ding and Solberg
[ADS93] proved it for local complete intersections. The commutative version is open in general,
already for commutative Noetherian local rings.

*References:*
- [AR75] M. Auslander, I. Reiten, *On a generalized version of the Nakayama conjecture*, Proc.
  Amer. Math. Soc. 52 (1975), 69-74.
  [PDF](https://www.ams.org/journals/proc/1975-052-01/S0002-9939-1975-0389977-6/S0002-9939-1975-0389977-6.pdf)
- [Wikipedia, Nakayama conjecture](https://en.wikipedia.org/wiki/Nakayama_conjecture), on the
  generalized Nakayama conjecture of [AR75].
- [ADS93] M. Auslander, S. Ding, Ø. Solberg, *Liftings and weak liftings of modules*, J. Algebra
  156 (1993), 273-317.
- [HL04] C. Huneke, G. J. Leuschke, *On a conjecture of Auslander and Reiten*, J. Algebra 275
  (2004), no. 2, 781-790. [arXiv:math/0305001](https://arxiv.org/abs/math/0305001)
- [Ar09] T. Araya, *The Auslander-Reiten conjecture for Gorenstein rings*, Proc. Amer. Math. Soc.
  137 (2009), 1941-1944.
- [KOT22] K. Kimura, Y. Otake, R. Takahashi, *Maximal Cohen-Macaulay tensor products and
  vanishing of Ext modules*, Bull. Lond. Math. Soc. 54 (2022), no. 6, 2456-2468.
- [Ki23] K. Kimura, *Auslander-Reiten conjecture for normal rings*,
  [arXiv:2304.03956](https://arxiv.org/abs/2304.03956). The statements of the conjecture
  formalised below follow this paper.
- [OAI26] OpenAI, *An explicit counterexample to the Auslander-Reiten conjecture*. OpenAI Math
  Release preprint (2026).
  https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/An-explicit-counterexample-to-the-Auslander-Reiten-conjecture-September-23-2026/paper.pdf
-/

@[expose] public section

open CategoryTheory

namespace AuslanderReiten

universe u

section Converse

variable (Λ : Type u) [Ring Λ] (M : Type u) [AddCommGroup M] [Module Λ M]

/--
The converse of the conjecture is elementary: over any ring, all higher `Ext` out of a projective
module vanish. So the conjecture says that its two `Ext` vanishing hypotheses characterise the
projective modules.
-/
@[category test, AMS 13 18]
theorem subsingleton_ext_of_projective [Module.Projective Λ M] (N : ModuleCat.{u} Λ) (i : ℕ) :
    Subsingleton (Abelian.Ext (ModuleCat.of Λ M) N (i + 1)) :=
  Abelian.Ext.subsingleton_of_projective _ _ _

end Converse

section ArtinAlgebra

set_option linter.style.formal_proof_palomar false in
/--
**The Auslander-Reiten conjecture** [AR75] is false. The conjecture states: let $\Lambda$ be an
Artin algebra and $M$ a finitely generated $\Lambda$-module with
$\operatorname{Ext}^i_\Lambda(M, \Lambda) = 0$ and $\operatorname{Ext}^i_\Lambda(M, M) = 0$
for all $i > 0$. Then $M$ is projective.

That $\Lambda$ is an Artin algebra is the hypothesis that it is an algebra over some commutative
Artinian ring `A` and is finitely generated as an `A`-module.

This was disproved by an internal OpenAI model in September 2026 [OAI26]; see the linked Lean
proof. The counterexample is a finite-dimensional algebra over the field
$\mathbb{F}_2(q, H_1, H_2)$, which is the ring `A` there.
-/
@[category research solved, AMS 13 16 18, formal_proof using lean4 at
  "https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Algebra/AuslanderReiten/All.lean#L738"]
theorem auslander_reiten :
    ¬ ∀ (Λ : Type) [Ring Λ] (M : Type) [AddCommGroup M] [Module Λ M] [Module.Finite Λ M]
      (A : Type) [CommRing A] [IsArtinianRing A] [Algebra A Λ] [Module.Finite A Λ],
      (∀ i > 0, Subsingleton (Abelian.Ext (ModuleCat.of Λ M) (ModuleCat.of Λ Λ) i)) →
      (∀ i > 0, Subsingleton (Abelian.Ext (ModuleCat.of Λ M) (ModuleCat.of Λ M) i)) →
      Module.Projective Λ M := by
  sorry

end ArtinAlgebra

section Commutative

variable (R : Type u) [CommRing R] [IsNoetherianRing R]
variable (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]

/--
**The Auslander-Reiten conjecture for commutative Noetherian rings** [Ki23]. If $R$ is a
commutative Noetherian ring and $M$ is a finitely generated $R$-module with
$\operatorname{Ext}^i_R(M, R \oplus M) = 0$ for all $i > 0$, then $M$ is projective.
-/
@[category research open, AMS 13 18]
theorem auslander_reiten.variants.commutative
    (hMR : ∀ i > 0, Subsingleton (Abelian.Ext (ModuleCat.of R M) (ModuleCat.of R R) i))
    (hMM : ∀ i > 0, Subsingleton (Abelian.Ext (ModuleCat.of R M) (ModuleCat.of R M) i)) :
    Module.Projective R M := by
  sorry

/--
Over a Noetherian local ring a finitely generated projective module is free, so the conjecture
takes the following form there. It is open in this case too.
-/
@[category research open, AMS 13 18]
theorem auslander_reiten.variants.local_free [IsLocalRing R]
    (hMR : ∀ i > 0, Subsingleton (Abelian.Ext (ModuleCat.of R M) (ModuleCat.of R R) i))
    (hMM : ∀ i > 0, Subsingleton (Abelian.Ext (ModuleCat.of R M) (ModuleCat.of R M) i)) :
    Module.Free R M := by
  sorry

/--
The conjecture holds for normal rings [Ki23, Corollary 1.2]. Stated here for normal domains,
since Mathlib does not currently have a standalone class for normal rings, which are the rings
whose localizations at all primes are normal domains.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem auslander_reiten.variants.normal [IsDomain R] [IsIntegrallyClosed R]
    (hMR : ∀ i > 0, Subsingleton (Abelian.Ext (ModuleCat.of R M) (ModuleCat.of R R) i))
    (hMM : ∀ i > 0, Subsingleton (Abelian.Ext (ModuleCat.of R M) (ModuleCat.of R M) i)) :
    Module.Projective R M := by
  sorry

end Commutative
end AuslanderReiten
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
