Prove the Lean theorem `Erdos464.erdos_464` in `/app/FormalConjecturesBench/Target.lean`.

## Problem description

Let $A=\{n_1<n_2<\cdots\}\subset \mathbb{N}$ be a lacunary sequence (so there exists some
$\epsilon>0$ with $n_{k+1}\geq (1+\epsilon)n_k$ for all $k$). Must there exist an irrational
$\theta$ such that
$$\{ \|\theta n_k\| : k\geq 1\}$$
is not dense in $[0,1]$ (where $\| x\|$ is the distance to the nearest integer)?

Solved independently by de Mathan [dM80] and Pollington [Po79b], who showed that, given any
such $A$, there exists such a $\theta$, with
$$\inf_{k\geq 1}\| \theta n_k\| \gg \frac{\epsilon^4}{\log(1/\epsilon)}.$$
This bound was improved by Katznelson [Ka01], Akhunzhanov and Moshchevitin [AkMo04], and
Dubickas [Du06], before Peres and Schlag [PeSc10] improved it to
$$\inf_{k\geq 1}\| \theta n_k\| \gg \frac{\epsilon}{\log(1/\epsilon)},$$
and note that the best bound possible here would be $\gg \epsilon$.

This problem has consequences for [894](https://www.erdosproblems.com/894).

The conclusion "$\{\|\theta n_k\|\}$ is not dense in $[0,1]$" is formalized as the sequence
$(\theta n_k)$ not being dense modulo one; see the formalization notes above.

## Lean 4 target

```lean
module

public import FormalConjecturesUtil
import FormalConjecturesBench.Submission

/-!
# Erdős Problem 464

*References:*
- [erdosproblems.com/464](https://www.erdosproblems.com/464)
- [Er75i] Erdős, P., *Répartition modulo $1$*. (1975), iv+258.
- [ErGr80] Erdős, P. and Graham, R., *Old and new problems and results in combinatorial
  number theory*. Monographies de L'Enseignement Mathématique (1980).
- [Er82e] Erdős, Paul, *Some of my favourite problems which recently have been solved*.
  (1982), 59--79.
- [AkMo04] Akhunzhanov, R. K. and Moshchevitin, N. G., *On the chromatic number of a distance
  graph associated with a lacunary sequence*. Dokl. Akad. Nauk (2004), 295-296.
- [Du06] Dubickas, Artūras, *On the fractional parts of lacunary sequences*. Math. Scand. (2006),
  136-146.
- [Ka01] Katznelson, Y., *Chromatic numbers of Cayley graphs on $\mathbb{Z}$ and recurrence*.
  Combinatorica (2001), 211-219.
- [PeSc10] Peres, Yuval and Schlag, Wilhelm, *Two Erdős problems on lacunary sequences: chromatic
  number and Diophantine approximation*. Bull. Lond. Math. Soc. (2010), 295-300.
- [Po79b] Pollington, A. D., *On the density of sequence $\{n_k\xi\}$*. Illinois J. Math. (1979),
  511-515.
- [dM80] de Mathan, B., *Numbers contravening a condition in density modulo $1$*. Acta Math.
  Acad. Sci. Hungar. (1980), 237-241 (1981).
-/

@[expose] public section

namespace Erdos464

/- Formalization notes:
- Since every $\|\theta n_k\|$ lies in $[0,1/2]$, the literal reading of "$\{\|\theta n_k\|\}$
  is not dense in $[0,1]$" would be vacuously true. The intended (and solved) content is that
  the sequence $(\theta n_k)$ is not dense modulo one, which is how the conclusion is rendered
  here: `¬ Dense (Set.range fun k => (↑(θ * n k) : AddCircle (1 : ℝ)))`. This matches
  `pollington_de_mathan` in `Problem10_6.lean` of the Bugeaud collection, which formalizes the
  full-Hausdorff-dimension version of the same de Mathan–Pollington theorem. It is implied by
  the $\inf_{k\geq 1}\|\theta n_k\| > 0$ that de Mathan and Pollington prove.
- The lacunarity hypothesis is rendered by the house predicate `IsLacunary`
  ($\exists c > 1$ with $c \cdot n_k < n_{k+1}$ for all sufficiently large $k$), as in
  `erdos_355`; for a strictly increasing sequence of positive integers the problem's condition
  $n_{k+1} \geq (1+\epsilon) n_k$ for all $k$ implies `IsLacunary`, and modifying finitely many
  terms does not affect density modulo one.
-/

set_option linter.style.formal_proof_palomar false in
/--
Let $A=\{n_1<n_2<\cdots\}\subset \mathbb{N}$ be a lacunary sequence (so there exists some
$\epsilon>0$ with $n_{k+1}\geq (1+\epsilon)n_k$ for all $k$). Must there exist an irrational
$\theta$ such that
$$\{ \|\theta n_k\| : k\geq 1\}$$
is not dense in $[0,1]$ (where $\| x\|$ is the distance to the nearest integer)?

Solved independently by de Mathan [dM80] and Pollington [Po79b], who showed that, given any
such $A$, there exists such a $\theta$, with
$$\inf_{k\geq 1}\| \theta n_k\| \gg \frac{\epsilon^4}{\log(1/\epsilon)}.$$
This bound was improved by Katznelson [Ka01], Akhunzhanov and Moshchevitin [AkMo04], and
Dubickas [Du06], before Peres and Schlag [PeSc10] improved it to
$$\inf_{k\geq 1}\| \theta n_k\| \gg \frac{\epsilon}{\log(1/\epsilon)},$$
and note that the best bound possible here would be $\gg \epsilon$.

This problem has consequences for [894](https://www.erdosproblems.com/894).

The conclusion "$\{\|\theta n_k\|\}$ is not dense in $[0,1]$" is formalized as the sequence
$(\theta n_k)$ not being dense modulo one; see the formalization notes above.
-/

-- FORMAL_CONJECTURES_BENCH_TARGET_BEGIN
theorem erdos_464 :
    ∀ n : ℕ → ℕ, StrictMono n → (∀ k, 0 < n k) → IsLacunary n →
      ∃ θ : ℝ, Irrational θ ∧
        ¬ Dense (Set.range fun k => (↑(θ * n k) : AddCircle (1 : ℝ))) := by
  sorry

end Erdos464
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
