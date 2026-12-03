/- @problem
id:          NT-0381
book:        Rubin
source:      Rubin, Euler Systems, Ch. I-II, Lem.3.2
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Rubin_Lem_3_2.lean
status:      staging
targets:     lem_3_2
interface:   conditional
issue:       https://github.com/EonMath/LeanNTBench/issues/2
reviewed_by:
defects:
-/
import Mathlib

set_option autoImplicit false

namespace Rubin.EulerSystemsBenchmark

open scoped Classical

section Rubin_3_2

/-- Interface axiomatizing the standard local Galois cohomology facts used in the proof of
Rubin, *Euler Systems*, Ch. I, Lemma 3.2. Here `K` is a local field with inertia group `I`,
Frobenius `Fr`, and `B` is a `G_K`-module of the class in the lemma (finitely generated
`Z_p`-module, finite dimensional `Q_p`-vector space, or discrete torsion `Z_p`-module); that
module-class hypothesis is absorbed into the fields below, which are exactly the facts Rubin
invokes (inflation–restriction, Lemma B.2.8, and `cd(Ẑ) ≤ 1` on this class of modules).

Carriers bound by the interface (all as abstract abelian groups):
* `H1K` — the full cohomology group `H^1(K,B)`;
* `H1I` — `H^1(I,B)`;
* `BI` — the inertia invariants `B^I`;
* `Z1` — continuous 1-cocycles of `Gal(K^ur/K)` valued in `B^I`;
* `H2` — `H^2(K^ur/K, B^I)`.

The theorem's own carriers are pinned as follows:
* `H1ur` (domain of `φ`) is the unramified subgroup `H^1_ur(K,B) := ker(res)`:
  `incl_ur` is an injection with `range incl_ur = ker restriction`;
* `H1KurK` (codomain of `φ`) is `H^1(K^ur/K, B^I)`, presented as cocycles modulo
  coboundaries: `cocycleClass` is surjective and, by the evaluation-at-Frobenius
  description of coboundaries (Rubin Lemma B.2.8, density of `⟨Fr⟩` in `Ẑ`),
  `ker cocycleClass = evalFrob⁻¹((Fr−1)B^I)`;
* `coinv` is `B^I/(Fr−1)B^I`: `proj_coinv` is surjective with
  `ker proj_coinv = range frobSub` where `frobSub` is `Fr − 1` on `B^I`;
* `Hquot` is `H^1(K,B)/H^1_ur(K,B)`: `projQuot` is surjective with
  `ker projQuot = ker restriction`;
* `H1IFr` is `H^1(I,B)^{Fr=1}`: `inclFix` is an injection with
  `range inclFix = ker frobSubI` where `frobSubI` is `Fr − 1` on `H^1(I,B)`.

The maps `φ`, `ψ`, `θ` are pinned as the canonical comparison maps:
* `φ_spec`: `φ` is the comparison of `H^1_ur` with `H^1(K^ur/K,B^I)` through inflation
  (`inflation ∘ φ = incl_ur`);
* `ψ_spec`: `ψ` is induced by evaluation of cocycles at the Frobenius
  (`ψ ∘ cocycleClass = proj_coinv ∘ evalFrob`);
* `θ_spec`: `θ` is induced by restriction on the quotient
  (`inclFix ∘ θ ∘ projQuot = restriction`).

The remaining fields are the standard exactness/vanishing inputs:
* `inflation_injective` and `range_inflation` — exactness of the inflation–restriction
  (five-term Hochschild–Serre) sequence at `H^1(K,B)` and injectivity of inflation;
* `evalFrob_surjective` — every element of `B^I` is `c(Fr)` for some continuous cocycle
  (procyclicity of `Gal(K^ur/K) ≅ Ẑ` on this module class);
* `transgression_exact` — exactness of the five-term sequence at `H^1(I,B)^{Fr=1}`
  (image of restriction = kernel of transgression into `H^2(K^ur/K,B^I)`);
* `h2_vanishes` — `H^2(K^ur/K, B^I) = 0` when the residue characteristic `ℓ ≠ p`
  (`Gal(K^ur/K) ≅ Ẑ` has cohomological dimension ≤ 1 on this class; Rubin App. B.2).

No field asserts any of the three bijectivity conclusions of `lem_3_2`; each conjunct is
recovered from these fields only by a diagram chase. -/
structure Lem32Interface
    (p ℓ : ℕ) [Fact p.Prime]
    {H1ur H1KurK coinv : Type*}
    [AddCommGroup H1ur] [AddCommGroup H1KurK] [AddCommGroup coinv]
    (φ : H1ur →+ H1KurK) (ψ : H1KurK →+ coinv)
    {Hquot H1IFr : Type*} [AddCommGroup Hquot] [AddCommGroup H1IFr]
    (θ : Hquot →+ H1IFr) where
  /-- Carrier for the full local cohomology group `H^1(K,B)`. -/
  H1K : Type*
  [addCommGroupH1K : AddCommGroup H1K]
  /-- Carrier for `H^1(I,B)`, `I` the inertia subgroup of `G_K`. -/
  H1I : Type*
  [addCommGroupH1I : AddCommGroup H1I]
  /-- Carrier for the inertia invariants `B^I`. -/
  BI : Type*
  [addCommGroupBI : AddCommGroup BI]
  /-- Carrier for continuous 1-cocycles of `Gal(K^ur/K)` with values in `B^I`. -/
  Z1 : Type*
  [addCommGroupZ1 : AddCommGroup Z1]
  /-- Carrier for `H^2(K^ur/K, B^I)`. -/
  H2 : Type*
  [addCommGroupH2 : AddCommGroup H2]
  /-- Restriction `H^1(K,B) → H^1(I,B)`. -/
  restriction : H1K →+ H1I
  /-- Inflation `H^1(K^ur/K, B^I) → H^1(K,B)`. -/
  inflation : H1KurK →+ H1K
  /-- Inflation is injective (start of the five-term inflation–restriction sequence). -/
  inflation_injective : Function.Injective inflation
  /-- Inclusion of the unramified subgroup `H^1_ur(K,B)` into `H^1(K,B)`. -/
  incl_ur : H1ur →+ H1K
  incl_ur_injective : Function.Injective incl_ur
  /-- `H^1_ur(K,B)` is by definition the kernel of restriction to inertia. -/
  range_incl_ur : incl_ur.range = restriction.ker
  /-- Exactness of inflation–restriction at `H^1(K,B)`: `im(inf) = ker(res)`. -/
  range_inflation : inflation.range = restriction.ker
  /-- `φ` is the canonical comparison map: transporting an unramified class through
  inflation recovers its inclusion into `H^1(K,B)`. -/
  φ_spec : ∀ x : H1ur, inflation (φ x) = incl_ur x
  /-- The endomorphism `Fr − 1` of `B^I`. -/
  frobSub : BI →+ BI
  /-- Projection `B^I → B^I/(Fr−1)B^I`. -/
  proj_coinv : BI →+ coinv
  proj_coinv_surjective : Function.Surjective proj_coinv
  /-- `coinv` is precisely the Frobenius coinvariants: `ker(proj) = (Fr−1)B^I`. -/
  ker_proj_coinv : proj_coinv.ker = frobSub.range
  /-- Evaluation of a continuous cocycle at the Frobenius `Fr`. -/
  evalFrob : Z1 →+ BI
  /-- Every element of `B^I` is `c(Fr)` for some continuous cocycle `c`
  (`Gal(K^ur/K) ≅ Ẑ` is topologically generated by `Fr`; Rubin Lemma B.2.8). -/
  evalFrob_surjective : Function.Surjective evalFrob
  /-- Passage from a cocycle to its cohomology class in `H^1(K^ur/K, B^I)`. -/
  cocycleClass : Z1 →+ H1KurK
  cocycleClass_surjective : Function.Surjective cocycleClass
  /-- A cocycle is a coboundary iff its value at `Fr` lies in `(Fr−1)B^I`
  (Rubin Lemma B.2.8; uses density of `⟨Fr⟩` in `Ẑ` and the module-class hypothesis). -/
  ker_cocycleClass : cocycleClass.ker = frobSub.range.comap evalFrob
  /-- `ψ` is induced by evaluation at the Frobenius. -/
  ψ_spec : ∀ c : Z1, ψ (cocycleClass c) = proj_coinv (evalFrob c)
  /-- Projection `H^1(K,B) → H^1(K,B)/H^1_ur(K,B)`. -/
  projQuot : H1K →+ Hquot
  projQuot_surjective : Function.Surjective projQuot
  /-- `Hquot` is precisely the quotient by the unramified classes:
  `ker(projQuot) = H^1_ur(K,B) = ker(res)`. -/
  ker_projQuot : projQuot.ker = restriction.ker
  /-- The endomorphism `Fr − 1` of `H^1(I,B)`. -/
  frobSubI : H1I →+ H1I
  /-- Inclusion of the Frobenius invariants `H^1(I,B)^{Fr=1}` into `H^1(I,B)`. -/
  inclFix : H1IFr →+ H1I
  inclFix_injective : Function.Injective inclFix
  /-- `H1IFr` is precisely the Frobenius-fixed subgroup: `im(inclFix) = ker(Fr−1)`. -/
  range_inclFix : inclFix.range = frobSubI.ker
  /-- `θ` is induced by restriction on the quotient `H^1(K,B)/H^1_ur(K,B)`. -/
  θ_spec : ∀ x : H1K, inclFix (θ (projQuot x)) = restriction x
  /-- Transgression `H^1(I,B)^{Fr=1} → H^2(K^ur/K, B^I)` of the five-term sequence. -/
  transgression : H1IFr →+ H2
  /-- Exactness of the five-term Hochschild–Serre sequence at `H^1(I,B)^{Fr=1}`:
  a Frobenius-invariant class with vanishing transgression comes from `H^1(K,B)`. -/
  transgression_exact : ∀ y : H1IFr, transgression y = 0 → ∃ x : H1K, restriction x = inclFix y
  /-- If the residue characteristic `ℓ` differs from `p`, then `H^2(K^ur/K, B^I) = 0`
  (`Gal(K^ur/K) ≅ Ẑ` has cohomological dimension ≤ 1 on the given class of modules). -/
  h2_vanishes : ℓ ≠ p → ∀ z : H2, z = 0

/-- Conditional formalization of Rubin, *Euler Systems*, Ch. I, Lemma 3.2.

[lem:3.2] *Suppose `B` is a `G_K`-module which is either a finitely generated `Z_p`-module, or
a finite dimensional `Q_p`-vector space, or a discrete torsion `Z_p`-module.*
(i) `H^1_ur(K,B) ≅ H^1(K^ur/K, B^I) ≅ B^I/(Fr-1)B^I`.
(ii) *If the residue characteristic `ℓ` of `K` is different from `p`, then*
`H^1(K,B)/H^1_ur(K,B) ≅ H^1(I,B)^{Fr=1}`.

The abstract abelian groups quantified over stand for the cohomological objects named in the
lemma (absent from Mathlib), and `φ`, `ψ`, `θ` for the three canonical comparison maps whose
bijectivity constitutes (i) and (ii). The hypothesis `hgate : Lem32Interface …` binds all of
them: it presents `H1ur` as `ker(res)`, `coinv` as `B^I/(Fr−1)B^I`, `Hquot` as
`H^1(K,B)/H^1_ur`, `H1IFr` as `H^1(I,B)^{Fr=1}`, and `H1KurK` via its cocycle description,
and it pins `φ`, `ψ`, `θ` as the maps induced by inflation, evaluation at Frobenius, and
restriction respectively. Its remaining fields axiomatize the standard facts Rubin's proof
uses: exactness of the five-term inflation–restriction sequence, the evaluation-at-Frobenius
description of `H^1(Ẑ, ·)` (Rubin Lemma B.2.8), and the vanishing of `H^2(K^ur/K, B^I)` for
`ℓ ≠ p`. None of those fields states any conjunct of the conclusion; each of the three
bijectivity claims follows from the interface by a finite diagram chase. -/
theorem lem_3_2
    (p ℓ : ℕ) [Fact p.Prime]
    {H1ur H1KurK coinv : Type*}
    [AddCommGroup H1ur] [AddCommGroup H1KurK] [AddCommGroup coinv]
    (φ : H1ur →+ H1KurK) (ψ : H1KurK →+ coinv)
    {Hquot H1IFr : Type*} [AddCommGroup Hquot] [AddCommGroup H1IFr]
    (θ : Hquot →+ H1IFr)
    (hgate : Lem32Interface p ℓ φ ψ θ) :
    Function.Bijective φ ∧ Function.Bijective ψ ∧ (ℓ ≠ p → Function.Bijective θ) := by
  letI : AddCommGroup hgate.H1K := hgate.addCommGroupH1K
  letI : AddCommGroup hgate.H1I := hgate.addCommGroupH1I
  letI : AddCommGroup hgate.BI := hgate.addCommGroupBI
  letI : AddCommGroup hgate.Z1 := hgate.addCommGroupZ1
  letI : AddCommGroup hgate.H2 := hgate.addCommGroupH2
  constructor
  · constructor
    · intro x y hxy
      apply hgate.incl_ur_injective
      have hinf : hgate.inflation (φ x) = hgate.inflation (φ y) :=
        congrArg hgate.inflation hxy
      rw [hgate.φ_spec x, hgate.φ_spec y] at hinf
      exact hinf
    · intro z
      have hker : hgate.inflation z ∈ hgate.restriction.ker := by
        rw [← hgate.range_inflation]
        exact ⟨z, rfl⟩
      have hex : ∃ x, hgate.incl_ur x = hgate.inflation z := by
        have hmem : hgate.inflation z ∈ hgate.incl_ur.range := by
          rw [hgate.range_incl_ur]
          exact hker
        exact hmem
      rcases hex with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      apply hgate.inflation_injective
      rw [hgate.φ_spec x]
      exact hx
  constructor
  · constructor
    · intro a b hab
      have hdiff : ψ (a - b) = 0 := by
        rw [map_sub, hab, sub_self]
      have hker : ∀ z : H1KurK, ψ z = 0 → z = 0 := by
        intro z hz
        obtain ⟨c, hc⟩ := hgate.cocycleClass_surjective z
        have hproj : hgate.proj_coinv (hgate.evalFrob c) = 0 := by
          rw [← hgate.ψ_spec c, hc]
          exact hz
        have hmem : hgate.evalFrob c ∈ hgate.frobSub.range := by
          have hm : hgate.evalFrob c ∈ hgate.proj_coinv.ker :=
            (AddMonoidHom.mem_ker).2 hproj
          rw [hgate.ker_proj_coinv] at hm
          exact hm
        have hclass : hgate.cocycleClass c = 0 := by
          apply (AddMonoidHom.mem_ker).1
          rw [hgate.ker_cocycleClass]
          exact hmem
        rw [← hc]
        exact hclass
      have hz : a - b = 0 := hker (a - b) hdiff
      exact sub_eq_zero.mp hz
    · intro y
      obtain ⟨b, hb⟩ := hgate.proj_coinv_surjective y
      obtain ⟨c, hc⟩ := hgate.evalFrob_surjective b
      refine ⟨hgate.cocycleClass c, ?_⟩
      rw [hgate.ψ_spec, hc, hb]
  intro hℓp
  constructor
  · intro a b hab
    have hdiff : θ (a - b) = 0 := by
      rw [map_sub, hab, sub_self]
    obtain ⟨x, hx⟩ := hgate.projQuot_surjective (a - b)
    have htheta : θ (hgate.projQuot x) = 0 := by
      rw [hx]
      exact hdiff
    have hres : hgate.restriction x = 0 := by
      rw [← hgate.θ_spec x, htheta]
      simp
    have hmem : x ∈ hgate.restriction.ker := (AddMonoidHom.mem_ker).2 hres
    have hproj : hgate.projQuot x = 0 := by
      apply (AddMonoidHom.mem_ker).1
      rw [hgate.ker_projQuot]
      exact hmem
    rw [hx] at hproj
    exact sub_eq_zero.mp hproj
  · intro y
    have hz : hgate.transgression y = 0 := hgate.h2_vanishes hℓp _
    obtain ⟨x, hx⟩ := hgate.transgression_exact y hz
    refine ⟨hgate.projQuot x, ?_⟩
    apply hgate.inclFix_injective
    rw [hgate.θ_spec x]
    exact hx

end Rubin_3_2

end Rubin.EulerSystemsBenchmark
