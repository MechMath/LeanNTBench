/- @problem
id:          NT-0121
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Exer.4.5.1
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Exer_4_5_1.lean
status:      in-review
targets:     exer_4_5_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/130
upstream:
reviewed_by:
defects:
-/
import Mathlib

/-! This solution incorporates its proof-only auxiliary lemmas below.
The nilpotent power-span argument is adapted from
`Common/PAdicHodge/NilpotentPrincipalGeneration.lean`; the finite free
adic completeness argument is adapted from
`Common/LocalField/AdicFiniteGeneration.lean`. -/

/-! A nilpotent principal thickening with a coefficient-field section is
finitely generated as a module. No linear independence is asserted. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
variable (k R : Type*) [CommRing k] [CommRing R] [Algebra k R]
variable (q : R →+* k) (hq : q.comp (algebraMap k R) = RingHom.id k)
variable (π : R) (hker : RingHom.ker q = Ideal.span {π})

/-- The span of the powers below `n`. -/
def powerSpan (n : ℕ) : Submodule k R :=
  Submodule.span k {x | ∃ i : ℕ, i < n ∧ x = π ^ i}

private theorem powerSpan_mono (n : ℕ) :
    powerSpan k R π n ≤ powerSpan k R π (n + 1) := by
  apply Submodule.span_mono
  rintro x ⟨i, hi, rfl⟩
  exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩

private theorem powerSpan_pow_mem (n : ℕ) :
    π ^ n ∈ powerSpan k R π (n + 1) :=
  Submodule.subset_span ⟨n, Nat.lt_succ_self n, rfl⟩

include q hq hker

private theorem powerSpan_approx (n : ℕ) (x : R) :
    ∃ y : R, y ∈ powerSpan k R π n ∧ ∃ z : R, x = y + π ^ n * z := by
  induction n generalizing x with
  | zero => exact ⟨0, (powerSpan k R π 0).zero_mem, x, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy, z, hz⟩ := ih x
    have hzero : q (z - algebraMap k R (q z)) = 0 := by
      rw [map_sub]
      have he := congrArg (fun f : k →+* k => f (q z)) hq
      change q (algebraMap k R (q z)) = q z at he
      rw [he, sub_self]
    have hmem : z - algebraMap k R (q z) ∈ Ideal.span {π} := by
      rw [← hker]
      exact hzero
    obtain ⟨w, hw⟩ := (Ideal.mem_span_singleton.mp hmem)
    refine ⟨y + (q z) • π ^ n, ?_, w, ?_⟩
    · exact Submodule.add_mem _ ((powerSpan_mono k R π n) hy)
        (Submodule.smul_mem _ (q z) (powerSpan_pow_mem k R π n))
    · rw [hz]
      simp only [Algebra.smul_def]
      calc
        y + π ^ n * z = y + π ^ n *
            (algebraMap k R (q z) + π * w) := by rw [← hw]; ring
        _ = y + algebraMap k R (q z) * π ^ n + π ^ (n + 1) * w := by
          rw [pow_succ]
          ring

/-- Powers below the nilpotence exponent generate the whole thickening. -/
theorem powerSpan_eq_top (e : ℕ) (hπ : π ^ e = 0) :
    powerSpan k R π e = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨y, hy, z, hz⟩ := powerSpan_approx k R q hq π hker e x
  rw [hπ, zero_mul, add_zero] at hz
  exact hz ▸ hy

end
end LeanNTBench.PAdicHodge

/-! Finite free adic lifting used to construct the finite Cohen coefficient
extension of a complete DVR. This is a construction prerequisite for the
base-field embedding in de Rham period rings. -/
namespace LeanNTBench.LocalField
noncomputable section
variable {R : Type*} [CommRing R] (I : Ideal R)
variable {ι : Type*} [Fintype ι]

lemma mem_ideal_smul_pi_top_iff (x : ι → R) :
    x ∈ (I • ⊤ : Submodule R (ι → R)) ↔ ∀ i, x i ∈ I := by
  constructor
  · intro hx
    induction hx using Submodule.smul_induction_on' with
    | smul r hr y _ =>
      intro i
      exact I.mul_mem_right (y i) hr
    | add x hx y hy hx' hy' =>
      intro i
      exact I.add_mem (hx' i) (hy' i)
  · intro hx
    classical
    have hs : (∑ i, x i • (Pi.single i (1 : R) : ι → R)) ∈
        (I • ⊤ : Submodule R (ι → R)) :=
      Submodule.sum_mem _ (fun i _ => Submodule.smul_mem_smul (hx i) (Submodule.mem_top))
    have he : (∑ i, x i • (Pi.single i (1 : R) : ι → R)) = x := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rwa [he] at hs

/-- Finite free modules over an adically precomplete ring are precomplete. -/
theorem finiteFree_isPrecomplete [IsPrecomplete I R] : IsPrecomplete I (ι → R) := by
  apply isPrecomplete_iff.mpr
  intro f hf
  have hcoord (i : ι) : ∀ {m n}, m ≤ n →
      f m i ≡ f n i [SMOD (I ^ m • ⊤ : Submodule R R)] := by
    intro m n hmn
    have h := (mem_ideal_smul_pi_top_iff (I ^ m) (f m - f n)).mp
      (SModEq.sub_mem.mp (hf hmn)) i
    apply SModEq.sub_mem.mpr
    simpa using h
  choose L hL using fun i => IsPrecomplete.prec (inferInstance : IsPrecomplete I R) (hcoord i)
  refine ⟨L, fun n => ?_⟩
  apply SModEq.sub_mem.mpr
  apply (mem_ideal_smul_pi_top_iff (I ^ n) _).mpr
  intro i
  have h := SModEq.sub_mem.mp (hL i n)
  simpa using h


variable {M : Type*} [AddCommGroup M] [Module R M]

/-- A finite set generating modulo I generates an I-Hausdorff module over
an I-precomplete ring. The map is concrete, so no finite-generation result
is assumed for the target. -/
theorem finite_of_mod_ideal_surjective [IsPrecomplete I R] [IsHausdorff I M]
    (f : (ι → R) →ₗ[R] M)
    (hf : Function.Surjective ((Submodule.mkQ (I • ⊤)).comp f)) :
    Module.Finite R M := by
  letI : IsPrecomplete I (ι → R) := finiteFree_isPrecomplete I
  exact Module.Finite.of_surjective f (surjective_of_mkQ_comp_surjective (I := I) hf)

end
end LeanNTBench.LocalField

namespace NT0121WittUniformizer

variable (p : ℕ) [Fact p.Prime]
variable (k A0 : Type*) [Field k] [CharP k p] [PerfectRing k p]
  [CommRing A0] [IsDomain A0] [IsDiscreteValuationRing A0]

/-- The actual Witt identification fixes the uniformizer of the coefficient DVR. -/
theorem maximalIdeal_eq_span_p (w : A0 ≃+* WittVector p k) :
    IsLocalRing.maximalIdeal A0 = Ideal.span {(p : A0)} := by
  have hp : Irreducible (p : A0) := by
    have h := (MulEquiv.irreducible_iff (f := w.toMulEquiv) (x := (p : A0))).mp
      (show Irreducible (w (p : A0)) from by
        simpa only [map_natCast] using WittVector.irreducible (p := p) (k := k))
    exact h
  exact hp.maximalIdeal_eq

end NT0121WittUniformizer

namespace NT0121PositiveExponent

variable (p : ℕ) [Fact p.Prime]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CharZero O] [CharP (IsLocalRing.ResidueField O) p]

/-- In a mixed-characteristic DVR, the ideal generated by p is a positive
power of the maximal ideal. -/
theorem exists_positive_exponent :
    ∃ e : ℕ, 0 < e ∧ Ideal.span {(p : O)} =
      (IsLocalRing.maximalIdeal O) ^ e := by
  have hne : (Ideal.span {(p : O)} : Ideal O) ≠ ⊥ := by
    intro h
    have hm : (p : O) ∈ Ideal.span {(p : O)} := Ideal.mem_span_singleton_self _
    rw [h] at hm
    have hp : (p : O) = 0 := by simpa using hm
    exact (Nat.Prime.ne_zero (Fact.out : Nat.Prime p)) (Nat.cast_eq_zero.mp hp)
  obtain ⟨e, he⟩ := exists_maximalIdeal_pow_eq_of_principal O
    (IsPrincipalIdealRing.principal (IsLocalRing.maximalIdeal O))
    (Ideal.span {(p : O)}) hne
  have hmem : (p : O) ∈ IsLocalRing.maximalIdeal O := by
    apply (IsLocalRing.residue_eq_zero_iff (p : O)).mp
    simpa only [map_natCast] using
      (CharP.cast_eq_zero (IsLocalRing.ResidueField O) p)
  have hpos : 0 < e := by
    by_contra hn
    have hz : e = 0 := by omega
    have htop : (Ideal.span {(p : O)} : Ideal O) = ⊤ := by
      simpa [hz] using he
    have hunit : IsUnit (p : O) := Ideal.span_singleton_eq_top.mp htop
    exact ((IsLocalRing.mem_maximalIdeal _).mp hmem) hunit
  exact ⟨e, hpos, he⟩

end NT0121PositiveExponent

namespace NT0121RamificationDimension
variable {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [Algebra R S] [IsLocalHom (algebraMap R S)]

/-- Quotient dimension equals the exact ramification exponent when residue fields agree. -/
theorem finrank_quotient_power_eq
    {e : ℕ} (he : 0 < e)
    (hmap : (IsLocalRing.maximalIdeal R).map (algebraMap R S) =
      (IsLocalRing.maximalIdeal S) ^ e)
    (hres : Function.Bijective (IsLocalRing.ResidueField.map (algebraMap R S))) :
    letI : Algebra (IsLocalRing.ResidueField R)
      (S ⧸ (IsLocalRing.maximalIdeal S) ^ e) :=
        Ideal.Quotient.algebraQuotientOfLEComap (Ideal.map_le_iff_le_comap.mp hmap.le)
    Module.finrank (IsLocalRing.ResidueField R)
      (S ⧸ (IsLocalRing.maximalIdeal S) ^ e) = e := by
  let p : Ideal R := IsLocalRing.maximalIdeal R
  let P : Ideal S := IsLocalRing.maximalIdeal S
  have hidx : Ideal.ramificationIdx p P = e := by
    apply Ideal.ramificationIdx_spec
    · exact hmap.le
    · intro hle
      rw [hmap] at hle
      obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible S
      have hdvd : π ^ (e + 1) ∣ π ^ e := by
        have hmem : π ^ e ∈ P ^ (e + 1) :=
          hle (by rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _)
        rwa [show P = Ideal.span {π} from hπ.maximalIdeal_eq,
          Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
      have := (pow_dvd_pow_iff hπ.ne_zero hπ.not_isUnit).mp hdvd
      omega
  have hP0 : P ≠ ⊥ := IsDiscreteValuationRing.not_a_field S
  have hdim := Ideal.finrank_prime_pow_ramificationIdx p P hP0 (by rw [hidx]; omega)
  simp only [hidx] at hdim
  have hresdim : Module.finrank (R ⧸ p) (S ⧸ P) = 1 := by
    let f := IsLocalRing.ResidueField.map (algebraMap R S)
    let ee : IsLocalRing.ResidueField R ≃ₗ[IsLocalRing.ResidueField R]
        IsLocalRing.ResidueField S :=
      LinearEquiv.ofBijective (Algebra.linearMap _ _) hres
    exact ee.finrank_eq.symm.trans (Module.finrank_self _)
  have hq : Module.finrank (R ⧸ p) (S ⧸ P ^ (Ideal.ramificationIdx p P)) = e := by
    rw [hdim, hresdim, mul_one]
  exact hidx ▸ hq

end NT0121RamificationDimension

namespace NT0121QuotientSection

variable {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [Algebra R S] [IsLocalHom (algebraMap R S)]

variable (e : ℕ) (he : 0 < e)
  (hmap : (IsLocalRing.maximalIdeal R).map (algebraMap R S) =
    (IsLocalRing.maximalIdeal S) ^ e)
  (hres : Function.Bijective (IsLocalRing.ResidueField.map (algebraMap R S)))

noncomputable def residueEquiv :
    IsLocalRing.ResidueField R ≃+* IsLocalRing.ResidueField S :=
  RingEquiv.ofBijective _ hres

noncomputable def quotientResidue :
    (S ⧸ (IsLocalRing.maximalIdeal S) ^ e) →+* IsLocalRing.ResidueField R :=
  (residueEquiv hres).symm.toRingHom.comp
    (Ideal.quotientMap (IsLocalRing.maximalIdeal S) (RingHom.id S)
      ((IsLocalRing.maximalIdeal S).pow_le_self (by omega)))

theorem quotientResidue_section :
    letI : Algebra (IsLocalRing.ResidueField R)
      (S ⧸ (IsLocalRing.maximalIdeal S) ^ e) :=
      Ideal.Quotient.algebraQuotientOfLEComap
        (Ideal.map_le_iff_le_comap.mp hmap.le)
    (quotientResidue e he hres).comp
      (algebraMap (IsLocalRing.ResidueField R)
        (S ⧸ (IsLocalRing.maximalIdeal S) ^ e)) =
      RingHom.id (IsLocalRing.ResidueField R) := by
  apply RingHom.ext
  intro x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  change (residueEquiv hres).symm
    ((Ideal.quotientMap (IsLocalRing.maximalIdeal S) (RingHom.id S)
      ((IsLocalRing.maximalIdeal S).pow_le_self (by omega)))
      ((Ideal.quotientMap ((IsLocalRing.maximalIdeal S) ^ e) (algebraMap R S)
        (Ideal.map_le_iff_le_comap.mp hmap.le))
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) r))) = _
  simp only [Ideal.quotientMap_mk, RingHom.id_apply]
  have hnatural : residueEquiv hres
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) r) =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal S) ((algebraMap R S) r) := rfl
  rw [← hnatural]
  exact (residueEquiv hres).symm_apply_apply _

theorem quotientResidue_ker (π : S) (hπ : Irreducible π) :
    RingHom.ker (quotientResidue e he hres) =
      Ideal.span {(Ideal.Quotient.mk ((IsLocalRing.maximalIdeal S) ^ e) π)} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hs : IsLocalRing.residue S s = 0 := by
      apply (residueEquiv hres).symm.injective
      simpa only [quotientResidue, RingHom.mem_ker, RingHom.comp_apply,
        Ideal.quotientMap_mk, RingHom.id_apply, map_zero] using hx
    have hmem : s ∈ Ideal.span {π} := by
      rw [← hπ.maximalIdeal_eq]
      exact (IsLocalRing.residue_eq_zero_iff s).mp hs
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hmem
    rw [hz, map_mul]
    exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    change quotientResidue e he hres
      (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal S) ^ e) π) = 0
    have hmem : π ∈ IsLocalRing.maximalIdeal S := by
      rw [hπ.maximalIdeal_eq]
      exact Ideal.mem_span_singleton_self π
    have hz : IsLocalRing.residue S π = 0 :=
      (IsLocalRing.residue_eq_zero_iff π).mpr hmem
    change (residueEquiv hres).symm
      ((Ideal.quotientMap (IsLocalRing.maximalIdeal S) (RingHom.id S)
        ((IsLocalRing.maximalIdeal S).pow_le_self (by omega)))
        (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal S) ^ e) π)) = 0
    rw [Ideal.quotientMap_mk]
    change (residueEquiv hres).symm (IsLocalRing.residue S π) = 0
    rw [hz, map_zero]

end NT0121QuotientSection

namespace NT0121QuotientPowerBasis

open LeanNTBench.PAdicHodge Module

variable {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [Algebra R S] [IsLocalHom (algebraMap R S)]

/-- The truncated DVR extension has the expected uniformizer power basis. -/
noncomputable def basis (e : ℕ) (he : 0 < e)
    (hm : (IsLocalRing.maximalIdeal R).map (algebraMap R S) =
      (IsLocalRing.maximalIdeal S) ^ e)
    (hr : Function.Bijective (IsLocalRing.ResidueField.map (algebraMap R S)))
    (π : S) (hπ : Irreducible π) :
    letI : Algebra (IsLocalRing.ResidueField R)
      (S ⧸ (IsLocalRing.maximalIdeal S) ^ e) :=
        Ideal.Quotient.algebraQuotientOfLEComap (Ideal.map_le_iff_le_comap.mp hm.le)
    Basis (Fin e) (IsLocalRing.ResidueField R)
      (S ⧸ (IsLocalRing.maximalIdeal S) ^ e) := by
  letI : Algebra (IsLocalRing.ResidueField R)
      (S ⧸ (IsLocalRing.maximalIdeal S) ^ e) :=
    Ideal.Quotient.algebraQuotientOfLEComap (Ideal.map_le_iff_le_comap.mp hm.le)
  let Q := S ⧸ (IsLocalRing.maximalIdeal S) ^ e
  let k := IsLocalRing.ResidueField R
  let q : Q →+* k := NT0121QuotientSection.quotientResidue e he hr
  let πbar : Q := Ideal.Quotient.mk _ π
  have hq : q.comp (algebraMap k Q) = RingHom.id k :=
    NT0121QuotientSection.quotientResidue_section e he hm hr
  have hker : RingHom.ker q = Ideal.span {πbar} :=
    NT0121QuotientSection.quotientResidue_ker e he hr π hπ
  have hπnil : πbar ^ e = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.pow_mem_pow (by
      rw [hπ.maximalIdeal_eq]
      exact Ideal.mem_span_singleton_self π) e
  have hdim : Module.finrank k Q = e :=
    NT0121RamificationDimension.finrank_quotient_power_eq he hm hr
  apply basisOfTopLeSpanOfCardEqFinrank (fun i : Fin e => πbar ^ (i : ℕ))
  · have hs := powerSpan_eq_top k Q q hq πbar hker e hπnil
    have hset : {x : Q | ∃ i : ℕ, i < e ∧ x = πbar ^ i} =
        Set.range (fun i : Fin e => πbar ^ (i : ℕ)) := by
      ext x
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i, i.isLt, rfl⟩
    change Submodule.span k {x : Q | ∃ i : ℕ, i < e ∧ x = πbar ^ i} = ⊤ at hs
    rw [hset] at hs
    exact hs.ge
  · simpa using hdim.symm

end NT0121QuotientPowerBasis

namespace NT0121BasisModReflection

open Module LeanNTBench.LocalField

variable {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [Algebra R S] [IsLocalHom (algebraMap R S)]

/-- Uniformizer powers independent in the truncated quotient give the
zero-reflection property needed for integral lifting. -/
theorem mod_ideal_reflects_zero (e : ℕ) (he : 0 < e)
    (hm : (IsLocalRing.maximalIdeal R).map (algebraMap R S) =
      (IsLocalRing.maximalIdeal S) ^ e)
    (hr : Function.Bijective (IsLocalRing.ResidueField.map (algebraMap R S)))
    (π : S) (hπ : Irreducible π)
    (x : Fin e → R)
    (hx : (Fintype.linearCombination R (fun i : Fin e => π ^ (i : ℕ))) x ∈
      (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R S)) :
    x ∈ (IsLocalRing.maximalIdeal R) •
      (⊤ : Submodule R (Fin e → R)) := by
  let I : Ideal R := IsLocalRing.maximalIdeal R
  let J : Ideal S := (IsLocalRing.maximalIdeal S) ^ e
  letI : Algebra (IsLocalRing.ResidueField R) (S ⧸ J) :=
    Ideal.Quotient.algebraQuotientOfLEComap
      (Ideal.map_le_iff_le_comap.mp hm.le)
  let b : Basis (Fin e) (IsLocalRing.ResidueField R) (S ⧸ J) :=
    NT0121QuotientPowerBasis.basis e he hm hr π hπ
  have hb (i : Fin e) : b i = (Ideal.Quotient.mk J π) ^ (i : ℕ) := by
    change NT0121QuotientPowerBasis.basis e he hm hr π hπ i = _
    simp [NT0121QuotientPowerBasis.basis, J]
  let c : Fin e → IsLocalRing.ResidueField R :=
    fun i => Ideal.Quotient.mk I (x i)
  have hprod : (I • ⊤ : Submodule R S) = J.restrictScalars R := by
    rw [Ideal.smul_top_eq_map, hm]
  have hy : (Ideal.Quotient.mk J)
      ((Fintype.linearCombination R (fun i : Fin e => π ^ (i : ℕ))) x) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change (Fintype.linearCombination R (fun i : Fin e => π ^ (i : ℕ))) x ∈
      I • (⊤ : Submodule R S) at hx
    rw [hprod] at hx
    exact hx
  have hcomb : (Ideal.Quotient.mk J)
      ((Fintype.linearCombination R (fun i : Fin e => π ^ (i : ℕ))) x) =
      ∑ i, c i • b i := by
    simp only [Fintype.linearCombination_apply, map_sum]
    congr 1
    ext i
    rw [hb i]
    simp only [Algebra.smul_def]
    change Ideal.Quotient.mk J ((algebraMap R S (x i)) * π ^ (i : ℕ)) =
      (algebraMap (IsLocalRing.ResidueField R) (S ⧸ J))
        (Ideal.Quotient.mk I (x i)) * (Ideal.Quotient.mk J π) ^ (i : ℕ)
    rw [map_mul, map_pow]
    change Ideal.Quotient.mk J (algebraMap R S (x i)) *
      (Ideal.Quotient.mk J π) ^ (i : ℕ) =
      (Ideal.quotientMap J (algebraMap R S)
        (Ideal.map_le_iff_le_comap.mp hm.le)) (Ideal.Quotient.mk I (x i)) *
        (Ideal.Quotient.mk J π) ^ (i : ℕ)
    rw [Ideal.quotientMap_mk]
  have hsum : b.equivFun.symm c = 0 := by
    rw [b.equivFun_symm_apply]
    exact hcomb.symm.trans hy
  have hc : c = 0 := b.equivFun.symm.injective (by simpa using hsum)
  apply (mem_ideal_smul_pi_top_iff I x).mpr
  intro i
  exact Ideal.Quotient.eq_zero_iff_mem.mp (by
    simpa only [c, Pi.zero_apply] using congrFun hc i)

end NT0121BasisModReflection

namespace NT0121BasisModSurjective

open Module LeanNTBench.LocalField

variable {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [Algebra R S] [IsLocalHom (algebraMap R S)]

/-- Uniformizer power basis gives surjectivity of the finite linear-combination
map after quotienting by the base maximal ideal. -/
theorem mod_ideal_surjective (e : ℕ) (he : 0 < e)
    (hm : (IsLocalRing.maximalIdeal R).map (algebraMap R S) =
      (IsLocalRing.maximalIdeal S) ^ e)
    (hr : Function.Bijective (IsLocalRing.ResidueField.map (algebraMap R S)))
    (π : S) (hπ : Irreducible π) :
    Function.Surjective
      ((Submodule.mkQ ((IsLocalRing.maximalIdeal R) •
        (⊤ : Submodule R S))).comp
          (Fintype.linearCombination R (fun i : Fin e => π ^ (i : ℕ)))) := by
  let I : Ideal R := IsLocalRing.maximalIdeal R
  let J : Ideal S := (IsLocalRing.maximalIdeal S) ^ e
  letI : Algebra (IsLocalRing.ResidueField R) (S ⧸ J) :=
    Ideal.Quotient.algebraQuotientOfLEComap
      (Ideal.map_le_iff_le_comap.mp hm.le)
  let b : Basis (Fin e) (IsLocalRing.ResidueField R) (S ⧸ J) :=
    NT0121QuotientPowerBasis.basis e he hm hr π hπ
  have hb (i : Fin e) : b i = (Ideal.Quotient.mk J π) ^ (i : ℕ) := by
    change NT0121QuotientPowerBasis.basis e he hm hr π hπ i = _
    simp [NT0121QuotientPowerBasis.basis, J]
  have hprod : (I • ⊤ : Submodule R S) = J.restrictScalars R := by
    rw [Ideal.smul_top_eq_map, hm]
  intro y
  obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective (I • ⊤) y
  let c : Fin e → IsLocalRing.ResidueField R :=
    b.equivFun (Ideal.Quotient.mk J s)
  let a : Fin e → R := fun i => Classical.choose
    (Ideal.Quotient.mk_surjective (c i))
  have ha (i : Fin e) : Ideal.Quotient.mk I (a i) = c i :=
    Classical.choose_spec (Ideal.Quotient.mk_surjective (c i))
  refine ⟨a, ?_⟩
  apply (Submodule.Quotient.eq (I • ⊤)).mpr
  rw [hprod]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have hcomb : (Ideal.Quotient.mk J)
      ((Fintype.linearCombination R (fun i : Fin e => π ^ (i : ℕ))) a) =
      ∑ i, c i • b i := by
    simp only [Fintype.linearCombination_apply, map_sum]
    congr 1
    ext i
    rw [hb i]
    simp only [Algebra.smul_def]
    change Ideal.Quotient.mk J ((algebraMap R S (a i)) * π ^ (i : ℕ)) =
      (algebraMap (IsLocalRing.ResidueField R) (S ⧸ J))
        (c i) * (Ideal.Quotient.mk J π) ^ (i : ℕ)
    rw [map_mul, map_pow, ← ha i]
    change Ideal.Quotient.mk J (algebraMap R S (a i)) *
      (Ideal.Quotient.mk J π) ^ (i : ℕ) =
      (Ideal.quotientMap J (algebraMap R S)
        (Ideal.map_le_iff_le_comap.mp hm.le)) (Ideal.Quotient.mk I (a i)) *
        (Ideal.Quotient.mk J π) ^ (i : ℕ)
    rw [Ideal.quotientMap_mk]
  rw [map_sub, hcomb]
  exact sub_eq_zero.mpr (b.sum_equivFun _)

end NT0121BasisModSurjective

namespace NT0121AdicInjective

open LeanNTBench.LocalField

variable {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [CommRing S] [IsDomain S] [Algebra R S]
variable {ι : Type*} [Fintype ι]

/-- A mod-uniformizer independent finite family stays independent over a
complete DVR when the coefficient ring embeds in the target domain. -/
theorem injective_of_mod_ideal_reflects_zero
    (hmapinj : Function.Injective (algebraMap R S))
    (π : R) (hπ : Irreducible π)
    (f : (ι → R) →ₗ[R] S)
    (hmod : ∀ x : ι → R,
      f x ∈ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R S) →
      x ∈ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R (ι → R))) :
    Function.Injective f := by
  let I : Ideal R := IsLocalRing.maximalIdeal R
  have hI : I = Ideal.span {π} := hπ.maximalIdeal_eq
  have hker : ∀ x : ι → R, f x = 0 →
      x ∈ I • (⊤ : Submodule R (ι → R)) := by
    intro x hx
    apply hmod x
    rw [hx]
    exact Submodule.zero_mem _
  have hdiv (n : ℕ) (x : ι → R)
      (hx : x ∈ I ^ n • (⊤ : Submodule R (ι → R))) :
      ∃ y : ι → R, x = π ^ n • y := by
    rw [hI, Ideal.span_singleton_pow,
      Submodule.ideal_span_singleton_smul] at hx
    obtain ⟨y, _, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists x
      (π ^ n) (⊤ : Submodule R (ι → R))).mp hx
    exact ⟨y, hy.symm⟩
  have hmem (x : ι → R) (hx : f x = 0) :
      ∀ n : ℕ, x ∈ I ^ n • (⊤ : Submodule R (ι → R)) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
      exact Submodule.mem_top
    | succ n ih =>
      obtain ⟨y, hxy⟩ := hdiv n x ih
      have hfy : f y = 0 := by
        have hzero : (algebraMap R S (π ^ n)) * f y = 0 := by
          calc
            (algebraMap R S (π ^ n)) * f y = (π ^ n) • f y := by
              rw [Algebra.smul_def]
            _ = f ((π ^ n) • y) := (map_smul f _ _).symm
            _ = f x := by rw [hxy]
            _ = 0 := hx
        have hnonzero : algebraMap R S (π ^ n) ≠ 0 :=
          by simpa using hmapinj.ne (pow_ne_zero n hπ.ne_zero)
        exact (mul_eq_zero.mp hzero).resolve_left hnonzero
      obtain ⟨z, hyz⟩ := hdiv 1 y (by simpa using hker y hfy)
      rw [hxy, hyz]
      have hz : π ^ (n + 1) • z ∈ I ^ (n + 1) •
          (⊤ : Submodule R (ι → R)) := by
        rw [hI, Ideal.span_singleton_pow,
          Submodule.ideal_span_singleton_smul]
        exact Submodule.smul_mem_pointwise_smul z _ _ (Submodule.mem_top)
      simpa [pow_succ, smul_smul] using hz
  intro x y hxy
  have hzero : f (x - y) = 0 := by simpa using sub_eq_zero.mpr hxy
  have hall := hmem (x - y) hzero
  have hz (i : ι) : (x - y) i = 0 := by
    have hhaus : IsHausdorff I R := inferInstance
    apply IsHausdorff.haus hhaus ((x - y) i)
    intro n
    apply SModEq.sub_mem.mpr
    simpa using (mem_ideal_smul_pi_top_iff (I ^ n) (x - y)).mp (hall n) i
  ext i
  exact sub_eq_zero.mp (by simpa using hz i)

end NT0121AdicInjective

namespace NT0121IntegralPowerBasis

open Module LeanNTBench.LocalField

variable {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [IsAdicComplete (IsLocalRing.maximalIdeal S) S]
  [Algebra R S] [IsLocalHom (algebraMap R S)]

/-- Adic lifting of the truncated uniformizer power basis. -/
noncomputable def integralPowerEquiv
    (hinj : Function.Injective (algebraMap R S))
    (e : ℕ) (he : 0 < e)
    (hm : (IsLocalRing.maximalIdeal R).map (algebraMap R S) =
      (IsLocalRing.maximalIdeal S) ^ e)
    (hr : Function.Bijective (IsLocalRing.ResidueField.map (algebraMap R S)))
    (π : S) (hπ : Irreducible π) :
    (Fin e → R) ≃ₗ[R] S := by
  let I : Ideal R := IsLocalRing.maximalIdeal R
  let f : (Fin e → R) →ₗ[R] S :=
    Fintype.linearCombination R (fun i => π ^ (i : ℕ))
  have hmodSurj : Function.Surjective ((Submodule.mkQ
      (I • (⊤ : Submodule R S))).comp f) :=
    NT0121BasisModSurjective.mod_ideal_surjective e he hm hr π hπ
  have hmodReflect (x : Fin e → R)
      (hx : f x ∈ I • (⊤ : Submodule R S)) :
      x ∈ I • (⊤ : Submodule R (Fin e → R)) :=
    NT0121BasisModReflection.mod_ideal_reflects_zero e he hm hr π hπ x hx
  have hsurj : Function.Surjective f := by
    letI : IsPrecomplete I (Fin e → R) := finiteFree_isPrecomplete I
    letI : IsHausdorff I S := IsHausdorff.of_map
      (J := IsLocalRing.maximalIdeal S) (by
      rw [hm]
      exact Ideal.pow_le_self (by omega))
    exact surjective_of_mkQ_comp_surjective hmodSurj
  let ρ := Classical.choose (IsDiscreteValuationRing.exists_irreducible R)
  have hρ : Irreducible ρ :=
    Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible R)
  have hfinj : Function.Injective f :=
    NT0121AdicInjective.injective_of_mod_ideal_reflects_zero
      hinj ρ hρ f hmodReflect
  exact LinearEquiv.ofBijective f ⟨hfinj, hsurj⟩

theorem integralPowerEquiv_apply
    (hinj : Function.Injective (algebraMap R S))
    (e : ℕ) (he : 0 < e)
    (hm : (IsLocalRing.maximalIdeal R).map (algebraMap R S) =
      (IsLocalRing.maximalIdeal S) ^ e)
    (hr : Function.Bijective (IsLocalRing.ResidueField.map (algebraMap R S)))
    (π : S) (hπ : Irreducible π) (x : Fin e → R) :
    integralPowerEquiv hinj e he hm hr π hπ x =
      (Fintype.linearCombination R (fun i : Fin e => π ^ (i : ℕ))) x := rfl

noncomputable def integralPowerBasis
    (hinj : Function.Injective (algebraMap R S))
    (e : ℕ) (he : 0 < e)
    (hm : (IsLocalRing.maximalIdeal R).map (algebraMap R S) =
      (IsLocalRing.maximalIdeal S) ^ e)
    (hr : Function.Bijective (IsLocalRing.ResidueField.map (algebraMap R S)))
    (π : S) (hπ : Irreducible π) : Basis (Fin e) R S :=
  Basis.ofEquivFun (integralPowerEquiv hinj e he hm hr π hπ).symm

theorem integralPowerBasis_apply
    (hinj : Function.Injective (algebraMap R S))
    (e : ℕ) (he : 0 < e)
    (hm : (IsLocalRing.maximalIdeal R).map (algebraMap R S) =
      (IsLocalRing.maximalIdeal S) ^ e)
    (hr : Function.Bijective (IsLocalRing.ResidueField.map (algebraMap R S)))
    (π : S) (hπ : Irreducible π) (i : Fin e) :
    integralPowerBasis hinj e he hm hr π hπ i = π ^ (i : ℕ) := by
  rw [integralPowerBasis, Basis.coe_ofEquivFun]
  change integralPowerEquiv hinj e he hm hr π hπ (Pi.single i 1) = π ^ (i : ℕ)
  rw [integralPowerEquiv_apply, Fintype.linearCombination_apply_single, one_smul]

end NT0121IntegralPowerBasis

namespace NT0121ActualQuotientBases

open Module

variable (p e : ℕ) (he : 0 < e)
variable {A0 A A0un Aun : Type*}
  [CommRing A0] [IsDomain A0] [IsDiscreteValuationRing A0]
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CommRing A0un] [IsDomain A0un] [IsDiscreteValuationRing A0un]
  [CommRing Aun] [IsDomain Aun] [IsDiscreteValuationRing Aun]
  [Algebra A0 A] [IsLocalHom (algebraMap A0 A)]
  [Algebra A0 A0un] [IsLocalHom (algebraMap A0 A0un)]
  [Algebra A Aun] [IsLocalHom (algebraMap A Aun)]
  [Algebra A0un Aun] [IsLocalHom (algebraMap A0un Aun)]

theorem first_hmap
    (h0 : IsLocalRing.maximalIdeal A0 = Ideal.span {(p : A0)})
    (hA : Ideal.span {(p : A)} = (IsLocalRing.maximalIdeal A) ^ e) :
    (IsLocalRing.maximalIdeal A0).map (algebraMap A0 A) =
      (IsLocalRing.maximalIdeal A) ^ e := by
  rw [h0, Ideal.map_span, Set.image_singleton, map_natCast, hA]

theorem second_hmap
    (h0 : IsLocalRing.maximalIdeal A0 = Ideal.span {(p : A0)})
    (hA : Ideal.span {(p : A)} = (IsLocalRing.maximalIdeal A) ^ e)
    (hunr0 : (IsLocalRing.maximalIdeal A0).map (algebraMap A0 A0un) =
      IsLocalRing.maximalIdeal A0un)
    (hunr : (IsLocalRing.maximalIdeal A).map (algebraMap A Aun) =
      IsLocalRing.maximalIdeal Aun) :
    (IsLocalRing.maximalIdeal A0un).map (algebraMap A0un Aun) =
      (IsLocalRing.maximalIdeal Aun) ^ e := by
  have h0un : IsLocalRing.maximalIdeal A0un = Ideal.span {(p : A0un)} := by
    calc
      IsLocalRing.maximalIdeal A0un =
          (IsLocalRing.maximalIdeal A0).map (algebraMap A0 A0un) := hunr0.symm
      _ = Ideal.span {(p : A0un)} := by
        rw [h0, Ideal.map_span, Set.image_singleton, map_natCast]
  calc
    (IsLocalRing.maximalIdeal A0un).map (algebraMap A0un Aun) =
        Ideal.span {(p : Aun)} := by
          rw [h0un, Ideal.map_span, Set.image_singleton, map_natCast]
    _ = ((Ideal.span {(p : A)}).map (algebraMap A Aun)) := by
          rw [Ideal.map_span, Set.image_singleton, map_natCast]
    _ = (IsLocalRing.maximalIdeal Aun) ^ e := by
          rw [hA, Ideal.map_pow, hunr]

theorem mapped_uniformizer
    (hunr : (IsLocalRing.maximalIdeal A).map (algebraMap A Aun) =
      IsLocalRing.maximalIdeal Aun)
    (π : A) (hπ : Irreducible π) : Irreducible ((algebraMap A Aun) π) := by
  apply (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
  calc
    IsLocalRing.maximalIdeal Aun =
        (IsLocalRing.maximalIdeal A).map (algebraMap A Aun) := hunr.symm
    _ = Ideal.span {(algebraMap A Aun) π} := by
      rw [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]

noncomputable def first_basis
    (h0 : IsLocalRing.maximalIdeal A0 = Ideal.span {(p : A0)})
    (hA : Ideal.span {(p : A)} = (IsLocalRing.maximalIdeal A) ^ e)
    (htot : Function.Bijective (IsLocalRing.ResidueField.map (algebraMap A0 A)))
    (π : A) (hπ : Irreducible π) :
    letI : Algebra (IsLocalRing.ResidueField A0)
      (A ⧸ (IsLocalRing.maximalIdeal A) ^ e) :=
      Ideal.Quotient.algebraQuotientOfLEComap
        (Ideal.map_le_iff_le_comap.mp (first_hmap p e h0 hA).le)
    Basis (Fin e) (IsLocalRing.ResidueField A0)
      (A ⧸ (IsLocalRing.maximalIdeal A) ^ e) :=
  NT0121QuotientPowerBasis.basis e he (first_hmap p e h0 hA) htot π hπ

noncomputable def second_basis
    (h0 : IsLocalRing.maximalIdeal A0 = Ideal.span {(p : A0)})
    (hA : Ideal.span {(p : A)} = (IsLocalRing.maximalIdeal A) ^ e)
    (hunr0 : (IsLocalRing.maximalIdeal A0).map (algebraMap A0 A0un) =
      IsLocalRing.maximalIdeal A0un)
    (hunr : (IsLocalRing.maximalIdeal A).map (algebraMap A Aun) =
      IsLocalRing.maximalIdeal Aun)
    (hres : Function.Bijective (IsLocalRing.ResidueField.map (algebraMap A0un Aun)))
    (π : A) (hπ : Irreducible π) :
    letI : Algebra (IsLocalRing.ResidueField A0un)
      (Aun ⧸ (IsLocalRing.maximalIdeal Aun) ^ e) :=
      Ideal.Quotient.algebraQuotientOfLEComap
        (Ideal.map_le_iff_le_comap.mp (second_hmap p e h0 hA hunr0 hunr).le)
    Basis (Fin e) (IsLocalRing.ResidueField A0un)
      (Aun ⧸ (IsLocalRing.maximalIdeal Aun) ^ e) :=
  NT0121QuotientPowerBasis.basis e he
    (second_hmap p e h0 hA hunr0 hunr) hres ((algebraMap A Aun) π)
    (mapped_uniformizer hunr π hπ)

end NT0121ActualQuotientBases

namespace NT0121ActualRingInjections

variable {R S FR FS : Type*}
  [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
  [Field FR] [Field FS]
  [Algebra R FR] [IsFractionRing R FR]
  [Algebra S FS] [IsFractionRing S FS]
  [Algebra R S] [Algebra FR FS] [Algebra R FS]

/-- A compatible embedding of fraction fields forces the corresponding
integer-ring map to be injective. -/
theorem ringMap_injective_of_compatible_fraction_maps
    (hcompat : ∀ r : R,
      algebraMap FR FS (algebraMap R FR r) =
        algebraMap S FS (algebraMap R S r)) :
    Function.Injective (algebraMap R S) := by
  intro x y hxy
  apply IsFractionRing.injective R FR
  apply (algebraMap FR FS).injective
  calc
    algebraMap FR FS (algebraMap R FR x) =
        algebraMap S FS (algebraMap R S x) := hcompat x
    _ = algebraMap S FS (algebraMap R S y) := congrArg _ hxy
    _ = algebraMap FR FS (algebraMap R FR y) := (hcompat y).symm

theorem ringMap_injective_of_fraction_tower
    [IsScalarTower R S FS] [IsScalarTower R FR FS] :
    Function.Injective (algebraMap R S) := by
  apply ringMap_injective_of_compatible_fraction_maps
    (R := R) (S := S) (FR := FR) (FS := FS)
  intro r
  exact (IsScalarTower.algebraMap_apply R FR FS r).symm.trans
    (IsScalarTower.algebraMap_apply R S FS r)

end NT0121ActualRingInjections

namespace NT0121FracLocalizationCriterion

variable {R S K L : Type*}
  [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
  [Field K] [Field L]
  [Algebra R K] [IsFractionRing R K]
  [Algebra S L] [IsFractionRing S L]
  [Algebra R S] [Algebra R L] [Algebra K L]
  [IsScalarTower R S L] [IsScalarTower R K L]

/-- If `L/K` is algebraic and `S` is integral over `R`, every fraction of `S`
is already a fraction with denominator from `R`. -/
theorem localization_over_base (K : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K] [Algebra K L]
    [IsScalarTower R K L] [Algebra.IsIntegral R S] :
    IsLocalization (Algebra.algebraMapSubmonoid S (nonZeroDivisors R)) L := by
  let M := Algebra.algebraMapSubmonoid S (nonZeroDivisors R)
  apply (isLocalization_iff (M := M) (S := L)).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro y
    obtain ⟨r, ⟨t, ht, hrt⟩⟩ := y
    subst r
    change IsUnit (algebraMap S L (algebraMap R S t))
    rw [← IsScalarTower.algebraMap_apply R S L]
    apply isUnit_iff_ne_zero.mpr
    have hr0 : t ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ht
    have hk : algebraMap R K t ≠ 0 := by
      exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr0
    have hcomp := IsScalarTower.algebraMap_apply R K L t
    rw [hcomp]
    simpa only [map_zero] using (algebraMap K L).injective.ne hk
  · intro z
    letI : Algebra.IsAlgebraic K L :=
      isAlgebraic_of_isFractionRing (R := R) (S := S) K L
    obtain ⟨r, hr, hz⟩ :=
      (IsFractionRing.isAlgebraic_iff R K L).mpr
        (Algebra.IsAlgebraic.isAlgebraic z) |>.exists_integral_multiple
    obtain ⟨s, hs⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
      (R := S) (K := L) hz.tower_top
    have hrM : algebraMap R S r ∈ M :=
      Algebra.mem_algebraMapSubmonoid_of_mem
        (⟨r, mem_nonZeroDivisors_iff_ne_zero.mpr hr⟩ : nonZeroDivisors R)
    refine ⟨⟨s, ⟨algebraMap R S r, hrM⟩⟩, ?_⟩
    change z * algebraMap S L (algebraMap R S r) = algebraMap S L s
    rw [← IsScalarTower.algebraMap_apply R S L, hs]
    simpa [Algebra.smul_def, mul_comm] using hz
  · intro x y hxy
    have hinj : Function.Injective (algebraMap S L) := IsFractionRing.injective S L
    exact ⟨1, by simpa using hinj hxy⟩

end NT0121FracLocalizationCriterion

namespace NT0121LocalizedPowerBasis

open Module

variable {R S K L : Type*}
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [IsAdicComplete (IsLocalRing.maximalIdeal S) S]
  [Field K] [Field L]
  [Algebra R S] [IsLocalHom (algebraMap R S)]
  [Algebra R K] [IsFractionRing R K]
  [Algebra S L] [IsFractionRing S L]
  [Algebra R L] [Algebra K L]
  [IsScalarTower R S L] [IsScalarTower R K L]

noncomputable def localizedPowerBasis
    (hinj : Function.Injective (algebraMap R S))
    (e : ℕ) (he : 0 < e)
    (hm : (IsLocalRing.maximalIdeal R).map (algebraMap R S) =
      (IsLocalRing.maximalIdeal S) ^ e)
    (hr : Function.Bijective (IsLocalRing.ResidueField.map (algebraMap R S)))
    (π : S) (hπ : Irreducible π) : Basis (Fin e) K L := by
  let b := NT0121IntegralPowerBasis.integralPowerBasis hinj e he hm hr π hπ
  letI : Module.Finite R S := Module.Finite.of_basis b
  letI : IsIntegrallyClosed S := inferInstance
  letI : IsLocalization
      (Algebra.algebraMapSubmonoid S (nonZeroDivisors R)) L :=
    NT0121FracLocalizationCriterion.localization_over_base K
  exact b.localizationLocalization K (nonZeroDivisors R) L

theorem localizedPowerBasis_apply
    (hinj : Function.Injective (algebraMap R S))
    (e : ℕ) (he : 0 < e)
    (hm : (IsLocalRing.maximalIdeal R).map (algebraMap R S) =
      (IsLocalRing.maximalIdeal S) ^ e)
    (hr : Function.Bijective (IsLocalRing.ResidueField.map (algebraMap R S)))
    (π : S) (hπ : Irreducible π) (i : Fin e) :
    localizedPowerBasis (K := K) hinj e he hm hr π hπ i =
      (algebraMap S L π) ^ (i : ℕ) := by
  simp [localizedPowerBasis,
    NT0121IntegralPowerBasis.integralPowerBasis_apply]

end NT0121LocalizedPowerBasis

namespace NT0121TensorBasisComparison

open Module TensorProduct

variable {R S A B : Type*}
  [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra S B]
  [Algebra R B] [IsScalarTower R S B]
variable {ι : Type*} [Fintype ι]

/-- A multiplication map between two free algebras is bijective when it
matches corresponding base-changed basis vectors. -/
theorem bijective_of_basis_images
    (bA : Basis ι R A) (bB : Basis ι S B)
    (F : S ⊗[R] A →ₐ[S] B)
    (hF : ∀ i : ι, F (1 ⊗ₜ[R] bA i) = bB i) :
    Function.Bijective F := by
  let bT : Basis ι S (S ⊗[R] A) := bA.baseChange S
  let E : (S ⊗[R] A) ≃ₗ[S] B := bT.equiv bB (Equiv.refl ι)
  have heq : F.toLinearMap = E.toLinearMap := by
    apply bT.ext
    intro i
    change F (bT i) = E (bT i)
    calc
      F (bT i) = bB i := by simpa [bT] using hF i
      _ = E (bT i) := by simp [E]
  change Function.Bijective F.toLinearMap
  rw [heq]
  exact E.bijective

end NT0121TensorBasisComparison

namespace NT0121FieldTensorIso

open Module TensorProduct

variable {F E L Ω : Type*}
  [Field F] [Field E] [Field L] [Field Ω]
  [Algebra F E] [Algebra F L] [Algebra L Ω] [Algebra E Ω]
  [Algebra F Ω] [IsScalarTower F L Ω] [IsScalarTower F E Ω]

/-- The field-level multiplication map is bijective when the same mapped
power family is a basis on both sides. -/
theorem fieldTensorMap_bijective_of_power_bases
    (e : ℕ) (π : E)
    (bE : Basis (Fin e) F E) (bΩ : Basis (Fin e) L Ω)
    (hbE : ∀ i : Fin e, bE i = π ^ (i : ℕ))
    (hbΩ : ∀ i : Fin e, bΩ i = (algebraMap E Ω π) ^ (i : ℕ))
    (φ : L ⊗[F] E →ₐ[L] Ω)
    (hφ : ∀ (a : L) (b : E), φ (a ⊗ₜ[F] b) =
      algebraMap L Ω a * algebraMap E Ω b) : Function.Bijective φ := by
  apply NT0121TensorBasisComparison.bijective_of_basis_images bE bΩ φ
  intro i
  rw [hφ, hbE i, hbΩ i, map_pow]
  simp

end NT0121FieldTensorIso


namespace BrinonConrad_Exer_4_5_1


namespace PAdicHodge.Section04

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped BigOperators Pointwise

/-! For §4.3 onward we fix the abstract data of a `p`-adic field `K`: its absolute
Galois group `G`, the tilt `R = R(O_{C_K}/p)` as a perfect valuation ring of an
algebraically closed field of characteristic `p`, with `G`-action, valuation `v_R`,
residue field `k̄`. -/

variable (p : ℕ) [Fact p.Prime]

/-! ## §4.5 Exercises -/

section BrinonConrad_4_5_1

/-- [exer:4.5.1] For a `p`-adic field `K` with maximal unramified subfield `K₀`, the
natural multiplication map `K̂₀^un ⊗_{K₀} K → K̂^un` is an isomorphism.

The base is mixed characteristic with perfect residue field k of characteristic p.
`wittBase` identifies A₀ with the actual Witt ring W(k), and `hwittBase` pins
its inclusion into A to the residue identity. Thus K₀ is W(k)[1/p], as in
the discussion preceding Remark 4.2.4 on p.50. The four fields are modeled
via complete discrete valuation rings: `K₀ = Frac A₀`;
`K = Frac A` is finite over `K₀` and *totally ramified* (the residue extension of
`A₀ → A` is trivial, so `e = [K : K₀]`); `K̂₀^un = Frac A₀un` with `A₀un` complete,
*unramified* over `A₀` (`𝔪₀·A₀un = 𝔪₀un`) and with residue field an algebraic closure
of that of `A₀`; `K̂^un = Frac Aun` with `Aun` complete, unramified over `A`, and with
residue field identified with that of `A₀un` (this encodes that `K̂^un` is the
completed compositum `K · K̂₀^un`). Modeling: "maximal unramified extension" and
"compositum" are expressed through these residue-field and ramification pinnings
together with completeness, which determine the fields up to isomorphism; the earlier
formalization used bare abstract field extensions, which is false. -/
theorem exer_4_5_1
    (p : ℕ) [Fact p.Prime]
    (A0 : Type*) [CommRing A0] [IsDomain A0] [IsDiscreteValuationRing A0]
    [IsAdicComplete (IsLocalRing.maximalIdeal A0) A0]
    (K0 : Type*) [Field K0] [Algebra A0 K0] [IsFractionRing A0 K0]
    (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
    [CharP (IsLocalRing.ResidueField A) p]
    [PerfectRing (IsLocalRing.ResidueField A) p]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    [Algebra A0 A] [IsLocalHom (algebraMap A0 A)]
    -- K₀ is W(k)[1/p], with the coefficient inclusion lifting the residue identity.
    (wittBase : A0 ≃+* WittVector p (IsLocalRing.ResidueField A))
    (hwittBase : (IsLocalRing.residue A).comp (algebraMap A0 A) =
      (WittVector.constantCoeff : WittVector p (IsLocalRing.ResidueField A) →+*
        IsLocalRing.ResidueField A).comp wittBase.toRingHom)
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    [Algebra K0 K] [FiniteDimensional K0 K]
    [Algebra A0 K] [IsScalarTower A0 A K] [IsScalarTower A0 K0 K]
    -- `K/K₀` is totally ramified: trivial residue extension.
    (htot : Function.Bijective (IsLocalRing.ResidueField.map (algebraMap A0 A)))
    (A0un : Type*) [CommRing A0un] [IsDomain A0un] [IsDiscreteValuationRing A0un]
    [IsAdicComplete (IsLocalRing.maximalIdeal A0un) A0un]
    [Algebra A0 A0un] [IsLocalHom (algebraMap A0 A0un)]
    -- `A₀un/A₀` is unramified with residue field an algebraic closure of that of `A₀`.
    (hunr0 : (IsLocalRing.maximalIdeal A0).map (algebraMap A0 A0un) =
      IsLocalRing.maximalIdeal A0un)
    [IsAlgClosed (IsLocalRing.ResidueField A0un)]
    (halg : ∀ x : IsLocalRing.ResidueField A0un,
      ∃ q : Polynomial (IsLocalRing.ResidueField A0), q.Monic ∧
        Polynomial.eval₂ (IsLocalRing.ResidueField.map (algebraMap A0 A0un)) x q = 0)
    (K0unhat : Type*) [Field K0unhat] [Algebra A0un K0unhat] [IsFractionRing A0un K0unhat]
    [Algebra K0 K0unhat] [Algebra A0 K0unhat]
    [IsScalarTower A0 A0un K0unhat] [IsScalarTower A0 K0 K0unhat]
    (Aun : Type*) [CommRing Aun] [IsDomain Aun] [IsDiscreteValuationRing Aun]
    [IsAdicComplete (IsLocalRing.maximalIdeal Aun) Aun]
    [Algebra A Aun] [IsLocalHom (algebraMap A Aun)]
    [Algebra A0un Aun] [IsLocalHom (algebraMap A0un Aun)]
    [Algebra A0 Aun] [IsScalarTower A0 A Aun] [IsScalarTower A0 A0un Aun]
    -- `Aun/A` is unramified, and its residue field is that of `A₀un` (compositum).
    (hunr : (IsLocalRing.maximalIdeal A).map (algebraMap A Aun) =
      IsLocalRing.maximalIdeal Aun)
    (hres : Function.Bijective (IsLocalRing.ResidueField.map (algebraMap A0un Aun)))
    (Kunhat : Type*) [Field Kunhat] [Algebra Aun Kunhat] [IsFractionRing Aun Kunhat]
    [Algebra K0 Kunhat] [Algebra K Kunhat] [Algebra K0unhat Kunhat]
    [IsScalarTower K0 K Kunhat] [IsScalarTower K0 K0unhat Kunhat]
    -- the field-level inclusions are tied to the ring-level data:
    (hcomp0 : ∀ a : A0un, algebraMap K0unhat Kunhat (algebraMap A0un K0unhat a) =
      algebraMap Aun Kunhat (algebraMap A0un Aun a))
    (hcompA : ∀ a : A, algebraMap K Kunhat (algebraMap A K a) =
      algebraMap Aun Kunhat (algebraMap A Aun a))
    -- `φ` is the natural multiplication map `a ⊗ b ↦ a · b`.
    (φ : TensorProduct K0 K0unhat K →ₐ[K0] Kunhat)
    (hφ : ∀ (a : K0unhat) (b : K),
      φ (TensorProduct.tmul K0 a b) =
        algebraMap K0unhat Kunhat a * algebraMap K Kunhat b) :
    Function.Bijective φ := by
  have h0 : IsLocalRing.maximalIdeal A0 = Ideal.span {(p : A0)} :=
    NT0121WittUniformizer.maximalIdeal_eq_span_p p
      (IsLocalRing.ResidueField A) A0 wittBase
  obtain ⟨e, he, hA⟩ := NT0121PositiveExponent.exists_positive_exponent p A
  have hm0 : (IsLocalRing.maximalIdeal A0).map (algebraMap A0 A) =
      (IsLocalRing.maximalIdeal A) ^ e :=
    NT0121ActualQuotientBases.first_hmap p e h0 hA
  have hm1 : (IsLocalRing.maximalIdeal A0un).map (algebraMap A0un Aun) =
      (IsLocalRing.maximalIdeal Aun) ^ e :=
    NT0121ActualQuotientBases.second_hmap p e h0 hA hunr0 hunr
  let π := Classical.choose (IsDiscreteValuationRing.exists_irreducible A)
  have hπ : Irreducible π :=
    Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible A)
  have hinj0 : Function.Injective (algebraMap A0 A) := by
    intro a b hab
    apply IsFractionRing.injective A0 K0
    apply (algebraMap K0 K).injective
    calc
      algebraMap K0 K (algebraMap A0 K0 a) = algebraMap A K (algebraMap A0 A a) :=
        IsScalarTower.algebraMap_apply A0 K0 K a |>.symm.trans
          (IsScalarTower.algebraMap_apply A0 A K a)
      _ = algebraMap A K (algebraMap A0 A b) := congrArg _ hab
      _ = algebraMap K0 K (algebraMap A0 K0 b) :=
        (IsScalarTower.algebraMap_apply A0 K0 K b |>.symm.trans
          (IsScalarTower.algebraMap_apply A0 A K b)).symm
  let bK : Module.Basis (Fin e) K0 K :=
    NT0121LocalizedPowerBasis.localizedPowerBasis (K := K0) hinj0 e he hm0 htot π hπ
  letI : Algebra A0un Kunhat :=
    ((algebraMap K0unhat Kunhat).comp (algebraMap A0un K0unhat)).toAlgebra
  letI : IsScalarTower A0un K0unhat Kunhat :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A0un Aun Kunhat :=
    IsScalarTower.of_algebraMap_eq (fun x => hcomp0 x)
  have hinj1 : Function.Injective (algebraMap A0un Aun) :=
    NT0121ActualRingInjections.ringMap_injective_of_compatible_fraction_maps
      (R := A0un) (S := Aun) (FR := K0unhat) (FS := Kunhat) hcomp0
  let bKunhat : Module.Basis (Fin e) K0unhat Kunhat :=
    NT0121LocalizedPowerBasis.localizedPowerBasis
      (K := K0unhat) hinj1 e he hm1 hres
      (algebraMap A Aun π)
      (NT0121ActualQuotientBases.mapped_uniformizer hunr π hπ)
  have hbK (i : Fin e) : bK i = (algebraMap A K π) ^ (i : ℕ) :=
    NT0121LocalizedPowerBasis.localizedPowerBasis_apply
      (K := K0) hinj0 e he hm0 htot π hπ i
  have hbKunhat (i : Fin e) : bKunhat i =
      (algebraMap Aun Kunhat (algebraMap A Aun π)) ^ (i : ℕ) :=
    NT0121LocalizedPowerBasis.localizedPowerBasis_apply
      (K := K0unhat) hinj1 e he hm1 hres
      (algebraMap A Aun π)
      (NT0121ActualQuotientBases.mapped_uniformizer hunr π hπ) i
  let φL : TensorProduct K0 K0unhat K →ₐ[K0unhat] Kunhat :=
    (IsScalarTower.toAlgHom K0 K Kunhat).liftEquiv K0 K0unhat K Kunhat
  have hφL (a : K0unhat) (b : K) :
      φL (TensorProduct.tmul K0 a b) =
        algebraMap K0unhat Kunhat a * algebraMap K Kunhat b := by
    simp [φL, Algebra.smul_def]
  have hφeq : φ = φL.restrictScalars K0 := by
    apply Algebra.TensorProduct.ext'
    intro a b
    exact (hφ a b).trans (hφL a b).symm
  rw [hφeq]
  apply NT0121FieldTensorIso.fieldTensorMap_bijective_of_power_bases
    e (algebraMap A K π) bK bKunhat hbK
  · intro i
    rw [hbKunhat i, ← hcompA π]
  · exact hφL

end BrinonConrad_4_5_1

end PAdicHodge.Section04

end BrinonConrad_Exer_4_5_1
