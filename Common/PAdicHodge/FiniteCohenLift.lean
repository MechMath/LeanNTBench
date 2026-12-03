import Common.PAdicHodge.CohenPeriodRing
import Common.PAdicHodge.AdicEtaleLift
import Common.PAdicHodge.FiniteAdicComplete
import Mathlib.LinearAlgebra.FreeModule.PID

/-! The finite unramified integral closures used to form the Cohen period
ring are p-adically complete. Semilinear residue maps lift uniquely on them.
This constructs the finite-extension step, not the unramified-union bridge. -/

namespace LeanNTBench.PAdicHodge
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (L : IntermediateField (CohenFractionField O) (CohenAlgebraicClosure O))

private theorem finiteCohen_torsionFree :
    Module.IsTorsionFree O (integralClosure O L) := by
  have hL : Function.Injective (algebraMap O L) :=
    (algebraMap (CohenFractionField O) L).injective.comp
      (IsFractionRing.injective O (CohenFractionField O))
  apply (Module.isTorsionFree_iff_algebraMap_injective).mpr
  intro x y hxy
  apply hL
  exact congrArg (fun z : integralClosure O L => (z : L)) hxy

/-- Completeness follows from the finite torsion-free module over the Cohen
DVR; it is not additional data required of a finite unramified extension. -/
theorem finiteCohen_isAdicComplete (D : CohenData p E O)
    (hL : IsFiniteUnramified O L) :
    IsAdicComplete (Ideal.span {(p : integralClosure O L)}) (integralClosure O L) := by
  haveI : Module.Finite O (integralClosure O L) := hL.2.1
  haveI : Module.IsTorsionFree O (integralClosure O L) := finiteCohen_torsionFree O L
  haveI : IsAdicComplete (Ideal.span {(p : O)}) O := D.complete
  haveI : IsAdicComplete (Ideal.span {(p : O)}) (integralClosure O L) :=
    finiteFree_isAdicComplete (M := integralClosure O L) _
  have hmap : (Ideal.span {(p : O)}).map (algebraMap O (integralClosure O L)) =
      Ideal.span {(p : integralClosure O L)} := by
    simp [Ideal.map_span]
  rw [← hmap]
  exact (IsAdicComplete.map_algebraMap_iff _ _).mpr inferInstance

/-- Given its actual residue map, the Frobenius-semilinear map on a finite
unramified integral closure exists uniquely. -/
theorem finiteCohen_existsUnique_lift (D : CohenData p E O)
    (hL : IsFiniteUnramified O L)
    (f : integralClosure O L →+*
      (integralClosure O L ⧸ Ideal.span {(p : integralClosure O L)}))
    (hf : ∀ a : O, f (algebraMap O (integralClosure O L) a) =
      Ideal.Quotient.mk _ (algebraMap O (integralClosure O L) (D.frobeniusLift a))) :
    ∃! g : integralClosure O L →+* integralClosure O L,
      (∀ a : O, g (algebraMap O (integralClosure O L) a) =
        algebraMap O (integralClosure O L) (D.frobeniusLift a)) ∧
      (Ideal.Quotient.mk (Ideal.span {(p : integralClosure O L)})).comp g = f := by
  haveI : Algebra.Etale O (integralClosure O L) := hL.2.2
  haveI := finiteCohen_isAdicComplete p E O L D hL
  exact existsUnique_semilinear_adicEtaleLift _ D.frobeniusLift f hf

/-- Actual p-power residue map; the quotient kills p even without selecting
an identification of its residue field. -/
def finiteCohen_residueFrobenius : integralClosure O L →+*
    (integralClosure O L ⧸ Ideal.span {(p : integralClosure O L)}) where
  toFun x := (Ideal.Quotient.mk _ x) ^ p
  map_one' := by simp
  map_mul' x y := by simp [mul_pow]
  map_zero' := by simp [(Fact.out : p.Prime).ne_zero]
  map_add' x y := by
    have hp0 : (p : integralClosure O L ⧸ Ideal.span {(p : integralClosure O L)}) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk _) p]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime)
      (Ideal.Quotient.mk (Ideal.span {(p : integralClosure O L)}) x)
      (Ideal.Quotient.mk (Ideal.span {(p : integralClosure O L)}) y)
    simpa [hp0] using hr

private theorem finiteCohen_residueFrobenius_base (D : CohenData p E O) (a : O) :
    finiteCohen_residueFrobenius p O L (algebraMap O (integralClosure O L) a) =
      Ideal.Quotient.mk _ (algebraMap O (integralClosure O L) (D.frobeniusLift a)) := by
  have hres : IsLocalRing.residue O (D.frobeniusLift a - a ^ p) = 0 := by
    apply D.residueEquiv.injective
    simp only [map_sub, map_pow, map_zero, D.frobeniusLift_residue, sub_self]
  have hmem : D.frobeniusLift a - a ^ p ∈ Ideal.span {(p : O)} := by
    rw [← D.maximalIdeal_eq]
    exact (IsLocalRing.residue_eq_zero_iff _).mp hres
  have hmap : (Ideal.span {(p : O)}).map (algebraMap O (integralClosure O L)) =
      Ideal.span {(p : integralClosure O L)} := by simp [Ideal.map_span]
  have himage := Ideal.mem_map_of_mem (algebraMap O (integralClosure O L)) hmem
  rw [hmap] at himage
  have hz := Ideal.Quotient.eq_zero_iff_mem.mpr himage
  simp only [map_sub, map_pow, sub_eq_zero] at hz
  exact hz.symm

/-- Frobenius on every finite unramified Cohen integral closure is constructed
from its actual p-power residue map, with no lift supplied as an assumption. -/
theorem finiteCohen_existsUnique_frobenius (D : CohenData p E O)
    (hL : IsFiniteUnramified O L) :
    ∃! g : integralClosure O L →+* integralClosure O L,
      (∀ a : O, g (algebraMap O (integralClosure O L) a) =
        algebraMap O (integralClosure O L) (D.frobeniusLift a)) ∧
      (∀ x, Ideal.Quotient.mk (Ideal.span {(p : integralClosure O L)}) (g x) =
        (Ideal.Quotient.mk (Ideal.span {(p : integralClosure O L)}) x) ^ p) := by
  obtain ⟨g, hg, hu⟩ := finiteCohen_existsUnique_lift p E O L D hL
    (finiteCohen_residueFrobenius p O L) (finiteCohen_residueFrobenius_base p E O L D)
  refine ⟨g, ⟨hg.1, ?_⟩, ?_⟩
  · intro x
    exact RingHom.congr_fun hg.2 x
  · intro h hh
    apply hu h
    exact ⟨hh.1, RingHom.ext hh.2⟩

/-- The actual uniquely specified finite-extension Frobenius. -/
def finiteCohenFrobenius (D : CohenData p E O) (hL : IsFiniteUnramified O L) :
    integralClosure O L →+* integralClosure O L :=
  (finiteCohen_existsUnique_frobenius p E O L D hL).exists.choose

theorem finiteCohenFrobenius_base (D : CohenData p E O) (hL : IsFiniteUnramified O L)
    (a : O) :
    finiteCohenFrobenius p E O L D hL (algebraMap O (integralClosure O L) a) =
      algebraMap O (integralClosure O L) (D.frobeniusLift a) :=
  (finiteCohen_existsUnique_frobenius p E O L D hL).exists.choose_spec.1 a

theorem finiteCohenFrobenius_residue (D : CohenData p E O) (hL : IsFiniteUnramified O L)
    (x : integralClosure O L) :
    Ideal.Quotient.mk (Ideal.span {(p : integralClosure O L)})
      (finiteCohenFrobenius p E O L D hL x) =
      (Ideal.Quotient.mk (Ideal.span {(p : integralClosure O L)}) x) ^ p :=
  (finiteCohen_existsUnique_frobenius p E O L D hL).exists.choose_spec.2 x

/-- Finite Frobenius lifts agree along actual algebra maps, supplying the
compatibility needed to pass to the union of finite unramified extensions. -/
theorem finiteCohenFrobenius_natural (D : CohenData p E O)
    (hL : IsFiniteUnramified O L)
    (L' : IntermediateField (CohenFractionField O) (CohenAlgebraicClosure O))
    (hL' : IsFiniteUnramified O L')
    (j : integralClosure O L →ₐ[O] integralClosure O L') :
    j.toRingHom.comp (finiteCohenFrobenius p E O L D hL) =
      (finiteCohenFrobenius p E O L' D hL').comp j.toRingHom := by
  let I : Ideal (integralClosure O L') := Ideal.span {(p : integralClosure O L')}
  let f := (finiteCohen_residueFrobenius p O L').comp j.toRingHom
  haveI : Algebra.Etale O (integralClosure O L) := hL.2.2
  haveI : IsAdicComplete I (integralClosure O L') :=
    finiteCohen_isAdicComplete p E O L' D hL'
  have hf : ∀ a : O, f (algebraMap O (integralClosure O L) a) =
      Ideal.Quotient.mk I (algebraMap O (integralClosure O L') (D.frobeniusLift a)) := by
    intro a
    change finiteCohen_residueFrobenius p O L' (j (algebraMap O (integralClosure O L) a)) = _
    rw [j.commutes]
    exact finiteCohen_residueFrobenius_base p E O L' D a
  obtain ⟨g, _, hu⟩ := existsUnique_semilinear_adicEtaleLift I D.frobeniusLift f hf
  have hleft : j.toRingHom.comp (finiteCohenFrobenius p E O L D hL) = g := by
    apply hu
    constructor
    · intro a
      change j (finiteCohenFrobenius p E O L D hL
        (algebraMap O (integralClosure O L) a)) = _
      rw [finiteCohenFrobenius_base, j.commutes]
    · apply RingHom.ext
      intro x
      have hmap : (Ideal.span {(p : integralClosure O L)}).map j.toRingHom = I := by
        simp [I, Ideal.map_span]
      let q := Ideal.quotientMap I j.toRingHom
        (Ideal.map_le_iff_le_comap.mp hmap.le)
      have h := congrArg q (finiteCohenFrobenius_residue p E O L D hL x)
      simpa only [map_pow] using h
  have hright : (finiteCohenFrobenius p E O L' D hL').comp j.toRingHom = g := by
    apply hu
    constructor
    · intro a
      change finiteCohenFrobenius p E O L' D hL' (j (algebraMap O (integralClosure O L) a)) = _
      rw [j.commutes, finiteCohenFrobenius_base]
    · apply RingHom.ext
      intro x
      exact finiteCohenFrobenius_residue p E O L' D hL' (j x)
  exact hleft.trans hright.symm

end
end LeanNTBench.PAdicHodge
