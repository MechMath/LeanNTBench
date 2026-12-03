import Common.PAdicHodge.FontaineScalars
import Common.PAdicHodge.DeRhamFractionCandidate
import Mathlib.NumberTheory.Padics.RingHoms

/-! Compare the canonical Witt scalar map with the ordinary inclusion of Z_p
into the valuation ring of C_p. -/
namespace LeanNTBench.PAdicHodge.Fontaine

noncomputable section
open scoped NNReal
variable (p : ℕ) [Fact p.Prime]

private theorem valued_eq_nnnorm (x : ℂ_[p]) : Valued.v x = ‖x‖₊ := by
  apply NNReal.coe_injective
  change ((Valued.v x : ℝ≥0) : ℝ) = ‖x‖
  rw [PadicComplex.norm_eq_norm p]
  simp only [Valued.v.norm_def, PadicComplex.RankOne.hom_eq_embedding]
  erw [Valuation.embedding_restrict (PadicComplex.valued p).v x]

/-- Standard inclusion of p-adic integers in the valuation ring of C_p. -/
def padicIntToIntegers : ℤ_[p] →+* Integers p :=
  ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])).codRestrict
    (Integers p) (fun x => by
    change Valued.v (((x : ℚ_[p]) : ℂ_[p])) ≤ 1
    rw [valued_eq_nnnorm p, PadicComplex.nnnorm_extends']
    apply NNReal.coe_le_coe.mp
    simpa using x.property)

@[simp]
theorem padicIntToIntegers_val (x : ℤ_[p]) :
    ((padicIntToIntegers p x : Integers p) : ℂ_[p]) = ((x : ℚ_[p]) : ℂ_[p]) := by
  simp only [padicIntToIntegers, RingHom.codRestrict_apply,
    RingHom.comp_apply, PadicInt.algebraMap_apply]
  exact IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p] x

private theorem padicIntRingHom_unique (f g : ℤ_[p] →+* Integers p) : f = g := by
  let I : Ideal (Integers p) := Ideal.span {(p : Integers p)}
  apply RingHom.ext
  intro x
  have heq := IsHausdorff.funext' I (f := fun x : ℤ_[p] => f x)
    (g := fun x : ℤ_[p] => g x)
  apply congrFun (heq ?_) x
  intro n x
  let m : ℕ := (PadicInt.toZModPow n x).val
  have hx : x - (m : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub]
    simp [m]
  have hf : f x - (m : Integers p) ∈ I ^ n := by
    have hm := Ideal.mem_map_of_mem f hx
    simpa only [Ideal.map_span, Set.image_singleton, map_pow,
      map_natCast, Ideal.span_singleton_pow, map_sub, I] using hm
  have hg : g x - (m : Integers p) ∈ I ^ n := by
    have hm := Ideal.mem_map_of_mem g hx
    simpa only [Ideal.map_span, Set.image_singleton, map_pow,
      map_natCast, Ideal.span_singleton_pow, map_sub, I] using hm
  apply Ideal.Quotient.eq.mpr
  simpa only [sub_sub_sub_cancel_right] using (I ^ n).sub_mem hf hg

/-- Fontaine theta agrees with the ordinary inclusion on canonical Z_p scalars. -/
theorem theta_padicIntToAInf (x : ℤ_[p]) :
    theta p (padicIntToAInf p x) = padicIntToIntegers p x := by
  exact congrArg (fun f : ℤ_[p] →+* Integers p => f x)
    (padicIntRingHom_unique p ((theta p).comp (padicIntToAInf p))
      (padicIntToIntegers p))

/-- Rational theta takes canonical Z_p scalars to their usual image in C_p. -/
theorem thetaQ_padicIntToAInfInvertP (x : ℤ_[p]) :
    ValuedFontaine.thetaQ ℂ_[p] p (padicIntToAInfInvertP p x) =
      ((x : ℚ_[p]) : ℂ_[p]) := by
  unfold padicIntToAInfInvertP ValuedFontaine.thetaQ
  rw [RingHom.comp_apply, IsLocalization.Away.lift_eq]
  change ((theta p (padicIntToAInf p x) : Integers p) : ℂ_[p]) = _
  rw [theta_padicIntToAInf, padicIntToIntegers_val]

/-- The entire Q_p scalar map is compatible with actual rational theta. -/
theorem thetaQ_padicToAInfInvertP :
    (ValuedFontaine.thetaQ ℂ_[p] p).comp (padicToAInfInvertP p) =
      algebraMap ℚ_[p] ℂ_[p] := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p])
  ext x
  simp only [RingHom.comp_apply, PadicInt.algebraMap_apply,
    padicToAInfInvertP_coe]
  exact thetaQ_padicIntToAInfInvertP p x

/-- Reduction of a constant in B_dR^+ is its standard value in C_p. -/
theorem deRhamReduction_padicToDeRhamPlus (x : ℚ_[p]) :
    ValuedFontaine.deRhamReduction ℂ_[p] p (padicToDeRhamPlus p x) =
      (x : ℂ_[p]) := by
  change ValuedFontaine.deRhamReduction ℂ_[p] p
      (ValuedFontaine.toDeRhamPlus ℂ_[p] p (padicToAInfInvertP p x)) = _
  rw [ValuedFontaine.deRhamReduction_toDeRhamPlus]
  exact congrArg (fun f : ℚ_[p] →+* ℂ_[p] => f x)
    (thetaQ_padicToAInfInvertP p)

end
end LeanNTBench.PAdicHodge.Fontaine
