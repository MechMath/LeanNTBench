import Common.EllipticCurve.GaloisTorsion

set_option autoImplicit false

/-! The p-power torsion of a geometric elliptic curve as an actual subgroup. -/

namespace LeanNTBench.EllipticCurve

open WeierstrassCurve
open WeierstrassCurve.Affine

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
  (E : WeierstrassCurve K) [E.IsElliptic]

noncomputable local instance instDecidableEqKbarPPowerTorsion : DecidableEq Kbar := Classical.decEq Kbar

/-- Coordinatewise Galois action on points over any extension field. -/
noncomputable def pointGaloisMap (σ : Kbar ≃ₐ[K] Kbar) :
    GeometricPoints (Kbar := Kbar) E →+ GeometricPoints (Kbar := Kbar) E :=
  Point.map σ.toAlgHom

omit [E.IsElliptic] in
private theorem pointGaloisMap_one (P : GeometricPoints (Kbar := Kbar) E) :
    pointGaloisMap E (1 : Kbar ≃ₐ[K] Kbar) P = P := Point.map_id P

omit [E.IsElliptic] in
private theorem pointGaloisMap_mul (σ τ : Kbar ≃ₐ[K] Kbar)
    (P : GeometricPoints (Kbar := Kbar) E) :
    pointGaloisMap E (σ * τ) P = pointGaloisMap E σ (pointGaloisMap E τ P) := by
  simpa only [pointGaloisMap] using (Point.map_map τ.toAlgHom σ.toAlgHom P).symm

/-- The union of the finite p-power torsion subgroups of `E(Kbar)`. -/
def pPowerTorsion (p : ℕ) : AddSubgroup (GeometricPoints (Kbar := Kbar) E) where
  carrier := {P | ∃ n : ℕ, (p ^ n) • P = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    intro P Q ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    have hP : (p ^ (n + m)) • P = 0 := by
      rw [pow_add, mul_nsmul, hn, smul_zero]
    have hQ : (p ^ (n + m)) • Q = 0 := by
      rw [add_comm n m, pow_add, mul_nsmul, hm, smul_zero]
    rw [smul_add, hP, hQ, add_zero]
  neg_mem' := by
    intro P ⟨n, hn⟩
    exact ⟨n, by simpa [smul_neg] using congrArg Neg.neg hn⟩

/-- The actual action of a field automorphism on p-power torsion. -/
noncomputable def galoisPPowerTorsionMap (p : ℕ) (σ : Kbar ≃ₐ[K] Kbar) :
    pPowerTorsion (Kbar := Kbar) E p →+
      pPowerTorsion (Kbar := Kbar) E p where
  toFun P := ⟨pointGaloisMap E σ P.1, by
    obtain ⟨n, hn⟩ := P.2
    exact ⟨n, by rw [← map_nsmul, hn]; exact map_zero _⟩⟩
  map_zero' := by ext; exact map_zero _
  map_add' := by intro P Q; ext; exact map_add _ _ _

omit [E.IsElliptic] in
@[simp] theorem galoisPPowerTorsionMap_one (p : ℕ)
    (P : pPowerTorsion (Kbar := Kbar) E p) :
    galoisPPowerTorsionMap E p (1 : Kbar ≃ₐ[K] Kbar) P = P := by
  apply Subtype.ext
  exact pointGaloisMap_one E P.1

omit [E.IsElliptic] in
theorem galoisPPowerTorsionMap_mul (p : ℕ) (σ τ : Kbar ≃ₐ[K] Kbar)
    (P : pPowerTorsion (Kbar := Kbar) E p) :
    galoisPPowerTorsionMap E p (σ * τ) P =
      galoisPPowerTorsionMap E p σ (galoisPPowerTorsionMap E p τ P) := by
  apply Subtype.ext
  exact pointGaloisMap_mul E σ τ P.1

/-- Galois automorphisms act by automorphisms of the actual p-power torsion group. -/
noncomputable def galoisPPowerTorsionAut (p : ℕ) (σ : Kbar ≃ₐ[K] Kbar) :
    pPowerTorsion (Kbar := Kbar) E p ≃+
      pPowerTorsion (Kbar := Kbar) E p where
  toFun := galoisPPowerTorsionMap E p σ
  invFun := galoisPPowerTorsionMap E p σ⁻¹
  left_inv := by
    intro P
    rw [← galoisPPowerTorsionMap_mul, inv_mul_cancel]
    exact galoisPPowerTorsionMap_one E p P
  right_inv := by
    intro P
    rw [← galoisPPowerTorsionMap_mul, mul_inv_cancel]
    exact galoisPPowerTorsionMap_one E p P
  map_add' := map_add (galoisPPowerTorsionMap E p σ)

/-- The absolute Galois representation on p-power torsion. -/
noncomputable def galoisPPowerTorsionRepresentation (p : ℕ) :
    (Kbar ≃ₐ[K] Kbar) →* AddAut (pPowerTorsion (Kbar := Kbar) E p) where
  toFun := galoisPPowerTorsionAut E p
  map_one' := by
    ext P
    change (galoisPPowerTorsionMap E p 1 P).1 = P.1
    exact congrArg Subtype.val (galoisPPowerTorsionMap_one E p P)
  map_mul' := by
    intro σ τ
    ext P
    change (galoisPPowerTorsionMap E p (σ * τ) P).1 =
      (galoisPPowerTorsionMap E p σ (galoisPPowerTorsionMap E p τ P)).1
    exact congrArg Subtype.val (galoisPPowerTorsionMap_mul E p σ τ P)

end LeanNTBench.EllipticCurve
