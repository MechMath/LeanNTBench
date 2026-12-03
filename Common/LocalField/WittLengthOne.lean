import Common.LocalField.ArtinSchreierWitt

/-! The actual length-one Witt identification needed to compare the
Artin--Schreier--Witt symbol with the residue formula in NT-0345. -/
namespace LeanNTBench.LocalField
noncomputable section
variable (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]

/-- The single Witt coordinate as a ring homomorphism. -/
def wittLengthOneCoordinate : TruncatedWittVector p 1 R →+* R where
  toFun x := x.coeff 0
  map_zero' := TruncatedWittVector.coeff_zero p 1 R 0
  map_one' := by
    change (WittVector.truncateFun 1 (1 : WittVector p R)).coeff 0 = 1
    simp only [WittVector.coeff_truncateFun, Fin.val_zero, WittVector.one_coeff_zero]
  map_add' x y := by
    change (WittVector.truncateFun 1 (x.out + y.out)).coeff 0 = _
    simp only [WittVector.coeff_truncateFun, Fin.val_zero, WittVector.add_coeff_zero]
    exact congrArg₂ (· + ·) (TruncatedWittVector.coeff_out x 0)
      (TruncatedWittVector.coeff_out y 0)
  map_mul' x y := by
    change (WittVector.truncateFun 1 (x.out * y.out)).coeff 0 = _
    simp only [WittVector.coeff_truncateFun, Fin.val_zero, WittVector.mul_coeff_zero]
    exact congrArg₂ (· * ·) (TruncatedWittVector.coeff_out x 0)
      (TruncatedWittVector.coeff_out y 0)

/-- Canonical identification of length-one Witt vectors with the base ring. -/
def wittLengthOneEquiv : TruncatedWittVector p 1 R ≃+* R :=
  RingEquiv.ofBijective (wittLengthOneCoordinate p R) ⟨by
    intro x y h
    apply TruncatedWittVector.ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact h, fun r => ⟨TruncatedWittVector.mk p (fun _ => r), rfl⟩⟩

/-- This identification turns the Witt coboundary into the scalar
Artin--Schreier map, fixing the convention used by the length-one symbol. -/
theorem wittLengthOneEquiv_artinSchreier [CharP R p]
    (x : TruncatedWittVector p 1 R) :
    wittLengthOneEquiv p R (truncatedArtinSchreierWitt p 1 R x) =
      (wittLengthOneEquiv p R x) ^ p - wittLengthOneEquiv p R x := by
  change wittLengthOneEquiv p R (truncatedWittFrobenius p 1 R x - x) = _
  rw [map_sub]
  exact congrArg (fun t => t - wittLengthOneEquiv p R x)
    (truncatedWittFrobenius_coeff p 1 R x 0)

end
end LeanNTBench.LocalField
