import Mathlib

/-! Concrete truncated Witt vectors and their Artin--Schreier--Witt map. -/

namespace LeanNTBench.LocalField

noncomputable section

variable {p n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
  [Fact p.Prime]

/-- Functorial map on truncated Witt vectors, descending the ordinary
coefficientwise Witt-vector map through the actual truncation quotient. -/
def truncatedWittMap (f : R →+* S) :
    TruncatedWittVector p n R →+* TruncatedWittVector p n S := by
  refine RingHom.liftOfRightInverse (WittVector.truncate n)
    TruncatedWittVector.out TruncatedWittVector.truncateFun_out ⟨
      (WittVector.truncate n).comp (WittVector.map f), ?_⟩
  intro x hx
  rw [WittVector.mem_ker_truncate] at hx
  change WittVector.map f x ∈ RingHom.ker (WittVector.truncate n)
  rw [WittVector.mem_ker_truncate]
  intro i hi
  simp [hx i hi]

/-- Truncated Witt maps act coefficientwise. -/
theorem truncatedWittMap_coeff (f : R →+* S)
    (x : TruncatedWittVector p n R) (i : Fin n) :
    (truncatedWittMap f x).coeff i = f (x.coeff i) := by
  have h := RingHom.liftOfRightInverse_comp_apply
    (WittVector.truncate (p := p) (R := R) n)
    TruncatedWittVector.out TruncatedWittVector.truncateFun_out
    (⟨(WittVector.truncate n).comp (WittVector.map f), by
      intro y hy
      rw [WittVector.mem_ker_truncate] at hy
      change WittVector.map f y ∈ RingHom.ker (WittVector.truncate n)
      rw [WittVector.mem_ker_truncate]
      intro j hj
      simp [hy j hj]⟩)
    x.out
  simpa [truncatedWittMap, WittVector.truncate, WittVector.coeff_truncateFun,
    TruncatedWittVector.truncateFun_out] using
    congrArg (TruncatedWittVector.coeff i) h

/-- Injectivity is checked coefficientwise. -/
theorem truncatedWittMap_injective (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (truncatedWittMap (p := p) (n := n) f) := by
  intro x y h
  apply TruncatedWittVector.ext
  intro i
  apply hf
  simpa only [truncatedWittMap_coeff] using
    congrArg (TruncatedWittVector.coeff i) h

section General

variable (p n : ℕ) (K : Type*) [CommRing K] [Fact p.Prime] [CharP K p]

/-- The Witt Frobenius descends through truncation: the first `n` output
coefficients only use the first `n` input coefficients. -/
def truncatedWittFrobenius :
    TruncatedWittVector p n K →+* TruncatedWittVector p n K := by
  refine RingHom.liftOfRightInverse (WittVector.truncate n)
    TruncatedWittVector.out TruncatedWittVector.truncateFun_out ⟨
      (WittVector.truncate n).comp WittVector.frobenius, ?_⟩
  intro x hx
  rw [WittVector.mem_ker_truncate] at hx
  change WittVector.frobenius x ∈ RingHom.ker (WittVector.truncate n)
  rw [WittVector.mem_ker_truncate]
  intro i hi
  rw [WittVector.coeff_frobenius_charP]
  simpa [hx i hi] using (zero_pow (Nat.Prime.ne_zero (Fact.out : p.Prime)) :
    (0 : K) ^ p = 0)

/-- In characteristic `p`, the descended Frobenius raises each Witt
coefficient to its `p`th power. -/
theorem truncatedWittFrobenius_coeff
    (x : TruncatedWittVector p n K) (i : Fin n) :
    (truncatedWittFrobenius p n K x).coeff i = (x.coeff i) ^ p := by
  have h := RingHom.liftOfRightInverse_comp_apply
    (WittVector.truncate (p := p) (R := K) n)
    TruncatedWittVector.out TruncatedWittVector.truncateFun_out
    (⟨(WittVector.truncate n).comp WittVector.frobenius, by
      intro y hy
      rw [WittVector.mem_ker_truncate] at hy
      change WittVector.frobenius y ∈ RingHom.ker (WittVector.truncate n)
      rw [WittVector.mem_ker_truncate]
      intro j hj
      rw [WittVector.coeff_frobenius_charP]
      simpa [hy j hj] using (zero_pow (Nat.Prime.ne_zero (Fact.out : p.Prime)) :
        (0 : K) ^ p = 0)⟩)
    x.out
  simpa [truncatedWittFrobenius, WittVector.truncate,
    WittVector.coeff_truncateFun, TruncatedWittVector.truncateFun_out,
    WittVector.coeff_frobenius_charP] using
      congrArg (TruncatedWittVector.coeff i) h

/-- The actual truncated Artin--Schreier--Witt map `F - 1`. -/
def truncatedArtinSchreierWitt :
    TruncatedWittVector p n K →+ TruncatedWittVector p n K :=
  (truncatedWittFrobenius p n K).toAddMonoidHom - AddMonoidHom.id _

/-- The canonical subgroup of Artin--Schreier--Witt coboundaries. -/
def artinSchreierWittRange :
    AddSubgroup (TruncatedWittVector p n K) :=
  (truncatedArtinSchreierWitt p n K).range

/-- The canonical quotient parameterizing length-`n` Artin--Schreier--Witt
classes. -/
def artinSchreierWittClasses :=
  TruncatedWittVector p n K ⧸ artinSchreierWittRange p n K

end General

section Naturality

variable {p n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
  [Fact p.Prime] [CharP R p] [CharP S p]

/-- The truncated Witt map commutes with the actual Artin--Schreier--Witt
operator. -/
theorem truncatedWittMap_artinSchreierWitt (f : R →+* S)
    (x : TruncatedWittVector p n R) :
    truncatedWittMap f (truncatedArtinSchreierWitt p n R x) =
      truncatedArtinSchreierWitt p n S (truncatedWittMap f x) := by
  change truncatedWittMap f (truncatedWittFrobenius p n R x - x) =
    truncatedWittFrobenius p n S (truncatedWittMap f x) -
      truncatedWittMap f x
  rw [map_sub]
  congr 1
  apply TruncatedWittVector.ext
  intro i
  rw [truncatedWittMap_coeff, truncatedWittFrobenius_coeff,
    truncatedWittFrobenius_coeff, truncatedWittMap_coeff, map_pow]

end Naturality

section SeparablyClosed

variable (p : ℕ) (E : Type*) [Field E] [IsSepClosed E]
  [Fact p.Prime] [CharP E p]

/-- The scalar Artin--Schreier equation has a root in a separably closed
field. This is the coordinate step in Witt lifting. -/
theorem scalarArtinSchreier_surjective :
    Function.Surjective (fun t : E => t ^ p - t) := by
  intro c
  obtain ⟨t, ht⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C'
    p p (1 : E) (-1) (-c) (dvd_refl p)
      (Fact.out : p.Prime).two_le (by simp)
  refine ⟨t, ?_⟩
  linear_combination ht

omit [IsSepClosed E] in
/-- A correction supported from Witt coordinate `n` onward changes its
first nonzero coordinate by the scalar Artin--Schreier map. -/
theorem wittArtinSchreier_correction_coeff (n : ℕ) (t : E) :
    ((WittVector.frobenius (WittVector.verschiebung^[n]
        (WittVector.mk p fun i => if i = 0 then t else 0))) -
      (WittVector.verschiebung^[n]
        (WittVector.mk p fun i => if i = 0 then t else 0))).coeff n =
      t ^ p - t := by
  let z : WittVector p E := WittVector.mk p fun i => if i = 0 then t else 0
  have hcomm : WittVector.frobenius (WittVector.verschiebung^[n] z) =
      WittVector.verschiebung^[n] (WittVector.frobenius z) := by
    exact (WittVector.verschiebung_frobenius_comm.iterate_left n z).symm
  rw [show WittVector.verschiebung^[n]
      (WittVector.mk p fun i => if i = 0 then t else 0) =
      WittVector.verschiebung^[n] z from rfl, hcomm]
  clear hcomm
  have hsub (a b : WittVector p E) :
      WittVector.verschiebung^[n] (a - b) =
      WittVector.verschiebung^[n] a -
        WittVector.verschiebung^[n] b := by
    induction n generalizing a b with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      rw [ih, map_sub]
  rw [← hsub]
  have hc := WittVector.iterate_verschiebung_coeff
    (WittVector.frobenius z - z) n 0
  have hc' : ((WittVector.verschiebung^[n]
      (WittVector.frobenius z - z))).coeff n =
      (WittVector.frobenius z - z).coeff 0 := by
    simpa only [Nat.zero_add] using hc
  rw [hc']
  rw [WittVector.sub_coeff, WittVector.wittSub_zero]
  simp [WittVector.peval, WittVector.coeff_frobenius_charP, z]

end SeparablyClosed

section Field

variable (p n : ℕ) (K : Type*) [Field K] [Fact p.Prime] [CharP K p]

/-- The actual truncated Witt ring of the prime field. -/
abbrev primeFieldTruncatedWitt := TruncatedWittVector p n (ZMod p)

/-- The canonical inclusion of constant Witt vectors over the prime field. -/
def primeFieldTruncatedWittMap :
    primeFieldTruncatedWitt p n →+* TruncatedWittVector p n K :=
  truncatedWittMap (ZMod.castHom (dvd_refl p) K)

/-- The prime-field constants are a genuine embedded copy of `W_n(𝔽_p)`. -/
theorem primeFieldTruncatedWittMap_injective :
    Function.Injective (primeFieldTruncatedWittMap p n K) := by
  apply truncatedWittMap_injective
  exact (ZMod.castHom (dvd_refl p) K).injective

/-- The constants `W_n(𝔽_p)` are exactly the kernel of `F - 1` inside
`W_n(K)`. -/
theorem primeFieldTruncatedWittMap_range_eq_ker :
    Set.range (primeFieldTruncatedWittMap p n K) =
      {x : TruncatedWittVector p n K |
        truncatedArtinSchreierWitt p n K x = 0} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change truncatedWittFrobenius p n K
      (primeFieldTruncatedWittMap p n K y) -
      primeFieldTruncatedWittMap p n K y = 0
    apply sub_eq_zero.mpr
    apply TruncatedWittVector.ext
    intro i
    rw [truncatedWittFrobenius_coeff]
    change (truncatedWittMap (ZMod.castHom (dvd_refl p) K) y).coeff i ^ p =
      (truncatedWittMap (ZMod.castHom (dvd_refl p) K) y).coeff i
    rw [truncatedWittMap_coeff]
    rw [← map_pow, ZMod.pow_card]
  · intro hx
    have hfix : truncatedWittFrobenius p n K x = x := by
      apply sub_eq_zero.mp
      exact hx
    have hcoeff (i : Fin n) : (x.coeff i) ^ p = x.coeff i := by
      simpa only [truncatedWittFrobenius_coeff] using
        congrArg (TruncatedWittVector.coeff i) hfix
    have hpre (i : Fin n) : ∃ z : ZMod p,
        ZMod.castHom (dvd_refl p) K z = x.coeff i := by
      have hbot : x.coeff i ∈ (⊥ : Subfield K) :=
        (Subfield.mem_bot_iff_pow_eq_self K p).mpr (hcoeff i)
      rw [← ZMod.fieldRange_castHom_eq_bot p] at hbot
      exact RingHom.mem_fieldRange.mp hbot
    let y : primeFieldTruncatedWitt p n :=
      TruncatedWittVector.mk p (fun i => Classical.choose (hpre i))
    refine ⟨y, ?_⟩
    apply TruncatedWittVector.ext
    intro i
    simpa [y, primeFieldTruncatedWittMap, truncatedWittMap_coeff] using
      Classical.choose_spec (hpre i)

end Field

end

end LeanNTBench.LocalField
