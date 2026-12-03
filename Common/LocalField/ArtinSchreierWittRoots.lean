import Common.LocalField.ArtinSchreierWitt

/-! Solving truncated Artin--Schreier--Witt equations over a separably
closed field by successive Verschiebung corrections. -/

namespace LeanNTBench.LocalField

noncomputable section

variable (p : ℕ) (E : Type*) [Field E] [IsSepClosed E]
  [Fact p.Prime] [CharP E p]

/-- The full Witt-vector Artin--Schreier operator. -/
def wittArtinSchreier : WittVector p E →+ WittVector p E :=
  WittVector.frobenius.toAddMonoidHom - AddMonoidHom.id _

/-- The first `n` coordinates of `F-1` can be solved in an algebraically
closed field. -/
theorem wittArtinSchreier_approximate_surjective
    (x : WittVector p E) :
    ∀ n : ℕ, ∃ y : WittVector p E,
      ∀ i < n, (wittArtinSchreier p E y).coeff i = x.coeff i := by
  intro n
  induction n with
  | zero => exact ⟨0, by intro i hi; omega⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    let d : WittVector p E := x - wittArtinSchreier p E y
    have hd : ∀ i < n, d.coeff i = 0 := by
      intro i hi
      have hEq : ∀ j < n, x.coeff j =
          (wittArtinSchreier p E y).coeff j := by
        intro j hj
        exact (hy j hj).symm
      exact (WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero).mp hEq i hi
    have hV : d = WittVector.verschiebung^[n] (d.shift n) :=
      WittVector.eq_iterate_verschiebung hd
    obtain ⟨t, ht⟩ := scalarArtinSchreier_surjective p E
      ((d.shift n).coeff 0)
    let z : WittVector p E := WittVector.verschiebung^[n]
      (WittVector.mk p fun i => if i = 0 then t else 0)
    have hzlow : ∀ i < n, (wittArtinSchreier p E z).coeff i = 0 := by
      intro i hi
      have hzi : z.coeff i = 0 :=
        WittVector.iterate_verschiebung_coeff_eq_zero _ hi
      have hfzi : (WittVector.frobenius z).coeff i = 0 := by
        rw [WittVector.coeff_frobenius_charP, hzi]
        exact zero_pow (Fact.out : p.Prime).ne_zero
      have heq : ∀ j < n, (WittVector.frobenius z).coeff j = z.coeff j := by
        intro j hj
        rw [WittVector.coeff_frobenius_charP]
        rw [WittVector.iterate_verschiebung_coeff_eq_zero _ hj]
        exact zero_pow (Fact.out : p.Prime).ne_zero
      exact (WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero).mp heq i hi
    have hzn : (wittArtinSchreier p E z).coeff n = d.coeff n := by
      change (WittVector.frobenius z - z).coeff n = d.coeff n
      rw [show d.coeff n = (d.shift n).coeff 0 by simp [WittVector.shift_coeff]]
      exact (wittArtinSchreier_correction_coeff p E n t).trans ht
    have hprefix : ∀ i < n + 1,
        (wittArtinSchreier p E z).coeff i = d.coeff i := by
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
      · rw [hzlow i hlt, hd i hlt]
      · exact hzn
    refine ⟨y + z, ?_⟩
    intro i hi
    have htrunc : (WittVector.truncate (n + 1))
        (wittArtinSchreier p E z) =
        (WittVector.truncate (n + 1)) d := by
      ext j
      exact hprefix j j.isLt
    have htotal : (WittVector.truncate (n + 1))
        (wittArtinSchreier p E (y + z)) =
        (WittVector.truncate (n + 1)) x := by
      rw [map_add, map_add, htrunc]
      simp [d]
    exact congrArg (TruncatedWittVector.coeff ⟨i, hi⟩) htotal

/-- Every truncated Artin--Schreier--Witt equation has an actual solution
over a separably closed field. -/
theorem truncatedArtinSchreierWitt_surjective (n : ℕ) :
    Function.Surjective (truncatedArtinSchreierWitt p n E) := by
  intro x
  let a : WittVector p E := x.out
  obtain ⟨y, hy⟩ := wittArtinSchreier_approximate_surjective p E a n
  refine ⟨WittVector.truncate n y, ?_⟩
  apply TruncatedWittVector.ext
  intro i
  have hnat := hy i i.isLt
  have hcompat : truncatedArtinSchreierWitt p n E
      (WittVector.truncate n y) =
      WittVector.truncate n (wittArtinSchreier p E y) := by
    change truncatedWittFrobenius p n E (WittVector.truncate n y) -
      WittVector.truncate n y =
      WittVector.truncate n (WittVector.frobenius y - y)
    rw [map_sub]
    congr 1
    apply TruncatedWittVector.ext
    intro j
    rw [truncatedWittFrobenius_coeff, WittVector.coeff_truncate,
      WittVector.coeff_truncate, WittVector.coeff_frobenius_charP]
  rw [hcompat, WittVector.coeff_truncate]
  simpa only [a, TruncatedWittVector.coeff_out] using hnat

variable (K : Type*) [Field K] [CharP K p]

/-- A concrete solution in the fixed algebraic closure, mapped from the
original truncated Witt vector over `K`. -/
def artinSchreierWittRootInAlgebraicClosure (n : ℕ)
    (x : TruncatedWittVector p n K) :
    TruncatedWittVector p n (AlgebraicClosure K) :=
  Classical.choose ((truncatedArtinSchreierWitt_surjective p
    (AlgebraicClosure K) n)
      (truncatedWittMap (algebraMap K (AlgebraicClosure K)) x))

theorem artinSchreierWittRootInAlgebraicClosure_eq (n : ℕ)
    (x : TruncatedWittVector p n K) :
    truncatedArtinSchreierWitt p n (AlgebraicClosure K)
      (artinSchreierWittRootInAlgebraicClosure p K n x) =
        truncatedWittMap (algebraMap K (AlgebraicClosure K)) x :=
  Classical.choose_spec ((truncatedArtinSchreierWitt_surjective p
    (AlgebraicClosure K) n)
      (truncatedWittMap (algebraMap K (AlgebraicClosure K)) x))

/-- The actual field `K(ξ)` generated by all coordinates of the fixed
Artin--Schreier--Witt root `ξ`. -/
def artinSchreierWittRootField (n : ℕ)
    (x : TruncatedWittVector p n K) :
    IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.adjoin K (Set.range
    (fun i : Fin n =>
      (artinSchreierWittRootInAlgebraicClosure p K n x).coeff i))

/-- The selected root belongs coefficientwise to its generated field. -/
def artinSchreierWittRootInField (n : ℕ)
    (x : TruncatedWittVector p n K) :
    TruncatedWittVector p n (artinSchreierWittRootField p K n x) :=
  TruncatedWittVector.mk p (fun i =>
    ⟨(artinSchreierWittRootInAlgebraicClosure p K n x).coeff i,
      IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩)

/-- The selected Witt vector in `K(ξ)` satisfies the defining equation
after the canonical inclusion into the algebraic closure. -/
theorem artinSchreierWittRootInField_eq (n : ℕ)
    (x : TruncatedWittVector p n K) :
    truncatedArtinSchreierWitt p n
      (artinSchreierWittRootField p K n x)
        (artinSchreierWittRootInField p K n x) =
      truncatedWittMap (algebraMap K
        (artinSchreierWittRootField p K n x)) x := by
  apply truncatedWittMap_injective
    (f := (artinSchreierWittRootField p K n x).subtype)
    Subtype.val_injective
  rw [truncatedWittMap_artinSchreierWitt]
  have hroot : truncatedWittMap
      (artinSchreierWittRootField p K n x).subtype
        (artinSchreierWittRootInField p K n x) =
      artinSchreierWittRootInAlgebraicClosure p K n x := by
    apply TruncatedWittVector.ext
    intro i
    rw [truncatedWittMap_coeff]
    rfl
  have hbase : truncatedWittMap
      (artinSchreierWittRootField p K n x).subtype
        (truncatedWittMap (algebraMap K
          (artinSchreierWittRootField p K n x)) x) =
      truncatedWittMap (algebraMap K (AlgebraicClosure K)) x := by
    apply TruncatedWittVector.ext
    intro i
    simp [truncatedWittMap_coeff]
  rw [hroot, hbase]
  exact artinSchreierWittRootInAlgebraicClosure_eq p K n x

/-- The field generated by the finitely many Witt coordinates is a finite
extension of `K`. -/
theorem artinSchreierWittRootField_finiteDimensional (n : ℕ)
    (x : TruncatedWittVector p n K) :
    FiniteDimensional K (artinSchreierWittRootField p K n x) := by
  unfold artinSchreierWittRootField
  apply IntermediateField.finiteDimensional_adjoin
  intro y hy
  exact Algebra.IsIntegral.isIntegral y

end

end LeanNTBench.LocalField
