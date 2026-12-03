import Common.LocalField.ArtinSchreierWittRoots

/-! The actual coordinate algebra cut out by an Artin--Schreier--Witt
equation of finite length. -/

namespace LeanNTBench.LocalField

noncomputable section


variable (p n : ℕ) (K : Type*) [Field K] [Fact p.Prime] [CharP K p]

abbrev artinSchreierWittPolynomialRing := MvPolynomial (Fin n) K

/-- The universal length-`n` Witt vector of coordinate variables. -/
def artinSchreierWittVariables :
    TruncatedWittVector p n (artinSchreierWittPolynomialRing n K) :=
  TruncatedWittVector.mk p (fun i => MvPolynomial.X i)

/-- The coefficient polynomials of `F ξ - ξ - x`. -/
def artinSchreierWittEquations (x : TruncatedWittVector p n K) :
    Fin n → artinSchreierWittPolynomialRing n K :=
  fun i => (truncatedArtinSchreierWitt p n
    (artinSchreierWittPolynomialRing n K)
      (artinSchreierWittVariables p n K) -
    truncatedWittMap (MvPolynomial.C : K →+*
      artinSchreierWittPolynomialRing n K) x).coeff i

/-- The canonical coordinate algebra of Witt vectors satisfying
`F ξ - ξ = x`; no root, field, or reciprocity map is chosen. -/
def artinSchreierWittIdeal (x : TruncatedWittVector p n K) :
    Ideal (artinSchreierWittPolynomialRing n K) :=
  Ideal.span (Set.range (artinSchreierWittEquations p n K x))

abbrev artinSchreierWittAlgebra (x : TruncatedWittVector p n K) :=
  artinSchreierWittPolynomialRing n K ⧸ artinSchreierWittIdeal p n K x

/-- The root in the actual quotient coordinate algebra. -/
def artinSchreierWittUniversalRoot (x : TruncatedWittVector p n K) :
    TruncatedWittVector p n (artinSchreierWittAlgebra p n K x) :=
  truncatedWittMap (Ideal.Quotient.mk (artinSchreierWittIdeal p n K x))
    (artinSchreierWittVariables p n K)

/-- The fixed base vector mapped into the coordinate algebra. -/
def artinSchreierWittBaseVector (x : TruncatedWittVector p n K) :
    TruncatedWittVector p n (artinSchreierWittAlgebra p n K x) :=
  truncatedWittMap ((Ideal.Quotient.mk
    (artinSchreierWittIdeal p n K x)).comp MvPolynomial.C) x

/-- Each defining equation vanishes on the universal Witt coordinates. -/
theorem artinSchreierWittEquation_eq_zero
    (x : TruncatedWittVector p n K) (i : Fin n) :
    (Ideal.Quotient.mk (artinSchreierWittIdeal p n K x))
      (artinSchreierWittEquations p n K x i) = 0 := by
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span ⟨i, rfl⟩)

/-- Evaluation at the actual root in the fixed algebraic closure. -/
def artinSchreierWittRootEvaluation (x : TruncatedWittVector p n K) :
    artinSchreierWittPolynomialRing n K →+* AlgebraicClosure K :=
  MvPolynomial.eval₂Hom (algebraMap K (AlgebraicClosure K))
    (fun i => (artinSchreierWittRootInAlgebraicClosure p K n x).coeff i)

/-- All defining equations vanish at the concrete algebraic-closure root. -/
theorem artinSchreierWittRootEvaluation_equations
    (x : TruncatedWittVector p n K) (i : Fin n) :
    artinSchreierWittRootEvaluation p n K x
      (artinSchreierWittEquations p n K x i) = 0 := by
  have hroot := artinSchreierWittRootInAlgebraicClosure_eq p K n x
  have hmap : truncatedWittMap (artinSchreierWittRootEvaluation p n K x)
      (artinSchreierWittVariables p n K) =
      artinSchreierWittRootInAlgebraicClosure p K n x := by
    apply TruncatedWittVector.ext
    intro j
    simp [truncatedWittMap_coeff, artinSchreierWittRootEvaluation,
      artinSchreierWittVariables]
  have hbase : truncatedWittMap (artinSchreierWittRootEvaluation p n K x)
      (truncatedWittMap (MvPolynomial.C : K →+*
        artinSchreierWittPolynomialRing n K) x) =
      truncatedWittMap (algebraMap K (AlgebraicClosure K)) x := by
    apply TruncatedWittVector.ext
    intro j
    simp [truncatedWittMap_coeff, artinSchreierWittRootEvaluation]
  have heq' : truncatedWittMap (artinSchreierWittRootEvaluation p n K x)
      (truncatedArtinSchreierWitt p n
        (artinSchreierWittPolynomialRing n K)
          (artinSchreierWittVariables p n K) -
        truncatedWittMap MvPolynomial.C x) = 0 := by
    rw [map_sub, truncatedWittMap_artinSchreierWitt,
      hmap, hbase, hroot, sub_self]
  have hcoeff := congrArg (TruncatedWittVector.coeff i) heq'
  rw [truncatedWittMap_coeff] at hcoeff
  simpa only [artinSchreierWittEquations, TruncatedWittVector.coeff_zero]
    using hcoeff

/-- The equation ideal is proper because the actual algebraic-closure root
gives a nonzero evaluation homomorphism. -/
theorem artinSchreierWittIdeal_ne_top
    (x : TruncatedWittVector p n K) :
    artinSchreierWittIdeal p n K x ≠ ⊤ := by
  intro htop
  have hle : artinSchreierWittIdeal p n K x ≤
      RingHom.ker (artinSchreierWittRootEvaluation p n K x) := by
    apply Ideal.span_le.mpr
    rintro y ⟨i, rfl⟩
    exact RingHom.mem_ker.mpr
      (artinSchreierWittRootEvaluation_equations p n K x i)
  have h1 : (1 : artinSchreierWittPolynomialRing n K) ∈
      RingHom.ker (artinSchreierWittRootEvaluation p n K x) :=
    hle (htop.symm ▸ Submodule.mem_top)
  have hzero : (1 : AlgebraicClosure K) = 0 := by
    simpa using RingHom.mem_ker.mp h1
  exact one_ne_zero hzero

instance artinSchreierWittAlgebra_charP
    (x : TruncatedWittVector p n K) :
    CharP (artinSchreierWittAlgebra p n K x) p := by
  apply CharP.quotient' p (artinSchreierWittIdeal p n K x)
  intro m hm
  have hval : artinSchreierWittRootEvaluation p n K x
      (m : artinSchreierWittPolynomialRing n K) = 0 := by
    apply RingHom.mem_ker.mp
    have hle : artinSchreierWittIdeal p n K x ≤
        RingHom.ker (artinSchreierWittRootEvaluation p n K x) := by
      apply Ideal.span_le.mpr
      rintro y ⟨i, rfl⟩
      exact RingHom.mem_ker.mpr
        (artinSchreierWittRootEvaluation_equations p n K x i)
    exact hle hm
  have hmK : (m : K) = 0 := by
    apply (algebraMap K (AlgebraicClosure K)).injective
    simpa [artinSchreierWittRootEvaluation] using hval
  simpa using congrArg MvPolynomial.C hmK

/-- The universal root really satisfies `F ξ - ξ = x` in the nontrivial
coordinate algebra. -/
theorem artinSchreierWittUniversalRoot_eq
    (x : TruncatedWittVector p n K) :
    truncatedArtinSchreierWitt p n (artinSchreierWittAlgebra p n K x)
      (artinSchreierWittUniversalRoot p n K x) =
      artinSchreierWittBaseVector p n K x := by
  let q : artinSchreierWittPolynomialRing n K →+*
      artinSchreierWittAlgebra p n K x :=
    Ideal.Quotient.mk (artinSchreierWittIdeal p n K x)
  have heq : truncatedWittMap q
      (truncatedArtinSchreierWitt p n
        (artinSchreierWittPolynomialRing n K)
          (artinSchreierWittVariables p n K) -
        truncatedWittMap MvPolynomial.C x) = 0 := by
    apply TruncatedWittVector.ext
    intro i
    rw [truncatedWittMap_coeff]
    simpa only [q, artinSchreierWittEquations,
      TruncatedWittVector.coeff_zero] using
        artinSchreierWittEquation_eq_zero p n K x i
  have heq' : truncatedWittMap q
      (truncatedArtinSchreierWitt p n
        (artinSchreierWittPolynomialRing n K)
          (artinSchreierWittVariables p n K)) -
      truncatedWittMap q (truncatedWittMap MvPolynomial.C x) = 0 := by
    simpa only [map_sub] using heq
  have heq'' := sub_eq_zero.mp heq'
  rw [truncatedWittMap_artinSchreierWitt] at heq''
  apply TruncatedWittVector.ext
  intro i
  have hi := congrArg (TruncatedWittVector.coeff i) heq''
  simpa [artinSchreierWittUniversalRoot, artinSchreierWittBaseVector,
    q, truncatedWittMap_coeff] using hi

end

end LeanNTBench.LocalField
