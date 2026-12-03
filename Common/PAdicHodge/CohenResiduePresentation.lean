import Common.PAdicHodge.CohenPeriodRing

/-! Presentations of the residue and Frobenius bridges on the *concrete*
unramified Cohen ring. No tensor comparison or descent assertion is included.
Existence of these presentations is a separate prerequisite, not proved here. -/

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace LeanNTBench.PAdicHodge

noncomputable section

variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]

abbrev SeparableGaloisGroup := SeparableClosure E ≃ₐ[E] SeparableClosure E

/-- The actual first residue quotient of the unramified Cohen ring. -/
abbrev unramifiedResidueRing :=
  unramifiedCohenRing O ⧸ Ideal.span {(p : unramifiedCohenRing O)}

def unramifiedResidueMap : unramifiedCohenRing O →+* unramifiedResidueRing p O :=
  Ideal.Quotient.mk _

/-- An identification of the actual residue quotient with E's separable
closure, compatible with the chosen residue identification on the base. -/
structure CohenResiduePresentation (D : CohenData p E O) where
  residue : unramifiedResidueRing p O ≃+* SeparableClosure E
  base : ∀ a : O,
    residue (unramifiedResidueMap p O (algebraMap O (unramifiedCohenRing O) a)) =
      algebraMap E (SeparableClosure E) (D.residueEquiv (IsLocalRing.residue O a))
  galois : SeparableGaloisGroup E ≃* UnramifiedGaloisGroup O
  galois_continuous : Continuous galois
  galois_inverse_continuous : Continuous galois.symm
  galois_residue : ∀ (σ : SeparableGaloisGroup E) (x : unramifiedCohenRing O),
    residue (unramifiedResidueMap p O (unramifiedGaloisMap O (galois σ) x)) =
      σ (residue (unramifiedResidueMap p O x))

/-- The defining base and residue conditions of the extended Frobenius on
the actual unramified ring. -/
def IsUnramifiedFrobeniusLift (D : CohenData p E O)
    (P : CohenResiduePresentation p E O D)
    (ψ : unramifiedCohenRing O →+* unramifiedCohenRing O) : Prop :=
  (∀ a : O, ψ (algebraMap O (unramifiedCohenRing O) a) =
    algebraMap O (unramifiedCohenRing O) (D.frobeniusLift a)) ∧
  (∀ x : unramifiedCohenRing O,
    P.residue (unramifiedResidueMap p O (ψ x)) =
      P.residue (unramifiedResidueMap p O x) ^ p)

/-- A presentation of the uniquely determined prior Frobenius extension.
The uniqueness concerns only the concrete base/residue lifting problem; it
contains no fixed-point or Fontaine-equivalence conclusion. -/
structure CohenFrobeniusPresentation (D : CohenData p E O)
    (P : CohenResiduePresentation p E O D) where
  map : unramifiedCohenRing O →+* unramifiedCohenRing O
  defining : IsUnramifiedFrobeniusLift p E O D P map
  unique : ∀ ψ, IsUnramifiedFrobeniusLift p E O D P ψ → ψ = map

/-- The completed Frobenius is constructed from the actual uncompleted lift
by its induced maps on p-power quotients. -/
def completedFrobenius (D : CohenData p E O)
    (P : CohenResiduePresentation p E O D)
    (F : CohenFrobeniusPresentation p E O D P) :
    cohenPeriodRing p O →+* cohenPeriodRing p O :=
  LeanNTBench.LocalField.primeAdicMap p F.map

/-- The source's absolute residue-field Galois action on the completed ring. -/
def residueGaloisMap (D : CohenData p E O)
    (P : CohenResiduePresentation p E O D) (σ : SeparableGaloisGroup E) :
    cohenPeriodRing p O →+* cohenPeriodRing p O :=
  periodGaloisMap p O (P.galois σ)

variable {p E O}

/-- Uniqueness of the concrete Frobenius lifting problem forces its
commutation with the residue-field Galois action. -/
theorem unramifiedFrobenius_galois (D : CohenData p E O)
    (P : CohenResiduePresentation p E O D)
    (F : CohenFrobeniusPresentation p E O D P) (σ : SeparableGaloisGroup E)
    (x : unramifiedCohenRing O) :
    F.map (unramifiedGaloisMap O (P.galois σ) x) =
      unramifiedGaloisMap O (P.galois σ) (F.map x) := by
  let g := (unramifiedGaloisMap O (P.galois σ)).toRingHom
  let gi := (unramifiedGaloisMap O (P.galois (σ⁻¹))).toRingHom
  have hc : IsUnramifiedFrobeniusLift p E O D P (gi.comp (F.map.comp g)) := by
    constructor
    · intro a
      change unramifiedGaloisMap O (P.galois (σ⁻¹))
        (F.map (unramifiedGaloisMap O (P.galois σ)
          (algebraMap O (unramifiedCohenRing O) a))) = _
      rw [(unramifiedGaloisMap O (P.galois σ)).commutes,
        F.defining.1, (unramifiedGaloisMap O (P.galois (σ⁻¹))).commutes]
    · intro y
      change P.residue (unramifiedResidueMap p O
        (unramifiedGaloisMap O (P.galois (σ⁻¹))
          (F.map (unramifiedGaloisMap O (P.galois σ) y)))) = _
      rw [P.galois_residue, F.defining.2, P.galois_residue, map_pow]
      simp
  have heq := F.unique _ hc
  have hh := congrArg g (RingHom.congr_fun heq x)
  have hinv (y : unramifiedCohenRing O) : g (gi y) = y := by
    change unramifiedGaloisMap O (P.galois σ)
      (unramifiedGaloisMap O (P.galois (σ⁻¹)) y) = y
    rw [map_inv]
    apply Subtype.ext
    exact (P.galois σ).apply_symm_apply y
  change g (gi (F.map (g x))) = g (F.map x) at hh
  rw [hinv] at hh
  exact hh

theorem completedFrobenius_cohenScalar (D : CohenData p E O)
    (P : CohenResiduePresentation p E O D)
    (F : CohenFrobeniusPresentation p E O D P) (a : O) :
    completedFrobenius p E O D P F (algebraMap O (cohenPeriodRing p O) a) =
      algebraMap O (cohenPeriodRing p O) (D.frobeniusLift a) := by
  unfold completedFrobenius
  rw [AdicCompletion.algebraMap_apply, LeanNTBench.LocalField.primeAdicMap_of,
    F.defining.1]
  rfl

theorem completedFrobenius_padicScalar (D : CohenData p E O)
    (P : CohenResiduePresentation p E O D)
    (F : CohenFrobeniusPresentation p E O D P) (a : ℤ_[p]) :
    completedFrobenius p E O D P F (algebraMap ℤ_[p] (cohenPeriodRing p O) a) =
      algebraMap ℤ_[p] (cohenPeriodRing p O) a :=
  LeanNTBench.LocalField.primeAdicMap_padicScalar p F.map a

theorem completedFrobenius_galois (D : CohenData p E O)
    (P : CohenResiduePresentation p E O D)
    (F : CohenFrobeniusPresentation p E O D P) (σ : SeparableGaloisGroup E) :
    (completedFrobenius p E O D P F).comp (residueGaloisMap p E O D P σ) =
      (residueGaloisMap p E O D P σ).comp (completedFrobenius p E O D P F) := by
  unfold completedFrobenius residueGaloisMap periodGaloisMap
  rw [← LeanNTBench.LocalField.primeAdicMap_comp,
    ← LeanNTBench.LocalField.primeAdicMap_comp]
  congr 1
  apply RingHom.ext
  exact unramifiedFrobenius_galois D P F σ

end
end LeanNTBench.PAdicHodge
