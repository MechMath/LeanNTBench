import Common.ClassField.TransferComposition

/-! Explicit orbit-stabilizer coordinates for the coset products entering
the Mackey formula for transfer. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

variable (H A : Type*) [Group H] [MulAction H A]

theorem orbitSigmaEquiv_symm_mk
    (o : MulAction.orbitRel.Quotient H A) (h : H) :
    (MulAction.selfEquivSigmaOrbitsQuotientStabilizer H A).symm
      ⟨o, QuotientGroup.mk h⟩ = h • o.out := by
  rfl

theorem orbitSigmaEquiv_symm_smul
    (o : MulAction.orbitRel.Quotient H A)
    (q : H ⧸ MulAction.stabilizer H o.out) (h : H) :
    (MulAction.selfEquivSigmaOrbitsQuotientStabilizer H A).symm
      ⟨o, h • q⟩ = h •
        (MulAction.selfEquivSigmaOrbitsQuotientStabilizer H A).symm ⟨o, q⟩ := by
  induction q using Quotient.inductionOn with | h a =>
    change (h * a) • o.out = h • (a • o.out)
    exact mul_smul h a o.out

theorem orbitSigmaEquiv_smul
    (o : MulAction.orbitRel.Quotient H A)
    (q : H ⧸ MulAction.stabilizer H o.out) (h : H) :
    MulAction.selfEquivSigmaOrbitsQuotientStabilizer H A
      (h • (MulAction.selfEquivSigmaOrbitsQuotientStabilizer H A).symm ⟨o, q⟩) =
        ⟨o, h • q⟩ := by
  rw [← orbitSigmaEquiv_symm_smul]
  exact Equiv.apply_symm_apply _ _

variable {K : Type*} [Group K]

/-- A stabilizer of a coset acts through its conjugate in the coset subgroup. -/
noncomputable def cosetStabilizerConjugation (J H : Subgroup K) (q : K ⧸ J) :
    MulAction.stabilizer H q →* J where
  toFun h := ⟨q.out⁻¹ * (h.1 : K) * q.out, by
    have he : (QuotientGroup.mk q.out : K ⧸ J) =
        QuotientGroup.mk ((h.1 : K) * q.out) := by
      calc
        QuotientGroup.mk q.out = q := Quotient.out_eq' q
        _ = h.1 • q := h.2.symm
        _ = h.1 • QuotientGroup.mk q.out :=
          congrArg (h.1 • ·) (Quotient.out_eq' q).symm
        _ = QuotientGroup.mk ((h.1 : K) * q.out) := rfl
    simpa only [mul_assoc] using QuotientGroup.eq.mp he⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' a b := by
    apply Subtype.ext
    change q.out⁻¹ * ((a.1 : K) * (b.1 : K)) * q.out =
      (q.out⁻¹ * (a.1 : K) * q.out) * (q.out⁻¹ * (b.1 : K) * q.out)
    group

/-- Representatives adapted to the decomposition into subgroup orbits. -/
noncomputable def orbitCosetRepresentative (J H : Subgroup K)
    (s : ∀ o : MulAction.orbitRel.Quotient H (K ⧸ J),
      H ⧸ MulAction.stabilizer H o.out → H) (q : K ⧸ J) : K :=
  let a := MulAction.selfEquivSigmaOrbitsQuotientStabilizer H (K ⧸ J) q
  (s a.1 a.2 : K) * a.1.out.out

theorem orbitCosetRepresentative_rightInverse (J H : Subgroup K)
    (s : ∀ o : MulAction.orbitRel.Quotient H (K ⧸ J),
      H ⧸ MulAction.stabilizer H o.out → H)
    (hs : ∀ o, Function.RightInverse (s o) QuotientGroup.mk) :
    Function.RightInverse (orbitCosetRepresentative J H s) QuotientGroup.mk := by
  intro q
  let E := MulAction.selfEquivSigmaOrbitsQuotientStabilizer H (K ⧸ J)
  let a := E q
  change QuotientGroup.mk ((s a.1 a.2 : K) * a.1.out.out) = q
  calc
    QuotientGroup.mk ((s a.1 a.2 : K) * a.1.out.out) =
        s a.1 a.2 • (QuotientGroup.mk a.1.out.out : K ⧸ J) := rfl
    _ = s a.1 a.2 • a.1.out :=
      congrArg (s a.1 a.2 • ·) (Quotient.out_eq' a.1.out)
    _ = E.symm ⟨a.1, QuotientGroup.mk (s a.1 a.2)⟩ :=
      (orbitSigmaEquiv_symm_mk H (K ⧸ J) a.1 (s a.1 a.2)).symm
    _ = E.symm a := by rw [hs a.1 a.2]
    _ = q := E.symm_apply_apply q

theorem orbitCosetRepresentative_factor (J H : Subgroup K)
    (s : ∀ o : MulAction.orbitRel.Quotient H (K ⧸ J),
      H ⧸ MulAction.stabilizer H o.out → H)
    (hs : ∀ o, Function.RightInverse (s o) QuotientGroup.mk)
    (h : H) (o : MulAction.orbitRel.Quotient H (K ⧸ J))
    (q : H ⧸ MulAction.stabilizer H o.out) :
    let E := MulAction.selfEquivSigmaOrbitsQuotientStabilizer H (K ⧸ J)
    (orbitCosetRepresentative J H s (E.symm ⟨o, q⟩))⁻¹ * (h : K) *
      orbitCosetRepresentative J H s ((h⁻¹ : H) • E.symm ⟨o, q⟩) =
        (cosetStabilizerConjugation J H o.out
          (towerActionElement (MulAction.stabilizer H o.out) (s o) (hs o) h q) : K) := by
  dsimp only
  unfold orbitCosetRepresentative
  rw [Equiv.apply_symm_apply, orbitSigmaEquiv_smul]
  change ((s o q : K) * o.out.out)⁻¹ * (h : K) *
      ((s o (h⁻¹ • q) : K) * o.out.out) =
        o.out.out⁻¹ * ((s o q : K)⁻¹ * (h : K) * (s o (h⁻¹ • q) : K)) * o.out.out
  group

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
