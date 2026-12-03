/- @problem
id:          NT-0195
book:        GTM106_Ch3
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. III, Prop.8.1
difficulty:  hard
origin:      NTbenchmark@21f1a31:medium/GTM106_Ch3_Prop_8_1.lean
status:      in-review
targets:     prop_8_1, prop_8_1d, prop_8_1e
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/205
upstream:
reviewed_by:
defects:
-/
import Common.EllipticCurve.WeilPairingMiller

namespace GTM106_Ch3_Prop_8_1

open WeierstrassCurve
open WeierstrassCurve.Affine
open LeanNTBench.EllipticCurve

noncomputable local instance (Kbar : Type*) : DecidableEq Kbar :=
  Classical.decEq Kbar

/-! The pairing is the fixed four-evaluation Miller formula from Silverman XI.8,
Remark 8.2. Its algebraic laws are all conclusions below. -/

/-- Coordinatewise Galois action restricted to the actual geometric torsion group. -/
noncomputable def galoisOnTors {K Kbar : Type*} [Field K] [Field Kbar]
    [Algebra K Kbar] [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    (E : WeierstrassCurve K) [E.IsElliptic] (m : ℕ)
    (σ : Kbar ≃ₐ[K] Kbar) :
    torsionBy (Kbar := Kbar) E m → torsionBy (Kbar := Kbar) E m :=
  fun P => ⟨galoisPointMap E σ P.1, by
    change m • galoisPointMap E σ P.1 = 0
    rw [← map_nsmul, P.2]
    exact map_zero _⟩

/-- Multiplication by `m'` maps `(mm')`-torsion to `m`-torsion. -/
noncomputable def torsionMulHom {K Kbar : Type*} [Field K] [Field Kbar]
    [Algebra K Kbar] [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    (E : WeierstrassCurve K) [E.IsElliptic] (m m' : ℕ) :
    torsionBy (Kbar := Kbar) E (m * m') →+
      torsionBy (Kbar := Kbar) E m where
  toFun S := ⟨m' • (S : E⟮Kbar⟯), by
    change m • (m' • (S : E⟮Kbar⟯)) = 0
    rw [← mul_smul]
    exact S.2⟩
  map_zero' := by ext; simp
  map_add' := by intro S T; ext; simp [smul_add]

/-- The actual inclusion of `m`-torsion into `(mm')`-torsion. -/
noncomputable def torsionInclHom {K Kbar : Type*} [Field K] [Field Kbar]
    [Algebra K Kbar] [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    (E : WeierstrassCurve K) [E.IsElliptic] (m m' : ℕ) :
    torsionBy (Kbar := Kbar) E m →+
      torsionBy (Kbar := Kbar) E (m * m') where
  toFun T := ⟨T, by
    change (m * m') • (T : E⟮Kbar⟯) = 0
    rw [mul_comm, mul_smul, T.2]
    simp⟩
  map_zero' := by ext; rfl
  map_add' := by intro S T; ext; rfl

/-- Silverman III.8.1(a-c): the actual Weil pairing has values in `μ_m`, is
bilinear and alternating, and is nondegenerate. -/
theorem prop_8_1 {K Kbar : Type*} [Field K] [Field Kbar]
    [Algebra K Kbar] [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    (E : WeierstrassCurve K) [E.IsElliptic]
    (m : ℕ) (hm : 2 ≤ m) [NeZero (m : Kbar)] :
    (∀ S T : torsionBy (Kbar := Kbar) E m,
      (weilPairingViaMiller E m S T) ^ m = 1) ∧
    (∀ S₁ S₂ T : torsionBy (Kbar := Kbar) E m,
      weilPairingViaMiller E m (S₁ + S₂) T =
        weilPairingViaMiller E m S₁ T * weilPairingViaMiller E m S₂ T) ∧
    (∀ S T₁ T₂ : torsionBy (Kbar := Kbar) E m,
      weilPairingViaMiller E m S (T₁ + T₂) =
        weilPairingViaMiller E m S T₁ * weilPairingViaMiller E m S T₂) ∧
    (∀ T : torsionBy (Kbar := Kbar) E m,
      weilPairingViaMiller E m T T = 1) ∧
    (∀ S T : torsionBy (Kbar := Kbar) E m,
      weilPairingViaMiller E m S T = (weilPairingViaMiller E m T S)⁻¹) ∧
    (∀ T : torsionBy (Kbar := Kbar) E m,
      (∀ S, weilPairingViaMiller E m S T = 1) → T = 0) := by
  sorry

/-- Silverman III.8.1(d): the Weil pairing commutes with the Galois action
on its value and on both geometric torsion points. -/
theorem prop_8_1d {K Kbar : Type*} [Field K] [Field Kbar]
    [Algebra K Kbar] [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    (E : WeierstrassCurve K) [E.IsElliptic]
    (m : ℕ) (hm : 2 ≤ m) [NeZero (m : Kbar)] :
    ∀ (σ : Kbar ≃ₐ[K] Kbar) (S T : torsionBy (Kbar := Kbar) E m),
      σ (weilPairingViaMiller E m S T) =
        weilPairingViaMiller E m
          (galoisOnTors E m σ S) (galoisOnTors E m σ T) := by
  sorry

/-- Silverman III.8.1(e): level compatibility for the same concrete pairing
at levels `m*m'` and `m`. -/
theorem prop_8_1e {K Kbar : Type*} [Field K] [Field Kbar]
    [Algebra K Kbar] [IsAlgClosed Kbar] [Algebra.IsAlgebraic K Kbar]
    (E : WeierstrassCurve K) [E.IsElliptic]
    (m m' : ℕ) (hm : 2 ≤ m) (hm' : 0 < m')
    [NeZero ((m * m' : ℕ) : Kbar)] :
    ∀ (S : torsionBy (Kbar := Kbar) E (m * m'))
      (T : torsionBy (Kbar := Kbar) E m),
      weilPairingViaMiller E (m * m') S (torsionInclHom E m m' T) =
        weilPairingViaMiller E m (torsionMulHom E m m' S) T := by
  sorry

end GTM106_Ch3_Prop_8_1
