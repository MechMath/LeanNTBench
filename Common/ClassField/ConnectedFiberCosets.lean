import Common.ClassField.OrbitFiberDecomposition

/-! The fiber of a map from a connected finite G-set is the actual coset
space of its source stabilizer inside the target point stabilizer. -/
namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20
open IV_6_common CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G]

def connectedFiberCosetMap {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    (MulAction.stabilizer G (f.1 x)) ⧸
        (MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x)) →
      pointFiber G f (f.1 x) :=
  Quotient.lift (fun s => ⟨s.1 • x, (f.2 s.1 x).trans s.2⟩) (by
    intro a b hab
    apply Subtype.ext
    have hm := QuotientGroup.eq.mp (Quotient.sound hab :
      (QuotientGroup.mk a : (MulAction.stabilizer G (f.1 x)) ⧸
        (MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x))) =
      QuotientGroup.mk b)
    change (a.1⁻¹ * b.1) • x = x at hm
    have hh := congrArg (a.1 • ·) hm
    simpa only [mul_smul, smul_inv_smul] using hh.symm)

theorem connectedFiberCosetMap_injective {X Y : BSet G}
    (f : X ⟶ Y) (x : X.carrier) :
    Function.Injective (connectedFiberCosetMap G f x) := by
  intro a b
  induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
      intro hab
      apply QuotientGroup.eq.mpr
      change (a.1⁻¹ * b.1) • x = x
      have hh : a.1 • x = b.1 • x := congrArg Subtype.val hab
      rw [mul_smul, ← hh, inv_smul_smul]

theorem connectedFiberCosetMap_surjective {X Y : BSet G}
    (f : X ⟶ Y) (hX : IsConn G X) (x : X.carrier) :
    Function.Surjective (connectedFiberCosetMap G f x) := by
  intro z
  obtain ⟨s, hs⟩ := hX.2 x z.1
  have hy : s • f.1 x = f.1 x :=
    (f.2 s x).symm.trans ((congrArg f.1 hs).trans z.2)
  exact ⟨QuotientGroup.mk ⟨s, hy⟩, Subtype.ext hs⟩

noncomputable def connectedFiberCosetEquiv {X Y : BSet G}
    (f : X ⟶ Y) (hX : IsConn G X) (x : X.carrier) :
    (MulAction.stabilizer G (f.1 x)) ⧸
        (MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x)) ≃
      pointFiber G f (f.1 x) :=
  Equiv.ofBijective (connectedFiberCosetMap G f x)
    ⟨connectedFiberCosetMap_injective G f x, connectedFiberCosetMap_surjective G f hX x⟩

theorem connectedFiberCosetEquiv_smul {X Y : BSet G}
    (f : X ⟶ Y) (hX : IsConn G X) (x : X.carrier)
    (s : MulAction.stabilizer G (f.1 x))
    (q : (MulAction.stabilizer G (f.1 x)) ⧸
        (MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x))) :
    connectedFiberCosetEquiv G f hX x (s • q) =
      s • connectedFiberCosetEquiv G f hX x q := by
  induction q using Quotient.inductionOn with | h a =>
    apply Subtype.ext
    exact mul_smul s.1 a.1 x

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
