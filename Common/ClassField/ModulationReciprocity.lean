import Common.ClassField.DegreeModulation

/-! The finite-level Frobenius/prime-element formula specifying reciprocity
for a modulation, as in Neukirch IV.(5.2) and IV.6 Exercise 18. -/
namespace LeanNTBench.ClassField
namespace ModulationReciprocity
open Sec6B Sec6B.IV_6_common Sec6B.IV_6_ex20 DegreeModulation CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

omit [TotallyDisconnectedSpace G] [T2Space G] in
/-- An actual finite coset space is connected. This supplies the index
needed to evaluate the valuation on its object. -/
theorem quotient_connected (S : OpenSubgroup G) : IsConn G (quotObj G S S.isOpen) := by
  refine ⟨⟨QuotientGroup.mk 1⟩, ?_⟩
  intro a b
  induction a using QuotientGroup.induction_on with | _ a =>
    induction b using QuotientGroup.induction_on with | _ b =>
      refine ⟨b * a⁻¹, ?_⟩
      change QuotientGroup.mk (b * a⁻¹ * a) = QuotientGroup.mk b
      rw [inv_mul_cancel_right]

/-- Formula (5.2) on a proposed homomorphism. The subgroup fixing Sigma
is generated, topologically, by the positive Frobenius lift and the
inertia subgroup fixing the maximal unramified extension of X. The norm
is the actual push along G/S → Y. The prime element is specified by
its valuation being 1. No existence or independence is assumed here. -/
def IsReciprocity (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → Zmod.obj X ≃+ ZHatModel)
    (A : GModulation G) (v : GModulationHom G A Zmod)
    {X Y : BSet G} (f : X ⟶ Y)
    (r : ↥(deck G f) →* Multiplicative (A.obj Y ⧸ (A.push f).range)) : Prop :=
  ∀ (x : X.carrier) (ε : ↥(deck G f)) (σ : G),
    σ ∈ MulAction.stabilizer G (f.1 x) → ε.val x = σ • x →
    (∃ n : ℕ, 0 < n ∧ d σ = ((n * absoluteDegree G d (f.1 x) : ℕ) : ZHatModel)) →
    ∀ (S : OpenSubgroup G) (hS : S.toSubgroup ≤ MulAction.stabilizer G (f.1 x)),
      S.toSubgroup = (Subgroup.zpowers σ ⊔ inertiaSub G d hd x).topologicalClosure →
      ∀ π : A.obj (quotObj G S S.isOpen),
        ιZ (quotObj G S S.isOpen) (quotient_connected G S)
          (v.app (quotObj G S S.isOpen) π) = 1 →
        r ε = Multiplicative.ofAdd (QuotientAddGroup.mk
          (A.push (quotientPointMor G S S.isOpen (f.1 x) hS) π))

end ModulationReciprocity
end LeanNTBench.ClassField
