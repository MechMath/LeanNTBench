import Common.ClassField.BasePValuation

/-! Statement objects for Neukirch IV.5 Exercise 1 (Dwork's theorem).
The units in the maximal unramified extension are the union of the units
in its finite subextensions (IV.4, p. 289). The norm between two maximal
unramified extensions is the actual finite coset product, even though their
absolute subgroups need not be open. No reciprocity identity is assumed.
-/

namespace LeanNTBench.ClassField
noncomputable section

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [CommGroup A] [MulDistribMulAction G A]
variable {P : Set Nat.Primes} (d : G →* Multiplicative (ZP P))

/-- The subgroup fixing the maximal unramified extension of the field H. -/
def unramifiedSubgroup (H : OpenSubgroup G) : Subgroup G :=
  H.toSubgroup ⊓ d.ker

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem unramifiedSubgroup_mono {L H : OpenSubgroup G} (h : L ≤ H) :
    unramifiedSubgroup d L ≤ unramifiedSubgroup d H :=
  inf_le_inf_right _ h

/-- Finiteness needed to define the relative norm; the two subgroups
themselves are usually not open. -/
theorem unramified_quotient_finite (L H : OpenSubgroup G) :
    Finite (unramifiedSubgroup d H ⧸
      (unramifiedSubgroup d L).subgroupOf (unramifiedSubgroup d H)) := by
  have heq : (unramifiedSubgroup d L).subgroupOf (unramifiedSubgroup d H) =
      L.toSubgroup.subgroupOf (unramifiedSubgroup d H) := by
    ext x
    change ((x : G) ∈ L ∧ d (x : G) = 1) ↔ (x : G) ∈ L
    exact and_iff_left x.property.2
  rw [heq]
  letI : L.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  infer_instance

/-- The actual norm from the maximal unramified extension of L to that of H. -/
def unramifiedNorm (L H : OpenSubgroup G) (h : L ≤ H) :
    fixedSubgroup G A (unramifiedSubgroup d L) →*
      fixedSubgroup G A (unramifiedSubgroup d H) :=
  letI := unramified_quotient_finite d L H
  relativeNorm G A (unramifiedSubgroup d H) (unramifiedSubgroup d L)
    (unramifiedSubgroup_mono d h)

/-- Membership in the union of finite unramified unit groups. Relative
valuations are constructed from the single Henselian base valuation.
This is the source's direct-limit definition, not a freely chosen valuation
on an infinite extension. -/
def IsUnramifiedUnit (v : BasePValuation (A := A) P d)
    (hd : Function.Surjective d) (H : OpenSubgroup G)
    (y : fixedSubgroup G A (unramifiedSubgroup d H)) : Prop :=
  ∃ (S : OpenSubgroup G), S ≤ H ∧ unramifiedSubgroup d H ≤ S.toSubgroup ∧
    ∃ u : Fixed (A := A) S,
      (u : A) = (y : A) ∧ v.normalizedHom hd S u = 1

end
end LeanNTBench.ClassField
