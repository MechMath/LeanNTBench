import Common.NumberField.FiniteAdeleBaseChange
import Common.NumberField.InfiniteBaseChange

namespace LeanNTBench.NumberField

open _root_.NumberField

noncomputable section

variable {A B K L : Type*}
variable [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] [Module.IsTorsionFree A B] [FaithfulSMul A B]
  [Algebra.IsIntegral A B]
variable [Field K] [Field L] [Algebra K L]
variable [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L]
variable [Algebra B L] [IsFractionRing B L] [IsScalarTower A B L]

/-- Base change on the full adele ring, using its infinite and finite factors. -/
def adeleBaseChange : AdeleRing A K →+* AdeleRing B L :=
  infiniteAdeleBaseChange.prodMap
    (finiteAdeleBaseChange (A := A) (B := B) (K := K) (L := L))

@[simp] theorem adeleBaseChange_algebraMap (x : K) :
    adeleBaseChange (A := A) (B := B) (K := K) (L := L)
      (algebraMap K (AdeleRing A K) x) =
      algebraMap L (AdeleRing B L) (algebraMap K L x) := by
  apply Prod.ext
  · exact infiniteAdeleBaseChange_algebraMap x
  · exact finiteAdeleBaseChange_algebraMap (A := A) (B := B) (K := K) (L := L) x

/-- Base change on ideles, induced by the adelic ring map. -/
def ideleBaseChange : IdeleGroup A K →* IdeleGroup B L :=
  Units.map (adeleBaseChange (A := A) (B := B) (K := K) (L := L)).toMonoidHom

@[simp] theorem ideleBaseChange_principalIdele (x : Kˣ) :
    ideleBaseChange (A := A) (B := B) (K := K) (L := L)
      (principalIdele A K x) =
      principalIdele B L (Units.map (algebraMap K L) x) := by
  apply Units.ext
  exact adeleBaseChange_algebraMap (A := A) (B := B) (K := K) (L := L) x

end

end LeanNTBench.NumberField
