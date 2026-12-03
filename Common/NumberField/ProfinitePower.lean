import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

/-! Canonical profinite powers obtained from the completion of `ℤ`. -/

namespace LeanNTBench.NumberField

open CategoryTheory

/-- The profinite completion of the integers as a group, used as the
exponent group `Ẑ` in Neukirch VI.1. -/
abbrev ZHatGroup : ProfiniteGrp :=
  ProfiniteGrp.ProfiniteCompletion.completion
    (GrpCat.of (Multiplicative ℤ))

/-- The diagonal embedding of integer exponents into the profinite completion. -/
def intToZHat (n : ℤ) : ZHatGroup :=
  ProfiniteGrp.ProfiniteCompletion.etaFn
    (GrpCat.of (Multiplicative ℤ)) (Multiplicative.ofAdd n)

/-- Integer powers of an element of a profinite group. -/
def integerPowerHom (G : ProfiniteGrp) (g : G) :
    Multiplicative ℤ →* G where
  toFun n := g ^ Multiplicative.toAdd n
  map_one' := by simp
  map_mul' n m := by simp [zpow_add]

/-- Canonical continuous extension of integer powers to profinite integer
exponents. This is the universal-property construction, not arbitrary data. -/
noncomputable def profinitePower (G : ProfiniteGrp) (g : G) :
    ZHatGroup →* G :=
  (ProfiniteGrp.ProfiniteCompletion.lift
    (GrpCat.ofHom (integerPowerHom G g))).hom

end LeanNTBench.NumberField
