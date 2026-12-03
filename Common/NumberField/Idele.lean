import Mathlib.NumberTheory.NumberField.AdeleRing

/-!
# Ideles and idele classes

Statement-level definitions for the multiplicative objects built from
Mathlib's adele ring. No class field theory results are assumed here.
-/

namespace LeanNTBench.NumberField

open NumberField
open scoped NumberField

noncomputable section

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- The idele group is the unit group of the adele ring. -/
abbrev IdeleGroup := (NumberField.AdeleRing R K)ˣ

/-- The diagonal map from nonzero field elements to principal ideles. -/
def principalIdele : Kˣ →* IdeleGroup R K :=
  Units.map (algebraMap K (NumberField.AdeleRing R K)).toMonoidHom

/-- The subgroup of principal ideles. -/
def principalIdeles : Subgroup (IdeleGroup R K) :=
  (principalIdele R K).range

/-- The idele class group, ideles modulo principal ideles. -/
abbrev IdeleClassGroup :=
  IdeleGroup R K ⧸ principalIdeles R K

end

end LeanNTBench.NumberField
