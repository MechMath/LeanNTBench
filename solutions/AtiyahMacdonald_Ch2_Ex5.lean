import Mathlib

namespace AM_2_ex5

/-- **A&M Ch 2, Ex 5.** "Let `A[x]` be the ring of polynomials in one indeterminate over
a ring `A`. Prove that `A[x]` is a flat `A`-algebra."  (`A[x]` is an `A`-algebra; flatness
of the algebra means flatness as an `A`-module, i.e. `Module.Flat A A[x]`.) -/
theorem statement (A : Type*) [CommRing A] : Module.Flat A (Polynomial A) := by
  infer_instance

end AM_2_ex5
