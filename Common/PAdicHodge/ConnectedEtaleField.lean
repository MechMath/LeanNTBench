import Mathlib.RingTheory.Etale.Field
import Mathlib.Algebra.Field.Equiv
import Mathlib.Algebra.Ring.Idempotent

/-! The connected finite étale residue algebra of a Cohen field extension
is a field. This bridges actual residue quotients to field extensions. -/

namespace LeanNTBench.PAdicHodge

/-- A nonzero étale algebra over a field with only trivial idempotents is
itself a field. The finite-product decomposition is Mathlib's actual one. -/
theorem etale_isField_of_trivial_idempotents
    (K A : Type*) [Field K] [CommRing A] [Nontrivial A] [Algebra K A]
    [Algebra.Etale K A]
    (hc : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1) : IsField A := by
  classical
  obtain ⟨ι, hι, F, hF, hKF, e, hsep⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod K A).mp inferInstance
  letI := hF
  haveI : Nonempty ι := by
    by_contra hn
    haveI : IsEmpty ι := not_nonempty_iff.mp hn
    have h : e (0 : A) = e 1 := Subsingleton.elim _ _
    exact zero_ne_one (e.injective h)
  haveI : Subsingleton ι := by
    constructor
    intro i j
    by_contra hij
    let u : (k : ι) → F k := fun k => if k = i then 1 else 0
    have hu : IsIdempotentElem u := by
      funext k
      simp [u]
    have hv : IsIdempotentElem (e.symm u) := by
      change e.symm u * e.symm u = e.symm u
      rw [← map_mul, hu]
    rcases hc (e.symm u) hv with h | h
    · have h' := congrArg (fun x : A => e x i) h
      simpa [u] using h'
    · have h' := congrArg (fun x : A => e x j) h
      simpa [u, Ne.symm hij] using h'
  letI : Unique ι := { default := Classical.choice inferInstance, uniq := fun _ => Subsingleton.elim _ _ }
  exact MulEquiv.isField (Field.toIsField (F default))
    (e.toRingEquiv.trans (RingEquiv.piUnique F)).toMulEquiv

end LeanNTBench.PAdicHodge
