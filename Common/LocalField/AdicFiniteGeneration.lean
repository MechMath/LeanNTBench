import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.Pi

/-! Finite free adic lifting used to construct the finite Cohen coefficient
extension of a complete DVR. This is a construction prerequisite for the
base-field embedding in de Rham period rings. -/
namespace LeanNTBench.LocalField
noncomputable section
variable {R : Type*} [CommRing R] (I : Ideal R)
variable {ι : Type*} [Fintype ι]

lemma mem_ideal_smul_pi_top_iff (x : ι → R) :
    x ∈ (I • ⊤ : Submodule R (ι → R)) ↔ ∀ i, x i ∈ I := by
  constructor
  · intro hx
    induction hx using Submodule.smul_induction_on' with
    | smul r hr y _ =>
      intro i
      exact I.mul_mem_right (y i) hr
    | add x hx y hy hx' hy' =>
      intro i
      exact I.add_mem (hx' i) (hy' i)
  · intro hx
    classical
    have hs : (∑ i, x i • (Pi.single i (1 : R) : ι → R)) ∈
        (I • ⊤ : Submodule R (ι → R)) :=
      Submodule.sum_mem _ (fun i _ => Submodule.smul_mem_smul (hx i) (Submodule.mem_top))
    have he : (∑ i, x i • (Pi.single i (1 : R) : ι → R)) = x := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rwa [he] at hs

/-- Finite free modules over an adically precomplete ring are precomplete. -/
theorem finiteFree_isPrecomplete [IsPrecomplete I R] : IsPrecomplete I (ι → R) := by
  apply isPrecomplete_iff.mpr
  intro f hf
  have hcoord (i : ι) : ∀ {m n}, m ≤ n →
      f m i ≡ f n i [SMOD (I ^ m • ⊤ : Submodule R R)] := by
    intro m n hmn
    have h := (mem_ideal_smul_pi_top_iff (I ^ m) (f m - f n)).mp
      (SModEq.sub_mem.mp (hf hmn)) i
    apply SModEq.sub_mem.mpr
    simpa using h
  choose L hL using fun i => IsPrecomplete.prec (inferInstance : IsPrecomplete I R) (hcoord i)
  refine ⟨L, fun n => ?_⟩
  apply SModEq.sub_mem.mpr
  apply (mem_ideal_smul_pi_top_iff (I ^ n) _).mpr
  intro i
  have h := SModEq.sub_mem.mp (hL i n)
  simpa using h


variable {M : Type*} [AddCommGroup M] [Module R M]

/-- A finite set generating modulo I generates an I-Hausdorff module over
an I-precomplete ring. The map is concrete, so no finite-generation result
is assumed for the target. -/
theorem finite_of_mod_ideal_surjective [IsPrecomplete I R] [IsHausdorff I M]
    (f : (ι → R) →ₗ[R] M)
    (hf : Function.Surjective ((Submodule.mkQ (I • ⊤)).comp f)) :
    Module.Finite R M := by
  letI : IsPrecomplete I (ι → R) := finiteFree_isPrecomplete I
  exact Module.Finite.of_surjective f (surjective_of_mkQ_comp_surjective (I := I) hf)

end
end LeanNTBench.LocalField
