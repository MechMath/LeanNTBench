import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Ideal.Operations

/-! Completeness of finite free modules, needed for the finite unramified
Cohen rings on which Frobenius is lifted. -/

namespace LeanNTBench.PAdicHodge

open Submodule

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Fintype ι]

private theorem basis_mem_ideal_smul (b : Module.Basis ι R M) (I : Ideal R) (x : M) :
    x ∈ I • (⊤ : Submodule R M) ↔ ∀ i, b.repr x i ∈ I := by
  constructor
  · intro hx i
    have h := Submodule.smul_top_le_comap_smul_top I (b.coord i) hx
    simpa using h
  · intro hx
    rw [← b.sum_repr x]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hx i) (Submodule.mem_top)

/-- Finite free modules over an adically complete ring are complete in the
actual ideal-adic module filtration. -/
theorem finiteBasis_isAdicComplete (b : Module.Basis ι R M) (I : Ideal R)
    [IsAdicComplete I R] : IsAdicComplete I M where
  haus' x hx := by
    apply b.repr.injective
    ext i
    simp only [map_zero, Finsupp.zero_apply]
    change b.repr x i = 0
    apply IsHausdorff.haus (inferInstance : IsHausdorff I R)
    intro n
    have h := (basis_mem_ideal_smul b (I ^ n) x).mp
      (by simpa [SModEq.sub_mem] using hx n) i
    simpa [SModEq.sub_mem] using h
  prec' f hf := by
    classical
    have hc (i : ι) : ∃ L : R, ∀ n,
        b.repr (f n) i ≡ L [SMOD (I ^ n • (⊤ : Submodule R R))] := by
      apply IsPrecomplete.prec (inferInstance : IsPrecomplete I R)
      intro m n hmn
      have h := (basis_mem_ideal_smul b (I ^ m) (f m - f n)).mp
        (SModEq.sub_mem.mp (hf hmn)) i
      simpa [SModEq.sub_mem] using h
    choose L hL using hc
    refine ⟨∑ i, L i • b i, ?_⟩
    intro n
    apply SModEq.sub_mem.mpr
    apply (basis_mem_ideal_smul b (I ^ n) _).mpr
    intro i
    rw [map_sub, Finsupp.sub_apply, b.repr_sum_self]
    simpa [SModEq.sub_mem] using hL i n

/-- Basis-independent form used for finite unramified extensions. -/
theorem finiteFree_isAdicComplete (I : Ideal R)
    [IsAdicComplete I R] [Module.Free R M] [Module.Finite R M] :
    IsAdicComplete I M := by
  classical
  exact finiteBasis_isAdicComplete (Module.Free.chooseBasis R M) I

end LeanNTBench.PAdicHodge
