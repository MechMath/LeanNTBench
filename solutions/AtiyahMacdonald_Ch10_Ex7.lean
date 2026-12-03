/- @problem
id:          NT-0100
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex7
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/AtiyahMacdonald_Ch10_Ex7.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/109
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped Topology TensorProduct

universe u


/- ═══════════════ AM 10.7 — Â faithfully flat over A ⟺ A is a Zariski ring ═══════════════ -/

namespace AM_10_ex7

/-- **A&M, Chapter 10, Exercise 7.** "Let `A` be a Noetherian ring, `𝔞` an
ideal of `A`, and `Â` the `𝔞`-adic completion. Prove that `Â` is faithfully
flat over `A` (Chapter 3, Exercise 16) [i.e., `Â` is flat over `A` and, for
every `A`-module `M`, the natural map `M → Â ⊗_A M` is injective] if and only
if `A` is a Zariski ring (for the `𝔞`-topology) [i.e., `𝔞` is contained in the
Jacobson radical of `A`; see Exercise 6]."

Faithful flatness is stated in the book's own Chapter 3, Exercise 16 form:
flatness of `Â = AdicCompletion a A` plus injectivity of
`m ↦ 1 ⊗ₜ m : M → Â ⊗[A] M` for every `A`-module `M` (with `M` ranging over
the universe of `A`). -/
theorem statement (A : Type u) [CommRing A] [IsNoetherianRing A] (a : Ideal A) :
    (Module.Flat A (AdicCompletion a A) ∧
      ∀ (M : Type u) (_ : AddCommGroup M) (_ : Module A M),
        Function.Injective (TensorProduct.mk A (AdicCompletion a A) M 1)) ↔
      a ≤ (⊥ : Ideal A).jacobson := by
  constructor
  · intro h
    have hflat : Module.Flat A (AdicCompletion a A) := h.1
    letI : Module.FaithfullyFlat A (AdicCompletion a A) := by
      letI : Module.Flat A (AdicCompletion a A) := hflat
      refine ⟨?_⟩
      intro m hm
      letI : m.IsMaximal := hm
      have hquot : ¬ Subsingleton (A ⧸ m) := by
        intro hs
        have h1 : (1 : A ⧸ m) = 0 := Subsingleton.elim _ _
        have hmTop : m = ⊤ := m.eq_top_iff_one.mpr (Ideal.Quotient.eq_zero_iff_mem.mp h1)
        exact hm.ne_top hmTop
      intro htop
      have htarget : Subsingleton (AdicCompletion a A ⊗[A] (A ⧸ m)) := by
        have hquot' : Subsingleton ((AdicCompletion a A) ⧸
            (m • (⊤ : Submodule A (AdicCompletion a A)))) :=
          (Submodule.Quotient.subsingleton_iff).2 htop
        letI := hquot'
        exact (TensorProduct.tensorQuotEquivQuotSMul (AdicCompletion a A) m).toEquiv.subsingleton
      have hinj := h.2 (A ⧸ m) (inferInstance) (inferInstance)
      exact hquot (hinj.subsingleton)
    intro x hx
    rw [Ideal.mem_jacobson_bot]
    intro y
    have hcomplete : IsAdicComplete a (AdicCompletion a A) :=
      AdicCompletion.isAdicComplete (I := a) (M := A)
        (Ideal.fg_of_isNoetherianRing a)
    have hcompleteC : IsAdicComplete (Ideal.map (algebraMap A (AdicCompletion a A)) a)
        (AdicCompletion a A) :=
      (IsAdicComplete.map_algebraMap_iff (I := a) (M := AdicCompletion a A)).mpr hcomplete
    have hxa : (algebraMap A (AdicCompletion a A)) x ∈
        (⊥ : Ideal (AdicCompletion a A)).jacobson := by
      have hmap : Ideal.map (algebraMap A (AdicCompletion a A)) a ≤
          (⊥ : Ideal (AdicCompletion a A)).jacobson :=
        @IsAdicComplete.le_jacobson_bot (AdicCompletion a A) (inferInstance)
          (Ideal.map (algebraMap A (AdicCompletion a A)) a) hcompleteC
      exact hmap (Ideal.mem_map_of_mem (algebraMap A (AdicCompletion a A)) hx)
    have hyunit : IsUnit ((algebraMap A (AdicCompletion a A)) x *
        (algebraMap A (AdicCompletion a A)) y + 1) :=
      (Ideal.mem_jacobson_bot.mp hxa) _
    let J : Ideal A := Ideal.span {(x * y + 1)}
    have hJmap : J.map (algebraMap A (AdicCompletion a A)) = ⊤ := by
      apply (J.map (algebraMap A (AdicCompletion a A))).eq_top_of_isUnit_mem
        (Ideal.mem_map_of_mem (algebraMap A (AdicCompletion a A))
          (Ideal.subset_span (Set.mem_singleton _)))
      simpa [map_add, map_mul] using hyunit
    have hJ : J = ⊤ := by
      calc
        J = (J.map (algebraMap A (AdicCompletion a A))).comap
            (algebraMap A (AdicCompletion a A)) :=
              (Ideal.comap_map_eq_self_of_faithfullyFlat J).symm
        _ = ⊤ := by rw [hJmap, Ideal.comap_top]
    simpa [J] using (Ideal.span_singleton_eq_top.mp hJ)
  · intro h
    have hflat : Module.Flat A (AdicCompletion a A) := inferInstance
    letI : Module.FaithfullyFlat A (AdicCompletion a A) := by
      letI : Module.Flat A (AdicCompletion a A) := hflat
      refine ⟨?_⟩
      intro m hm
      letI : m.IsMaximal := hm
      have haJ : a ≤ Ring.jacobson A := by simpa [Ideal.jacobson_bot] using h
      have ham : a ≤ m := haJ.trans (Ring.jacobson_le_of_isMaximal m)
      have htop : m • (⊤ : Submodule A (AdicCompletion a A)) ≠ ⊤ := by
        intro heq
        have hmaptop : Ideal.map (algebraMap A (AdicCompletion a A)) m = ⊤ := by
          simpa [Ideal.smul_top_eq_map] using heq
        have hle : a ^ 1 ≤ m := by simpa using ham
        let g : AdicCompletion a A →ₐ[A] A ⧸ m :=
          (Ideal.Quotient.factorₐ A hle).comp (AdicCompletion.evalₐ a 1)
        have hg : (g : AdicCompletion a A →+* A ⧸ m).comp
            (algebraMap A (AdicCompletion a A)) = Ideal.Quotient.mk m := by
          ext x
          simp [g]
        have hmap : (Ideal.map (algebraMap A (AdicCompletion a A)) m).map g.toRingHom = ⊥ := by
          rw [Ideal.map_map]
          change Ideal.map ((g : AdicCompletion a A →+* A ⧸ m).comp
            (algebraMap A (AdicCompletion a A))) m = ⊥
          rw [hg]
          exact Ideal.map_quotient_self m
        have htopbot : (⊤ : Ideal (A ⧸ m)) = ⊥ := by
          calc
            ⊤ = (Ideal.map (algebraMap A (AdicCompletion a A)) m).map g.toRingHom := by
              rw [hmaptop, Ideal.map_top]
            _ = ⊥ := hmap
        have hone : (1 : A ⧸ m) ≠ 0 := by
          intro hzero
          have hmem : (1 : A) ∈ m := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hzero)
          exact hm.ne_top (m.eq_top_iff_one.mpr hmem)
        exact hone (Ideal.mem_bot.mp (by rw [← htopbot]; simp))
      exact htop
    refine ⟨hflat, ?_⟩
    intro M _ _
    exact Module.FaithfullyFlat.tensorProduct_mk_injective (A := A)
      (B := AdicCompletion a A) M

end AM_10_ex7
