import Mathlib

/- Proof material consolidated from .workspace/tmp/NT0142ActualProjectionRankAssembly.lean. -/
namespace NT0142ActualProjectionRankAssembly

set_option autoImplicit false
open scoped Classical TensorProduct

universe u v

variable {K : Type u} [Field K]
variable {V : Type v} [AddCommGroup V] [Module K V]
variable {ι : Type*} [DecidableEq ι]

section Projection

variable (D : ι → Submodule K V) (hind : iSupIndep D)
variable (hspan : ⨆ i, D i = ⊤)

/-- The coordinate projection onto one member of an independent spanning
family of subspaces. -/
noncomputable def coordinateProjection (i : ι) : Module.End K V :=
  (D i).subtype.comp ((DFinsupp.lapply i).comp (hind.linearEquiv hspan).symm.toLinearMap)

@[simp] theorem coordinateProjection_apply_mem (i : ι) (x : V) (hx : x ∈ D i) :
    coordinateProjection D hind hspan i x = x := by
  simp [coordinateProjection, hind.linearEquiv_symm_apply hspan hx]

@[simp] theorem coordinateProjection_apply_mem_ne (i j : ι) (hji : j ≠ i)
    (x : V) (hx : x ∈ D j) :
    coordinateProjection D hind hspan i x = 0 := by
  rw [coordinateProjection]
  simp [hind.linearEquiv_symm_apply hspan hx, hji]

theorem coordinateProjection_range (i : ι) :
    LinearMap.range (coordinateProjection D hind hspan i) = D i := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact Submodule.coe_mem _
  · intro x hx
    exact ⟨x, coordinateProjection_apply_mem D hind hspan i x hx⟩

theorem coordinateProjection_idem (i : ι) (x : V) :
    coordinateProjection D hind hspan i (coordinateProjection D hind hspan i x) =
      coordinateProjection D hind hspan i x := by
  apply coordinateProjection_apply_mem D hind hspan
  exact (coordinateProjection_range D hind hspan i).symm ▸ LinearMap.mem_range_self _ x

/-- Every additive operator preserving all the summands commutes with their
canonical coordinate projections. This applies directly to semilinear
Frobenius maps. -/
theorem coordinateProjection_commute
    (f : V →+ V) (hf : ∀ i x, x ∈ D i → f x ∈ D i)
    (i : ι) (x : V) :
    coordinateProjection D hind hspan i (f x) =
      f (coordinateProjection D hind hspan i x) := by
  have hx : x ∈ ⨆ j, D j := by rw [hspan]; trivial
  refine Submodule.iSup_induction (motive := fun x =>
      coordinateProjection D hind hspan i (f x) =
        f (coordinateProjection D hind hspan i x)) D hx ?_ ?_ ?_
  · intro j y hy
    by_cases hji : j = i
    · subst j
      rw [coordinateProjection_apply_mem D hind hspan i y hy,
        coordinateProjection_apply_mem D hind hspan i (f y) (hf i y hy)]
    · rw [coordinateProjection_apply_mem_ne D hind hspan i j hji y hy,
        map_zero]
      exact coordinateProjection_apply_mem_ne D hind hspan i j hji (f y) (hf j y hy)
  · simp
  · intro y z ihy ihz
    simp only [map_add, ihy, ihz]

end Projection



section Rank

variable [Fintype ι] [Module.Finite K V]
variable (D : ι → Submodule K V)

/-- The ambient rank is the sum of the ranks of an independent spanning finite
family. -/
theorem finrank_eq_sum_finrank (hind : iSupIndep D)
    (hspan : ⨆ i, D i = ⊤) :
    Module.finrank K V = ∑ i, Module.finrank K (D i) := by
  let e := hind.linearEquiv hspan
  rw [← LinearEquiv.finrank_eq e,
    LinearEquiv.finrank_eq DFinsupp.linearEquivFunOnFintype]
  exact Module.finrank_pi_fintype K

end Rank

section SpectralRank

variable {Qp : Type*} [Field Qp]
variable {C : Type*} [Field C] [Algebra Qp C]
variable {W : Type*} [AddCommGroup W] [Module Qp W] [Module.Finite Qp W]

/-- The rank of the actual maximal generalized eigenspace equals the
multiplicity of the eigenvalue in an explicit linear factorization of the
characteristic polynomial. -/
theorem finrank_maxGenEigenspace_eq_count
    (T : Module.End Qp W) (evs : Multiset C)
    (hsplit : (LinearMap.charpoly T).map (algebraMap Qp C) =
      (evs.map fun μ : C => Polynomial.X - Polynomial.C μ).prod)
    (μ : C) :
    Module.finrank C
        (Module.End.maxGenEigenspace (T.baseChange C : Module.End C (C ⊗[Qp] W)) μ) =
      Multiset.count μ evs := by
  rw [LinearMap.finrank_maxGenEigenspace_eq, LinearMap.charpoly_baseChange, hsplit,
    ← Polynomial.count_roots]
  have hroots : ∀ es : Multiset C,
      ((es.map fun a : C => Polynomial.X - Polynomial.C a).prod).roots = es := by
    intro es
    induction es using Multiset.induction_on with
    | empty => simp
    | cons a es ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons]
        have hprod0 : (es.map fun b : C => Polynomial.X - Polynomial.C b).prod ≠ 0 := by
          apply Multiset.prod_ne_zero
          intro hzero
          obtain ⟨b, -, hb⟩ := Multiset.mem_map.mp hzero
          exact Polynomial.X_sub_C_ne_zero b hb
        rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero a) hprod0),
          Polynomial.roots_X_sub_C, ih]
        rfl
  rw [hroots evs]

end SpectralRank

end NT0142ActualProjectionRankAssembly

/- Proof material consolidated from .workspace/tmp/NT0142ActualProjectionSlopeRankFinish.lean. -/
namespace NT0142ActualProjectionSlopeRankFinish

set_option autoImplicit false
open scoped Classical

universe u v

variable {K : Type u} [Field K]
variable {V : Type v} [AddCommGroup V] [Module K V] [Module.Finite K V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def selectedProjection
    (D : ι → Submodule K V) (hind : iSupIndep D)
    (hspan : ⨆ i, D i = ⊤) (s : Finset ι) :
    V →ₗ[K] ((i : {i // i ∈ s}) → D i.1) where
  toFun x i :=
    ⟨NT0142ActualProjectionRankAssembly.coordinateProjection D hind hspan i.1 x,
      (NT0142ActualProjectionRankAssembly.coordinateProjection_range
        D hind hspan i.1).symm ▸ LinearMap.mem_range_self _ x⟩
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

private theorem eq_zero_of_all_coordinateProjection_eq_zero
    (D : ι → Submodule K V) (hind : iSupIndep D)
    (hspan : ⨆ i, D i = ⊤) (x : V)
    (hx : ∀ i, NT0142ActualProjectionRankAssembly.coordinateProjection
      D hind hspan i x = 0) : x = 0 := by
  suffices (hind.linearEquiv hspan).symm x = (hind.linearEquiv hspan).symm 0 by
    exact (hind.linearEquiv hspan).symm.injective this
  simp only [map_zero]
  apply DFinsupp.ext
  intro i
  have hi := hx i
  apply Subtype.ext
  simpa [NT0142ActualProjectionRankAssembly.coordinateProjection] using hi

/-- If all coordinates of `U` outside `s` vanish, the simultaneous projection
to the coordinates in `s` is injective on `U`.  This is the rank step needed
after the nonzero projected orbit argument has ruled out every mismatched
eigenblock. -/
theorem finrank_le_sum_of_projection_vanishes
    (D : ι → Submodule K V) (hind : iSupIndep D)
    (hspan : ⨆ i, D i = ⊤) (U : Submodule K V) (s : Finset ι)
    (hzero : ∀ i, i ∉ s → ∀ x ∈ U,
      NT0142ActualProjectionRankAssembly.coordinateProjection
        D hind hspan i x = 0) :
    Module.finrank K U ≤ ∑ i ∈ s, Module.finrank K (D i) := by
  let f : U →ₗ[K] ((i : {i // i ∈ s}) → D i.1) :=
    (selectedProjection D hind hspan s).comp U.subtype
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply eq_zero_of_all_coordinateProjection_eq_zero D hind hspan (x.1 - y.1)
    intro i
    by_cases hi : i ∈ s
    · have hcoord := congrFun hxy (⟨i, hi⟩ : {j // j ∈ s})
      change NT0142ActualProjectionRankAssembly.coordinateProjection
          D hind hspan i (x.1 - y.1) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr (Subtype.ext_iff.mp hcoord)
    · simp only [map_sub]
      rw [hzero i hi x.1 x.2, hzero i hi y.1 y.2, sub_zero]
  have hle := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_pi_fintype] at hle
  exact hle.trans_eq (Finset.sum_subtype s (fun _ => Iff.rfl)
    (fun i => Module.finrank K (D i))).symm

/-- Pointwise rank inequalities between two finitely supported multiplicity
functions are equalities when their total ranks agree. -/
theorem multiplicities_eq_of_le
    (a b : ℚ → ℕ) (ha : (Function.support a).Finite)
    (hb : (Function.support b).Finite)
    (hle : ∀ q, a q ≤ b q)
    (htotal : ∑ᶠ q, a q = ∑ᶠ q, b q) :
    ∀ q, a q = b q := by
  intro q
  by_contra hne
  have hlt : a q < b q := lt_of_le_of_ne (hle q) hne
  let S : Finset ℚ := (ha.union hb).toFinset
  have hqS : q ∈ S := by
    rw [Set.Finite.mem_toFinset]
    right
    exact Function.mem_support.mpr (by omega)
  have hsumle : ∑ x ∈ S.erase q, a x ≤ ∑ x ∈ S.erase q, b x :=
    Finset.sum_le_sum fun i _ => hle i
  have hsumlt : ∑ x ∈ S, a x < ∑ x ∈ S, b x := by
    rw [← Finset.sum_erase_add _ _ hqS, ← Finset.sum_erase_add _ _ hqS]
    omega
  have haS : ∑ᶠ x, a x = ∑ x ∈ S, a x := by
    rw [finsum_eq_sum_of_support_subset _]
    intro x hx
    change x ∈ S
    simpa [S] using (show x ∈ Function.support a ∪ Function.support b from Or.inl hx)
  have hbS : ∑ᶠ x, b x = ∑ x ∈ S, b x := by
    rw [finsum_eq_sum_of_support_subset _]
    intro x hx
    change x ∈ S
    simpa [S] using (show x ∈ Function.support a ∪ Function.support b from Or.inr hx)
  rw [haS, hbS] at htotal
  omega

end NT0142ActualProjectionSlopeRankFinish

/- Proof material consolidated from .workspace/tmp/NT0142SpectralFiniteDecomposition.lean. -/
namespace NT0142SpectralFiniteDecomposition

open scoped Classical TensorProduct

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem span_of_independent_rank_sum
    (D : ι → Submodule K V) (hind : iSupIndep D)
    (hrank : ∑ i, Module.finrank K (D i) = Module.finrank K V) :
    ⨆ i, D i = ⊤ := by
  let f : ((i : ι) → D i) →ₗ[K] V :=
    (DFinsupp.lsum ℕ fun i => (D i).subtype).comp
      DFinsupp.linearEquivFunOnFintype.symm.toLinearMap
  have hf : Function.Injective f := by
    exact (hind.dfinsupp_lsum_injective).comp
      DFinsupp.linearEquivFunOnFintype.symm.injective
  have hdim : Module.finrank K ((i : ι) → D i) = Module.finrank K V := by
    rw [Module.finrank_pi_fintype]
    exact hrank
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hf
  apply top_unique
  intro x _
  obtain ⟨y, hy⟩ := hsurj x
  rw [← hy]
  apply (Submodule.mem_iSup_iff_exists_dfinsupp D _).2
  exact ⟨DFinsupp.linearEquivFunOnFintype.symm y, rfl⟩

end NT0142SpectralFiniteDecomposition

namespace NT0142SpectralFiniteDecomposition

open scoped Classical TensorProduct

variable {Qp : Type*} [Field Qp]
variable {C : Type*} [Field C] [Algebra Qp C]
variable {D : Type*} [AddCommGroup D] [Module Qp D] [Module.Finite Qp D]

theorem split_spectral_blocks_independent_spanning
    (T : Module.End Qp D) (evs : Multiset C)
    (hsplit : T.charpoly.map (algebraMap Qp C) =
      (evs.map fun μ : C => Polynomial.X - Polynomial.C μ).prod)
    (hcard : evs.card = Module.finrank Qp D) :
    let B := fun μ : {μ : C // μ ∈ evs.toFinset} =>
      Module.End.maxGenEigenspace (T.baseChange C) μ.1
    iSupIndep B ∧ (⨆ μ, B μ) = ⊤ := by
  classical
  dsimp only
  let B := fun μ : {μ : C // μ ∈ evs.toFinset} =>
    Module.End.maxGenEigenspace (T.baseChange C) μ.1
  have hind : iSupIndep B := by
    exact (Module.End.independent_maxGenEigenspace (T.baseChange C)).comp
      Subtype.coe_injective
  refine ⟨hind, ?_⟩
  apply span_of_independent_rank_sum B hind
  calc
    ∑ μ, Module.finrank C (B μ) =
        ∑ μ : {μ : C // μ ∈ evs.toFinset}, evs.count μ.1 := by
          apply Finset.sum_congr rfl
          intro μ _
          exact NT0142ActualProjectionRankAssembly.finrank_maxGenEigenspace_eq_count
            T evs hsplit μ.1
    _ = ∑ μ ∈ evs.toFinset, evs.count μ := by
      rw [Finset.sum_subtype evs.toFinset (fun _ => Iff.rfl)]
    _ = evs.card := Multiset.toFinset_sum_count_eq evs
    _ = Module.finrank C (C ⊗[Qp] D) := by
      rw [hcard, Module.finrank_baseChange]

end NT0142SpectralFiniteDecomposition


namespace NT0142SpectralFiniteDecomposition

open scoped Classical TensorProduct

variable {Qp : Type*} [Field Qp]
variable {C : Type*} [Field C] [Algebra Qp C]
variable {D : Type*} [AddCommGroup D] [Module Qp D] [Module.Finite Qp D]

theorem spectral_fiber_rank_bound
    (T : Module.End Qp D) (evs : Multiset C)
    (hsplit : T.charpoly.map (algebraMap Qp C) =
      (evs.map fun μ : C => Polynomial.X - Polynomial.C μ).prod)
    (hcard : evs.card = Module.finrank Qp D)
    (U : Submodule C (C ⊗[Qp] D)) (ord : C → ℚ) (q : ℚ)
    (hmatch : ∀ μ : {μ : C // μ ∈ evs.toFinset},
      (∃ x ∈ U, NT0142ActualProjectionRankAssembly.coordinateProjection
        (fun ν : {ν : C // ν ∈ evs.toFinset} =>
          Module.End.maxGenEigenspace (T.baseChange C) ν.1)
        (split_spectral_blocks_independent_spanning T evs hsplit hcard).1
        (split_spectral_blocks_independent_spanning T evs hsplit hcard).2
        μ x ≠ 0) → q = ord μ.1) :
    Module.finrank C U ≤ (evs.filter fun μ => ord μ = q).card := by
  classical
  let B := fun μ : {μ : C // μ ∈ evs.toFinset} =>
    Module.End.maxGenEigenspace (T.baseChange C) μ.1
  obtain ⟨hind, hspan⟩ :=
    split_spectral_blocks_independent_spanning T evs hsplit hcard
  let s : Finset {μ : C // μ ∈ evs.toFinset} :=
    Finset.univ.filter fun μ => ord μ.1 = q
  have hzero : ∀ μ, μ ∉ s → ∀ x ∈ U,
      NT0142ActualProjectionRankAssembly.coordinateProjection B hind hspan μ x = 0 := by
    intro μ hμ x hx
    by_contra hne
    have hq := hmatch μ ⟨x, hx, hne⟩
    exact hμ (Finset.mem_filter.mpr ⟨Finset.mem_univ μ, hq.symm⟩)
  have hbound := NT0142ActualProjectionSlopeRankFinish.finrank_le_sum_of_projection_vanishes
    B hind hspan U s hzero
  have hcount : ∀ μ : {μ : C // μ ∈ evs.toFinset},
      Module.finrank C (B μ) = evs.count μ.1 := by
    intro μ
    exact NT0142ActualProjectionRankAssembly.finrank_maxGenEigenspace_eq_count
      T evs hsplit μ.1
  have hsum : ∑ μ ∈ s, Module.finrank C (B μ) =
      (evs.filter fun μ => ord μ = q).card := by
    simp_rw [hcount]
    rw [Finset.sum_filter]
    calc
      (∑ μ : {μ : C // μ ∈ evs.toFinset},
          if ord μ.1 = q then evs.count μ.1 else 0) =
          ∑ μ ∈ evs.toFinset, if ord μ = q then evs.count μ else 0 := by
            exact (Finset.sum_subtype evs.toFinset (fun _ => Iff.rfl)
              (fun μ : C => if ord μ = q then evs.count μ else 0)).symm
      _ = ∑ μ ∈ (evs.filter fun μ => ord μ = q).toFinset,
            (evs.filter fun μ => ord μ = q).count μ := by
        rw [Multiset.toFinset_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro μ hμ
        rw [Multiset.count_filter]
        by_cases h : ord μ = q <;> simp [h]
      _ = (evs.filter fun μ => ord μ = q).card :=
        Multiset.toFinset_sum_count_eq _
  exact hbound.trans_eq hsum

end NT0142SpectralFiniteDecomposition

/- Proof material consolidated from .workspace/tmp/NT0142FullActualSlopeStatementIntegration.lean. -/
namespace NT0142FullActualSlopeStatementIntegration

set_option autoImplicit false
open scoped Classical

/-- Fiber counting over a finite multiset gives a finitely supported multiplicity
function whose total is the size of the multiset. -/
theorem multiset_fiber_count_total {A B : Type*} [DecidableEq B]
    (s : Multiset A) (f : A → B) :
    (Function.support (fun b : B => Multiset.card (s.filter fun a => f a = b))).Finite ∧
      ∑ᶠ b : B, Multiset.card (s.filter fun a => f a = b) = s.card := by
  classical
  let g : B → ℕ := fun b => Multiset.card (s.filter fun a => f a = b)
  have hsupport : Function.support g ⊆ (s.map f).toFinset := by
    intro b hb
    have hne : (s.filter fun a => f a = b) ≠ 0 := by
      simpa [g, Function.mem_support] using hb
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    exact Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr
      ⟨a, (Multiset.mem_filter.mp ha).1, (Multiset.mem_filter.mp ha).2⟩)
  have hfinite : (Function.support g).Finite :=
    (Set.toFinite (s.map f).toFinset).subset hsupport
  refine ⟨hfinite, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsupport]
  have hcount : ∀ b : B, (s.map f).count b = g b := by
    intro b
    simp only [g, Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
    congr 1
    ext a
    simp [eq_comm]
  simp_rw [← hcount]
  simpa using Multiset.toFinset_sum_count_eq (s.map f)

/-- Once every slope multiplicity is bounded by its spectral valuation fiber,
the equal total ranks force pointwise equality. -/
theorem slope_multiplicities_eq_of_spectral_rank_bounds
    {A : Type*} (slopeMult : ℚ → ℕ) (hslopeFinite : (Function.support slopeMult).Finite)
    (evs : Multiset A) (ord : A → ℚ)
    (hle : ∀ q, slopeMult q ≤ (evs.filter fun a => ord a = q).card)
    (htotal : ∑ᶠ q, slopeMult q = evs.card) :
    ∀ q, slopeMult q = (evs.filter fun a => ord a = q).card := by
  classical
  let eigenMult : ℚ → ℕ := fun q => (evs.filter fun a => ord a = q).card
  obtain ⟨heigenFinite, heigenTotal⟩ := multiset_fiber_count_total evs ord
  exact NT0142ActualProjectionSlopeRankFinish.multiplicities_eq_of_le
    slopeMult eigenMult hslopeFinite heigenFinite hle (htotal.trans heigenTotal.symm)


end NT0142FullActualSlopeStatementIntegration

/- Proof material consolidated from .workspace/tmp/NT0142ActualRankFromMatching.lean. -/
namespace NT0142ActualRankFromMatching

set_option autoImplicit false
open scoped Classical TensorProduct

variable {Qp C D : Type*} [Field Qp] [Field C] [Algebra Qp C]
variable [AddCommGroup D] [Module Qp D] [Module.Finite Qp D]

/-- Once projected source vectors can occur only in eigenblocks with the
matching valuation, the supplied slope ranks equal the actual spectral
valuation fibers. -/
theorem slope_ranks_eq_spectral_fibers
    (T : Module.End Qp D) (evs : Multiset C)
    (hsplit : T.charpoly.map (algebraMap Qp C) =
      (evs.map fun μ : C => Polynomial.X - Polynomial.C μ).prod)
    (hcard : evs.card = Module.finrank Qp D)
    (ord : C → ℚ)
    (s : ℚ → ℕ) (hsfinite : (Function.support s).Finite)
    (hstotal : ∑ᶠ q, s q = Module.finrank Qp D)
    (U : ℚ → Submodule C (C ⊗[Qp] D))
    (hrank : ∀ q, Module.finrank C (U q) = s q)
    (hmatch : ∀ q (μ : {μ : C // μ ∈ evs.toFinset}),
      (∃ x ∈ U q, NT0142ActualProjectionRankAssembly.coordinateProjection
        (fun ν : {ν : C // ν ∈ evs.toFinset} =>
          Module.End.maxGenEigenspace (T.baseChange C) ν.1)
        (NT0142SpectralFiniteDecomposition.split_spectral_blocks_independent_spanning
          T evs hsplit hcard).1
        (NT0142SpectralFiniteDecomposition.split_spectral_blocks_independent_spanning
          T evs hsplit hcard).2
        μ x ≠ 0) → q = ord μ.1) :
    ∀ q, s q = (evs.filter fun μ => ord μ = q).card := by
  apply NT0142FullActualSlopeStatementIntegration.slope_multiplicities_eq_of_spectral_rank_bounds
    s hsfinite evs ord
  · intro q
    rw [← hrank]
    exact NT0142SpectralFiniteDecomposition.spectral_fiber_rank_bound
      T evs hsplit hcard (U q) ord q (hmatch q)
  · exact hstotal.trans hcard.symm

end NT0142ActualRankFromMatching

/- Proof material consolidated from .workspace/tmp/NT0142PoweredSlopeGrowthTransport.lean. -/
namespace NT0142PoweredSlopeGrowthTransport

set_option autoImplicit false
open scoped Classical

universe uR uS uM uN uK

/-- Equality of spans can be pushed through a semilinear map, without any
surjectivity hypothesis on its scalar homomorphism. -/
theorem span_image_eq_of_span_eq
    {R : Type uR} {S : Type uS} [Semiring R] [Semiring S]
    {M : Type uM} {N : Type uN} [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module S N] (ρ : R →+* S) (f : M →ₛₗ[ρ] N)
    {A B : Set M} (h : Submodule.span R A = Submodule.span R B) :
    Submodule.span S (f '' A) = Submodule.span S (f '' B) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    let P := Submodule.span S (f '' B)
    have hB : Submodule.span R B ≤ P.comap f :=
      Submodule.span_le.2 fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩
    have hA : Submodule.span R A ≤ P.comap f := by rw [h]; exact hB
    rintro _ ⟨x, hx, rfl⟩
    exact hA (Submodule.subset_span hx)
  · rw [Submodule.span_le]
    let P := Submodule.span S (f '' A)
    have hA : Submodule.span R A ≤ P.comap f :=
      Submodule.span_le.2 fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩
    have hB : Submodule.span R B ≤ P.comap f := by rw [← h]; exact hA
    rintro _ ⟨x, hx, rfl⟩
    exact hB (Submodule.subset_span hx)

/-- A commuting scalar extension square commutes with every iterate. -/
theorem iterate_extension_commutes
    {R : Type uR} {S : Type uS} [Semiring R] [Semiring S]
    {M : Type uM} {N : Type uN} [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module S N]
    (ρ : R →+* S) (τ : S →+* S) (e : M →ₛₗ[ρ] N)
    (φ : M → M) (F : N →ₛₗ[τ] N)
    (hcomm : Function.Semiconj e φ F) (n : ℕ) (x : M) :
    (⇑F)^[n] (e x) = e ((φ^[n]) x) :=
  (Function.Semiconj.iterate_right hcomm n x).symm

/-- Exact powered lattice growth transports to the common valuation ring.
This is the complete span argument needed after source powered growth has been
established. -/
theorem transported_powered_growth
    {R : Type uR} {S : Type uS} [Semiring R] [Semiring S]
    {M : Type uM} {N : Type uN} [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module S N]
    (ρ : R →+* S) (τ : S →+* S) (e : M →ₛₗ[ρ] N)
    (φ : M → M) (F : N →ₛₗ[τ] N)
    (hcomm : Function.Semiconj e φ F)
    (L : Submodule R M) (n : ℕ) (q : M → M) (a : N → N)
    (hscalar : Function.Semiconj e q a)
    (hgrowth : Submodule.span R (φ^[n] '' (L : Set M)) =
      Submodule.span R (q '' (L : Set M))) :
    Submodule.span S ((⇑F)^[n] '' (e '' (L : Set M))) =
      Submodule.span S (a '' (e '' (L : Set M))) := by
  rw [← Set.image_comp, ← Set.image_comp]
  have hn : (⇑F)^[n] ∘ e = e ∘ φ^[n] := by
    funext x
    exact iterate_extension_commutes ρ τ e φ F hcomm n x
  have ha : a ∘ e = e ∘ q := by
    funext x
    exact (hscalar x).symm
  rw [hn, ha]
  simp only [Set.image_comp]
  exact span_image_eq_of_span_eq ρ e hgrowth

section MissingSourceStructure

variable {R : Type uR} [CommRing R]
variable {K : Type uK} [Field K] [Algebra R K]
variable {M : Type uM} [AddCommGroup M] [Module K M] [Module R M]
variable [IsScalarTower R K M]

/-- With an explicit automorphism of the source valuation ring, a semilinear
map over the fraction field restricts to a semilinear map over that ring.  This
is precisely the datum missing from the proposed powered corrected statement. -/
def restrictScalars (σ : K ≃+* K) (σR : R ≃+* R)
    (hσR : ∀ r : R, σ (algebraMap R K r) = algebraMap R K (σR r))
    (φ : M →ₛₗ[(σ : K →+* K)] M) : M →ₛₗ[(σR : R →+* R)] M where
  toFun := φ
  map_add' := map_add φ
  map_smul' r x := by
    rw [← IsScalarTower.algebraMap_smul K r x, φ.map_smulₛₗ]
    calc
      σ (algebraMap R K r) • φ x =
          algebraMap R K (σR r) • φ x := by rw [hσR]
      _ = σR r • φ x := IsScalarTower.algebraMap_smul K (σR r) (φ x)

@[simp] theorem restrictScalars_apply (σ : K ≃+* K) (σR : R ≃+* R)
    (hσR : ∀ r : R, σ (algebraMap R K r) = algebraMap R K (σR r))
    (φ : M →ₛₗ[(σ : K →+* K)] M) (x : M) :
    restrictScalars σ σR hσR φ x = φ x := rfl

/-- A Frobenius-fixed scalar and all of its integral powers remain fixed under
all Frobenius iterates. -/
theorem iterate_fixed_zpow (σ : K ≃+* K) (p : K) (hσp : σ p = p)
    (a : ℤ) (n : ℕ) : (⇑σ)^[n] (p ^ a) = p ^ a := by
  have hpow : σ (p ^ a) = p ^ a := by rw [map_zpow₀ σ p a, hσp]
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, hpow]

end MissingSourceStructure

end NT0142PoweredSlopeGrowthTransport

/- Proof material consolidated from .workspace/tmp/NT0142TransportedLatticeFinite.lean. -/
namespace NT0142TransportedLatticeFinite

set_option autoImplicit false
open scoped Classical

variable {R S M N : Type*}
variable [CommRing R] [CommRing S]
variable [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module S N]

theorem finite_span_semilinear_image
    (rho : R →+* S) (e : M →ₛₗ[rho] N)
    (L : Submodule R M) (hLfg : L.FG) :
    (Submodule.span S (e '' (L : Set M))).FG := by
  obtain ⟨A, hAfin, hAspan⟩ := Submodule.fg_def.mp hLfg
  have hbase : Submodule.span R (L : Set M) = Submodule.span R A := by
    rw [Submodule.span_eq, hAspan]
  have hspan := NT0142PoweredSlopeGrowthTransport.span_image_eq_of_span_eq
    rho e hbase
  rw [hspan]
  exact Submodule.fg_span (hAfin.image e)

variable {K : Type*} [Field K] [Algebra S K]
variable [Module K N] [IsScalarTower S K N]

theorem finite_projected_transport
    (rho : R →+* S) (e : M →ₛₗ[rho] N)
    (P : Module.End K N)
    (L : Submodule R M) (hLfg : L.FG) :
    (Submodule.map (P.restrictScalars S)
      (Submodule.span S (e '' (L : Set M)))).FG :=
  (finite_span_semilinear_image rho e L hLfg).map (P.restrictScalars S)

theorem projected_lattice_ne_bot_of_nonzero_span_projection
    (P : Module.End K N) (L : Submodule S N)
    (x : N) (hx : x ∈ Submodule.span K (L : Set N))
    (hPx : P x ≠ 0) :
    Submodule.map (P.restrictScalars S) L ≠ ⊥ := by
  intro hbot
  have hzero : ∀ y ∈ L, P y = 0 := by
    intro y hy
    have hPy : P y ∈ Submodule.map (P.restrictScalars S) L :=
      ⟨y, hy, rfl⟩
    rw [hbot] at hPy
    exact hPy
  have hxzero : P x = 0 := by
    have hker : Submodule.span K (L : Set N) ≤ LinearMap.ker P :=
      Submodule.span_le.mpr (fun y hy => hzero y hy)
    exact hker hx
  exact hPx hxzero

end NT0142TransportedLatticeFinite

/- Proof material consolidated from .workspace/tmp/NT0142ProjectionFromSlopeSpan.lean. -/
namespace NT0142ProjectionFromSlopeSpan

set_option autoImplicit false
open scoped Classical

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K]
variable [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

theorem projected_lattice_nonzero_of_slope_vector
    (P : Module.End K V) (L : Submodule R V)
    (x : V) (hx : x ∈ Submodule.span K (L : Set V))
    (hPx : P x ≠ 0) :
    Submodule.map (P.restrictScalars R) L ≠ ⊥ :=
  NT0142TransportedLatticeFinite.projected_lattice_ne_bot_of_nonzero_span_projection
    P L x hx hPx

theorem projected_span_contained_in_range
    (P : Module.End K V) (L : Submodule R V) :
    Submodule.span K
      (Submodule.map (P.restrictScalars R) L : Set V) ≤
      LinearMap.range P := by
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨y, _, rfl⟩ := hx
  exact LinearMap.mem_range_self P y

end NT0142ProjectionFromSlopeSpan

/- Proof material consolidated from .workspace/tmp/NT0142ActualProjectedLatticeData.lean. -/
namespace NT0142ActualProjectedLatticeData

set_option autoImplicit false
open scoped Classical

variable {R OC K C V W : Type*}
  [CommRing R] [CommRing OC] [Field K] [Field C]
  [Algebra R K] [Algebra OC C]
  [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  [AddCommGroup W] [Module OC W] [Module C W] [IsScalarTower OC C W]

theorem projected_transport_data
    (rho : R →+* OC) (e : V →ₛₗ[rho] W)
    (L : Submodule R V) (hLfg : L.FG)
    (P : Module.End C W)
    (B : Submodule C W)
    (hPrange : LinearMap.range P = B)
    (x : W) (hx : x ∈ Submodule.span C (e '' (L : Set V)))
    (hPx : P x ≠ 0) :
    let LR := Submodule.span OC (e '' (L : Set V))
    let LI := Submodule.map (P.restrictScalars OC) LR
    LI.FG ∧ LI ≠ ⊥ ∧
      (LI : Set W) = P '' (LR : Set W) ∧
      Submodule.span C (LI : Set W) ≤ B := by
  dsimp only
  let LR := Submodule.span OC (e '' (L : Set V))
  let LI := Submodule.map (P.restrictScalars OC) LR
  have hLRfg : LR.FG :=
    NT0142TransportedLatticeFinite.finite_span_semilinear_image rho e L hLfg
  have hLIfg : LI.FG := hLRfg.map (P.restrictScalars OC)
  have hspan : Submodule.span C (LR : Set W) =
      Submodule.span C (e '' (L : Set V)) := by
    simpa [LR] using (Submodule.span_span_of_tower OC C (e '' (L : Set V)))
  have hxLR : x ∈ Submodule.span C (LR : Set W) := hspan.symm ▸ hx
  have hLI0 : LI ≠ ⊥ :=
    NT0142ProjectionFromSlopeSpan.projected_lattice_nonzero_of_slope_vector
      P LR x hxLR hPx
  have hLI : (LI : Set W) = P '' (LR : Set W) := by
    rfl
  have hcontain : Submodule.span C (LI : Set W) ≤ B := by
    rw [← hPrange]
    exact NT0142ProjectionFromSlopeSpan.projected_span_contained_in_range P LR
  exact ⟨hLIfg, hLI0, hLI, hcontain⟩

end NT0142ActualProjectedLatticeData

/- Proof material consolidated from .workspace/tmp/NT0142BlockDescentEquivActual.lean. -/
namespace NT0142BlockDescentEquivActual

set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical TensorProduct

universe u v w z

section

variable {Qp : Type u} [Field Qp]
variable {L : Type v} [Field L] [Algebra Qp L]
variable {C : Type w} [Field C] [Algebra Qp C] [Algebra L C]
variable [IsScalarTower Qp L C]
variable {D : Type z} [AddCommGroup D] [Module Qp D] [Module.Finite Qp D]

private abbrev TL (T : Module.End Qp D) : Module.End L (L ⊗[Qp] D) := T.baseChange L
private abbrev TC (T : Module.End Qp D) : Module.End C (C ⊗[Qp] D) := T.baseChange C
private abbrev blockL (T : Module.End Qp D) (mu : L) :=
  Module.End.maxGenEigenspace (TL T) mu
private abbrev blockC (T : Module.End Qp D) (mu : L) :=
  Module.End.maxGenEigenspace (TC T) (algebraMap L C mu)

private noncomputable def ambientMap (T : Module.End Qp D) (mu : L) :
    C ⊗[L] blockL T mu →ₗ[C] C ⊗[Qp] D :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange Qp L C C D).toLinearMap.comp
    ((blockL T mu).subtype.baseChange C)

private theorem ambientMap_injective (T : Module.End Qp D) (mu : L) :
    Function.Injective (ambientMap (C := C) T mu) := by
  apply (TensorProduct.AlgebraTensorModule.cancelBaseChange Qp L C C D).injective.comp
  rw [LinearMap.baseChange_eq_ltensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := C)
    ((blockL T mu).subtype : blockL T mu →ₗ[L] L ⊗[Qp] D)
    (blockL T mu).injective_subtype

private theorem cancelBaseChange_T (T : Module.End Qp D) (c : C) (x : L ⊗[Qp] D) :
    TC T (TensorProduct.AlgebraTensorModule.cancelBaseChange Qp L C C D
      (c ⊗ₜ[L] x)) =
    TensorProduct.AlgebraTensorModule.cancelBaseChange Qp L C C D
      (c ⊗ₜ[L] TL T x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul a d => simp

private theorem ambientMap_intertwines (T : Module.End Qp D) (mu : L)
    (x : C ⊗[L] blockL T mu) :
    ((TC T : Module.End C (C ⊗[Qp] D)) - algebraMap L C mu • 1)
        (ambientMap (C := C) T mu x) =
      ambientMap (C := C) T mu
        (((TL T - mu • 1).restrict
          (Module.End.mapsTo_maxGenEigenspace_of_comm
            (Algebra.mul_sub_algebraMap_commutes (TL T) mu) mu)).baseChange C x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add] using congrArg₂ (.+.) hx hy
  | tmul c x =>
      simp only [ambientMap, LinearMap.comp_apply, LinearMap.baseChange_tmul,
        LinearMap.restrict_apply]
      change TC T
          (TensorProduct.AlgebraTensorModule.cancelBaseChange Qp L C C D
            (c ⊗ₜ[L] (x : L ⊗[Qp] D))) -
          algebraMap L C mu •
            (TensorProduct.AlgebraTensorModule.cancelBaseChange Qp L C C D
              (c ⊗ₜ[L] (x : L ⊗[Qp] D))) = _
      rw [cancelBaseChange_T]
      change _ - _ =
        TensorProduct.AlgebraTensorModule.cancelBaseChange Qp L C C D
          (c ⊗ₜ[L] ((TL T) (x : L ⊗[Qp] D) - mu • (x : L ⊗[Qp] D)))
      rw [TensorProduct.tmul_sub, map_sub]
      congr 1
      change algebraMap L C mu •
          (TensorProduct.AlgebraTensorModule.cancelBaseChange Qp L C C D
            (c ⊗ₜ[L] (x : L ⊗[Qp] D))) =
        TensorProduct.AlgebraTensorModule.cancelBaseChange Qp L C C D
          (c ⊗ₜ[L] (mu • (x : L ⊗[Qp] D)))
      rw [← map_smul]
      congr 1
      rw [TensorProduct.tmul_smul]
      exact IsScalarTower.algebraMap_smul C mu (c ⊗ₜ[L] (x : L ⊗[Qp] D))

private theorem ambientMap_pow_intertwines (T : Module.End Qp D) (mu : L)
    (n : ℕ) (x : C ⊗[L] blockL T mu) :
    (((TC T : Module.End C (C ⊗[Qp] D)) - algebraMap L C mu • 1) ^ n)
        (ambientMap (C := C) T mu x) =
      ambientMap (C := C) T mu
        (((((TL T - mu • 1).restrict
          (Module.End.mapsTo_maxGenEigenspace_of_comm
            (Algebra.mul_sub_algebraMap_commutes (TL T) mu) mu)).baseChange C) ^ n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, ambientMap_intertwines (C := C)]
      rw [pow_succ', Module.End.mul_apply]

private theorem ambientMap_mem (T : Module.End Qp D) (mu : L)
    (x : C ⊗[L] blockL T mu) : ambientMap (C := C) T mu x ∈ blockC (C := C) T mu := by
  rw [Module.End.mem_maxGenEigenspace]
  obtain ⟨n, hn⟩ :=
    Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap (TL T) mu
  have hn0 :
      (((TL T - mu • (1 : Module.End L (L ⊗[Qp] D))).restrict
        (Module.End.mapsTo_maxGenEigenspace_of_comm
          (Algebra.mul_sub_algebraMap_commutes (TL T) mu) mu)) ^ n) = 0 := by
    simpa only [Algebra.smul_def] using hn
  refine ⟨n, ?_⟩
  rw [ambientMap_pow_intertwines (C := C) T mu n x]
  have hn' :
      ((((TL T - mu • 1).restrict
        (Module.End.mapsTo_maxGenEigenspace_of_comm
          (Algebra.mul_sub_algebraMap_commutes (TL T) mu) mu)).baseChange C) ^ n) = 0 := by
    rw [← LinearMap.baseChange_pow, hn0]
    simp
  rw [hn']
  simp

noncomputable def blockMap (T : Module.End Qp D) (mu : L) :
    C ⊗[L] blockL T mu →ₗ[C] blockC (C := C) T mu :=
  { toFun := fun x => ⟨ambientMap (C := C) T mu x,
        ambientMap_mem (C := C) T mu x⟩
    map_add' := by
      intro x y
      apply Subtype.ext
      exact (ambientMap (C := C) T mu).map_add x y
    map_smul' := by
      intro c x
      apply Subtype.ext
      exact (ambientMap (C := C) T mu).map_smul c x }

end

end NT0142BlockDescentEquivActual

namespace NT0142BlockDescentEquivActual

set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical TensorProduct

universe u v w z

lemma rootMultiplicity_prod_X_sub_C
    {K : Type*} [Field K] (s : Multiset K) (mu : K) :
    Polynomial.rootMultiplicity mu
      ((s.map fun x : K => Polynomial.X - Polynomial.C x).prod) = s.count mu := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.rootMultiplicity_mul]
      · rw [Polynomial.rootMultiplicity_X_sub_C, ih, Multiset.count_cons]
        split_ifs with h <;> simp_all [eq_comm, Nat.add_comm]
      · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero a)
          (Multiset.prod_ne_zero fun hzero => by
            obtain ⟨x, _, hx⟩ := Multiset.mem_map.mp hzero
            exact Polynomial.X_sub_C_ne_zero x hx)

lemma rootMultiplicity_prod_mapped_X_sub_C
    {K E : Type*} [Field K] [Field E] (f : K →+* E)
    (hf : Function.Injective f) (s : Multiset K) (mu : K) :
    Polynomial.rootMultiplicity (f mu)
      ((s.map fun x : K => Polynomial.X - Polynomial.C (f x)).prod) = s.count mu := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.rootMultiplicity_mul]
      · rw [Polynomial.rootMultiplicity_X_sub_C, ih, Multiset.count_cons]
        have heq : f mu = f a ↔ mu = a := hf.eq_iff
        rw [if_congr heq rfl rfl]
        split_ifs <;> simp [Nat.add_comm]
      · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero (f a))
          (Multiset.prod_ne_zero fun hzero => by
            obtain ⟨x, _, hx⟩ := Multiset.mem_map.mp hzero
            exact Polynomial.X_sub_C_ne_zero (f x) hx)

section Equiv

variable {Qp : Type u} [Field Qp]
variable {L : Type v} [Field L] [Algebra Qp L]
variable {C : Type w} [Field C] [Algebra Qp C] [Algebra L C]
variable [IsScalarTower Qp L C]
variable {D : Type z} [AddCommGroup D] [Module Qp D] [Module.Finite Qp D]

private abbrev blockL' (T : Module.End Qp D) (mu : L) :=
  Module.End.maxGenEigenspace (T.baseChange L) mu
private abbrev blockC' (T : Module.End Qp D) (mu : L) :=
  Module.End.maxGenEigenspace (T.baseChange C) (algebraMap L C mu)

theorem block_finrank_eq_count (T : Module.End Qp D) (evs : Multiset L)
    (hsplit : T.charpoly.map (algebraMap Qp L) =
      (evs.map fun x : L => Polynomial.X - Polynomial.C x).prod) (mu : L) :
    Module.finrank L (blockL' T mu) = evs.count mu := by
  rw [LinearMap.finrank_maxGenEigenspace_eq, LinearMap.charpoly_baseChange,
    hsplit, rootMultiplicity_prod_X_sub_C]

theorem common_block_finrank_eq_count (T : Module.End Qp D) (evs : Multiset L)
    (hsplit : T.charpoly.map (algebraMap Qp L) =
      (evs.map fun x : L => Polynomial.X - Polynomial.C x).prod) (mu : L) :
    Module.finrank C (blockC' (C := C) T mu) = evs.count mu := by
  rw [LinearMap.finrank_maxGenEigenspace_eq, LinearMap.charpoly_baseChange]
  have hpoly : T.charpoly.map (algebraMap Qp C) =
      ((evs.map fun x : L => Polynomial.X - Polynomial.C x).prod).map
        (algebraMap L C) := by
    rw [← hsplit, Polynomial.map_map]
    congr 2
    exact IsScalarTower.algebraMap_eq Qp L C
  rw [hpoly, Polynomial.map_multiset_prod, Multiset.map_map]
  simp_rw [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  exact rootMultiplicity_prod_mapped_X_sub_C (algebraMap L C)
    (algebraMap L C).injective evs mu

/-- The canonical scalar extension of the `L` generalized eigenspace is the
actual generalized eigenspace after extension to `C`. -/
noncomputable def blockDescentEquiv (T : Module.End Qp D) (evs : Multiset L)
    (hsplit : T.charpoly.map (algebraMap Qp L) =
      (evs.map fun x : L => Polynomial.X - Polynomial.C x).prod) (mu : L) :
    C ⊗[L] blockL' T mu ≃ₗ[C] blockC' (C := C) T mu := by
  let f : C ⊗[L] blockL' T mu →ₗ[C] blockC' (C := C) T mu :=
    blockMap (C := C) T mu
  apply LinearEquiv.ofBijective f
  have hinj : Function.Injective f := by
    intro x y hxy
    apply ambientMap_injective (C := C) T mu
    exact congrArg Subtype.val hxy
  letI : Module.Free L (blockL' T mu) := Module.Free.of_divisionRing L (blockL' T mu)
  have hrank : Module.finrank C (C ⊗[L] blockL' T mu) =
      Module.finrank C (blockC' (C := C) T mu) := by
    rw [Module.finrank_baseChange,
      block_finrank_eq_count T evs hsplit mu,
      common_block_finrank_eq_count (C := C) T evs hsplit mu]
  have hiff : Function.Injective f ↔ Function.Surjective f :=
    @LinearMap.injective_iff_surjective_of_finrank_eq_finrank C
      (C ⊗[L] blockL' T mu) _ _ _ (blockC' (C := C) T mu) _ _ _ _ hrank f
  have hsurj : Function.Surjective f := hiff.mp hinj
  exact ⟨hinj, hsurj⟩



theorem blockDescentEquiv_val (T : Module.End Qp D) (evs : Multiset L)
    (hsplit : T.charpoly.map (algebraMap Qp L) =
      (evs.map fun x : L => Polynomial.X - Polynomial.C x).prod) (mu : L)
    (x : C ⊗[L] blockL' T mu) :
    ((blockDescentEquiv (C := C) T evs hsplit mu x :
        blockC' (C := C) T mu) : C ⊗[Qp] D) =
      ambientMap (C := C) T mu x := by
  unfold blockDescentEquiv
  rfl

/-- The descent equivalence has the coefficient-twist formula needed to
construct a stable integral lattice on the actual generalized eigenblock. -/
theorem blockDescentEquiv_coefficient_twist
    (T : Module.End Qp D) (evs : Multiset L)
    (hsplit : T.charpoly.map (algebraMap Qp L) =
      (evs.map fun x : L => Polynomial.X - Polynomial.C x).prod) (mu : L)
    (tau : C ≃+* C)
    (S : C ⊗[Qp] D →ₛₗ[(tau : C →+* C)] C ⊗[Qp] D)
    (hS : ∀ (c : C) (x : L ⊗[Qp] D),
      S (TensorProduct.AlgebraTensorModule.cancelBaseChange Qp L C C D
        (c ⊗ₜ[L] x)) =
      TensorProduct.AlgebraTensorModule.cancelBaseChange Qp L C C D
        (tau c ⊗ₜ[L] x))
    (c : C) (x : blockL' T mu) :
    S ((blockDescentEquiv (C := C) T evs hsplit mu (c ⊗ₜ[L] x) :
        blockC' (C := C) T mu) : C ⊗[Qp] D) =
      ((blockDescentEquiv (C := C) T evs hsplit mu (tau c ⊗ₜ[L] x) :
        blockC' (C := C) T mu) : C ⊗[Qp] D) := by
  rw [blockDescentEquiv_val, blockDescentEquiv_val]
  simp only [ambientMap, LinearMap.comp_apply, LinearMap.baseChange_tmul,
    Submodule.coe_subtype]
  exact hS c x

end Equiv
end NT0142BlockDescentEquivActual

/- Proof material consolidated from .workspace/tmp/NT0142ActualStableBlockLattice.lean. -/
namespace NT0142ActualStableBlockLattice

set_option autoImplicit false
open scoped Classical TensorProduct

universe u v w

section FixedBasis

variable {R : Type u} [CommRing R]
variable {K : Type v} [Field K] [Algebra R K]
variable {V : Type w} [AddCommGroup V] [Module K V] [Module R V]
variable [IsScalarTower R K V] [Module.Finite K V]

/-- A semilinear map which fixes a basis commutes with powers of an endomorphism
on that basis as soon as it commutes with the endomorphism. -/
private theorem map_pow_apply_basis
    (tau : K ≃+* K) (S : V →ₛₗ[(tau : K →+* K)] V)
    (N : Module.End K V) (hcomm : ∀ x, S (N x) = N (S x))
    {I : Type*} (b : Module.Basis I K V) (hb : ∀ i, S (b i) = b i) :
    ∀ (j : ℕ) (i : I), S ((N ^ j) (b i)) = (N ^ j) (b i) := by
  intro j i
  induction j with
  | zero => simpa using hb i
  | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, hcomm, ih]

/-- The integral span of the finitely many vectors `N^j b_i` is simultaneously
full, `N`-stable, and carried onto itself by coefficient twisting.

The hypothesis that `S` fixes `b` is the precise descent datum supplied by a
basis of the generalized eigenspace over the splitting field fixed by the
coefficient automorphism. -/
theorem exists_stable_block_lattice_of_fixed_basis
    (rho : R ≃+* R) (tau : K ≃+* K)
    (htau : ∀ r : R,
      tau (algebraMap R K r) = algebraMap R K (rho r))
    (S : V →ₛₗ[(tau : K →+* K)] V)
    (N : Module.End K V) (m : ℕ) (hN : N ^ m = 0)
    (hcomm : ∀ x, S (N x) = N (S x))
    {I : Type*} [Finite I] (b : Module.Basis I K V)
    (hb : ∀ i, S (b i) = b i) :
    ∃ L : Submodule R V,
      L.FG ∧ Submodule.span K (L : Set V) = ⊤ ∧
      (∀ x ∈ L, N x ∈ L) ∧ S '' (L : Set V) = (L : Set V) := by
  classical
  let g : I × Fin (m + 1) → V := fun ij => (N ^ (ij.2 : ℕ)) (b ij.1)
  let L : Submodule R V := Submodule.span R (Set.range g)
  have hSgen (ij : I × Fin (m + 1)) : S (g ij) = g ij := by
    exact map_pow_apply_basis tau S N hcomm b hb (ij.2 : ℕ) ij.1
  have hNgen (ij : I × Fin (m + 1)) : N (g ij) ∈ L := by
    by_cases hj : (ij.2 : ℕ) < m
    · let j' : Fin (m + 1) := ⟨ij.2 + 1, by omega⟩
      apply Submodule.subset_span
      refine ⟨(ij.1, j'), ?_⟩
      simp only [g, j']
      rw [pow_succ']
      rfl
    · have heq : (ij.2 : ℕ) = m := by omega
      simp only [g, heq, hN, LinearMap.zero_apply, N.map_zero]
      exact L.zero_mem
  have hSmem : ∀ x ∈ L, S x ∈ L := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨ij, rfl⟩ := hx
        rw [hSgen]
        exact Submodule.subset_span ⟨ij, rfl⟩
    | zero => simpa using L.zero_mem
    | add x y hx hy ihx ihy => simpa using L.add_mem ihx ihy
    | smul r x hx ih =>
        rw [← IsScalarTower.algebraMap_smul K r x, S.map_smulₛₗ,
          show (tau : K →+* K) (algebraMap R K r) = algebraMap R K (rho r) from htau r]
        exact IsScalarTower.algebraMap_smul K (rho r) (S x) ▸ L.smul_mem (rho r) ih
  have hSonto : ∀ y ∈ L, ∃ x ∈ L, S x = y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨ij, rfl⟩ := hy
        exact ⟨g ij, Submodule.subset_span ⟨ij, rfl⟩, hSgen ij⟩
    | zero => exact ⟨0, L.zero_mem, map_zero S⟩
    | add x y hx hy ihx ihy =>
        obtain ⟨x', hx'L, hx'⟩ := ihx
        obtain ⟨y', hy'L, hy'⟩ := ihy
        exact ⟨x' + y', L.add_mem hx'L hy'L, by rw [map_add, hx', hy']⟩
    | smul r x hx ih =>
        obtain ⟨x', hx'L, hx'⟩ := ih
        refine ⟨rho.symm r • x', L.smul_mem (rho.symm r) hx'L, ?_⟩
        rw [← IsScalarTower.algebraMap_smul K (rho.symm r) x', S.map_smulₛₗ,
          show (tau : K →+* K) (algebraMap R K (rho.symm r)) =
            algebraMap R K (rho (rho.symm r)) from htau (rho.symm r),
          rho.apply_symm_apply, IsScalarTower.algebraMap_smul, hx']
  refine ⟨L, Submodule.fg_span (Set.finite_range g), ?_, ?_, ?_⟩
  · apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_mono
    intro x hx
    obtain ⟨i, rfl⟩ := hx
    apply Submodule.subset_span
    refine ⟨(i, ⟨0, by omega⟩), ?_⟩
    simp [g]
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨ij, rfl⟩ := hx; exact hNgen ij
    | zero => simpa using L.zero_mem
    | add x y hx hy ihx ihy => simpa using L.add_mem ihx ihy
    | smul r x hx ih =>
        rw [← IsScalarTower.algebraMap_smul K r x, N.map_smul]
        exact IsScalarTower.algebraMap_smul K r (N x) ▸ L.smul_mem r ih
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hSmem x hx
    · intro hy
      obtain ⟨x, hx, hxy⟩ := hSonto y hy
      exact ⟨x, hx, hxy⟩

end FixedBasis

section ScalarExtension

variable {R : Type u} [CommRing R]
variable {F : Type v} [Field F]
variable {K : Type w} [Field K] [Algebra F K] [Algebra R K]
variable {W V : Type*}
variable [AddCommGroup W] [Module F W] [Module.Finite F W]
variable [AddCommGroup V] [Module K V] [Module R V] [Module.Finite K V]
variable [IsScalarTower R K V]

/-- Scalar extension provides the fixed basis required by
`exists_stable_block_lattice_of_fixed_basis`: the base changed basis vectors
are `1 ⊗ w`, hence coefficient twisting fixes them. -/
theorem exists_stable_block_lattice_of_scalar_extension
    (rho : R ≃+* R) (tau : K ≃+* K)
    (htauR : ∀ r : R,
      tau (algebraMap R K r) = algebraMap R K (rho r))
    (S : V →ₛₗ[(tau : K →+* K)] V)
    (e : (K ⊗[F] W) ≃ₗ[K] V)
    (hS : ∀ (c : K) (w : W),
      S (e (c ⊗ₜ[F] w)) = e (tau c ⊗ₜ[F] w))
    (N : Module.End K V) (m : ℕ) (hN : N ^ m = 0)
    (hcomm : ∀ x, S (N x) = N (S x)) :
    ∃ L : Submodule R V,
      L.FG ∧ Submodule.span K (L : Set V) = ⊤ ∧
      (∀ x ∈ L, N x ∈ L) ∧ S '' (L : Set V) = (L : Set V) := by
  classical
  let bF := Module.finBasis F W
  let b : Module.Basis (Fin (Module.finrank F W)) K V :=
    (bF.baseChange K).map e
  have hb (i : Fin (Module.finrank F W)) : S (b i) = b i := by
    simp only [b, Module.Basis.map_apply, Module.Basis.baseChange_apply]
    rw [hS]
    simp
  exact exists_stable_block_lattice_of_fixed_basis rho tau htauR S N m hN hcomm b hb

end ScalarExtension

end NT0142ActualStableBlockLattice

/- Proof material consolidated from .workspace/tmp/NT0142ActualJordanSemilinearBlocks.lean. -/
namespace NT0142SemilinearExtension

set_option autoImplicit false
open scoped TensorProduct

universe u v w

variable {K : Type u} [Field K] (σ : K ≃+* K)
variable {C : Type v} [Field C] [Algebra K C] (τ : C ≃+* C)
variable (hτ : ∀ x : K, τ (algebraMap K C x) = algebraMap K C (σ x))
variable {V : Type w} [AddCommGroup V] [Module K V]

private def tensorTwistBilinear
    (φ : V →ₛₗ[(σ : K →+* K)] V) : C →+ V →+ C ⊗[K] V where
  toFun c :=
    { toFun := fun x => τ c ⊗ₜ[K] φ x
      map_zero' := by simp
      map_add' := by intros; simp only [map_add, TensorProduct.tmul_add] }
  map_zero' := by ext x; simp
  map_add' c d := by
    apply AddMonoidHom.ext
    intro x
    change τ (c + d) ⊗ₜ[K] φ x = _
    rw [map_add]
    exact TensorProduct.add_tmul (R := K) (τ c) (τ d) (φ x)

private lemma tensorTwist_balanced
    (hτ : ∀ x : K, τ (algebraMap K C x) = algebraMap K C (σ x))
    (φ : V →ₛₗ[(σ : K →+* K)] V) (r : K) (c : C) (x : V) :
    tensorTwistBilinear σ τ φ (r • c) x =
      tensorTwistBilinear σ τ φ c (r • x) := by
  dsimp [tensorTwistBilinear]
  rw [Algebra.smul_def]
  change τ (algebraMap K C r * c) ⊗ₜ[K] φ x = τ c ⊗ₜ[K] φ (r • x)
  rw [map_mul, hτ, φ.map_smulₛₗ]
  rw [TensorProduct.tmul_smul]
  rw [TensorProduct.smul_tmul']
  rw [Algebra.smul_def]
  rfl

/-- Scalar extension of a `σ`-semilinear map along an automorphism `τ` extending `σ`.
It sends `c ⊗ x` to `τ(c) ⊗ φ(x)`. -/
noncomputable def tensorTwist
    (hτ : ∀ x : K, τ (algebraMap K C x) = algebraMap K C (σ x))
    (φ : V →ₛₗ[(σ : K →+* K)] V) :
    C ⊗[K] V →ₛₗ[(τ : C →+* C)] C ⊗[K] V where
  toFun := TensorProduct.liftAddHom (tensorTwistBilinear σ τ φ)
    (tensorTwist_balanced (σ := σ) (τ := τ) hτ φ)
  map_add' := map_add _
  map_smul' c z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul d x =>
        change τ (c * d) ⊗ₜ[K] φ x = τ c • (τ d ⊗ₜ[K] φ x)
        rw [map_mul, TensorProduct.smul_tmul']
        rfl
    | add x y hx hy => simp [hx, hy, smul_add]

@[simp] theorem tensorTwist_tmul
    (φ : V →ₛₗ[(σ : K →+* K)] V) (c : C) (x : V) :
    tensorTwist (σ := σ) (τ := τ) hτ φ (c ⊗ₜ[K] x) = τ c ⊗ₜ[K] φ x := rfl

end NT0142SemilinearExtension

namespace NT0142ActualJordanSemilinearBlocks

set_option autoImplicit false
open scoped Classical TensorProduct

universe u v w

section RationalTwist

variable {Qp : Type u} [Field Qp]
variable {C : Type v} [Field C] [Algebra Qp C]
variable {D : Type w} [AddCommGroup D] [Module Qp D] [Module.Finite Qp D]
variable (τ : C ≃+* C)
variable (hτ_Qp : ∀ x : Qp, τ (algebraMap Qp C x) = algebraMap Qp C x)

private def semilinearId : D →ₛₗ[((RingEquiv.refl Qp) : Qp →+* Qp)] D where
  toFun := id
  map_add' := by simp
  map_smul' := by simp

/-- The coefficient twist `c ⊗ x ↦ τ(c) ⊗ x`. -/
noncomputable def coefficientTwist :
    C ⊗[Qp] D →ₛₗ[(τ : C →+* C)] C ⊗[Qp] D :=
  NT0142SemilinearExtension.tensorTwist (RingEquiv.refl Qp) τ hτ_Qp semilinearId

@[simp] theorem coefficientTwist_tmul (c : C) (x : D) :
    coefficientTwist τ hτ_Qp (c ⊗ₜ[Qp] x) = τ c ⊗ₜ[Qp] x := rfl

/-- The coefficient twist commutes with the actual scalar extension of a
`Qp`-linear operator. -/
theorem coefficientTwist_baseChange_comm (T : Module.End Qp D)
    (z : C ⊗[Qp] D) :
    coefficientTwist τ hτ_Qp (T.baseChange C z) =
      T.baseChange C (coefficientTwist τ hτ_Qp z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c x => simp
  | add x y hx hy => simp [hx, hy]

/-- The coefficient twist commutes with powers of `T_C - μ` when `τ μ = μ`. -/
theorem pow_sub_coefficientTwist (T : Module.End Qp D) (μ : C) (hμ : τ μ = μ)
    (n : ℕ) (z : C ⊗[Qp] D) :
    (((T.baseChange C : Module.End C (C ⊗[Qp] D)) - μ • 1) ^ n)
        (coefficientTwist τ hτ_Qp z) =
      coefficientTwist τ hτ_Qp
        ((((T.baseChange C : Module.End C (C ⊗[Qp] D)) - μ • 1) ^ n) z) := by
  let A : Module.End C (C ⊗[Qp] D) := T.baseChange C - μ • 1
  have hcomm (z : C ⊗[Qp] D) :
      A (coefficientTwist τ hτ_Qp z) = coefficientTwist τ hτ_Qp (A z) := by
    dsimp [A]
    rw [← coefficientTwist_baseChange_comm τ hτ_Qp T z]
    rw [(coefficientTwist τ hτ_Qp).map_sub,
      (coefficientTwist τ hτ_Qp).map_smulₛₗ]
    change _ - μ • _ = _ - τ μ • _
    rw [hμ]
  change (A ^ n) (coefficientTwist τ hτ_Qp z) = coefficientTwist τ hτ_Qp ((A ^ n) z)
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, hcomm , Module.End.mul_apply]

/-- The actual coefficient twist preserves every maximal generalized eigenspace
whose eigenvalue is fixed by `τ`. -/
theorem coefficientTwist_mem_maxGenEigenspace (T : Module.End Qp D)
    (μ : C) (hμ : τ μ = μ) (z : C ⊗[Qp] D)
    (hz : z ∈ Module.End.maxGenEigenspace (T.baseChange C : Module.End C (C ⊗[Qp] D)) μ) :
    coefficientTwist τ hτ_Qp z ∈ Module.End.maxGenEigenspace (T.baseChange C : Module.End C (C ⊗[Qp] D)) μ := by
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
    Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hz ⊢
  have hc := pow_sub_coefficientTwist τ hτ_Qp T μ hμ
    (Module.finrank C (C ⊗[Qp] D)) z
  rw [hc, hz]
  exact map_zero _

variable (T : Module.End Qp D) (μ : C) (hμ : τ μ = μ)

private abbrev block (T : Module.End Qp D) (μ : C) := Module.End.maxGenEigenspace (T.baseChange C : Module.End C (C ⊗[Qp] D)) μ

/-- The coefficient twist restricted to the actual maximal generalized
`μ`-eigenspace. -/
noncomputable def blockTwist :
    block T μ →ₛₗ[(τ : C →+* C)] block T μ where
  toFun x := ⟨coefficientTwist τ hτ_Qp x,
    coefficientTwist_mem_maxGenEigenspace τ hτ_Qp T μ hμ x x.property⟩
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; exact (coefficientTwist τ hτ_Qp).map_smulₛₗ _ _

/-- The nilpotent part `(T_C - μ)/μ` on the actual generalized eigenspace. -/
noncomputable def blockNilpotent : Module.End C (block T μ) :=
  μ⁻¹ • (T.baseChange C - μ • 1).restrict
    (Module.End.mapsTo_maxGenEigenspace_of_comm
      (Algebra.mul_sub_algebraMap_commutes (T.baseChange C) μ) μ)

/-- The nilpotent part is genuinely nilpotent; this follows from the defining
kernel property of Mathlib's maximal generalized eigenspace. -/
theorem blockNilpotent_isNilpotent : IsNilpotent (blockNilpotent T μ) := by
  apply IsNilpotent.smul
  exact Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap
    (T.baseChange C) μ

/-- The linear part on an actual generalized eigenvalue block is `μ(1+N)`. -/
theorem actual_linear_block_formula (hμ0 : μ ≠ 0) (x : block T μ) :
    μ • ((1 + blockNilpotent T μ) x) =
      ⟨T.baseChange C x,
        Module.End.mapsTo_maxGenEigenspace_of_comm (f := T.baseChange C) (g := T.baseChange C) rfl μ x.property⟩ := by
  apply Subtype.ext
  simp only [blockNilpotent, LinearMap.add_apply, Module.End.one_apply,
    LinearMap.smul_apply, LinearMap.restrict_apply, LinearMap.sub_apply]
  simp [hμ0, smul_add, smul_sub]

/-- Thus the actual semilinear Frobenius on the block has Jordan form
`μ · S · (1+N)`, where `S` is coefficient twisting. -/
theorem actual_semilinear_block_formula (hμ0 : μ ≠ 0) (x : block T μ) :
    blockTwist τ hτ_Qp T μ hμ (μ • ((1 + blockNilpotent T μ) x)) =
      ⟨coefficientTwist τ hτ_Qp (T.baseChange C x),
        coefficientTwist_mem_maxGenEigenspace τ hτ_Qp T μ hμ _
          (Module.End.mapsTo_maxGenEigenspace_of_comm (f := T.baseChange C)
            (g := T.baseChange C) rfl μ x.property)⟩ := by
  rw [actual_linear_block_formula T μ hμ0 x]
  rfl

end RationalTwist

end NT0142ActualJordanSemilinearBlocks

namespace NT0142ActualJordanSemilinearBlocks

set_option autoImplicit false

/-- In the corrected exercise, `τ` fixes the image of the base field because it
extends `σ` and `σ` fixes that base field. -/
theorem tau_fixes_base
    {Qp K0 C : Type*} [Field Qp] [Field K0] [Field C]
    [Algebra Qp K0] [Algebra Qp C] [Algebra K0 C]
    [IsScalarTower Qp K0 C]
    (σ : K0 ≃+* K0) (τ : C ≃+* C)
    (hσ : ∀ x : Qp, σ (algebraMap Qp K0 x) = algebraMap Qp K0 x)
    (hτ : ∀ x : K0, τ (algebraMap K0 C x) = algebraMap K0 C (σ x)) :
    ∀ x : Qp, τ (algebraMap Qp C x) = algebraMap Qp C x := by
  intro x
  rw [show algebraMap Qp C x = algebraMap K0 C (algebraMap Qp K0 x) from
    (IsScalarTower.algebraMap_apply Qp K0 C x), hτ, hσ,
    show algebraMap K0 C (algebraMap Qp K0 x) = algebraMap Qp C x from
      (IsScalarTower.algebraMap_apply Qp K0 C x).symm]

end NT0142ActualJordanSemilinearBlocks

namespace NT0142ActualJordanSemilinearBlocks

set_option autoImplicit false
open scoped Classical TensorProduct

universe u v w

section CommonValuedBlock

variable {Qp : Type u} [Field Qp]
variable {C : Type v} [Field C] [Algebra Qp C]
variable {D : Type w} [AddCommGroup D] [Module Qp D] [Module.Finite Qp D]
variable (T : Module.End Qp D)
variable (τ : C ≃+* C)
variable (hτ_Qp : ∀ x : Qp, τ (algebraMap Qp C x) = algebraMap Qp C x)
variable (μ : C) (hμ : τ μ = μ)

private abbrev commonBlock :=
  Module.End.maxGenEigenspace (T.baseChange C : Module.End C (C ⊗[Qp] D)) μ

/-- The actual Frobenius on the generalized block: coefficient twisting after
applying the scalar extension of `T`. -/
noncomputable def actualBlockFrobenius :
    commonBlock T μ →ₛₗ[(τ : C →+* C)] commonBlock T μ where
  toFun x := ⟨coefficientTwist τ hτ_Qp (T.baseChange C x),
    coefficientTwist_mem_maxGenEigenspace τ hτ_Qp T μ hμ _
      (Module.End.mapsTo_maxGenEigenspace_of_comm
        (f := T.baseChange C) (g := T.baseChange C) rfl μ x.property)⟩
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

/-- This actual Frobenius has the promised semilinear Jordan block formula. -/
theorem actualBlockFrobenius_eq (hμ0 : μ ≠ 0) (x : commonBlock T μ) :
    actualBlockFrobenius T τ hτ_Qp μ hμ x =
      blockTwist τ hτ_Qp T μ hμ (μ • ((1 + blockNilpotent T μ) x)) := by
  symm
  exact actual_semilinear_block_formula τ hτ_Qp T μ hμ hμ0 x

end CommonValuedBlock

end NT0142ActualJordanSemilinearBlocks

/- Proof material consolidated from .workspace/tmp/NT0142SemilinearBlockSlope.lean. -/
namespace NT0142SemilinearBlockSlope

set_option autoImplicit false
open scoped Classical

universe u v

section NilpotentInverse

variable {K : Type u} [Field K]
variable {V : Type v} [AddCommGroup V] [Module K V]

/-- The finite geometric series which inverts `1 + N` when `N` is nilpotent. -/
private noncomputable def nilpotentInverseAux
    (N : Module.End K V) (m : ℕ) : Module.End K V :=
  ∑ i ∈ Finset.range m, (-N) ^ i

private theorem nilpotentInverseAux_mem
    {R : Type*} [CommRing R] [Algebra R K] [Module R V] [IsScalarTower R K V]
    (L : Submodule R V) (N : Module.End K V)
    (hstable : ∀ x ∈ L, N x ∈ L) (m : ℕ) {x : V} (hx : x ∈ L) :
    nilpotentInverseAux N m x ∈ L := by
  have hpow : ∀ i : ℕ, ((-N) ^ i) x ∈ L := by
    intro i
    induction i with
    | zero => simpa using hx
    | succ i ih =>
        rw [pow_succ', Module.End.mul_apply]
        change -(N (((-N) ^ i) x)) ∈ L
        exact L.neg_mem (hstable _ ih)
  rw [nilpotentInverseAux, LinearMap.sum_apply]
  exact Submodule.sum_mem L fun i _ => hpow i

private theorem one_add_mul_nilpotentInverseAux
    (N : Module.End K V) (m : ℕ) (hN : N ^ m = 0) :
    (1 + N) * nilpotentInverseAux N m = 1 := by
  have hn : (-N) ^ m = 0 := by rw [neg_pow, hN]; simp
  rw [nilpotentInverseAux]
  rw [show (1 + N) = - ((-N) - 1) by simp]
  rw [neg_mul, mul_geom_sum, hn]
  simp

/-- A nilpotent perturbation of the identity maps an invariant lattice onto itself. -/
theorem one_add_maps_stable_lattice_onto
    {R : Type*} [CommRing R] [Algebra R K] [Module R V] [IsScalarTower R K V]
    (L : Submodule R V) (N : Module.End K V) (m : ℕ)
    (hN : N ^ m = 0) (hstable : ∀ x ∈ L, N x ∈ L) :
    ((1 : Module.End K V) + N) '' (L : Set V) = (L : Set V) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using L.add_mem hx (hstable x hx)
  · intro hy
    let x := nilpotentInverseAux N m y
    have hx : x ∈ L := nilpotentInverseAux_mem L N hstable m hy
    refine ⟨x, hx, ?_⟩
    dsimp [x]
    exact DFunLike.congr_fun (one_add_mul_nilpotentInverseAux N m hN) y

end NilpotentInverse

section SemilinearBlock

variable {K : Type u} [Field K]
variable {V : Type v} [AddCommGroup V] [Module K V]
variable {R : Type*} [CommRing R] [Algebra R K] [Module R V]
variable [IsScalarTower R K V]

/-- If a semilinear map carries `L` onto `a L` and fixes `a` on coefficients,
then its `n`th iterate carries `L` onto `a^n L`.  This is the exact growth
calculation behind a semilinear generalized-eigenvalue block. -/
theorem iterate_image_eq_smul_image
    (τ : K ≃+* K) (f : V →ₛₗ[(τ : K →+* K)] V)
    (L : Submodule R V) (a : K) (ha : τ a = a)
    (hmap : f '' (L : Set V) = (a • ·) '' (L : Set V)) :
    ∀ n : ℕ, (⇑f)^[n] '' (L : Set V) = (a ^ n • ·) '' (L : Set V) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [Function.iterate_succ_apply']
        have hnx : (⇑f)^[n] x ∈ (a ^ n • ·) '' (L : Set V) := by
          rw [← ih]
          exact ⟨x, hx, rfl⟩
        obtain ⟨z, hz, hnz⟩ := hnx
        have hfz : f z ∈ (a • ·) '' (L : Set V) := by
          rw [← hmap]
          exact ⟨z, hz, rfl⟩
        obtain ⟨w, hw, hfw⟩ := hfz
        refine ⟨w, hw, ?_⟩
        symm
        calc
          f ((⇑f)^[n] x) = f (a ^ n • z) := congrArg f hnz.symm
          _ = τ (a ^ n) • f z := f.map_smulₛₗ _ _
          _ = a ^ n • (a • w) := by rw [map_pow, ha, ← hfw]
          _ = a ^ (n + 1) • w := by rw [pow_succ, mul_smul]
      · rintro ⟨w, hw, rfl⟩
        have haw : a • w ∈ f '' (L : Set V) := by
          rw [hmap]
          exact ⟨w, hw, rfl⟩
        obtain ⟨z, hz, hfz⟩ := haw
        have hn : a ^ n • z ∈ (⇑f)^[n] '' (L : Set V) := by
          rw [ih]
          exact ⟨z, hz, rfl⟩
        obtain ⟨x, hx, hnx⟩ := hn
        refine ⟨x, hx, ?_⟩
        rw [Function.iterate_succ_apply']
        calc
          f ((⇑f)^[n] x) = f (a ^ n • z) := congrArg f hnx
          _ = τ (a ^ n) • f z := f.map_smulₛₗ _ _
          _ = a ^ n • (a • w) := by rw [map_pow, ha, hfz]
          _ = a ^ (n + 1) • w := by rw [pow_succ, mul_smul]

/-- A semilinear generalized-eigenvalue block maps its stable lattice exactly
onto the eigenvalue-scaled lattice.  Nilpotence supplies surjectivity for the
unipotent factor, so no Jordan basis is needed. -/
theorem semilinear_nilpotent_block_maps_lattice
    (τ : K ≃+* K) (S f : V →ₛₗ[(τ : K →+* K)] V)
    (L : Submodule R V) (N : Module.End K V) (m : ℕ)
    (hN : N ^ m = 0) (hNstable : ∀ x ∈ L, N x ∈ L)
    (hS : S '' (L : Set V) = (L : Set V))
    (a : K) (ha : τ a = a)
    (hf : ∀ x : V, f x = a • S (((1 : Module.End K V) + N) x)) :
    ∀ n : ℕ, (⇑f)^[n] '' (L : Set V) = (a ^ n • ·) '' (L : Set V) := by
  apply iterate_image_eq_smul_image τ f L a ha
  have hU := one_add_maps_stable_lattice_onto L N m hN hNstable
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hf]
    refine ⟨S (((1 : Module.End K V) + N) x), ?_, rfl⟩
    rw [← hS]
    refine ⟨((1 : Module.End K V) + N) x, ?_, rfl⟩
    rw [← hU]
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rw [← hS] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [← hU] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨x, hx, by rw [hf]⟩

/-- Span form of `semilinear_nilpotent_block_maps_lattice`, matching the exact
equation used by `SlopeRealization`. -/
theorem semilinear_nilpotent_block_span
    (τ : K ≃+* K) (S f : V →ₛₗ[(τ : K →+* K)] V)
    (L : Submodule R V) (N : Module.End K V) (m n : ℕ)
    (hN : N ^ m = 0) (hNstable : ∀ x ∈ L, N x ∈ L)
    (hS : S '' (L : Set V) = (L : Set V))
    (a : K) (ha : τ a = a)
    (hf : ∀ x : V, f x = a • S (((1 : Module.End K V) + N) x)) :
    Submodule.span R ((⇑f)^[n] '' (L : Set V)) =
      Submodule.span R ((a ^ n • ·) '' (L : Set V)) := by
  rw [semilinear_nilpotent_block_maps_lattice τ S f L N m hN hNstable hS a ha hf n]

end SemilinearBlock

end NT0142SemilinearBlockSlope

/- Proof material consolidated from .workspace/tmp/NT0142InstantiateActualBlockLatticePower.lean. -/
namespace NT0142InstantiateActualBlockLatticePower

set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical TensorProduct

universe u v w z o

variable {Qp : Type u} [Field Qp]
variable {L : Type v} [Field L] [Algebra Qp L]
variable {C : Type w} [Field C] [Algebra Qp C] [Algebra L C]
variable [IsScalarTower Qp L C]
variable {OC : Type o} [CommRing OC] [Algebra OC C]
variable {D : Type z} [AddCommGroup D] [Module Qp D] [Module.Finite Qp D]

private abbrev blockL (T : Module.End Qp D) (mu : L) :=
  Module.End.maxGenEigenspace (T.baseChange L) mu

private abbrev blockC (T : Module.End Qp D) (mu : L) :=
  Module.End.maxGenEigenspace (T.baseChange C) (algebraMap L C mu)

private lemma coefficientTwist_cancelBaseChange
    (tau : C ≃+* C)
    (htauQp : ∀ q : Qp, tau (algebraMap Qp C q) = algebraMap Qp C q)
    (htauL : ∀ a : L, tau (algebraMap L C a) = algebraMap L C a)
    (c : C) (x : L ⊗[Qp] D) :
    NT0142ActualJordanSemilinearBlocks.coefficientTwist tau htauQp
        (TensorProduct.AlgebraTensorModule.cancelBaseChange Qp L C C D
          (c ⊗ₜ[L] x)) =
      TensorProduct.AlgebraTensorModule.cancelBaseChange Qp L C C D
        (tau c ⊗ₜ[L] x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul a d =>
      rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
        NT0142ActualJordanSemilinearBlocks.coefficientTwist_tmul]
      simp only [Algebra.smul_def, map_mul, htauL]

/-- The actual generalized eigenblock carries an integral lattice which is
full, stable under its nilpotent part, and fixed as a set by coefficient
Frobenius.  Moreover the powered Frobenius has exact lattice growth by
`mu^(m*n)`. -/
theorem exists_actual_block_lattice_power_growth
    (T : Module.End Qp D) (evs : Multiset L)
    (hsplit : T.charpoly.map (algebraMap Qp L) =
      (evs.map fun x : L => Polynomial.X - Polynomial.C x).prod)
    (mu : L) (hmu0 : mu ≠ 0)
    (tau : C ≃+* C) (tauOC : OC ≃+* OC)
    (htauOC : ∀ r : OC,
      tau (algebraMap OC C r) = algebraMap OC C (tauOC r))
    (htauQp : ∀ q : Qp, tau (algebraMap Qp C q) = algebraMap Qp C q)
    (htauL : ∀ a : L, tau (algebraMap L C a) = algebraMap L C a)
    (m : ℕ) :
    let V := blockC (C := C) T mu
    let S := NT0142ActualJordanSemilinearBlocks.blockTwist tau htauQp T
      (algebraMap L C mu) (htauL mu)
    let N := NT0142ActualJordanSemilinearBlocks.blockNilpotent T
      (algebraMap L C mu)
    let F : V →ₛₗ[(tau : C →+* C)] V :=
      { toFun := fun x => S ((((T.baseChange C : Module.End C (C ⊗[Qp] D)).restrict
          (Module.End.mapsTo_maxGenEigenspace_of_comm
            (f := T.baseChange C) (g := T.baseChange C) rfl
            (algebraMap L C mu))) ^ m) x)
        map_add' := by intros; simp
        map_smul' := by intros; simp }
    ∃ M : Submodule OC V,
      M.FG ∧ Submodule.span C (M : Set V) = ⊤ ∧
      (∀ x ∈ M, N x ∈ M) ∧ S '' (M : Set V) = (M : Set V) ∧
      ∀ n : ℕ, (⇑F)^[n] '' (M : Set V) =
        ((algebraMap L C mu) ^ (m * n) • ·) '' (M : Set V) := by
  dsimp only
  let muC : C := algebraMap L C mu
  let V := blockC (C := C) T mu
  let S := NT0142ActualJordanSemilinearBlocks.blockTwist tau htauQp T muC (htauL mu)
  let N := NT0142ActualJordanSemilinearBlocks.blockNilpotent T muC
  let e := NT0142BlockDescentEquivActual.blockDescentEquiv (C := C) T evs hsplit mu
  have htwist : ∀ (c : C) (x : blockL T mu),
      S (e (c ⊗ₜ[L] x)) = e (tau c ⊗ₜ[L] x) := by
    intro c x
    apply Subtype.ext
    exact NT0142BlockDescentEquivActual.blockDescentEquiv_coefficient_twist
      T evs hsplit mu tau
      (NT0142ActualJordanSemilinearBlocks.coefficientTwist tau htauQp)
      (coefficientTwist_cancelBaseChange tau htauQp htauL) c x
  obtain ⟨k, hk⟩ := NT0142ActualJordanSemilinearBlocks.blockNilpotent_isNilpotent T muC
  have hcomm : ∀ x : V, S (N x) = N (S x) := by
    intro x
    apply Subtype.ext
    change NT0142ActualJordanSemilinearBlocks.coefficientTwist tau htauQp
        (muC⁻¹ • (T.baseChange C - muC • 1) (x : C ⊗[Qp] D)) =
      muC⁻¹ • (T.baseChange C - muC • 1)
        (NT0142ActualJordanSemilinearBlocks.coefficientTwist tau htauQp x)
    rw [(NT0142ActualJordanSemilinearBlocks.coefficientTwist tau htauQp).map_smulₛₗ,
      map_inv₀]
    change (tau muC)⁻¹ • _ = _
    rw [show tau muC = muC from htauL mu]
    congr 1
    exact (NT0142ActualJordanSemilinearBlocks.pow_sub_coefficientTwist
      tau htauQp T muC (htauL mu) 1 x).symm
  obtain ⟨M, hMfg, hMspan, hNstable, hSM⟩ :=
    NT0142ActualStableBlockLattice.exists_stable_block_lattice_of_scalar_extension
      (R := OC) (F := L) (K := C) (W := blockL T mu) (V := V)
      tauOC tau htauOC S e htwist N k hk hcomm
  refine ⟨M, hMfg, hMspan, hNstable, hSM, ?_⟩
  intro n
  let U : Module.End C V := 1 + N
  have hTC (x : V) :
      ((T.baseChange C : Module.End C (C ⊗[Qp] D)).restrict
        (Module.End.mapsTo_maxGenEigenspace_of_comm
          (f := T.baseChange C) (g := T.baseChange C) rfl muC)) x = muC • U x := by
    symm
    exact NT0142ActualJordanSemilinearBlocks.actual_linear_block_formula T muC
      ((map_ne_zero (algebraMap L C)).2 hmu0) x
  have hUM : U '' (M : Set V) = (M : Set V) :=
    NT0142SemilinearBlockSlope.one_add_maps_stable_lattice_onto
      (K := C) (V := V) (R := OC) M N k hk hNstable
  have hUpowM : ∀ j : ℕ, (U ^ j) '' (M : Set V) = (M : Set V) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        ext y
        simp only [pow_succ', Module.End.mul_apply]
        rw [← Set.image_image, ih]
        exact Set.ext_iff.mp hUM y
  let A : Module.End C V :=
    (T.baseChange C).restrict
      (Module.End.mapsTo_maxGenEigenspace_of_comm
        (f := T.baseChange C) (g := T.baseChange C) rfl muC)
  have hApow (j : ℕ) (x : V) : (A ^ j) x = muC ^ j • (U ^ j) x := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, hTC,
          pow_succ, mul_smul, pow_succ', Module.End.mul_apply]
  let F : V →ₛₗ[(tau : C →+* C)] V :=
    { toFun := fun x => S ((A ^ m) x)
      map_add' := by intro x y; rw [map_add, map_add]
      map_smul' := by intro c x; rw [map_smul, S.map_smulₛₗ] }
  have hFM : F '' (M : Set V) = (muC ^ m • ·) '' (M : Set V) := by
    have hmuC : tau muC = muC := htauL mu
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [show F x = S ((A ^ m) x) from rfl, hApow]
      rw [S.map_smulₛₗ, map_pow]
      change tau muC ^ m • _ ∈ _
      rw [hmuC]
      refine ⟨S ((U ^ m) x), ?_, rfl⟩
      have hu : (U ^ m) x ∈ M := by
        have hu' : (U ^ m) x ∈ (U ^ m) '' (M : Set V) := ⟨x, hx, rfl⟩
        rwa [hUpowM m] at hu'
      have hs : S ((U ^ m) x) ∈ S '' (M : Set V) := ⟨_, hu, rfl⟩
      rwa [hSM] at hs
    · rintro ⟨y, hy, rfl⟩
      rw [← hSM] at hy
      obtain ⟨z, hz, hSz⟩ := hy
      rw [← hUpowM] at hz
      obtain ⟨x, hx, hUx⟩ := hz
      refine ⟨x, hx, ?_⟩
      rw [show F x = S ((A ^ m) x) from rfl, hApow, S.map_smulₛₗ,
        map_pow]
      change tau muC ^ m • _ = _
      rw [hmuC, hUx, hSz]
  have hfix : tau (muC ^ m) = muC ^ m := by rw [map_pow, htauL]
  have hgrowth := NT0142SemilinearBlockSlope.iterate_image_eq_smul_image
    (K := C) (V := V) (R := OC) tau F M (muC ^ m) hfix hFM n
  simpa [F, A, Nat.mul_comm, pow_mul] using hgrowth

end NT0142InstantiateActualBlockLatticePower

/- Proof material consolidated from .workspace/tmp/NT0142ProjectionUniformSandwichFinal.lean. -/
namespace NT0142ProjectionUniformSandwichFinal

set_option autoImplicit false
open scoped Classical

universe u v w

/-- A finite integral lattice can be cleared into any other lattice whose
field span contains it. -/
theorem finite_common_denominator
    {R : Type u} {K : Type v} {V : Type w}
    [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    (L M : Submodule R V) (hL : L.FG)
    (hspan : (L : Set V) ⊆ Submodule.span K (M : Set V)) :
    ∃ d : R, d ≠ 0 ∧ ∀ x ∈ L, algebraMap R K d • x ∈ M := by
  classical
  obtain ⟨t, ht⟩ := hL
  let S := nonZeroDivisors R
  haveI : IsLocalization S K := inferInstance
  haveI : IsLocalizedModule S (.id : V →ₗ[R] V) :=
    isLocalizedModule_id S V K
  have hgen : ∀ x ∈ t, ∃ d : R, d ≠ 0 ∧ algebraMap R K d • x ∈ M := by
    intro x hx
    have hxspan : x ∈ Submodule.span K (M : Set V) :=
      hspan (by rw [← ht]; exact Submodule.subset_span hx)
    have hxspan' : x ∈ Submodule.span K
        ((⇑(.id : V →ₗ[R] V)) '' (M : Set V)) := by
      simpa using hxspan
    rw [← Submodule.localized'_eq_span K S (.id : V →ₗ[R] V) M] at hxspan'
    obtain ⟨m, hm, den, hden⟩ := hxspan'
    refine ⟨den, mem_nonZeroDivisors_iff_ne_zero.mp den.property, ?_⟩
    rw [← hden]
    have hc := IsLocalizedModule.mk'_cancel' (.id : V →ₗ[R] V) m den
    simpa only [Submonoid.smul_def, algebraMap_smul, LinearMap.id_apply]
      using hc.symm ▸ hm
  let den : {x // x ∈ t} → R := fun x => (hgen x.1 x.2).choose
  have hden0 : ∀ x : {x // x ∈ t}, den x ≠ 0 :=
    fun x => (hgen x.1 x.2).choose_spec.1
  have hdmem : ∀ x : {x // x ∈ t}, algebraMap R K (den x) • x.1 ∈ M :=
    fun x => (hgen x.1 x.2).choose_spec.2
  let d : R := ∏ x, den x
  refine ⟨d, Finset.prod_ne_zero_iff.mpr (fun x _ => hden0 x), ?_⟩
  intro x hx
  rw [← ht] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      let xi : {y // y ∈ t} := ⟨x, hx⟩
      let rest : R := ∏ y ∈ Finset.univ.erase xi, den y
      have hd : d = rest * den xi := by
        rw [show d = ∏ y : {y // y ∈ t}, den y from rfl,
          ← Finset.prod_erase_mul _ _ (Finset.mem_univ xi)]
      rw [hd, map_mul, mul_smul, algebraMap_smul]
      exact M.smul_mem rest (hdmem xi)
  | zero => simp
  | add x y hx hy ihx ihy => simpa only [smul_add] using M.add_mem ihx ihy
  | smul r x hx ih =>
      simpa only [algebraMap_smul, smul_comm r d] using M.smul_mem r ih

/-- Over a DVR, a common denominator can be replaced by a power of any
uniformizer. -/
theorem finite_uniformizer_power
    {R : Type u} {K : Type v} {V : Type w}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    (L M : Submodule R V) (hL : L.FG)
    (hspan : (L : Set V) ⊆ Submodule.span K (M : Set V))
    (π : R) (hπ : Irreducible π) :
    ∃ e : ℕ, ∀ x ∈ L, π ^ e • x ∈ M := by
  obtain ⟨a, ha0, ha⟩ := finite_common_denominator L M hL hspan
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hπ
  refine ⟨e, ?_⟩
  intro x hx
  have hm := ha x hx
  rw [hu, map_mul, mul_smul, algebraMap_smul] at hm
  have hm' := M.smul_mem (↑(u⁻¹) : R) hm
  rw [← algebraMap_smul K (π ^ e) x]
  simpa [smul_smul] using hm'

/-- Two finite lattices with the same field span are bounded by one fixed
uniformizer power in both directions.  This is the uniform commensurability
needed before iterating the two exact growth laws. -/
theorem finite_lattices_uniform_sandwich
    {R : Type u} {K : Type v} {V : Type w}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    (L E : Submodule R V) (hL : L.FG) (hE : E.FG)
    (hspan : Submodule.span K (L : Set V) =
      Submodule.span K (E : Set V))
    (π : R) (hπ : Irreducible π) :
    ∃ c : ℕ,
      (∀ x ∈ L, π ^ c • x ∈ E) ∧
      (∀ x ∈ E, π ^ c • x ∈ L) := by
  obtain ⟨a, ha⟩ := finite_uniformizer_power L E hL
    (fun x hx => hspan ▸ Submodule.subset_span hx) π hπ
  obtain ⟨b, hb⟩ := finite_uniformizer_power E L hE
    (fun x hx => hspan.symm ▸ Submodule.subset_span hx) π hπ
  refine ⟨max a b, ?_, ?_⟩
  · intro x hx
    have hle : a ≤ max a b := le_max_left _ _
    rw [show π ^ max a b = π ^ (max a b - a) * π ^ a by
      rw [← pow_add, Nat.sub_add_cancel hle], mul_smul]
    exact E.smul_mem _ (ha x hx)
  · intro x hx
    have hle : b ≤ max a b := le_max_right _ _
    rw [show π ^ max a b = π ^ (max a b - b) * π ^ b by
      rw [← pow_add, Nat.sub_add_cancel hle], mul_smul]
    exact L.smul_mem _ (hb x hx)

section Projection

variable {R : Type u} {K : Type v} {V : Type w}
variable [CommRing R] [Field K] [Algebra R K]
variable [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- The image of a finite lattice under a field-linear projection is finite as
an integral module. -/
theorem projection_lattice_fg
    (P : Module.End K V) (L : Submodule R V) (hL : L.FG) :
    (Submodule.map (P.restrictScalars R) L).FG := by
  exact hL.map (P.restrictScalars R)

/-- If `L` spans the ambient field vector space, its image under a projection
spans the projection range. -/
theorem span_projection_lattice
    (P : Module.End K V) (L : Submodule R V)
    (hLspan : Submodule.span K (L : Set V) = ⊤) :
    Submodule.span K
        (Submodule.map (P.restrictScalars R) L : Set V) =
      LinearMap.range P := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro y ⟨x, hx, rfl⟩
    exact ⟨x, rfl⟩
  · rintro y ⟨x, rfl⟩
    have hx : x ∈ Submodule.span K (L : Set V) := by rw [hLspan]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
        apply Submodule.subset_span
        show P x ∈ Submodule.map (P.restrictScalars R) L
        exact ⟨x, hx, rfl⟩
    | zero => simp
    | add x y hx hy ihx ihy => simpa using
        (Submodule.span K (Submodule.map (P.restrictScalars R) L : Set V)).add_mem ihx ihy
    | smul c x hx ihx => simpa using
        (Submodule.span K (Submodule.map (P.restrictScalars R) L : Set V)).smul_mem c ihx

/-- Final projection form: the actual projected source lattice and any finite
full lattice in the generalized eigenblock have a uniform two-sided bound. -/
theorem projection_uniform_sandwich
    [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]
    (P : Module.End K V) (L E : Submodule R V)
    (hLfg : L.FG) (hLspan : Submodule.span K (L : Set V) = ⊤)
    (hEfg : E.FG)
    (hEspan : Submodule.span K (E : Set V) = LinearMap.range P)
    (π : R) (hπ : Irreducible π) :
    let LI := Submodule.map (P.restrictScalars R) L
    ∃ c : ℕ,
      (∀ x ∈ LI, π ^ c • x ∈ E) ∧
      (∀ x ∈ E, π ^ c • x ∈ LI) := by
  dsimp
  apply finite_lattices_uniform_sandwich (R := R) (K := K) (V := V)
    (Submodule.map (P.restrictScalars R) L) E
    (projection_lattice_fg P L hLfg) hEfg (π := π)
  · rw [span_projection_lattice P L hLspan, hEspan]
  · exact hπ

end Projection

end NT0142ProjectionUniformSandwichFinal

/- Proof material consolidated from .workspace/tmp/NT0142ProjectedImageLatticeSaturationValuation.lean. -/
namespace NT0142ProjectedImageLatticeSaturationValuation

set_option autoImplicit false
open scoped Classical

universe u v w

variable {R : Type u} {K : Type v} {V : Type w}
variable [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- The part of an integral lattice lying in a field subspace.  This is the
correct target lattice when the projected source spans only a proper subspace
of a generalized eigenblock. -/
def saturationLattice (M : Submodule R V) (W : Submodule K V) : Submodule R V :=
  M ⊓ W.restrictScalars R

/-- Intersecting a finite lattice with a field subspace remains finite over a
DVR. -/
theorem saturationLattice_fg (M : Submodule R V) (W : Submodule K V)
    (hMfg : M.FG) : (saturationLattice M W).FG := by
  exact hMfg.of_le inf_le_left

/-- The intersection of a full lattice with any field subspace spans that
subspace.  Denominator clearing is done one vector at a time; no complement
or integral projection is required. -/
theorem span_saturationLattice (M : Submodule R V) (W : Submodule K V)
    (hMspan : Submodule.span K (M : Set V) = ⊤) :
    Submodule.span K (saturationLattice M W : Set V) = W := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    exact hx.2
  · intro x hxW
    let Lx : Submodule R V := Submodule.span R {x}
    have hLxfg : Lx.FG := Submodule.fg_span (Set.finite_singleton x)
    have hLxspan : (Lx : Set V) ⊆ Submodule.span K (M : Set V) := by
      intro y hy
      rw [hMspan]
      trivial
    obtain ⟨d, hd0, hd⟩ :=
      NT0142ProjectionUniformSandwichFinal.finite_common_denominator
        Lx M hLxfg hLxspan
    have hxLx : x ∈ Lx := Submodule.subset_span (Set.mem_singleton x)
    have hdxM : algebraMap R K d • x ∈ M := hd x hxLx
    have hdxW : algebraMap R K d • x ∈ W := W.smul_mem _ hxW
    have hdx : algebraMap R K d • x ∈ saturationLattice M W := ⟨hdxM, hdxW⟩
    have hdK0 : algebraMap R K d ≠ 0 := by
      simpa using (IsFractionRing.injective R K).ne hd0
    have hm := (Submodule.span K (saturationLattice M W : Set V)).smul_mem
      (algebraMap R K d)⁻¹ (Submodule.subset_span hdx)
    rw [smul_smul, inv_mul_cancel₀ hdK0, one_smul] at hm
    exact hm

/-- An exact scalar growth law on an ambient lattice restricts to its
saturation in any subspace preserved by the operator in both directions. -/
theorem image_saturationLattice_eq
    (f : V → V) (a : K) (ha : a ≠ 0)
    (M : Submodule R V) (W : Submodule K V)
    (hM : f '' (M : Set V) = (a • ·) '' (M : Set V))
    (hW : ∀ x : V, f x ∈ W ↔ x ∈ W) :
    f '' (saturationLattice M W : Set V) =
      (a • ·) '' (saturationLattice M W : Set V) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hfx : f x ∈ f '' (M : Set V) := ⟨x, hx.1, rfl⟩
    rw [hM] at hfx
    obtain ⟨z, hzM, hz⟩ := hfx
    refine ⟨z, ⟨hzM, ?_⟩, hz⟩
    have hfxW : f x ∈ W := (hW x).2 hx.2
    rw [← hz] at hfxW
    have hm := W.smul_mem a⁻¹ hfxW
    rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at hm
  · rintro ⟨z, hz, rfl⟩
    have haz : a • z ∈ (a • ·) '' (M : Set V) := ⟨z, hz.1, rfl⟩
    rw [← hM] at haz
    obtain ⟨x, hxM, hfx⟩ := haz
    refine ⟨x, ⟨hxM, ?_⟩, hfx⟩
    apply (hW x).1
    rw [hfx]
    exact W.smul_mem a hz.2

/-- The actual projected source lattice is uniformly commensurable with the
saturation of the ambient stable block lattice inside its field span.  This
is the lattice comparison needed before taking valuation growth rates. -/
theorem projected_lattice_saturation_uniform_sandwich
    (LI M : Submodule R V) (W : Submodule K V)
    (hLIfg : LI.FG) (hLIspan : Submodule.span K (LI : Set V) = W)
    (hMfg : M.FG) (hMspan : Submodule.span K (M : Set V) = ⊤)
    (π : R) (hπ : Irreducible π) :
    ∃ c : ℕ,
      (∀ x ∈ LI, π ^ c • x ∈ saturationLattice M W) ∧
      (∀ x ∈ saturationLattice M W, π ^ c • x ∈ LI) := by
  apply NT0142ProjectionUniformSandwichFinal.finite_lattices_uniform_sandwich
    LI (saturationLattice M W) hLIfg (saturationLattice_fg M W hMfg)
    (hLIspan.trans (span_saturationLattice M W hMspan).symm) π hπ

end NT0142ProjectedImageLatticeSaturationValuation

/- Proof material consolidated from .workspace/tmp/NT0142CompareIterateSandwichFullRank.lean. -/
namespace NT0142CompareIterateSandwichFullRank

set_option autoImplicit false
open scoped Classical

universe u v w

variable {R : Type u} [CommRing R]
variable {K : Type v} [Field K] [Algebra R K]
variable {V : Type w} [AddCommGroup V] [Module K V] [Module R V]
variable [IsScalarTower R K V]

/-- The minimum of a scalar homothety of a lattice is the minimum of the
lattice translated by the valuation of the scalar.  This formulation takes
the attained minimum as input, so it can be used with any construction of a
vector valuation. -/
theorem scalar_span_minimum_of_minimum
    (ord : K → ℤ) (val : V → ℤ)
    (hval_add : ∀ x y : V, x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
      min (val x) (val y) ≤ val (x + y))
    (hval_smul : ∀ (a : K) (x : V), a ≠ 0 → x ≠ 0 →
      val (a • x) = ord a + val x)
    (hint_nonneg : ∀ r : R, r ≠ 0 → 0 ≤ ord (algebraMap R K r))
    (halg_inj : Function.Injective (algebraMap R K))
    (L : Submodule R V) (B : ℤ)
    (hmin : (∃ x ∈ L, x ≠ 0 ∧ val x = B) ∧
      ∀ x ∈ L, x ≠ 0 → B ≤ val x)
    (a : K) (ha : a ≠ 0) :
    let A := Submodule.span R ((a • ·) '' (L : Set V))
    (∃ x ∈ A, x ≠ 0 ∧ val x = ord a + B) ∧
      ∀ x ∈ A, x ≠ 0 → ord a + B ≤ val x := by
  dsimp
  obtain ⟨x0, hx0L, hx00, hx0v⟩ := hmin.1
  constructor
  · refine ⟨a • x0, Submodule.subset_span ⟨x0, hx0L, rfl⟩,
      smul_ne_zero ha hx00, ?_⟩
    rw [hval_smul a x0 ha hx00, hx0v]
  · intro y hy hy0
    refine (Submodule.span_induction
      (p := fun z _ => z = 0 ∨ ord a + B ≤ val z) ?_ ?_ ?_ ?_ hy).resolve_left hy0
    · rintro z ⟨x, hxL, rfl⟩
      by_cases hx0 : x = 0
      · subst x; simp
      right
      rw [hval_smul a x ha hx0]
      simpa [add_comm] using add_le_add_left (hmin.2 x hxL hx0) (ord a)
    · exact Or.inl rfl
    · intro x y _ _ ihx ihy
      by_cases hx0 : x = 0
      · subst x; simpa using ihy
      by_cases hy0 : y = 0
      · subst y; simpa using ihx
      by_cases hxy0 : x + y = 0
      · exact Or.inl hxy0
      · exact Or.inr (le_trans (le_min (ihx.resolve_left hx0)
          (ihy.resolve_left hy0)) (hval_add x y hx0 hy0 hxy0))
    · intro r x _ ih
      by_cases hr0 : r = 0
      · subst r; simp
      by_cases hx0 : x = 0
      · subst x; simp
      right
      rw [show r • x = algebraMap R K r • x by
        exact (IsScalarTower.algebraMap_smul K r x).symm,
        hval_smul _ _ (by simpa using halg_inj.ne hr0) hx0]
      exact le_trans (ih.resolve_left hx0)
        (le_add_of_nonneg_left (hint_nonneg r hr0))

/-- Applying an additive operator iterate to a denominator inclusion gives
the corresponding inclusion between the two iterate spans.  The scalar
`dn` is the image of the original denominator under the scalar twist of the
iterate. -/
theorem iterate_span_sandwich
    (f : V →+ V) (L E : Submodule R V) (d dn : K) (n : ℕ)
    (hLE : ∀ x ∈ L, d • x ∈ E)
    (htwist : ∀ x : V, dn • ((⇑f)^[n] x) = (⇑f)^[n] (d • x)) :
    ∀ x ∈ Submodule.span R (((⇑f)^[n]) '' (L : Set V)),
      dn • x ∈ Submodule.span R (((⇑f)^[n]) '' (E : Set V)) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      rw [htwist]
      exact Submodule.subset_span ⟨d • y, hLE y hy, rfl⟩
  | zero => simp
  | add x y _ _ ihx ihy => simpa [smul_add] using
      (Submodule.span R (((⇑f)^[n]) '' (E : Set V))).add_mem ihx ihy
  | smul r x _ ih =>
      rw [smul_comm dn r]
      exact (Submodule.span R (((⇑f)^[n]) '' (E : Set V))).smul_mem r ih

/-- Compare two exact iterate-growth laws through a uniformly bounded
sandwich.  The multipliers `dLE n` and `dEL n` allow the bounded denominator
to be twisted by a semilinear iterate: only their (constant) valuations
matter.

This is the missing comparison step for projected source lattices.  It does
not require the projected source lattice to equal the chosen stable lattice
in the generalized eigenblock; uniform commensurability and full rank suffice. -/
theorem growth_rates_eq_of_iterate_sandwich
    (ord : K → ℤ) (val : V → ℤ)
    (hval_add : ∀ x y : V, x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
      min (val x) (val y) ≤ val (x + y))
    (hval_smul : ∀ (a : K) (x : V), a ≠ 0 → x ≠ 0 →
      val (a • x) = ord a + val x)
    (hint_nonneg : ∀ r : R, r ≠ 0 → 0 ≤ ord (algebraMap R K r))
    (halg_inj : Function.Injective (algebraMap R K))
    (L E : Submodule R V) (BL BE : ℤ)
    (hLmin : (∃ x ∈ L, x ≠ 0 ∧ val x = BL) ∧
      ∀ x ∈ L, x ≠ 0 → BL ≤ val x)
    (hEmin : (∃ x ∈ E, x ≠ 0 ∧ val x = BE) ∧
      ∀ x ∈ E, x ≠ 0 → BE ≤ val x)
    (a b dLE dEL : ℕ → K)
    (A B : ℤ) (r s : ℕ) (hr : r ≠ 0) (hs : s ≠ 0) (C : ℤ)
    (ha0 : ∀ n, a n ≠ 0) (hb0 : ∀ n, b n ≠ 0)
    (hdLE0 : ∀ n, dLE n ≠ 0) (hdEL0 : ∀ n, dEL n ≠ 0)
    (haord : ∀ n, ord (a n) = (n : ℤ) * (s : ℤ) * A)
    (hbord : ∀ n, ord (b n) = (n : ℤ) * (r : ℤ) * B)
    (hdLEord : ∀ n, ord (dLE n) = C)
    (hdELord : ∀ n, ord (dEL n) = C)
    (hLE : ∀ n x,
      x ∈ Submodule.span R ((a n • ·) '' (L : Set V)) →
      dLE n • x ∈ Submodule.span R ((b n • ·) '' (E : Set V)))
    (hEL : ∀ n x,
      x ∈ Submodule.span R ((b n • ·) '' (E : Set V)) →
      dEL n • x ∈ Submodule.span R ((a n • ·) '' (L : Set V))) :
    (A : ℚ) / r = (B : ℚ) / s := by
  have hAmin (n : ℕ) := scalar_span_minimum_of_minimum ord val hval_add
    hval_smul hint_nonneg halg_inj L BL hLmin (a n) (ha0 n)
  have hBmin (n : ℕ) := scalar_span_minimum_of_minimum ord val hval_add
    hval_smul hint_nonneg halg_inj E BE hEmin (b n) (hb0 n)
  have hba : ∀ n : ℕ,
      (n : ℤ) * (r : ℤ) * B ≤ (n : ℤ) * (s : ℤ) * A + (C + BL - BE) := by
    intro n
    obtain ⟨x, hx, hx0, hxv⟩ := (hAmin n).1
    have hdx0 : dLE n • x ≠ 0 := smul_ne_zero (hdLE0 n) hx0
    have hlower := (hBmin n).2 (dLE n • x) (hLE n x hx) hdx0
    rw [hval_smul (dLE n) x (hdLE0 n) hx0, hdLEord n, hxv,
      haord n, hbord n] at hlower
    omega
  have hab : ∀ n : ℕ,
      (n : ℤ) * (s : ℤ) * A ≤ (n : ℤ) * (r : ℤ) * B + (C + BE - BL) := by
    intro n
    obtain ⟨x, hx, hx0, hxv⟩ := (hBmin n).1
    have hdx0 : dEL n • x ≠ 0 := smul_ne_zero (hdEL0 n) hx0
    have hlower := (hAmin n).2 (dEL n • x) (hEL n x hx) hdx0
    rw [hval_smul (dEL n) x (hdEL0 n) hx0, hdELord n, hxv,
      haord n, hbord n] at hlower
    omega
  let C' : ℤ := max (C + BE - BL) (C + BL - BE)
  have hC' : 0 ≤ C' := by
    have h0a := hab 0
    have h0b := hba 0
    dsimp [C']
    omega
  have hab' : ∀ n : ℕ,
      (n : ℤ) * (s : ℤ) * A ≤ (n : ℤ) * (r : ℤ) * B + C' := by
    intro n
    have hm : C + BE - BL ≤ C' := le_max_left _ _
    have hn := hab n
    omega
  have hba' : ∀ n : ℕ,
      (n : ℤ) * (r : ℤ) * B ≤ (n : ℤ) * (s : ℤ) * A + C' := by
    intro n
    have hm : C + BL - BE ≤ C' := le_max_right _ _
    have hn := hba n
    omega
  have hle : (s : ℤ) * A ≤ (r : ℤ) * B := by
    by_contra h
    have hpos : 0 < (s : ℤ) * A - (r : ℤ) * B := sub_pos.mpr (lt_of_not_ge h)
    let n : ℕ := C'.natAbs + 1
    have hnC : C' < (n : ℤ) := by
      dsimp [n]
      have ht : C' ≤ (C'.natAbs : ℤ) := Int.le_natAbs
      omega
    have hi := hab' n
    have hn0 : (0 : ℤ) ≤ n := by positivity
    nlinarith
  have hge : (r : ℤ) * B ≤ (s : ℤ) * A := by
    by_contra h
    have hpos : 0 < (r : ℤ) * B - (s : ℤ) * A := sub_pos.mpr (lt_of_not_ge h)
    let n : ℕ := C'.natAbs + 1
    have hnC : C' < (n : ℤ) := by
      dsimp [n]
      have ht : C' ≤ (C'.natAbs : ℤ) := Int.le_natAbs
      omega
    have hi := hba' n
    have hn0 : (0 : ℤ) ≤ n := by positivity
    nlinarith
  have heq : (s : ℤ) * A = (r : ℤ) * B := le_antisymm hle hge
  have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast hr
  have hsq : (s : ℚ) ≠ 0 := by exact_mod_cast hs
  field_simp
  exact_mod_cast (show A * (s : ℤ) = (r : ℤ) * B by simpa [mul_comm] using heq)

/-- Full comparison theorem starting from one uniform lattice sandwich.
The exact growth laws identify the two iterate spans with scalar homotheties;
`htwistLE` and `htwistEL` record how the fixed denominator is transformed by
the semilinear iterate. -/
theorem growth_rates_eq_of_full_rank_sandwich
    (ord : K → ℤ) (val : V → ℤ)
    (hval_add : ∀ x y : V, x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
      min (val x) (val y) ≤ val (x + y))
    (hval_smul : ∀ (a : K) (x : V), a ≠ 0 → x ≠ 0 →
      val (a • x) = ord a + val x)
    (hint_nonneg : ∀ r : R, r ≠ 0 → 0 ≤ ord (algebraMap R K r))
    (halg_inj : Function.Injective (algebraMap R K))
    (f : V →+ V) (L E : Submodule R V) (BL BE : ℤ)
    (hLmin : (∃ x ∈ L, x ≠ 0 ∧ val x = BL) ∧
      ∀ x ∈ L, x ≠ 0 → BL ≤ val x)
    (hEmin : (∃ x ∈ E, x ≠ 0 ∧ val x = BE) ∧
      ∀ x ∈ E, x ≠ 0 → BE ≤ val x)
    (d : K)
    (hsandLE : ∀ x ∈ L, d • x ∈ E)
    (hsandEL : ∀ x ∈ E, d • x ∈ L)
    (a b dLE dEL : ℕ → K)
    (A B : ℤ) (r s : ℕ) (hr : r ≠ 0) (hs : s ≠ 0) (C : ℤ)
    (ha0 : ∀ n, a n ≠ 0) (hb0 : ∀ n, b n ≠ 0)
    (hdLE0 : ∀ n, dLE n ≠ 0) (hdEL0 : ∀ n, dEL n ≠ 0)
    (haord : ∀ n, ord (a n) = (n : ℤ) * (s : ℤ) * A)
    (hbord : ∀ n, ord (b n) = (n : ℤ) * (r : ℤ) * B)
    (hdLEord : ∀ n, ord (dLE n) = C)
    (hdELord : ∀ n, ord (dEL n) = C)
    (htwistLE : ∀ n x, dLE n • ((⇑f)^[n] x) = (⇑f)^[n] (d • x))
    (htwistEL : ∀ n x, dEL n • ((⇑f)^[n] x) = (⇑f)^[n] (d • x))
    (hLgrowth : ∀ n,
      Submodule.span R (((⇑f)^[n]) '' (L : Set V)) =
        Submodule.span R ((a n • ·) '' (L : Set V)))
    (hEgrowth : ∀ n,
      Submodule.span R (((⇑f)^[n]) '' (E : Set V)) =
        Submodule.span R ((b n • ·) '' (E : Set V))) :
    (A : ℚ) / r = (B : ℚ) / s := by
  apply growth_rates_eq_of_iterate_sandwich ord val hval_add hval_smul
    hint_nonneg halg_inj L E BL BE hLmin hEmin a b dLE dEL A B r s hr hs C
    ha0 hb0 hdLE0 hdEL0 haord hbord hdLEord hdELord
  · intro n x hx
    apply (hEgrowth n) ▸ iterate_span_sandwich f L E d (dLE n) n hsandLE
      (htwistLE n) x ((hLgrowth n).symm ▸ hx)
  · intro n x hx
    apply (hLgrowth n) ▸ iterate_span_sandwich f E L d (dEL n) n hsandEL
      (htwistEL n) x ((hEgrowth n).symm ▸ hx)

end NT0142CompareIterateSandwichFullRank

/- Proof material consolidated from .workspace/tmp/NT0142SlopeLatticeUniquenessActual.lean. -/
namespace NT0142SlopeLatticeUniquenessActual

set_option autoImplicit false
open scoped Classical

universe u v w

section Minimum

variable {R : Type u} [CommRing R]
variable {K : Type v} [Field K] [Algebra R K]
variable {V : Type w} [AddCommGroup V] [Module K V] [Module R V]
variable [IsScalarTower R K V]

/-- A finitely generated nonzero lattice has a vector of minimum valuation.

This deliberately uses only the three properties needed in the slope argument:
the ultrametric inequality, nonnegative valuation of integral scalars, and
compatibility with scalar multiplication.  Thus it applies to the minimum of
the coordinate valuations in any chosen basis. -/
theorem fg_lattice_has_minimum
    (ord : K → ℤ) (val : V → ℤ)
    (hval_add : ∀ x y : V, x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
      min (val x) (val y) ≤ val (x + y))
    (hval_smul : ∀ (a : K) (x : V), a ≠ 0 → x ≠ 0 →
      val (a • x) = ord a + val x)
    (hint_nonneg : ∀ r : R, r ≠ 0 → 0 ≤ ord (algebraMap R K r))
    (halg_inj : Function.Injective (algebraMap R K))
    (L : Submodule R V) (hLfg : L.FG) (hL0 : L ≠ ⊥) :
    ∃ B : ℤ, (∃ x ∈ L, x ≠ 0 ∧ val x = B) ∧
      ∀ x ∈ L, x ≠ 0 → B ≤ val x := by
  obtain ⟨S0, hS0fin, hS0span⟩ := Submodule.fg_def.mp hLfg
  let S : Set V := {x ∈ S0 | x ≠ 0}
  have hSfin : S.Finite := hS0fin.subset (fun _ hx => hx.1)
  have hSspan : Submodule.span R S = L := by
    rw [← hS0span]
    apply le_antisymm
    · exact Submodule.span_mono (fun _ hx => hx.1)
    · rw [Submodule.span_le]
      intro x hx
      by_cases hx0 : x = 0
      · subst x
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨hx, hx0⟩
  have hSne : S.Nonempty := by
    by_contra h
    have hSempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [hSempty, Submodule.span_empty] at hSspan
    exact hL0 hSspan.symm
  have hvalsne : (hSfin.image val).toFinset.Nonempty :=
    (Set.Finite.toFinset_nonempty (hSfin.image val)).mpr
      (Set.image_nonempty.mpr hSne)
  let B : ℤ := (hSfin.image val).toFinset.inf' hvalsne id
  obtain ⟨b, hb, hbB⟩ := Finset.exists_mem_eq_inf' hvalsne id
  have hbimg : b ∈ val '' S :=
    (Set.Finite.mem_toFinset (hSfin.image val)).mp hb
  obtain ⟨y, hyS, hyval⟩ := hbimg
  refine ⟨B, ⟨y, hSspan ▸ Submodule.subset_span hyS, hyS.2, ?_⟩, ?_⟩
  · exact hyval.trans hbB.symm
  · intro x hx hx0
    rw [← hSspan] at hx
    refine (Submodule.span_induction
      (p := fun z _ => z = 0 ∨ B ≤ val z) ?_ ?_ ?_ ?_ hx).resolve_left hx0
    · intro z hz
      right
      have hzmem : val z ∈ val '' S := ⟨z, hz, rfl⟩
      exact Finset.inf'_le id
        ((Set.Finite.mem_toFinset (hSfin.image val)).mpr hzmem)
    · exact Or.inl rfl
    · intro x y _ _ ihx ihy
      by_cases hx0 : x = 0
      · subst x
        simpa using ihy
      by_cases hy0 : y = 0
      · subst y
        simpa using ihx
      by_cases hxy0 : x + y = 0
      · exact Or.inl hxy0
      · exact Or.inr (le_trans (le_min (ihx.resolve_left hx0)
          (ihy.resolve_left hy0)) (hval_add x y hx0 hy0 hxy0))
    · intro r x _ ih
      by_cases hr0 : r = 0
      · subst r
        simp
      by_cases hx0 : x = 0
      · subst x
        simp
      right
      rw [show r • x = algebraMap R K r • x by
        exact (IsScalarTower.algebraMap_smul K r x).symm,
        hval_smul _ _ ((by simpa using halg_inj.ne hr0)) hx0]
      exact le_trans (ih.resolve_left hx0)
        (le_add_of_nonneg_left (hint_nonneg r hr0))

/-- Scaling every generator of a nonzero finite lattice shifts its minimum
by exactly the scalar valuation. -/
theorem scalar_span_minimum
    (ord : K → ℤ) (val : V → ℤ)
    (hval_add : ∀ x y : V, x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
      min (val x) (val y) ≤ val (x + y))
    (hval_smul : ∀ (a : K) (x : V), a ≠ 0 → x ≠ 0 →
      val (a • x) = ord a + val x)
    (hint_nonneg : ∀ r : R, r ≠ 0 → 0 ≤ ord (algebraMap R K r))
    (halg_inj : Function.Injective (algebraMap R K))
    (L : Submodule R V) (B : ℤ)
    (hmin : (∃ x ∈ L, x ≠ 0 ∧ val x = B) ∧
      ∀ x ∈ L, x ≠ 0 → B ≤ val x)
    (a : K) (ha : a ≠ 0) :
    let A := Submodule.span R ((a • ·) '' (L : Set V))
    (∃ x ∈ A, x ≠ 0 ∧ val x = ord a + B) ∧
      ∀ x ∈ A, x ≠ 0 → ord a + B ≤ val x := by
  dsimp
  obtain ⟨x0, hx0L, hx00, hx0v⟩ := hmin.1
  constructor
  · refine ⟨a • x0, Submodule.subset_span ⟨x0, hx0L, rfl⟩,
      smul_ne_zero ha hx00, ?_⟩
    rw [hval_smul a x0 ha hx00, hx0v]
  · intro y hy hy0
    refine (Submodule.span_induction
      (p := fun z _ => z = 0 ∨ ord a + B ≤ val z) ?_ ?_ ?_ ?_ hy).resolve_left hy0
    · rintro z ⟨x, hxL, rfl⟩
      by_cases hx0 : x = 0
      · subst x; simp
      right
      rw [hval_smul a x ha hx0]
      simpa [add_comm] using add_le_add_left (hmin.2 x hxL hx0) (ord a)
    · exact Or.inl rfl
    · intro x y _ _ ihx ihy
      by_cases hx0 : x = 0
      · subst x; simpa using ihy
      by_cases hy0 : y = 0
      · subst y; simpa using ihx
      by_cases hxy0 : x + y = 0
      · exact Or.inl hxy0
      · exact Or.inr (le_trans (le_min (ihx.resolve_left hx0)
          (ihy.resolve_left hy0)) (hval_add x y hx0 hy0 hxy0))
    · intro r x _ ih
      by_cases hr0 : r = 0
      · subst r; simp
      by_cases hx0 : x = 0
      · subst x; simp
      right
      rw [show r • x = algebraMap R K r • x by
        exact (IsScalarTower.algebraMap_smul K r x).symm,
        hval_smul _ _ (by simpa using halg_inj.ne hr0) hx0]
      exact le_trans (ih.resolve_left hx0)
        (le_add_of_nonneg_left (hint_nonneg r hr0))

/-- Two nonzero scalar dilations of the same finite lattice can be equal only
when the scalars have equal valuation. -/
theorem ord_eq_of_scalar_spans_eq
    (ord : K → ℤ) (val : V → ℤ)
    (hval_add : ∀ x y : V, x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
      min (val x) (val y) ≤ val (x + y))
    (hval_smul : ∀ (a : K) (x : V), a ≠ 0 → x ≠ 0 →
      val (a • x) = ord a + val x)
    (hint_nonneg : ∀ r : R, r ≠ 0 → 0 ≤ ord (algebraMap R K r))
    (halg_inj : Function.Injective (algebraMap R K))
    (L : Submodule R V) (hLfg : L.FG) (hL0 : L ≠ ⊥)
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (heq : Submodule.span R ((a • ·) '' (L : Set V)) =
      Submodule.span R ((b • ·) '' (L : Set V))) :
    ord a = ord b := by
  obtain ⟨B, hmin⟩ := fg_lattice_has_minimum ord val hval_add hval_smul
    hint_nonneg halg_inj L hLfg hL0
  have hma := scalar_span_minimum ord val hval_add hval_smul hint_nonneg
    halg_inj L B hmin a ha
  have hmb := scalar_span_minimum ord val hval_add hval_smul hint_nonneg
    halg_inj L B hmin b hb
  obtain ⟨xa, hxa, hxa0, hxav⟩ := hma.1
  obtain ⟨xb, hxb, hxb0, hxbv⟩ := hmb.1
  have hab : ord b + B ≤ ord a + B := by
    rw [← hxav]
    exact hmb.2 xa (heq ▸ hxa) hxa0
  have hba : ord a + B ≤ ord b + B := by
    rw [← hxbv]
    exact hma.2 xb (heq.symm ▸ hxb) hxb0
  omega

end Minimum

section ArithmeticUniqueness

/-- If two exact lattice growth laws can be compared with a uniform bounded
shift in both directions, their integral growth rates agree.  This is the
Archimedean final step of the DVR lattice sandwich argument. -/
theorem growth_rates_eq_of_uniform_sandwich
    (a b : ℤ) (r s : ℕ) (hr : r ≠ 0) (hs : s ≠ 0)
    (C : ℤ)
    (hab : ∀ n : ℕ, (n : ℤ) * (s : ℤ) * a ≤ (n : ℤ) * (r : ℤ) * b + C)
    (hba : ∀ n : ℕ, (n : ℤ) * (r : ℤ) * b ≤ (n : ℤ) * (s : ℤ) * a + C) :
    (a : ℚ) / r = (b : ℚ) / s := by
  have hC : 0 ≤ C := by
    have := hab 0
    norm_num at this ⊢
    exact this
  have hle : (s : ℤ) * a ≤ (r : ℤ) * b := by
    by_contra h
    have hpos : 0 < (s : ℤ) * a - (r : ℤ) * b := sub_pos.mpr (lt_of_not_ge h)
    let n : ℕ := C.natAbs + 1
    have hnC : C < (n : ℤ) := by
      dsimp [n]
      have ht : C ≤ (C.natAbs : ℤ) := Int.le_natAbs
      omega
    have hi := hab n
    have hn0 : (0 : ℤ) ≤ n := by positivity
    nlinarith
  have hge : (r : ℤ) * b ≤ (s : ℤ) * a := by
    by_contra h
    have hpos : 0 < (r : ℤ) * b - (s : ℤ) * a := sub_pos.mpr (lt_of_not_ge h)
    let n : ℕ := C.natAbs + 1
    have hnC : C < (n : ℤ) := by
      dsimp [n]
      have ht : C ≤ (C.natAbs : ℤ) := Int.le_natAbs
      omega
    have hi := hba n
    have hn0 : (0 : ℤ) ≤ n := by positivity
    nlinarith
  have heq : (s : ℤ) * a = (r : ℤ) * b := le_antisymm hle hge
  have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast hr
  have hsq : (s : ℚ) ≠ 0 := by exact_mod_cast hs
  field_simp
  have heq' : a * (s : ℤ) = (r : ℤ) * b := by
    simpa [mul_comm] using heq
  exact_mod_cast heq' 

/-- Rational-slope spelling of `growth_rates_eq_of_uniform_sandwich`.  This is
the form used directly for two `SlopeRealization` pieces. -/
theorem rational_slopes_eq_of_uniform_sandwich
    (α β : ℚ) (C : ℤ)
    (hab : ∀ n : ℕ,
      (n : ℤ) * (β.den : ℤ) * α.num ≤
        (n : ℤ) * (α.den : ℤ) * β.num + C)
    (hba : ∀ n : ℕ,
      (n : ℤ) * (α.den : ℤ) * β.num ≤
        (n : ℤ) * (β.den : ℤ) * α.num + C) :
    α = β := by
  have h := growth_rates_eq_of_uniform_sandwich
    α.num β.num α.den β.den α.den_nz β.den_nz C hab hba
  rw [Rat.num_div_den, Rat.num_div_den] at h
  exact h

end ArithmeticUniqueness

end NT0142SlopeLatticeUniquenessActual

/- Proof material consolidated from .workspace/tmp/NT0142SaturatedLatticeValuationComparisonFinal.lean. -/
namespace NT0142ActualProjectedGrowthWithSaturationFinish

set_option autoImplicit false
open scoped Classical

universe u v w

variable {R : Type u} {K : Type v} {V : Type w}
variable [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- The source growth equation passes through any canonical coordinate
projection commuting with the powered Frobenius. The projected lattice is
defined by its actual integral image. -/
theorem projected_growth_of_source_growth
    (tau : K ≃+* K) (F : V →ₛₗ[(tau : K →+* K)] V)
    (P : Module.End K V) (hcomm : ∀ x, P (F x) = F (P x))
    (L LI : Submodule R V)
    (hLI : (LI : Set V) = P '' (L : Set V))
    (a : K)
    (hsource : Submodule.span R (F '' (L : Set V)) =
      Submodule.span R ((a • ·) '' (L : Set V))) :
    Submodule.span R (F '' (LI : Set V)) =
      Submodule.span R ((a • ·) '' (LI : Set V)) := by
  let PR : V →ₗ[R] V := P.restrictScalars R
  have h := congrArg (Submodule.map PR) hsource
  simp only [Submodule.map_span] at h
  have hleft : PR '' (F '' (L : Set V)) = F '' (LI : Set V) := by
    rw [hLI]
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨P x, ⟨x, hx, rfl⟩, (hcomm x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨F x, ⟨x, hx, rfl⟩, hcomm x⟩
  have hright : PR '' ((a • ·) '' (L : Set V)) =
      (a • ·) '' (LI : Set V) := by
    rw [hLI]
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨P x, ⟨x, hx, rfl⟩, (map_smul P a x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨a • x, ⟨x, hx, rfl⟩, map_smul P a x⟩
  rwa [hleft, hright] at h

/-- A semilinear bijection preserves the field span of a lattice whenever its
image spans the same field space. This gives invariance in both directions. -/
theorem span_invariant_of_span_image_eq
    (tau : K ≃+* K) (F : V →ₛₗ[(tau : K →+* K)] V)
    (hFinj : Function.Injective F)
    (LI : Submodule R V)
    (hspan : Submodule.span K (F '' (LI : Set V)) =
      Submodule.span K (LI : Set V)) :
    ∀ x : V, F x ∈ Submodule.span K (LI : Set V) ↔
      x ∈ Submodule.span K (LI : Set V) := by
  intro x
  calc
    F x ∈ Submodule.span K (LI : Set V) ↔
        F x ∈ Submodule.span K (F '' (LI : Set V)) := by rw [hspan]
    _ ↔ x ∈ Submodule.span K (LI : Set V) :=
      Submodule.apply_mem_span_image_iff_mem_span (f := F) hFinj

/-- Exact source growth by a nonzero scalar implies that the source image
spans the original field space. -/
theorem span_image_eq_of_lattice_growth
    (tau : K ≃+* K) (F : V →ₛₗ[(tau : K →+* K)] V)
    (LI : Submodule R V) (a : K) (ha : a ≠ 0)
    (hgrowth : Submodule.span R (F '' (LI : Set V)) =
      Submodule.span R ((a • ·) '' (LI : Set V))) :
    Submodule.span K (F '' (LI : Set V)) =
      Submodule.span K (LI : Set V) := by
  have h := congrArg (fun E : Submodule R V => Submodule.span K (E : Set V)) hgrowth
  simp only [Submodule.span_span_of_tower] at h
  rw [h]
  exact (Submodule.span_smul_eq_of_isUnit (LI : Set V) a (isUnit_iff_ne_zero.mpr ha))

/-- The exact projected source growth and ambient eigenblock growth induce
exact growth of the target lattice saturated within the actual projected
image span. -/
theorem actual_saturation_growth
    (tau : K ≃+* K) (F : V →ₛₗ[(tau : K →+* K)] V)
    (hFinj : Function.Injective F)
    (LI M : Submodule R V) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hLIgrowth : Submodule.span R (F '' (LI : Set V)) =
      Submodule.span R ((a • ·) '' (LI : Set V)))
    (hMgrowth : F '' (M : Set V) = (b • ·) '' (M : Set V)) :
    F '' (NT0142ProjectedImageLatticeSaturationValuation.saturationLattice M
      (Submodule.span K (LI : Set V)) : Set V) =
      (b • ·) '' (NT0142ProjectedImageLatticeSaturationValuation.saturationLattice M
        (Submodule.span K (LI : Set V)) : Set V) := by
  have hspan := span_image_eq_of_lattice_growth tau F LI a ha hLIgrowth
  exact NT0142ProjectedImageLatticeSaturationValuation.image_saturationLattice_eq
    F b hb M (Submodule.span K (LI : Set V)) hMgrowth
    (span_invariant_of_span_image_eq tau F hFinj LI hspan)

/-- The restriction of every exact ambient iterate growth law to the
saturation follows from the one-step projected source growth equation. -/
theorem actual_saturation_iterate_growth
    (tau : K ≃+* K) (F : V →ₛₗ[(tau : K →+* K)] V)
    (hFinj : Function.Injective F)
    (LI M : Submodule R V) (a : K) (ha : a ≠ 0)
    (hLIgrowth : Submodule.span R (F '' (LI : Set V)) =
      Submodule.span R ((a • ·) '' (LI : Set V)))
    (b : ℕ → K) (hb : ∀ n, b n ≠ 0)
    (hMgrowth : ∀ n, (⇑F)^[n] '' (M : Set V) =
      (b n • ·) '' (M : Set V)) :
    ∀ n, (⇑F)^[n] ''
        (NT0142ProjectedImageLatticeSaturationValuation.saturationLattice M
          (Submodule.span K (LI : Set V)) : Set V) =
      (b n • ·) ''
        (NT0142ProjectedImageLatticeSaturationValuation.saturationLattice M
          (Submodule.span K (LI : Set V)) : Set V) := by
  have hspan := span_image_eq_of_lattice_growth tau F LI a ha hLIgrowth
  have hW := span_invariant_of_span_image_eq tau F hFinj LI hspan
  have hWn : ∀ (n : ℕ) (x : V),
      (⇑F)^[n] x ∈ Submodule.span K (LI : Set V) ↔
        x ∈ Submodule.span K (LI : Set V) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
        intro x
        rw [Function.iterate_succ_apply', hW, ih]
  intro n
  exact NT0142ProjectedImageLatticeSaturationValuation.image_saturationLattice_eq
    ((⇑F)^[n]) (b n) (hb n) M (Submodule.span K (LI : Set V))
    (hMgrowth n) (hWn n)

/-- Concrete projected growth package: the projected source lattice and
the saturated target lattice have the same field span, a uniform lattice
sandwich, and exact powered growth for every target iterate. -/
theorem projected_saturation_growth_package
    (tau : K ≃+* K) (F : V →ₛₗ[(tau : K →+* K)] V)
    (hFinj : Function.Injective F)
    (P : Module.End K V) (hcomm : ∀ x, P (F x) = F (P x))
    (L LI M : Submodule R V)
    (hLI : (LI : Set V) = P '' (L : Set V))
    (hLIfg : LI.FG) (hLI0 : LI ≠ ⊥)
    (hMfg : M.FG) (hMspan : Submodule.span K (M : Set V) = ⊤)
    (π : R) (hπ : Irreducible π)
    (a : K) (ha : a ≠ 0)
    (hsource : Submodule.span R (F '' (L : Set V)) =
      Submodule.span R ((a • ·) '' (L : Set V)))
    (b : ℕ → K) (hb : ∀ n, b n ≠ 0)
    (hMgrowth : ∀ n, (⇑F)^[n] '' (M : Set V) =
      (b n • ·) '' (M : Set V)) :
    let W := Submodule.span K (LI : Set V)
    let E := NT0142ProjectedImageLatticeSaturationValuation.saturationLattice M W
    LI.FG ∧ E.FG ∧ LI ≠ ⊥ ∧ E ≠ ⊥ ∧
      Submodule.span K (LI : Set V) = Submodule.span K (E : Set V) ∧
      (∃ c : ℕ, (∀ x ∈ LI, π ^ c • x ∈ E) ∧
        (∀ x ∈ E, π ^ c • x ∈ LI)) ∧
      (Submodule.span R (F '' (LI : Set V)) =
        Submodule.span R ((a • ·) '' (LI : Set V))) ∧
      (∀ n, (⇑F)^[n] '' (E : Set V) = (b n • ·) '' (E : Set V)) := by
  dsimp only
  let W := Submodule.span K (LI : Set V)
  let E := NT0142ProjectedImageLatticeSaturationValuation.saturationLattice M W
  have hprojected := projected_growth_of_source_growth tau F P hcomm L LI hLI a hsource
  have hEfg := NT0142ProjectedImageLatticeSaturationValuation.saturationLattice_fg M W hMfg
  have hspanE := NT0142ProjectedImageLatticeSaturationValuation.span_saturationLattice
    M W hMspan
  have hE0 : E ≠ ⊥ := by
    intro h
    have hW0 : W = ⊥ := by
      calc
        W = Submodule.span K (E : Set V) := hspanE.symm
        _ = ⊥ := by simp [h]
    have hLIle : LI ≤ W.restrictScalars R := by
      intro x hx
      exact Submodule.subset_span hx
    have hLIbot : LI = ⊥ := by
      apply le_bot_iff.mp
      intro x hx
      have hxW : x ∈ W := hLIle hx
      rw [hW0] at hxW
      exact hxW
    exact hLI0 hLIbot
  have hsand :=
    NT0142ProjectedImageLatticeSaturationValuation.projected_lattice_saturation_uniform_sandwich
      LI M W hLIfg rfl hMfg hMspan π hπ
  have hEgrowth := actual_saturation_iterate_growth tau F hFinj LI M a ha
    hprojected b hb hMgrowth
  exact ⟨hLIfg, hEfg, hLI0, hE0, hspanE.symm, hsand, hprojected, hEgrowth⟩

/-- Uniformly commensurable finite lattices with exact scalar iterate
growth have equal valuation growth rates. The source growth is only a span
equality, while the saturated target has set equality. -/
theorem slopes_eq_of_projected_saturation_growth
    (tau : K ≃+* K) (F : V →ₛₗ[(tau : K →+* K)] V)
    (hFinj : Function.Injective F)
    (P : Module.End K V) (hcomm : ∀ x, P (F x) = F (P x))
    (L LI M : Submodule R V)
    (hLI : (LI : Set V) = P '' (L : Set V))
    (hLIfg : LI.FG) (hLI0 : LI ≠ ⊥)
    (hMfg : M.FG) (hMspan : Submodule.span K (M : Set V) = ⊤)
    (π : R) (hπ : Irreducible π)
    (a : K) (ha : a ≠ 0)
    (hsource : Submodule.span R (F '' (L : Set V)) =
      Submodule.span R ((a • ·) '' (L : Set V)))
    (hsourceIter : ∀ n,
      Submodule.span R (F^[n] '' (L : Set V)) =
        Submodule.span R (((a ^ n) • ·) '' (L : Set V)))
    (b : ℕ → K) (hb : ∀ n, b n ≠ 0)
    (hMgrowth : ∀ n, (⇑F)^[n] '' (M : Set V) =
      (b n • ·) '' (M : Set V))
    (ord : K → ℤ) (val : V → ℤ)
    (hval_add : ∀ x y : V, x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
      min (val x) (val y) ≤ val (x + y))
    (hval_smul : ∀ (c : K) (x : V), c ≠ 0 → x ≠ 0 →
      val (c • x) = ord c + val x)
    (hint_nonneg : ∀ r : R, r ≠ 0 → 0 ≤ ord (algebraMap R K r))
    (hordtau : ∀ x : K, ord (tau x) = ord x)
    (A B C : ℤ) (r s : ℕ) (hr : r ≠ 0) (hs : s ≠ 0)
    (haord : ∀ n : ℕ, ord (a ^ n) = (n : ℤ) * (s : ℤ) * A)
    (hbord : ∀ n, ord (b n) = (n : ℤ) * (r : ℤ) * B)
    (hπpow : ∀ n : ℕ, ord ((algebraMap R K π) ^ n) = (n : ℤ) * C) :
    (A : ℚ) / r = (B : ℚ) / s := by
  let W := Submodule.span K (LI : Set V)
  let E := NT0142ProjectedImageLatticeSaturationValuation.saturationLattice M W
  obtain ⟨_, hEfg, _, hE0, _, ⟨c, hsandLE, hsandEL⟩,
    hLIgrowth, hEgrowth⟩ :=
    projected_saturation_growth_package tau F hFinj P hcomm L LI M hLI
      hLIfg hLI0 hMfg hMspan π hπ a ha hsource b hb hMgrowth
  obtain ⟨BL, hLmin⟩ := NT0142SlopeLatticeUniquenessActual.fg_lattice_has_minimum
    ord val hval_add hval_smul hint_nonneg (IsFractionRing.injective R K) LI
    hLIfg hLI0
  obtain ⟨BE, hEmin⟩ := NT0142SlopeLatticeUniquenessActual.fg_lattice_has_minimum
    ord val hval_add hval_smul hint_nonneg (IsFractionRing.injective R K) E
    hEfg hE0
  let d : K := algebraMap R K (π ^ c)
  have hd0 : d ≠ 0 := by
    dsimp [d]
    simpa using (IsFractionRing.injective R K).ne (pow_ne_zero c hπ.ne_zero)
  let dn : ℕ → K := fun n => (⇑tau)^[n] d
  have hdn0 : ∀ n, dn n ≠ 0 := by
    intro n
    induction n with
    | zero => simpa [dn] using hd0
    | succ n ih =>
        simpa only [dn, Function.iterate_succ_apply', map_zero] using tau.injective.ne ih
  have hdnord : ∀ n, ord (dn n) = (c : ℤ) * C := by
    intro n
    induction n with
    | zero => simpa [dn, d, map_pow] using hπpow c
    | succ n ih =>
        simpa only [dn, Function.iterate_succ_apply', hordtau] using ih
  have hiter : ∀ n x, F^[n] (d • x) = dn n • F^[n] x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          ih, F.map_smulₛₗ]
        change tau (dn n) • _ = dn (n + 1) • _
        rw [show dn (n + 1) = tau (dn n) by
          simp only [dn, Function.iterate_succ_apply']]
  have hLIiter : ∀ n,
      Submodule.span R (F^[n] '' (LI : Set V)) =
        Submodule.span R (((a ^ n) • ·) '' (LI : Set V)) := by
    intro n
    let PR : V →ₗ[R] V := P.restrictScalars R
    have hcommIter : ∀ x, P (F^[n] x) = F^[n] (P x) := by
      intro x
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [Function.iterate_succ_apply', hcomm,
            Function.iterate_succ_apply', ih]
    have h := congrArg (Submodule.map PR) (hsourceIter n)
    simp only [Submodule.map_span] at h
    have hleft : PR '' (F^[n] '' (L : Set V)) =
        F^[n] '' (LI : Set V) := by
      rw [hLI]
      ext y
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨P x, ⟨x, hx, rfl⟩, (hcommIter x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨F^[n] x, ⟨x, hx, rfl⟩, hcommIter x⟩
    have hright : PR '' (((a ^ n) • ·) '' (L : Set V)) =
        (a ^ n • ·) '' (LI : Set V) := by
      rw [hLI]
      ext y
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨P x, ⟨x, hx, rfl⟩, (map_smul P (a ^ n) x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨a ^ n • x, ⟨x, hx, rfl⟩, map_smul P (a ^ n) x⟩
    simpa only [hleft, hright] using h
  have hEIter : ∀ n,
      Submodule.span R (F^[n] '' (E : Set V)) =
        Submodule.span R ((b n • ·) '' (E : Set V)) := by
    intro n
    exact congrArg (Submodule.span R) (hEgrowth n)
  exact NT0142CompareIterateSandwichFullRank.growth_rates_eq_of_full_rank_sandwich
    ord val hval_add hval_smul hint_nonneg (IsFractionRing.injective R K)
    F.toAddMonoidHom LI E BL BE hLmin hEmin d
    (by intro x hx; simpa [d, ← algebraMap_smul K] using hsandLE x hx)
    (by intro x hx; simpa [d, ← algebraMap_smul K] using hsandEL x hx)
    (fun n => a ^ n) b dn dn
    A B r s hr hs ((c : ℤ) * C)
    (fun n => pow_ne_zero _ ha) hb hdn0 hdn0
    haord hbord hdnord hdnord
    (fun n x => (hiter n x).symm) (fun n x => (hiter n x).symm)
    hLIiter hEIter

end NT0142ActualProjectedGrowthWithSaturationFinish

/- Proof material consolidated from .workspace/tmp/NT0142RelativeSaturation.lean. -/
namespace NT0142RelativeSaturation

set_option autoImplicit false
open scoped Classical

variable {R K V : Type*}
variable [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- A finite lattice inside a proper field subspace can be saturated against
an eigenblock lattice spanning that subspace. -/
theorem span_saturation_of_le (M : Submodule R V) (W : Submodule K V)
    (hW : W ≤ Submodule.span K (M : Set V)) :
    Submodule.span K
      (NT0142ProjectedImageLatticeSaturationValuation.saturationLattice M W : Set V) = W := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    exact hx.2
  · intro x hxW
    let Lx : Submodule R V := Submodule.span R {x}
    have hLxfg : Lx.FG := Submodule.fg_span (Set.finite_singleton x)
    have hLxspan : (Lx : Set V) ⊆ Submodule.span K (M : Set V) := by
      intro y hy
      have hxspan : x ∈ Submodule.span K (M : Set V) := hW hxW
      induction hy using Submodule.span_induction with
      | mem z hz =>
          have hz' : z = x := Set.mem_singleton_iff.mp hz
          subst z
          exact hxspan
      | zero => exact (Submodule.span K (M : Set V)).zero_mem
      | add a b ha hb iha ihb => exact (Submodule.span K (M : Set V)).add_mem iha ihb
      | smul r a ha iha =>
          rw [← IsScalarTower.algebraMap_smul K]
          exact (Submodule.span K (M : Set V)).smul_mem _ iha
    obtain ⟨d, hd0, hd⟩ :=
      NT0142ProjectionUniformSandwichFinal.finite_common_denominator
        Lx M hLxfg hLxspan
    have hxLx : x ∈ Lx := Submodule.subset_span (Set.mem_singleton x)
    have hdxM : algebraMap R K d • x ∈ M := hd x hxLx
    have hdxW : algebraMap R K d • x ∈ W := W.smul_mem _ hxW
    have hdx : algebraMap R K d • x ∈
        NT0142ProjectedImageLatticeSaturationValuation.saturationLattice M W :=
      ⟨hdxM, hdxW⟩
    have hdK0 : algebraMap R K d ≠ 0 := by
      simpa using (IsFractionRing.injective R K).ne hd0
    have hm := (Submodule.span K
      (NT0142ProjectedImageLatticeSaturationValuation.saturationLattice M W : Set V)).smul_mem
        (algebraMap R K d)⁻¹ (Submodule.subset_span hdx)
    rw [smul_smul, inv_mul_cancel₀ hdK0, one_smul] at hm
    exact hm

end NT0142RelativeSaturation


namespace NT0142RelativeSaturation

set_option autoImplicit false
open scoped Classical

variable {R K V : Type*}
variable [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- The source projection can be compared to a stable lattice spanning only
its eigenblock, provided the projected source lies in that block. -/
theorem relative_projected_saturation_package
    (tau : K ≃+* K) (F : V →ₛₗ[(tau : K →+* K)] V)
    (hFinj : Function.Injective F)
    (P : Module.End K V) (hcomm : ∀ x, P (F x) = F (P x))
    (L LI M : Submodule R V)
    (hLI : (LI : Set V) = P '' (L : Set V))
    (hLIfg : LI.FG) (hLI0 : LI ≠ ⊥)
    (hMfg : M.FG)
    (hcontain : Submodule.span K (LI : Set V) ≤
      Submodule.span K (M : Set V))
    (π : R) (hπ : Irreducible π)
    (a : K) (ha : a ≠ 0)
    (hsource : Submodule.span R (F '' (L : Set V)) =
      Submodule.span R ((a • ·) '' (L : Set V)))
    (b : ℕ → K) (hb : ∀ n, b n ≠ 0)
    (hMgrowth : ∀ n, (⇑F)^[n] '' (M : Set V) =
      (b n • ·) '' (M : Set V)) :
    let W := Submodule.span K (LI : Set V)
    let E := NT0142ProjectedImageLatticeSaturationValuation.saturationLattice M W
    E.FG ∧ E ≠ ⊥ ∧
      Submodule.span K (LI : Set V) = Submodule.span K (E : Set V) ∧
      (∃ c : ℕ, (∀ x ∈ LI, π ^ c • x ∈ E) ∧
        (∀ x ∈ E, π ^ c • x ∈ LI)) ∧
      (Submodule.span R (F '' (LI : Set V)) =
        Submodule.span R ((a • ·) '' (LI : Set V))) ∧
      (∀ n, (⇑F)^[n] '' (E : Set V) = (b n • ·) '' (E : Set V)) := by
  dsimp only
  let W := Submodule.span K (LI : Set V)
  let E := NT0142ProjectedImageLatticeSaturationValuation.saturationLattice M W
  have hprojected :=
    NT0142ActualProjectedGrowthWithSaturationFinish.projected_growth_of_source_growth
      tau F P hcomm L LI hLI a hsource
  have hEfg := NT0142ProjectedImageLatticeSaturationValuation.saturationLattice_fg
    M W hMfg
  have hspanE := span_saturation_of_le M W hcontain
  have hE0 : E ≠ ⊥ := by
    intro h
    have hW0 : W = ⊥ := by
      calc
        W = Submodule.span K (E : Set V) := hspanE.symm
        _ = ⊥ := by simp [h]
    have hLIle : LI ≤ W.restrictScalars R := by
      intro x hx
      exact Submodule.subset_span hx
    have hLIbot : LI = ⊥ := by
      apply le_bot_iff.mp
      intro x hx
      have hxW : x ∈ W := hLIle hx
      rw [hW0] at hxW
      exact hxW
    exact hLI0 hLIbot
  have hsand :=
    NT0142ProjectionUniformSandwichFinal.finite_lattices_uniform_sandwich
      LI E hLIfg hEfg (by exact hspanE.symm) π hπ
  have hEgrowth :=
    NT0142ActualProjectedGrowthWithSaturationFinish.actual_saturation_iterate_growth
      tau F hFinj LI M a ha hprojected b hb hMgrowth
  exact ⟨hEfg, hE0, hspanE.symm, hsand, hprojected, hEgrowth⟩

end NT0142RelativeSaturation


namespace NT0142RelativeSaturation

set_option autoImplicit false
open scoped Classical

variable {R K V : Type*}
variable [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- Compare actual projected source growth with a stable eigenblock lattice,
which may span a proper subspace of the ambient tensor product. -/
theorem relative_projected_slope_eq
    (tau : K ≃+* K) (F : V →ₛₗ[(tau : K →+* K)] V)
    (hFinj : Function.Injective F)
    (P : Module.End K V) (hcomm : ∀ x, P (F x) = F (P x))
    (L LI M : Submodule R V)
    (hLI : (LI : Set V) = P '' (L : Set V))
    (hLIfg : LI.FG) (hLI0 : LI ≠ ⊥)
    (hMfg : M.FG)
    (hcontain : Submodule.span K (LI : Set V) ≤
      Submodule.span K (M : Set V))
    (π : R) (hπ : Irreducible π)
    (a : K) (ha : a ≠ 0)
    (hsource : Submodule.span R (F '' (L : Set V)) =
      Submodule.span R ((a • ·) '' (L : Set V)))
    (hsourceIter : ∀ n,
      Submodule.span R (F^[n] '' (L : Set V)) =
        Submodule.span R (((a ^ n) • ·) '' (L : Set V)))
    (b : ℕ → K) (hb : ∀ n, b n ≠ 0)
    (hMgrowth : ∀ n, (⇑F)^[n] '' (M : Set V) =
      (b n • ·) '' (M : Set V))
    (ord : K → ℤ) (val : V → ℤ)
    (hval_add : ∀ x y : V, x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
      min (val x) (val y) ≤ val (x + y))
    (hval_smul : ∀ (c : K) (x : V), c ≠ 0 → x ≠ 0 →
      val (c • x) = ord c + val x)
    (hint_nonneg : ∀ r : R, r ≠ 0 → 0 ≤ ord (algebraMap R K r))
    (hordtau : ∀ x : K, ord (tau x) = ord x)
    (A B C : ℤ) (r s : ℕ) (hr : r ≠ 0) (hs : s ≠ 0)
    (haord : ∀ n : ℕ, ord (a ^ n) = (n : ℤ) * (s : ℤ) * A)
    (hbord : ∀ n, ord (b n) = (n : ℤ) * (r : ℤ) * B)
    (hπpow : ∀ n : ℕ, ord ((algebraMap R K π) ^ n) = (n : ℤ) * C) :
    (A : ℚ) / r = (B : ℚ) / s := by
  let W := Submodule.span K (LI : Set V)
  let E := NT0142ProjectedImageLatticeSaturationValuation.saturationLattice M W
  obtain ⟨hEfg, hE0, _, ⟨c, hsandLE, hsandEL⟩,
    _, hEgrowth⟩ :=
    relative_projected_saturation_package tau F hFinj P hcomm L LI M hLI
      hLIfg hLI0 hMfg hcontain π hπ a ha hsource b hb hMgrowth
  obtain ⟨BL, hLmin⟩ := NT0142SlopeLatticeUniquenessActual.fg_lattice_has_minimum
    ord val hval_add hval_smul hint_nonneg (IsFractionRing.injective R K) LI
    hLIfg hLI0
  obtain ⟨BE, hEmin⟩ := NT0142SlopeLatticeUniquenessActual.fg_lattice_has_minimum
    ord val hval_add hval_smul hint_nonneg (IsFractionRing.injective R K) E
    hEfg hE0
  let d : K := algebraMap R K (π ^ c)
  have hd0 : d ≠ 0 := by
    dsimp [d]
    simpa using (IsFractionRing.injective R K).ne (pow_ne_zero c hπ.ne_zero)
  let dn : ℕ → K := fun n => (⇑tau)^[n] d
  have hdn0 : ∀ n, dn n ≠ 0 := by
    intro n
    induction n with
    | zero => simpa [dn] using hd0
    | succ n ih =>
        simpa only [dn, Function.iterate_succ_apply', map_zero] using tau.injective.ne ih
  have hdnord : ∀ n, ord (dn n) = (c : ℤ) * C := by
    intro n
    induction n with
    | zero => simpa [dn, d, map_pow] using hπpow c
    | succ n ih =>
        simpa only [dn, Function.iterate_succ_apply', hordtau] using ih
  have hiter : ∀ n x, F^[n] (d • x) = dn n • F^[n] x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          ih, F.map_smulₛₗ]
        change tau (dn n) • _ = dn (n + 1) • _
        rw [show dn (n + 1) = tau (dn n) by
          simp only [dn, Function.iterate_succ_apply']]
  have hLIiter : ∀ n,
      Submodule.span R (F^[n] '' (LI : Set V)) =
        Submodule.span R (((a ^ n) • ·) '' (LI : Set V)) := by
    intro n
    let PR : V →ₗ[R] V := P.restrictScalars R
    have hcommIter : ∀ x, P (F^[n] x) = F^[n] (P x) := by
      intro x
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [Function.iterate_succ_apply', hcomm,
            Function.iterate_succ_apply', ih]
    have h := congrArg (Submodule.map PR) (hsourceIter n)
    simp only [Submodule.map_span] at h
    have hleft : PR '' (F^[n] '' (L : Set V)) =
        F^[n] '' (LI : Set V) := by
      rw [hLI]
      ext y
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨P x, ⟨x, hx, rfl⟩, (hcommIter x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨F^[n] x, ⟨x, hx, rfl⟩, hcommIter x⟩
    have hright : PR '' (((a ^ n) • ·) '' (L : Set V)) =
        (a ^ n • ·) '' (LI : Set V) := by
      rw [hLI]
      ext y
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨P x, ⟨x, hx, rfl⟩, (map_smul P (a ^ n) x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨a ^ n • x, ⟨x, hx, rfl⟩, map_smul P (a ^ n) x⟩
    simpa only [hleft, hright] using h
  have hEIter : ∀ n,
      Submodule.span R (F^[n] '' (E : Set V)) =
        Submodule.span R ((b n • ·) '' (E : Set V)) := by
    intro n
    exact congrArg (Submodule.span R) (hEgrowth n)
  exact NT0142CompareIterateSandwichFullRank.growth_rates_eq_of_full_rank_sandwich
    ord val hval_add hval_smul hint_nonneg (IsFractionRing.injective R K)
    F.toAddMonoidHom LI E BL BE hLmin hEmin d
    (by intro x hx; simpa [d, ← algebraMap_smul K] using hsandLE x hx)
    (by intro x hx; simpa [d, ← algebraMap_smul K] using hsandEL x hx)
    (fun n => a ^ n) b dn dn
    A B r s hr hs ((c : ℤ) * C)
    (fun n => pow_ne_zero _ ha) hb hdn0 hdn0
    haord hbord hdnord hdnord
    (fun n x => (hiter n x).symm) (fun n x => (hiter n x).symm)
    hLIiter hEIter

end NT0142RelativeSaturation

/- Proof material consolidated from .workspace/tmp/NT0142EmbeddedBlockLattice.lean. -/
namespace NT0142EmbeddedBlockLattice

set_option autoImplicit false
open scoped Classical

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K]
variable [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

noncomputable def embedLattice (U : Submodule K V) (M : Submodule R U) :
    Submodule R V := M.map (U.subtype.restrictScalars R)

theorem embedLattice_fg (U : Submodule K V) (M : Submodule R U)
    (hMfg : M.FG) : (embedLattice U M).FG :=
  hMfg.map (U.subtype.restrictScalars R)

theorem embedLattice_mem (U : Submodule K V) (M : Submodule R U)
    (x : V) : x ∈ embedLattice U M ↔ ∃ y ∈ M, (y : V) = x := by
  rfl

theorem span_embedLattice (U : Submodule K V) (M : Submodule R U)
    (hMspan : Submodule.span K (M : Set U) = ⊤) :
    Submodule.span K (embedLattice U M : Set V) = U := by
  have h : Submodule.span K ((U.subtype : U →ₗ[K] V) '' (M : Set U)) = U := by
    rw [← Submodule.map_span]
    rw [hMspan]
    exact Submodule.map_subtype_top U
  simpa [embedLattice, Submodule.map_coe] using h

theorem embedLattice_growth
    (U : Submodule K V) (M : Submodule R U)
    (F : V → V) (FU : U → U)
    (hcompat : ∀ x : U, F x = FU x)
    (b : ℕ → K)
    (hMgrowth : ∀ n : ℕ, FU^[n] '' (M : Set U) =
      (b n • ·) '' (M : Set U)) :
    ∀ n : ℕ, F^[n] '' (embedLattice U M : Set V) =
      (b n • ·) '' (embedLattice U M : Set V) := by
  have hiter (n : ℕ) (x : U) : F^[n] (x : V) = (FU^[n] x : V) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        hcompat]
  intro n
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (embedLattice_mem U M x).mp hx
    rw [hiter]
    have hzn : FU^[n] z ∈ FU^[n] '' (M : Set U) := ⟨z, hz, rfl⟩
    rw [hMgrowth n] at hzn
    obtain ⟨w, hw, hwz⟩ := hzn
    refine ⟨(w : V), (embedLattice_mem U M _).mpr ⟨w, hw, rfl⟩, ?_⟩
    rw [← hwz]
    rfl
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (embedLattice_mem U M x).mp hx
    have hzn : b n • z ∈ (b n • ·) '' (M : Set U) := ⟨z, hz, rfl⟩
    rw [← hMgrowth n] at hzn
    obtain ⟨w, hw, hwz⟩ := hzn
    refine ⟨(w : V), (embedLattice_mem U M _).mpr ⟨w, hw, rfl⟩, ?_⟩
    rw [hiter, hwz]
    rfl

end NT0142EmbeddedBlockLattice

/- Proof material consolidated from .workspace/tmp/NT0142ActualProjectionGrowthInstantiation.lean. -/
namespace NT0142ActualProjectionGrowthInstantiation

set_option autoImplicit false
open scoped Classical TensorProduct

universe u v w o

variable {Qp : Type u} [Field Qp]
variable {C : Type v} [Field C] [Algebra Qp C]
variable {D : Type w} [AddCommGroup D] [Module Qp D] [Module.Finite Qp D]

/-- The powered operator on the actual scalar extension: apply `T_C^m`, then
twist coefficients by the common-field Frobenius. -/
noncomputable def poweredSpectralFrobenius
    (T : Module.End Qp D) (m : ℕ) (τ : C ≃+* C)
    (hτQp : ∀ q : Qp, τ (algebraMap Qp C q) = algebraMap Qp C q) :
    C ⊗[Qp] D →ₛₗ[(τ : C →+* C)] C ⊗[Qp] D where
  toFun x := NT0142ActualJordanSemilinearBlocks.coefficientTwist τ hτQp
    ((T.baseChange C ^ m) x)
  map_add' x y := by simp
  map_smul' c x := by
    rw [map_smul, (NT0142ActualJordanSemilinearBlocks.coefficientTwist τ hτQp).map_smulₛₗ]

/-- Every actual generalized eigenblock fixed by `τ` is invariant under the
powered spectral Frobenius. -/
theorem poweredSpectralFrobenius_mem_block
    (T : Module.End Qp D) (m : ℕ) (τ : C ≃+* C)
    (hτQp : ∀ q : Qp, τ (algebraMap Qp C q) = algebraMap Qp C q)
    (μ : C) (hτμ : τ μ = μ) (x : C ⊗[Qp] D)
    (hx : x ∈ Module.End.maxGenEigenspace (T.baseChange C) μ) :
    poweredSpectralFrobenius T m τ hτQp x ∈
      Module.End.maxGenEigenspace (T.baseChange C) μ := by
  change NT0142ActualJordanSemilinearBlocks.coefficientTwist τ hτQp
    ((T.baseChange C ^ m) x) ∈ _
  apply NT0142ActualJordanSemilinearBlocks.coefficientTwist_mem_maxGenEigenspace
    τ hτQp T μ hτμ
  induction m with
  | zero => simpa using hx
  | succ m ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact Module.End.mapsTo_maxGenEigenspace_of_comm
        (f := T.baseChange C) (g := T.baseChange C) rfl μ ih

/-- The canonical coordinate projection onto each actual generalized
eigenblock commutes with the powered Frobenius. -/
theorem coordinateProjection_commute_poweredSpectralFrobenius
    {ι : Type*} (μ : ι → C)
    (T : Module.End Qp D) (m : ℕ) (τ : C ≃+* C)
    (hτQp : ∀ q : Qp, τ (algebraMap Qp C q) = algebraMap Qp C q)
    (hτμ : ∀ i, τ (μ i) = μ i)
    (hind : iSupIndep (fun i => Module.End.maxGenEigenspace (T.baseChange C) (μ i)))
    (hspan : (⨆ i, Module.End.maxGenEigenspace (T.baseChange C) (μ i)) = ⊤)
    (i : ι) (x : C ⊗[Qp] D) :
    NT0142ActualProjectionRankAssembly.coordinateProjection
      (fun i => Module.End.maxGenEigenspace (T.baseChange C) (μ i))
      hind hspan i (poweredSpectralFrobenius T m τ hτQp x) =
    poweredSpectralFrobenius T m τ hτQp
      (NT0142ActualProjectionRankAssembly.coordinateProjection
        (fun i => Module.End.maxGenEigenspace (T.baseChange C) (μ i))
        hind hspan i x) := by
  exact NT0142ActualProjectionRankAssembly.coordinateProjection_commute
    (fun i => Module.End.maxGenEigenspace (T.baseChange C) (μ i))
    hind hspan (poweredSpectralFrobenius T m τ hτQp).toAddMonoidHom
    (fun j y hy => poweredSpectralFrobenius_mem_block T m τ hτQp
      (μ j) (hτμ j) y hy) i x

/-- Instantiate projected source growth at the actual powered Frobenius and
the canonical generalized-eigenblock projection.  The image lattice is the
image of the supplied source lattice, not an independently chosen lattice. -/
theorem actual_projected_source_growth
    {OC : Type o} [CommRing OC] [IsDomain OC] [IsDiscreteValuationRing OC]
    [Algebra OC C] [IsFractionRing OC C]
    [Module OC (C ⊗[Qp] D)] [IsScalarTower OC C (C ⊗[Qp] D)]
    {ι : Type*} (μ : ι → C)
    (T : Module.End Qp D) (m : ℕ) (τ : C ≃+* C)
    (hτQp : ∀ q : Qp, τ (algebraMap Qp C q) = algebraMap Qp C q)
    (hτμ : ∀ i, τ (μ i) = μ i)
    (hind : iSupIndep (fun i => Module.End.maxGenEigenspace (T.baseChange C) (μ i)))
    (hspan : (⨆ i, Module.End.maxGenEigenspace (T.baseChange C) (μ i)) = ⊤)
    (L : Submodule OC (C ⊗[Qp] D)) (i : ι) (a : C)
    (PR : Module.End OC (C ⊗[Qp] D))
    (hPR : ∀ x, PR x =
      NT0142ActualProjectionRankAssembly.coordinateProjection
        (fun i => Module.End.maxGenEigenspace (T.baseChange C) (μ i))
        hind hspan i x)
    (hsource : Submodule.span OC
        (poweredSpectralFrobenius T m τ hτQp '' (L : Set (C ⊗[Qp] D))) =
      Submodule.span OC ((a • ·) '' (L : Set (C ⊗[Qp] D)))) :
    let LI := Submodule.map PR L
    Submodule.span OC
        (poweredSpectralFrobenius T m τ hτQp '' (LI : Set (C ⊗[Qp] D))) =
      Submodule.span OC ((a • ·) '' (LI : Set (C ⊗[Qp] D))) := by
  dsimp only
  let P := NT0142ActualProjectionRankAssembly.coordinateProjection
    (fun i => Module.End.maxGenEigenspace (T.baseChange C) (μ i)) hind hspan i
  have hLI :
      (Submodule.map PR L : Set (C ⊗[Qp] D)) =
        P '' (L : Set (C ⊗[Qp] D)) := by
    ext x
    simp only [Set.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, (hPR y).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, hPR y⟩
  have hcomm : ∀ x, PR (poweredSpectralFrobenius T m τ hτQp x) =
      poweredSpectralFrobenius T m τ hτQp (PR x) := by
    intro x
    rw [hPR, hPR]
    exact coordinateProjection_commute_poweredSpectralFrobenius μ T m τ hτQp
      hτμ hind hspan i x
  have h := congrArg (Submodule.map PR) hsource
  simp only [Submodule.map_span] at h
  have hleft : PR '' (poweredSpectralFrobenius T m τ hτQp '' (L : Set _)) =
      poweredSpectralFrobenius T m τ hτQp '' (Submodule.map PR L : Set _) := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨PR x, ⟨x, hx, rfl⟩, (hcomm x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨poweredSpectralFrobenius T m τ hτQp x, ⟨x, hx, rfl⟩, hcomm x⟩
  have hright : PR '' ((a • ·) '' (L : Set _)) =
      (a • ·) '' (Submodule.map PR L : Set _) := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨PR x, ⟨x, hx, rfl⟩, ?_⟩
      rw [hPR, hPR]
      exact (map_smul P a x).symm
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨a • x, ⟨x, hx, rfl⟩, ?_⟩
      rw [hPR, hPR]
      exact map_smul P a x
  rwa [hleft, hright] at h

end NT0142ActualProjectionGrowthInstantiation

/- Proof material consolidated from .workspace/tmp/NT0142ActualBlockAmbientCompatibility.lean. -/
namespace NT0142ActualBlockAmbientCompatibility

set_option autoImplicit false
open scoped Classical TensorProduct

variable {Qp C D : Type*} [Field Qp] [Field C] [Algebra Qp C]
variable [AddCommGroup D] [Module Qp D] [Module.Finite Qp D]

theorem restricted_pow_coe
    (T : Module.End Qp D) (μ : C) (m : ℕ)
    (x : Module.End.maxGenEigenspace (T.baseChange C) μ) :
    let A := (T.baseChange C : Module.End C (C ⊗[Qp] D)).restrict
      (Module.End.mapsTo_maxGenEigenspace_of_comm
        (f := T.baseChange C) (g := T.baseChange C) rfl μ)
    ((A ^ m) x : C ⊗[Qp] D) =
      ((T.baseChange C : Module.End C (C ⊗[Qp] D)) ^ m) x := by
  dsimp only
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
      change (T.baseChange C : Module.End C (C ⊗[Qp] D))
        ((((T.baseChange C : Module.End C (C ⊗[Qp] D)).restrict
          (Module.End.mapsTo_maxGenEigenspace_of_comm
            (f := T.baseChange C) (g := T.baseChange C) rfl μ)) ^ m) x :
          C ⊗[Qp] D) = _
      rw [ih]

theorem powered_ambient_agrees_with_block
    (T : Module.End Qp D) (μ : C) (m : ℕ) (τ : C ≃+* C)
    (hτQp : ∀ q : Qp, τ (algebraMap Qp C q) = algebraMap Qp C q)
    (hτμ : τ μ = μ)
    (x : Module.End.maxGenEigenspace (T.baseChange C) μ) :
    let A := (T.baseChange C : Module.End C (C ⊗[Qp] D)).restrict
      (Module.End.mapsTo_maxGenEigenspace_of_comm
        (f := T.baseChange C) (g := T.baseChange C) rfl μ)
    NT0142ActualProjectionGrowthInstantiation.poweredSpectralFrobenius
        T m τ hτQp (x : C ⊗[Qp] D) =
      (NT0142ActualJordanSemilinearBlocks.blockTwist τ hτQp T μ hτμ
        ((A ^ m) x) :
        C ⊗[Qp] D) := by
  dsimp only
  change NT0142ActualJordanSemilinearBlocks.coefficientTwist τ hτQp
      ((T.baseChange C ^ m) x) =
    NT0142ActualJordanSemilinearBlocks.coefficientTwist τ hτQp
      (((((T.baseChange C).restrict
        (Module.End.mapsTo_maxGenEigenspace_of_comm
          (f := T.baseChange C) (g := T.baseChange C) rfl μ)) ^ m) x) :
        C ⊗[Qp] D)
  rw [restricted_pow_coe T μ m x]

end NT0142ActualBlockAmbientCompatibility

/- Proof material consolidated from .workspace/tmp/NT0142ActualAmbientBlockGrowth.lean. -/
namespace NT0142ActualAmbientBlockGrowth

set_option autoImplicit false
open scoped Classical TensorProduct

variable {Qp L C OC D : Type*}
  [Field Qp] [Field L] [Algebra Qp L]
  [Field C] [Algebra Qp C] [Algebra L C] [IsScalarTower Qp L C]
  [CommRing OC] [IsDomain OC] [IsDiscreteValuationRing OC]
  [Algebra OC C] [IsFractionRing OC C]
  [AddCommGroup D] [Module Qp D] [Module.Finite Qp D]

theorem exists_ambient_block_growth
    (T : Module.End Qp D) (evs : Multiset L)
    (hsplit : T.charpoly.map (algebraMap Qp L) =
      (evs.map fun x : L => Polynomial.X - Polynomial.C x).prod)
    (μ : L) (hμ0 : μ ≠ 0)
    (τ : C ≃+* C) (τOC : OC ≃+* OC)
    (hτOC : ∀ r : OC,
      τ (algebraMap OC C r) = algebraMap OC C (τOC r))
    (hτQp : ∀ q : Qp, τ (algebraMap Qp C q) = algebraMap Qp C q)
    (hτL : ∀ a : L, τ (algebraMap L C a) = algebraMap L C a)
    (m : ℕ) :
    let B := Module.End.maxGenEigenspace (T.baseChange C)
      (algebraMap L C μ)
    let F := NT0142ActualProjectionGrowthInstantiation.poweredSpectralFrobenius
      T m τ hτQp
    ∃ M : Submodule OC (C ⊗[Qp] D),
      M.FG ∧ Submodule.span C (M : Set (C ⊗[Qp] D)) = B ∧
      ∀ n : ℕ, (⇑F)^[n] '' (M : Set (C ⊗[Qp] D)) =
        ((algebraMap L C μ) ^ (m * n) • ·) ''
          (M : Set (C ⊗[Qp] D)) := by
  dsimp only
  let μC : C := algebraMap L C μ
  let B := Module.End.maxGenEigenspace (T.baseChange C) μC
  let F := NT0142ActualProjectionGrowthInstantiation.poweredSpectralFrobenius
    T m τ hτQp
  let S := NT0142ActualJordanSemilinearBlocks.blockTwist
    τ hτQp T μC (hτL μ)
  let A := (T.baseChange C : Module.End C (C ⊗[Qp] D)).restrict
    (Module.End.mapsTo_maxGenEigenspace_of_comm
      (f := T.baseChange C) (g := T.baseChange C) rfl μC)
  let FB : B →ₛₗ[(τ : C →+* C)] B :=
    { toFun := fun x => S ((A ^ m) x)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  obtain ⟨M, hMfg, hMspan, _, _, hMgrowth⟩ :=
    NT0142InstantiateActualBlockLatticePower.exists_actual_block_lattice_power_growth
      T evs hsplit μ hμ0 τ τOC hτOC hτQp hτL m
  let MA := NT0142EmbeddedBlockLattice.embedLattice B M
  refine ⟨MA, NT0142EmbeddedBlockLattice.embedLattice_fg B M hMfg,
    NT0142EmbeddedBlockLattice.span_embedLattice B M hMspan, ?_⟩
  have hcompat : ∀ x : B, F x = (FB x : C ⊗[Qp] D) := by
    intro x
    exact NT0142ActualBlockAmbientCompatibility.powered_ambient_agrees_with_block
      T μC m τ hτQp (hτL μ) x
  exact NT0142EmbeddedBlockLattice.embedLattice_growth B M F FB hcompat
    (fun n => μC ^ (m * n)) hMgrowth

end NT0142ActualAmbientBlockGrowth

/- Proof material consolidated from .workspace/tmp/NT0142SampledGrowthReindex.lean. -/
namespace NT0142SampledGrowthReindex

set_option autoImplicit false
open scoped Classical

variable {R K V : Type*} [CommRing R] [Field K]
variable [AddCommGroup V] [Module K V] [Module R V]

theorem source_growth_reindex
    (F : V → V) (L : Submodule R V)
    (p : K) (m d : ℕ) (z : ℤ)
    (hgrowth : ∀ n : ℕ,
      Submodule.span R ((F^[n * d]) '' (L : Set V)) =
        Submodule.span R
          (((p ^ (((m * n : ℕ) : ℤ) * z)) • ·) '' (L : Set V))) :
    ∀ n : ℕ,
      Submodule.span R ((((F^[d])^[n]) '' (L : Set V))) =
        Submodule.span R
          (((p ^ ((m : ℤ) * z)) ^ n • ·) '' (L : Set V)) := by
  intro n
  have hiter : (F^[d])^[n] = F^[n * d] := by
    rw [← Function.iterate_mul]
    rw [Nat.mul_comm]
  rw [hiter, hgrowth n]
  have hpow : p ^ (((m * n : ℕ) : ℤ) * z) =
      (p ^ ((m : ℤ) * z)) ^ n := by
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    ring
  rw [hpow]

theorem block_growth_reindex
    (F : V → V) (M : Set V)
    (μ : K) (m d : ℕ)
    (hgrowth : ∀ n : ℕ, (F^[n]) '' M =
      ((μ ^ (m * n)) • ·) '' M) :
    ∀ n : ℕ, (((F^[d])^[n]) '' M) =
      ((μ ^ (m * (d * n))) • ·) '' M := by
  intro n
  rw [← Function.iterate_mul]
  exact hgrowth (d * n)

end NT0142SampledGrowthReindex

/- Proof material consolidated from .workspace/tmp/NT0142CommonValuationComparison.lean. -/
namespace NT0142CommonValuationComparison

set_option autoImplicit false
open scoped Classical

universe uQ uL uC uO uR

variable {Qp : Type uQ} [Field Qp]
variable {L : Type uL} [Field L] [Algebra Qp L]
variable {C : Type uC} [Field C] [Algebra Qp C] [Algebra L C]
  [IsScalarTower Qp L C]
variable {RL : Type uR} [CommRing RL] [IsDomain RL]
  [Algebra RL L] [IsFractionRing RL L]
variable {OC : Type uO} [CommRing OC] [Algebra OC C]

/-- The common valuation's restriction to a splitting field has exactly the
normalization forced by the common value of `p`. The only compatibility used
is that integral splitting-field units remain units in the common ring. -/
theorem common_valuation_on_splitting_field
    (ordC : C → ℚ)
    (hordC_mul : ∀ x y : C, x ≠ 0 → y ≠ 0 →
      ordC (x * y) = ordC x + ordC y)
    (hordC_zpow : ∀ x : C, x ≠ 0 → ∀ n : ℤ,
      ordC (x ^ n) = n * ordC x)
    (hordC_unit : ∀ u : OC, IsUnit u →
      ordC (algebraMap OC C u) = 0)
    (rho : RL →+* OC)
    (hcommon : ∀ r : RL,
      algebraMap OC C (rho r) = algebraMap L C (algebraMap RL L r))
    (ordL : L → ℚ)
    (π : RL) (hπ : Irreducible π)
    (hunif : ∀ x : L, x ≠ 0 → ∃ (n : ℤ) (u : RL), IsUnit u ∧
      x = (algebraMap RL L π) ^ n * algebraMap RL L u ∧
      ordL x = n * ordL (algebraMap RL L π))
    (p : Qp) (hp : p ≠ 0)
    (hpL : ordL (algebraMap Qp L p) = 1) :
    ∀ x : L, x ≠ 0 →
      ordC (algebraMap L C x) =
        ordC (algebraMap Qp C p) * ordL x := by
  have hπ0 : algebraMap RL L π ≠ 0 := by
    simpa using (IsFractionRing.injective RL L).ne hπ.ne_zero
  have hπC : algebraMap L C (algebraMap RL L π) ≠ 0 := by
    simpa using (FaithfulSMul.algebraMap_injective L C).ne hπ0
  have hpL0 : algebraMap Qp L p ≠ 0 := by
    simpa using (FaithfulSMul.algebraMap_injective Qp L).ne hp
  obtain ⟨k, up, hup, hpdecomp, hpord⟩ := hunif _ hpL0
  have hcommon_unit (u : RL) (hu : IsUnit u) :
      ordC (algebraMap L C (algebraMap RL L u)) = 0 := by
    rw [← hcommon]
    exact hordC_unit (rho u) (hu.map rho)
  have hCdecomp (x : L) (hx : x ≠ 0)
      (n : ℤ) (u : RL) (hu : IsUnit u)
      (heq : x = (algebraMap RL L π) ^ n * algebraMap RL L u) :
      ordC (algebraMap L C x) =
        n * ordC (algebraMap L C (algebraMap RL L π)) := by
    have huL : algebraMap RL L u ≠ 0 := by
      simpa using (IsFractionRing.injective RL L).ne hu.ne_zero
    rw [heq, map_mul, map_zpow₀ (algebraMap L C) (algebraMap RL L π) n,
      hordC_mul _ _ (zpow_ne_zero _ hπC)
        (by simpa using (FaithfulSMul.algebraMap_injective L C).ne huL),
      hordC_zpow _ hπC, hcommon_unit u hu, add_zero]
  intro x hx
  obtain ⟨n, u, hu, hdecomp, horder⟩ := hunif x hx
  have hpC : ordC (algebraMap Qp C p) =
      k * ordC (algebraMap L C (algebraMap RL L π)) := by
    rw [IsScalarTower.algebraMap_apply Qp L C p]
    exact hCdecomp _ hpL0 k up hup hpdecomp
  have hk : k * ordL (algebraMap RL L π) = 1 := by
    rw [← hpord, hpL]
  have hxC := hCdecomp x hx n u hu hdecomp
  rw [hxC, hpC, horder]
  calc
    (n : ℚ) * ordC (algebraMap L C (algebraMap RL L π)) =
        (k * ordL (algebraMap RL L π)) *
          ((n : ℚ) * ordC (algebraMap L C (algebraMap RL L π))) := by rw [hk]; ring
    _ = (k : ℚ) * ordC (algebraMap L C (algebraMap RL L π)) *
          ((n : ℚ) * ordL (algebraMap RL L π)) := by ring

/-- Once the actual projected growth laws equate scalar valuations at a
common positive iterate, the common normalization identifies the slope. -/
theorem slope_eq_of_common_scalar_growth
    (ordC : C → ℚ)
    (hordC_zpow : ∀ x : C, x ≠ 0 → ∀ n : ℤ,
      ordC (x ^ n) = n * ordC x)
    (ordL : L → ℚ) (p : Qp) (hp : p ≠ 0)
    (he : ordC (algebraMap Qp C p) ≠ 0)
    (μ : L) (hμ : μ ≠ 0)
    (hcompatible : ordC (algebraMap L C μ) =
      ordC (algebraMap Qp C p) * ordL μ)
    (α : ℚ) (m : ℕ) (hm : 0 < m)
    (hgrowth : ordC ((algebraMap Qp C p) ^ ((m : ℤ) * α.num)) =
      ordC ((algebraMap L C μ) ^ (m * α.den))) :
    α = ordL μ := by
  have hpC : algebraMap Qp C p ≠ 0 := by
    simpa using (FaithfulSMul.algebraMap_injective Qp C).ne hp
  have hμC : algebraMap L C μ ≠ 0 := by
    simpa using (FaithfulSMul.algebraMap_injective L C).ne hμ
  rw [hordC_zpow _ hpC, ← zpow_natCast,
    hordC_zpow _ hμC, hcompatible] at hgrowth
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hden : (α.den : ℚ) ≠ 0 := by exact_mod_cast α.den_nz
  have hcross : (α.num : ℚ) = (α.den : ℚ) * ordL μ := by
    have h := hgrowth
    push_cast at h
    have hmul : (m : ℚ) * (α.num : ℚ) *
        ordC (algebraMap Qp C p) =
        (m : ℚ) * (α.den : ℚ) *
          (ordC (algebraMap Qp C p) * ordL μ) := by
      exact_mod_cast h
    have hfactor : (m : ℚ) *
        ((α.num : ℚ) - (α.den : ℚ) * ordL μ) *
        ordC (algebraMap Qp C p) = 0 := by
      calc
        _ = (m : ℚ) * (α.num : ℚ) * ordC (algebraMap Qp C p) -
            (m : ℚ) * (α.den : ℚ) *
              (ordC (algebraMap Qp C p) * ordL μ) := by ring
        _ = 0 := sub_eq_zero.mpr hmul
    rcases mul_eq_zero.mp hfactor with hzero | hzero
    · rcases mul_eq_zero.mp hzero with hmzero | hdiff
      · exact False.elim (hmQ hmzero)
      · exact sub_eq_zero.mp hdiff
    · exact False.elim (he hzero)
  rw [← Rat.num_div_den α]
  exact (div_eq_iff hden).2 (by simpa [mul_comm] using hcross)

end NT0142CommonValuationComparison

/- Proof material consolidated from .workspace/tmp/NT0142CommonCanonicalValuation.lean. -/
namespace NT0142CommonCanonicalValuation

set_option autoImplicit false
open scoped WithZero
open Classical

variable {OC : Type*} [CommRing OC] [IsDomain OC] [IsDiscreteValuationRing OC]
variable {C : Type*} [Field C] [Algebra OC C] [IsFractionRing OC C]

noncomputable def val : Valuation C ℤᵐ⁰ :=
  (IsDiscreteValuationRing.maximalIdeal OC).valuation C

noncomputable def ord (x : C) : ℤ :=
  -WithZero.log (val (OC := OC) (C := C) x)

theorem ord_mul (x y : C) (hx : x ≠ 0) (hy : y ≠ 0) :
    ord (OC := OC) (x * y) = ord (OC := OC) x + ord (OC := OC) y := by
  have hvx : val (OC := OC) (C := C) x ≠ 0 :=
    (val (OC := OC) (C := C)).ne_zero_iff.mpr hx
  have hvy : val (OC := OC) (C := C) y ≠ 0 :=
    (val (OC := OC) (C := C)).ne_zero_iff.mpr hy
  simp only [ord, Valuation.map_mul]
  rw [WithZero.log_mul hvx hvy]
  ring

theorem ord_zpow (x : C) (n : ℤ) :
    ord (OC := OC) (x ^ n) = n * ord (OC := OC) x := by
  simp [ord, val, map_zpow₀, WithZero.log_zpow, mul_neg]

theorem ord_unit (u : OC) (hu : IsUnit u) :
    ord (OC := OC) (algebraMap OC C u) = 0 := by
  have hle : ∀ x : OC, val (OC := OC) (C := C) (algebraMap OC C x) ≤ 1 := by
    intro x
    exact (IsDiscreteValuationRing.maximalIdeal OC).valuation_le_one (K := C) x
  have hv : val (OC := OC) (C := C) (algebraMap OC C u) = 1 :=
    Valuation.Integers.one_of_isUnit' hu hle
  simp [ord, hv]

theorem ord_integral_nonneg (u : OC) (hu : u ≠ 0) :
    0 ≤ ord (OC := OC) (algebraMap OC C u) := by
  let v := val (OC := OC) (C := C)
  have hv0 : v (algebraMap OC C u) ≠ 0 :=
    v.ne_zero_iff.mpr (by simpa using (IsFractionRing.injective OC C).ne hu)
  have hvle : v (algebraMap OC C u) ≤ 1 :=
    (IsDiscreteValuationRing.maximalIdeal OC).valuation_le_one (K := C) u
  have hlog : WithZero.log (v (algebraMap OC C u)) ≤ (0 : ℤ) :=
    (WithZero.log_le_iff_le_exp hv0).2 (by simpa using hvle)
  change 0 ≤ -WithZero.log (v (algebraMap OC C u))
  omega

theorem ord_nonunit_ne_zero (u : OC) (hu0 : u ≠ 0)
    (hu : ¬ IsUnit u) : ord (OC := OC) (algebraMap OC C u) ≠ 0 := by
  let v := val (OC := OC) (C := C)
  have hv0 : v (algebraMap OC C u) ≠ 0 :=
    v.ne_zero_iff.mpr (by simpa using (IsFractionRing.injective OC C).ne hu0)
  have humem : u ∈ (IsDiscreteValuationRing.maximalIdeal OC).asIdeal := by
    simpa [IsDiscreteValuationRing.maximalIdeal,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hu
  have hvlt : v (algebraMap OC C u) < 1 := by
    exact ((IsDiscreteValuationRing.maximalIdeal OC).valuation_lt_one_iff_mem
      (K := C) u).2 humem
  intro hord
  have hlog : WithZero.log (v (algebraMap OC C u)) = 0 := by
    simpa [ord, v, val] using hord
  have hveq : v (algebraMap OC C u) = 1 := by
    rw [← WithZero.exp_log hv0, hlog, WithZero.exp_zero]
  exact (ne_of_lt hvlt) hveq

universe uQ uL uR

variable {Qp : Type uQ} [Field Qp]
variable {L : Type uL} [Field L] [Algebra Qp L]
variable [Algebra Qp C] [Algebra L C] [IsScalarTower Qp L C]
variable {RL : Type uR} [CommRing RL] [IsDomain RL]
  [Algebra RL L] [IsFractionRing RL L]

/-- The canonical valuation supplied by the common DVR restricts to the
specified normalized valuation on the actual splitting field, with the
ramification factor measured by the common value of `p`. -/
theorem canonical_ord_restricts_to_splitting_field
    (rho : RL →+* OC)
    (hcommon : ∀ r : RL,
      algebraMap OC C (rho r) = algebraMap L C (algebraMap RL L r))
    (ordL : L → ℚ)
    (π : RL) (hπ : Irreducible π)
    (hunif : ∀ x : L, x ≠ 0 → ∃ (n : ℤ) (u : RL), IsUnit u ∧
      x = (algebraMap RL L π) ^ n * algebraMap RL L u ∧
      ordL x = n * ordL (algebraMap RL L π))
    (p : Qp) (hp : p ≠ 0)
    (hpL : ordL (algebraMap Qp L p) = 1) :
    ∀ x : L, x ≠ 0 →
      (ord (OC := OC) (algebraMap L C x) : ℚ) =
        (ord (OC := OC) (algebraMap Qp C p) : ℚ) * ordL x := by
  apply NT0142CommonValuationComparison.common_valuation_on_splitting_field
    (ordC := fun x : C => (ord (OC := OC) x : ℚ))
    (rho := rho) (ordL := ordL) (π := π) (p := p)
    (hcommon := hcommon) (hπ := hπ) (hunif := hunif) (hp := hp) (hpL := hpL)
  · intro x y hx hy
    simpa only [Int.cast_add] using
      congrArg (fun z : ℤ => (z : ℚ)) (ord_mul (OC := OC) x y hx hy)
  · intro x hx n
    simpa only [Int.cast_mul] using
      congrArg (fun z : ℤ => (z : ℚ)) (ord_zpow (OC := OC) x n)
  · intro u hu
    simp [ord_unit (OC := OC) u hu]

universe uK uS

variable {K0 : Type uK} [Field K0] [Algebra Qp K0]
variable [Algebra K0 C] [IsScalarTower Qp K0 C]
variable {R : Type uS} [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [Algebra R K0] [IsFractionRing R K0]

/-- A compatible local map sends the actual source uniformizer to a nonunit
of the common valuation ring. Therefore the common value of `p` is nonzero. -/
theorem canonical_ord_p_nonzero
    (rho : R →+* OC) [IsLocalHom rho]
    (hcommon : ∀ r : R,
      algebraMap OC C (rho r) = algebraMap K0 C (algebraMap R K0 r))
    (π : R) (hπ : Irreducible π)
    (p : Qp)
    (hpR : algebraMap R K0 π = algebraMap Qp K0 p) :
    ord (OC := OC) (algebraMap Qp C p) ≠ 0 := by
  have hπK : algebraMap R K0 π ≠ 0 := by
    simpa using (IsFractionRing.injective R K0).ne hπ.ne_zero
  have hπC : algebraMap K0 C (algebraMap R K0 π) ≠ 0 := by
    simpa using (FaithfulSMul.algebraMap_injective K0 C).ne hπK
  have hρ0 : rho π ≠ 0 := by
    intro h
    have hc := hcommon π
    rw [h, map_zero] at hc
    exact hπC hc.symm
  have hπmem : π ∈ IsLocalRing.maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact hπ.not_isUnit
  have hρmem : rho π ∈ IsLocalRing.maximalIdeal OC := by
    rw [IsLocalRing.mem_maximalIdeal, map_mem_nonunits_iff rho,
      ← IsLocalRing.mem_maximalIdeal]
    exact hπmem
  have hρunit : ¬ IsUnit (rho π) := by
    simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hρmem
  have hρord := ord_nonunit_ne_zero (OC := OC) (C := C) (rho π) hρ0 hρunit
  rw [hcommon, hpR, ← IsScalarTower.algebraMap_apply Qp K0 C p] at hρord
  exact hρord

/-- The compatible source and splitting DVRs turn an actual scalar growth
equality into equality of the source slope and eigenvalue valuation. -/
theorem canonical_slope_eq_of_scalar_growth
    (rhoR : R →+* OC) [IsLocalHom rhoR]
    (hsource : ∀ r : R,
      algebraMap OC C (rhoR r) = algebraMap K0 C (algebraMap R K0 r))
    (πR : R) (hπR : Irreducible πR)
    (rhoL : RL →+* OC)
    (hsplit : ∀ r : RL,
      algebraMap OC C (rhoL r) = algebraMap L C (algebraMap RL L r))
    (ordL : L → ℚ)
    (πL : RL) (hπL : Irreducible πL)
    (hunif : ∀ x : L, x ≠ 0 → ∃ (n : ℤ) (u : RL), IsUnit u ∧
      x = (algebraMap RL L πL) ^ n * algebraMap RL L u ∧
      ordL x = n * ordL (algebraMap RL L πL))
    (p : Qp) (hp : p ≠ 0)
    (hpR : algebraMap R K0 πR = algebraMap Qp K0 p)
    (hpL : ordL (algebraMap Qp L p) = 1)
    (μ : L) (hμ : μ ≠ 0)
    (α : ℚ) (m : ℕ) (hm : 0 < m)
    (hgrowth : (ord (OC := OC)
        ((algebraMap Qp C p) ^ ((m : ℤ) * α.num)) : ℚ) =
      (ord (OC := OC) ((algebraMap L C μ) ^ (m * α.den)) : ℚ)) :
    α = ordL μ := by
  have hcompatible := canonical_ord_restricts_to_splitting_field
    (OC := OC) (C := C) rhoL hsplit ordL πL hπL hunif p hp hpL μ hμ
  have he := canonical_ord_p_nonzero (OC := OC) (C := C)
    rhoR hsource πR hπR p hpR
  apply NT0142CommonValuationComparison.slope_eq_of_common_scalar_growth
    (ordC := fun x : C => (ord (OC := OC) x : ℚ))
    (ordL := ordL) (p := p) (μ := μ) (α := α) (m := m)
    (hp := hp) (hμ := hμ) (hm := hm)
  · intro x hx n
    simpa only [Int.cast_mul] using
      congrArg (fun z : ℤ => (z : ℚ)) (ord_zpow (OC := OC) x n)
  · intro hz
    apply he
    change (ord (OC := OC) (algebraMap Qp C p) : ℚ) = 0 at hz
    exact_mod_cast hz
  · exact hcompatible
  · exact hgrowth

end NT0142CommonCanonicalValuation

/- Proof material consolidated from .workspace/tmp/NT0142CanonicalGrowthOrders.lean. -/
namespace NT0142CanonicalGrowthOrders

set_option autoImplicit false

variable {OC C : Type*} [CommRing OC] [IsDomain OC] [IsDiscreteValuationRing OC]
  [Field C] [Algebra OC C] [IsFractionRing OC C]

theorem source_order_formula (p : C) (m n : ℕ) (z : ℤ) :
    NT0142CommonCanonicalValuation.ord (OC := OC)
      ((p ^ ((m : ℤ) * z)) ^ n) =
      (n : ℤ) * ((m : ℤ) * z *
        NT0142CommonCanonicalValuation.ord (OC := OC) p) := by
  rw [← zpow_natCast, ← zpow_mul,
    NT0142CommonCanonicalValuation.ord_zpow]
  ring

theorem block_order_formula (μ : C) (m d n : ℕ) :
    NT0142CommonCanonicalValuation.ord (OC := OC)
      (μ ^ (m * (d * n))) =
      (n : ℤ) * (d : ℤ) *
        ((m : ℤ) * NT0142CommonCanonicalValuation.ord (OC := OC) μ) := by
  rw [← zpow_natCast, NT0142CommonCanonicalValuation.ord_zpow]
  push_cast
  ring

theorem uniformizer_order_formula (π : OC) (n : ℕ) :
    NT0142CommonCanonicalValuation.ord (OC := OC)
      ((algebraMap OC C π) ^ n) =
      (n : ℤ) * NT0142CommonCanonicalValuation.ord (OC := OC)
        (algebraMap OC C π) := by
  rw [← zpow_natCast, NT0142CommonCanonicalValuation.ord_zpow]

end NT0142CanonicalGrowthOrders

/- Proof material consolidated from .workspace/tmp/NT0142CanonicalTauValuation.lean. -/
namespace NT0142CanonicalTauValuation

open scoped WithZero
open NT0142CommonCanonicalValuation

variable {OC : Type*} [CommRing OC] [IsDomain OC] [IsDiscreteValuationRing OC]
variable {C : Type*} [Field C] [Algebra OC C] [IsFractionRing OC C]

theorem ord_invariant (τ : C ≃+* C) (τOC : OC ≃+* OC)
    (hτOC : ∀ x : OC, τ (algebraMap OC C x) = algebraMap OC C (τOC x)) :
    ∀ x : C, ord (OC := OC) (τ x) = ord (OC := OC) x := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible OC
  have hτπ : Irreducible (τOC π) := hπ.map τOC
  have hassoc : Associated (τOC π) π :=
    IsDiscreteValuationRing.associated_of_irreducible (R := OC) hτπ hπ
  obtain ⟨u, hu⟩ := hassoc
  have hπord : ord (OC := OC) (algebraMap OC C (τOC π)) =
      ord (OC := OC) (algebraMap OC C π) := by
    have hmul := congrArg (fun z : OC => ord (OC := OC) (algebraMap OC C z)) hu
    change ord (OC := OC) (algebraMap OC C (τOC π * (u : OC))) = _ at hmul
    rw [map_mul, ord_mul _ _
      (by simpa using (IsFractionRing.injective OC C).ne hτπ.ne_zero)
      (by simpa using (IsFractionRing.injective OC C).ne u.ne_zero),
      ord_unit _ u.isUnit] at hmul
    simpa using hmul
  have hInt : ∀ a : OC, a ≠ 0 →
      ord (OC := OC) (algebraMap OC C (τOC a)) =
        ord (OC := OC) (algebraMap OC C a) := by
    intro a ha0
    obtain ⟨n, u, ha⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hπ
    subst a
    have hu0 : algebraMap OC C (u : OC) ≠ 0 := by
      simpa using (IsFractionRing.injective OC C).ne u.ne_zero
    have hτu0 : algebraMap OC C (τOC (u : OC)) ≠ 0 := by
      simpa using (IsFractionRing.injective OC C).ne
        (τOC.injective.ne u.ne_zero)
    have hπ0 : algebraMap OC C π ≠ 0 := by
      simpa using (IsFractionRing.injective OC C).ne hπ.ne_zero
    have hτπ0 : algebraMap OC C (τOC π) ≠ 0 := by
      simpa using (IsFractionRing.injective OC C).ne hτπ.ne_zero
    simp only [map_mul, map_pow]
    rw [ord_mul _ _ hτu0 (pow_ne_zero n hτπ0),
      ord_mul _ _ hu0 (pow_ne_zero n hπ0)]
    have hτuUnit : IsUnit (τOC (u : OC)) := u.isUnit.map τOC.toRingHom
    rw [ord_unit (OC := OC) _ hτuUnit, ord_unit (OC := OC) _ u.isUnit]
    have hpτ := ord_zpow (OC := OC) (algebraMap OC C (τOC π)) (n : ℤ)
    have hp := ord_zpow (OC := OC) (algebraMap OC C π) (n : ℤ)
    have hpow : ord (OC := OC) (algebraMap OC C (τOC π) ^ n) =
        ord (OC := OC) (algebraMap OC C π ^ n) := by
      have hp' : ord (OC := OC) (algebraMap OC C π ^ n) =
          (n : ℤ) * ord (OC := OC) (algebraMap OC C π) := by
        simpa only [zpow_natCast] using hp
      have hpτ' : ord (OC := OC) (algebraMap OC C (τOC π) ^ n) =
          (n : ℤ) * ord (OC := OC) (algebraMap OC C (τOC π)) := by
        simpa only [zpow_natCast] using hpτ
      rw [hpτ', hp', hπord]
    simpa using hpow
  intro x
  obtain ⟨a, b, hb, hx⟩ := IsFractionRing.div_surjective OC x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  by_cases ha0 : a = 0
  · simp [← hx, ha0, ord]
  have hxa : x * algebraMap OC C b = algebraMap OC C a := by
    rw [← hx, div_mul_cancel₀]
    simpa using (IsFractionRing.injective OC C).ne hb0
  have hbC : algebraMap OC C b ≠ 0 := by
    simpa using (IsFractionRing.injective OC C).ne hb0
  have haC : algebraMap OC C a ≠ 0 := by
    simpa using (IsFractionRing.injective OC C).ne ha0
  have hx0 : x ≠ 0 := by
    intro h; rw [h, zero_mul] at hxa; exact haC hxa.symm
  have hτx0 : τ x ≠ 0 := by simpa using τ.injective.ne hx0
  have hτbC : τ (algebraMap OC C b) ≠ 0 := by
    simpa using τ.injective.ne hbC
  have hsum := ord_mul (OC := OC) x (algebraMap OC C b) hx0 hbC
  have hsumτ := ord_mul (OC := OC) (τ x) (τ (algebraMap OC C b)) hτx0 hτbC
  rw [hxa] at hsum
  rw [← map_mul, hxa, hτOC, hτOC] at hsumτ
  rw [hInt a ha0, hInt b hb0] at hsumτ
  omega

end NT0142CanonicalTauValuation

/- Proof material consolidated from .workspace/tmp/NT0142CanonicalTauIterates.lean. -/
namespace NT0142CanonicalTauIterates

set_option autoImplicit false

variable {OC C : Type*} [CommRing OC] [IsDomain OC] [IsDiscreteValuationRing OC]
  [Field C] [Algebra OC C] [IsFractionRing OC C]

theorem ord_invariant_iterate
    (τ : C ≃+* C) (τOC : OC ≃+* OC)
    (hτOC : ∀ x : OC,
      τ (algebraMap OC C x) = algebraMap OC C (τOC x))
    (d : ℕ) (x : C) :
    NT0142CommonCanonicalValuation.ord (OC := OC) ((τ ^ d) x) =
      NT0142CommonCanonicalValuation.ord (OC := OC) x := by
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [pow_succ']
      change NT0142CommonCanonicalValuation.ord (OC := OC) (τ ((τ ^ d) x)) = _
      rw [NT0142CanonicalTauValuation.ord_invariant τ τOC hτOC, ih]

end NT0142CanonicalTauIterates

/- Proof material consolidated from .workspace/tmp/NT0142IntegerVectorValuationConstruction.lean. -/
namespace NT0142IntegerVectorValuationConstruction

set_option autoImplicit false
open scoped Classical

universe u v w

variable {C : Type u} [Field C]
variable {V : Type v} [AddCommGroup V] [Module C V]
variable {ι : Type w} [Fintype ι]

/-- The minimum valuation of the coordinates in an actual chosen basis.
The value of the zero vector is `⊤`. -/
noncomputable def coordinateValuation (b : Module.Basis ι C V)
    (ord : AddValuation C (WithTop ℤ)) (x : V) : WithTop ℤ :=
  Finset.univ.inf fun i => ord (b.repr x i)

theorem coordinateValuation_le_coordinate (b : Module.Basis ι C V)
    (ord : AddValuation C (WithTop ℤ)) (x : V) (i : ι) :
    coordinateValuation b ord x ≤ ord (b.repr x i) := by
  exact Finset.inf_le (Finset.mem_univ i)

theorem coordinateValuation_le_iff (b : Module.Basis ι C V)
    (ord : AddValuation C (WithTop ℤ)) (x : V) (q : WithTop ℤ) :
    q ≤ coordinateValuation b ord x ↔
      ∀ i : ι, q ≤ ord (b.repr x i) := by
  constructor
  · intro h i
    exact le_trans h (coordinateValuation_le_coordinate b ord x i)
  · intro h
    exact Finset.le_inf (fun i _ => h i)

theorem coordinateValuation_zero (b : Module.Basis ι C V)
    (ord : AddValuation C (WithTop ℤ)) :
    coordinateValuation b ord (0 : V) = ⊤ := by
  simp [coordinateValuation]

theorem coordinateValuation_add (b : Module.Basis ι C V)
    (ord : AddValuation C (WithTop ℤ)) (x y : V) :
    min (coordinateValuation b ord x) (coordinateValuation b ord y) ≤
      coordinateValuation b ord (x + y) := by
  apply (coordinateValuation_le_iff b ord (x + y) _).2
  intro i
  simp only [map_add, Finsupp.add_apply]
  exact le_trans (min_le_min (coordinateValuation_le_coordinate b ord x i)
    (coordinateValuation_le_coordinate b ord y i)) (ord.map_add _ _)

theorem coordinateValuation_smul (b : Module.Basis ι C V)
    (ord : AddValuation C (WithTop ℤ)) (a : C) (x : V) :
    coordinateValuation b ord (a • x) = ord a + coordinateValuation b ord x := by
  simp only [coordinateValuation, map_smul, Finsupp.smul_apply, smul_eq_mul,
    ord.map_mul]
  by_cases ha : ord a = ⊤
  · simp [ha]
  · apply le_antisymm
    · let t : WithTop ℤ := Finset.univ.inf (fun i => ord (b.repr x i))
      have h : ∀ i : ι,
          Finset.univ.inf (fun j => ord a + ord (b.repr x j)) ≤
            ord a + ord (b.repr x i) := by
        intro i
        exact Finset.inf_le (Finset.mem_univ i)
      by_cases ht : t = ⊤
      · have hcoord : ∀ i : ι, ord (b.repr x i) = ⊤ := by
          intro i
          exact top_unique (ht ▸ Finset.inf_le (Finset.mem_univ i))
        simp [hcoord]
      · have hne : (Finset.univ : Finset ι).Nonempty := by
          by_contra h
          have hempty : (Finset.univ : Finset ι) = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
          simp [t, hempty] at ht
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf Finset.univ hne
          (fun i => ord (b.repr x i))
        change t = ord (b.repr x i) at hi
        change (Finset.univ.inf fun j => ord a + ord (b.repr x j)) ≤ ord a + t
        rw [hi]
        exact Finset.inf_le (Finset.mem_univ i)
    · apply Finset.le_inf
      intro i _
      exact add_le_add_right (Finset.inf_le (Finset.mem_univ i) :
        Finset.univ.inf (fun j => ord (b.repr x j)) ≤ ord (b.repr x i)) _

theorem coordinateValuation_top_iff (b : Module.Basis ι C V)
    (ord : AddValuation C (WithTop ℤ)) (x : V) :
    coordinateValuation b ord x = ⊤ ↔ x = 0 := by
  constructor
  · intro hx
    apply b.repr.injective
    ext i
    have hi := coordinateValuation_le_coordinate b ord x i
    rw [hx] at hi
    have htop : ord (b.repr x i) = ⊤ := top_unique hi
    simpa using (ord.top_iff).mp htop
  · rintro rfl
    exact coordinateValuation_zero b ord

end NT0142IntegerVectorValuationConstruction




namespace NT0142IntegerVectorValuationConstruction

universe uR uC uV

variable {OC : Type uR} [CommRing OC]
variable {C : Type uC} [Field C] [Algebra OC C]
variable {V : Type uV} [AddCommGroup V] [Module C V]
  [Module OC V] [IsScalarTower OC C V]

/-- Every nonzero finite lattice has an attained least vector valuation,
even if the scalar value group is rational rather than integer valued. -/
theorem fg_lattice_has_minimum_integer
    (ord : AddValuation C (WithTop ℤ))
    (val : V → WithTop ℤ)
    (hval_add : ∀ x y : V, min (val x) (val y) ≤ val (x + y))
    (hval_smul : ∀ (a : C) (x : V), val (a • x) = ord a + val x)
    (hint_nonneg : ∀ r : OC, r ≠ 0 →
      (0 : WithTop ℤ) ≤ ord (algebraMap OC C r))
    (L : Submodule OC V) (hLfg : L.FG) (hL0 : L ≠ ⊥) :
    ∃ B : WithTop ℤ, (∃ x ∈ L, x ≠ 0 ∧ val x = B) ∧
      ∀ x ∈ L, x ≠ 0 → B ≤ val x := by
  obtain ⟨S0, hS0fin, hS0span⟩ := Submodule.fg_def.mp hLfg
  let S : Set V := {x ∈ S0 | x ≠ 0}
  have hSfin : S.Finite := hS0fin.subset (fun _ hx => hx.1)
  have hSspan : Submodule.span OC S = L := by
    rw [← hS0span]
    apply le_antisymm
    · exact Submodule.span_mono (fun _ hx => hx.1)
    · rw [Submodule.span_le]
      intro x hx
      by_cases hx0 : x = 0
      · subst x
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨hx, hx0⟩
  have hSne : S.Nonempty := by
    by_contra h
    have hSempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [hSempty, Submodule.span_empty] at hSspan
    exact hL0 hSspan.symm
  have hvalsne : (hSfin.image val).toFinset.Nonempty :=
    (Set.Finite.toFinset_nonempty (hSfin.image val)).mpr
      (Set.image_nonempty.mpr hSne)
  let B : WithTop ℤ := (hSfin.image val).toFinset.inf' hvalsne id
  obtain ⟨b, hb, hbB⟩ := Finset.exists_mem_eq_inf' hvalsne id
  have hbimg : b ∈ val '' S :=
    (Set.Finite.mem_toFinset (hSfin.image val)).mp hb
  obtain ⟨y, hyS, hyval⟩ := hbimg
  refine ⟨B, ⟨y, hSspan ▸ Submodule.subset_span hyS, hyS.2, ?_⟩, ?_⟩
  · exact hyval.trans hbB.symm
  · intro x hx hx0
    rw [← hSspan] at hx
    refine (Submodule.span_induction
      (p := fun z _ => z = 0 ∨ B ≤ val z) ?_ ?_ ?_ ?_ hx).resolve_left hx0
    · intro z hz
      right
      have hzmem : val z ∈ val '' S := ⟨z, hz, rfl⟩
      exact Finset.inf'_le id
        ((Set.Finite.mem_toFinset (hSfin.image val)).mpr hzmem)
    · exact Or.inl rfl
    · intro x y _ _ ihx ihy
      by_cases hx0 : x = 0
      · subst x
        simpa using ihy
      by_cases hy0 : y = 0
      · subst y
        simpa using ihx
      by_cases hxy0 : x + y = 0
      · exact Or.inl hxy0
      · exact Or.inr (le_trans (le_min (ihx.resolve_left hx0)
          (ihy.resolve_left hy0)) (hval_add x y))
    · intro r x _ ih
      by_cases hr0 : r = 0
      · subst r
        simp
      by_cases hx0 : x = 0
      · subst x
        simp
      right
      rw [show r • x = algebraMap OC C r • x by
        exact (IsScalarTower.algebraMap_smul C r x).symm,
        hval_smul]
      exact le_trans (ih.resolve_left hx0)
        (le_add_of_nonneg_left (hint_nonneg r hr0))

end NT0142IntegerVectorValuationConstruction

namespace NT0142IntegerVectorValuationConstruction

universe uOC uCF uVec uIdx

variable {OC : Type uOC} [CommRing OC]
variable {C : Type uCF} [Field C] [Algebra OC C]
variable {V : Type uVec} [AddCommGroup V] [Module C V]
  [Module OC V] [IsScalarTower OC C V]
variable {ι : Type uIdx} [Fintype ι]

/-- Package the coordinate construction for a concrete finite lattice. -/
theorem coordinate_lattice_minimum_integer
    (b : Module.Basis ι C V) (ord : AddValuation C (WithTop ℤ))
    (hint_nonneg : ∀ r : OC, r ≠ 0 →
      (0 : WithTop ℤ) ≤ ord (algebraMap OC C r))
    (L : Submodule OC V) (hLfg : L.FG) (hL0 : L ≠ ⊥) :
    ∃ B : WithTop ℤ,
      (∃ x ∈ L, x ≠ 0 ∧ coordinateValuation b ord x = B) ∧
      ∀ x ∈ L, x ≠ 0 → B ≤ coordinateValuation b ord x := by
  exact fg_lattice_has_minimum_integer ord (coordinateValuation b ord)
    (coordinateValuation_add b ord) (coordinateValuation_smul b ord)
    hint_nonneg L hLfg hL0

end NT0142IntegerVectorValuationConstruction

/- Proof material consolidated from .workspace/tmp/NT0142CanonicalIntegerAddValuation.lean. -/
namespace NT0142CanonicalIntegerAddValuation

open NT0142CommonCanonicalValuation
open scoped Classical WithZero

variable {OC : Type*} [CommRing OC] [IsDomain OC] [IsDiscreteValuationRing OC]
variable {C : Type*} [Field C] [Algebra OC C] [IsFractionRing OC C]

private noncomputable def ordTopDef (x : C) : WithTop ℤ :=
  if x = 0 then ⊤ else (ord (OC := OC) x : ℤ)

private theorem ordTopDef_add (x y : C) :
    min (ordTopDef (OC := OC) x) (ordTopDef (OC := OC) y) ≤
      ordTopDef (OC := OC) (x + y) := by
  by_cases hx : x = 0
  · subst x; simp [ordTopDef]
  by_cases hy : y = 0
  · subst y; simp [ordTopDef]
  by_cases hxy : x + y = 0
  · simp [ordTopDef, hxy]
  have hvx : val (OC := OC) (C := C) x ≠ 0 :=
    (val (OC := OC) (C := C)).ne_zero_iff.mpr hx
  have hvy : val (OC := OC) (C := C) y ≠ 0 :=
    (val (OC := OC) (C := C)).ne_zero_iff.mpr hy
  have hvxy : val (OC := OC) (C := C) (x + y) ≠ 0 :=
    (val (OC := OC) (C := C)).ne_zero_iff.mpr hxy
  have hvadd := (val (OC := OC) (C := C)).map_add x y
  have hlog : WithZero.log (val (OC := OC) (C := C) (x + y)) ≤
      max (WithZero.log (val (OC := OC) (C := C) x))
        (WithZero.log (val (OC := OC) (C := C) y)) := by
    rw [le_max_iff]
    rcases (le_max_iff.mp hvadd) with h | h
    · exact Or.inl ((WithZero.log_le_log hvxy hvx).2 h)
    · exact Or.inr ((WithZero.log_le_log hvxy hvy).2 h)
  have hord : min (ord (OC := OC) x) (ord (OC := OC) y) ≤
      ord (OC := OC) (x + y) := by
    dsimp [ord]
    omega
  simpa [ordTopDef, hx, hy, hxy] using
    (show (↑(min (ord (OC := OC) x) (ord (OC := OC) y)) : WithTop ℤ) ≤
      ↑(ord (OC := OC) (x + y)) from WithTop.coe_le_coe.mpr hord)

noncomputable def ordTop : AddValuation C (WithTop ℤ) :=
  AddValuation.of (ordTopDef (OC := OC)) (by simp [ordTopDef])
    (by simp [ordTopDef, ord, val])
    (ordTopDef_add (OC := OC)) (by
      intro x y
      by_cases hx : x = 0
      · simp [ordTopDef, hx]
      by_cases hy : y = 0
      · simp [ordTopDef, hy]
      simp [ordTopDef, hx, hy, mul_ne_zero hx hy,
        ord_mul (OC := OC) x y hx hy])

end NT0142CanonicalIntegerAddValuation

namespace NT0142CanonicalIntegerAddValuation

open NT0142CommonCanonicalValuation

variable {OC : Type*} [CommRing OC] [IsDomain OC] [IsDiscreteValuationRing OC]
variable {C : Type*} [Field C] [Algebra OC C] [IsFractionRing OC C]

theorem ordTop_ne_top (x : C) (hx : x ≠ 0) :
    ordTop (OC := OC) x ≠ ⊤ := by
  simp [ordTop, ordTopDef, hx]

theorem ordTop_eq_coe_ord (x : C) (hx : x ≠ 0) :
    ordTop (OC := OC) x = (ord (OC := OC) x : WithTop ℤ) := by
  simp [ordTop, ordTopDef, hx]

theorem ordTop_integral_nonneg (u : OC) (hu : u ≠ 0) :
    (0 : WithTop ℤ) ≤ ordTop (OC := OC) (algebraMap OC C u) := by
  rw [ordTop_eq_coe_ord _ (by simpa using (IsFractionRing.injective OC C).ne hu)]
  exact WithTop.coe_le_coe.mpr (ord_integral_nonneg (OC := OC) u hu)

variable {V : Type*} [AddCommGroup V] [Module C V]
variable {ι : Type*} [Fintype ι]

noncomputable def vectorValuation (b : Module.Basis ι C V) (x : V) : WithTop ℤ :=
  NT0142IntegerVectorValuationConstruction.coordinateValuation b (ordTop (OC := OC)) x

theorem vectorValuation_add (b : Module.Basis ι C V) (x y : V) :
    min (vectorValuation (OC := OC) b x) (vectorValuation (OC := OC) b y) ≤
      vectorValuation (OC := OC) b (x + y) :=
  NT0142IntegerVectorValuationConstruction.coordinateValuation_add b (ordTop (OC := OC)) x y

theorem vectorValuation_smul (b : Module.Basis ι C V) (a : C) (x : V) :
    vectorValuation (OC := OC) b (a • x) =
      ordTop (OC := OC) a + vectorValuation (OC := OC) b x :=
  NT0142IntegerVectorValuationConstruction.coordinateValuation_smul b (ordTop (OC := OC)) a x

theorem vectorValuation_ne_top (b : Module.Basis ι C V) (x : V) (hx : x ≠ 0) :
    vectorValuation (OC := OC) b x ≠ ⊤ := by
  exact (NT0142IntegerVectorValuationConstruction.coordinateValuation_top_iff
    b (ordTop (OC := OC)) x).not.mpr hx

end NT0142CanonicalIntegerAddValuation

namespace NT0142CanonicalIntegerAddValuation

open NT0142CommonCanonicalValuation
open scoped Classical

variable {OC : Type*} [CommRing OC] [IsDomain OC] [IsDiscreteValuationRing OC]
variable {C : Type*} [Field C] [Algebra OC C] [IsFractionRing OC C]
variable {V : Type*} [AddCommGroup V] [Module C V]
variable {ι : Type*} [Fintype ι]

noncomputable def intVectorValuation (b : Module.Basis ι C V) (x : V) : ℤ :=
  (vectorValuation (OC := OC) b x).untop₀

theorem intVectorValuation_add (b : Module.Basis ι C V) (x y : V)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (intVectorValuation (OC := OC) b x)
      (intVectorValuation (OC := OC) b y) ≤
      intVectorValuation (OC := OC) b (x + y) := by
  have h := WithTop.untop₀_le_untop₀
    (vectorValuation_ne_top b (x + y) hxy)
    (vectorValuation_add (OC := OC) b x y)
  simpa [intVectorValuation,
    WithTop.untop₀_min (vectorValuation_ne_top b x hx)
      (vectorValuation_ne_top b y hy)] using h

theorem intVectorValuation_smul (b : Module.Basis ι C V) (a : C) (x : V)
    (ha : a ≠ 0) (hx : x ≠ 0) :
    intVectorValuation (OC := OC) b (a • x) =
      ord (OC := OC) a + intVectorValuation (OC := OC) b x := by
  rw [intVectorValuation, vectorValuation_smul]
  rw [WithTop.untop₀_add (ordTop_ne_top a ha) (vectorValuation_ne_top b x hx)]
  simp [intVectorValuation, ordTop_eq_coe_ord a ha]

end NT0142CanonicalIntegerAddValuation


namespace NT0142CanonicalIntegerAddValuation

open NT0142CommonCanonicalValuation

variable {OC : Type*} [CommRing OC] [IsDomain OC] [IsDiscreteValuationRing OC]
variable {C : Type*} [Field C] [Algebra OC C] [IsFractionRing OC C]
variable {V : Type*} [AddCommGroup V] [Module C V]
  [Module OC V] [IsScalarTower OC C V]
variable {ι : Type*} [Fintype ι]

theorem finite_lattice_minimum (b : Module.Basis ι C V)
    (L : Submodule OC V) (hLfg : L.FG) (hL0 : L ≠ ⊥) :
    ∃ B : ℤ, (∃ x ∈ L, x ≠ 0 ∧ intVectorValuation (OC := OC) b x = B) ∧
      ∀ x ∈ L, x ≠ 0 → B ≤ intVectorValuation (OC := OC) b x := by
  exact NT0142SlopeLatticeUniquenessActual.fg_lattice_has_minimum
    (ord (OC := OC)) (intVectorValuation (OC := OC) b)
    (intVectorValuation_add b) (intVectorValuation_smul b)
    (ord_integral_nonneg (OC := OC)) (IsFractionRing.injective OC C)
    L hLfg hL0

end NT0142CanonicalIntegerAddValuation


namespace NT0142CanonicalIntegerAddValuation

variable {OC : Type*} [CommRing OC] [IsDomain OC] [IsDiscreteValuationRing OC]
variable {C : Type*} [Field C] [Algebra OC C] [IsFractionRing OC C]

theorem ordTop_invariant (τ : C ≃+* C) (τOC : OC ≃+* OC)
    (hτOC : ∀ x : OC, τ (algebraMap OC C x) = algebraMap OC C (τOC x))
    (x : C) : ordTop (OC := OC) (τ x) = ordTop (OC := OC) x := by
  by_cases hx : x = 0
  · subst x; simp [ordTop]
  rw [ordTop_eq_coe_ord _ (by simpa using τ.injective.ne hx), ordTop_eq_coe_ord _ hx,
    NT0142CanonicalTauValuation.ord_invariant τ τOC hτOC x]

end NT0142CanonicalIntegerAddValuation


namespace NT0142CanonicalIntegerAddValuation

variable {OC : Type*} [CommRing OC] [IsDomain OC] [IsDiscreteValuationRing OC]
variable {C : Type*} [Field C] [Algebra OC C] [IsFractionRing OC C]
variable {V : Type*} [AddCommGroup V] [Module C V] [Module.Finite C V]
  [Module OC V] [IsScalarTower OC C V]

noncomputable def chosenIntVectorValuation (x : V) : ℤ :=
  letI : Fintype (Module.Free.ChooseBasisIndex C V) :=
    Module.Free.ChooseBasisIndex.fintype C V
  intVectorValuation (OC := OC) (Module.Free.chooseBasis C V) x

theorem chosenIntVectorValuation_add (x y : V)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (chosenIntVectorValuation (OC := OC) (C := C) x)
      (chosenIntVectorValuation (OC := OC) (C := C) y) ≤
      chosenIntVectorValuation (OC := OC) (C := C) (x + y) := by
  letI : Fintype (Module.Free.ChooseBasisIndex C V) :=
    Module.Free.ChooseBasisIndex.fintype C V
  exact intVectorValuation_add (Module.Free.chooseBasis C V) x y hx hy hxy

theorem chosenIntVectorValuation_smul (a : C) (x : V)
    (ha : a ≠ 0) (hx : x ≠ 0) :
    chosenIntVectorValuation (OC := OC) (C := C) (a • x) =
      NT0142CommonCanonicalValuation.ord (OC := OC) a +
        chosenIntVectorValuation (OC := OC) (C := C) x := by
  letI : Fintype (Module.Free.ChooseBasisIndex C V) :=
    Module.Free.ChooseBasisIndex.fintype C V
  exact intVectorValuation_smul (Module.Free.chooseBasis C V) a x ha hx

end NT0142CanonicalIntegerAddValuation

/- Proof material consolidated from .workspace/tmp/NT0142PoweredActualScalarRealization.lean. -/
namespace NT0142PoweredActualScalarRealization

set_option autoImplicit false
open scoped TensorProduct

universe u v w

section Iterate

variable {K : Type u} [Semiring K] (σ : K ≃+* K)
variable {V : Type v} [AddCommMonoid V] [Module K V]

/-- The positive (or zero) iterate of a semilinear endomorphism, with the
corresponding iterate of its scalar automorphism. -/
def semilinearIterate (φ : V →ₛₗ[(σ : K →+* K)] V) (m : ℕ) :
    V →ₛₗ[((σ ^ m : K ≃+* K) : K →+* K)] V where
  toFun := (⇑φ)^[m]
  map_add' x y := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_add]
  map_smul' c x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        map_smulₛₗ]
      simp [pow_succ']

@[simp] theorem semilinearIterate_apply
    (φ : V →ₛₗ[(σ : K →+* K)] V) (m : ℕ) (x : V) :
    semilinearIterate σ φ m x = (⇑φ)^[m] x := rfl

end Iterate

section Extension

variable {K : Type u} [Field K] (σ : K ≃+* K)
variable {C : Type v} [Field C] [Algebra K C] (τ : C ≃+* C)
variable {V : Type w} [AddCommGroup V] [Module K V]

private def tensorTwistBilinear
    (φ : V →ₛₗ[(σ : K →+* K)] V) : C →+ V →+ C ⊗[K] V where
  toFun c :=
    { toFun := fun x => τ c ⊗ₜ[K] φ x
      map_zero' := by simp
      map_add' := by intros; simp only [map_add, TensorProduct.tmul_add] }
  map_zero' := by ext x; simp
  map_add' c d := by
    apply AddMonoidHom.ext
    intro x
    change τ (c + d) ⊗ₜ[K] φ x = _
    rw [map_add]
    exact TensorProduct.add_tmul (R := K) (τ c) (τ d) (φ x)

private theorem tensorTwistBilinear_balanced
    (hτ : ∀ x : K, τ (algebraMap K C x) = algebraMap K C (σ x))
    (φ : V →ₛₗ[(σ : K →+* K)] V) (r : K) (c : C) (x : V) :
    tensorTwistBilinear σ τ φ (r • c) x =
      tensorTwistBilinear σ τ φ c (r • x) := by
  dsimp [tensorTwistBilinear]
  rw [Algebra.smul_def]
  change τ (algebraMap K C r * c) ⊗ₜ[K] φ x = τ c ⊗ₜ[K] φ (r • x)
  rw [map_mul, hτ, φ.map_smulₛₗ, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul', Algebra.smul_def]
  rfl

/-- Scalar extension of a semilinear endomorphism along a compatible
coefficient automorphism. -/
noncomputable def tensorTwist
    (hτ : ∀ x : K, τ (algebraMap K C x) = algebraMap K C (σ x))
    (φ : V →ₛₗ[(σ : K →+* K)] V) :
    C ⊗[K] V →ₛₗ[(τ : C →+* C)] C ⊗[K] V where
  toFun := TensorProduct.liftAddHom (tensorTwistBilinear σ τ φ)
    (tensorTwistBilinear_balanced σ τ hτ φ)
  map_add' := map_add _
  map_smul' c z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy, smul_add]
    | tmul d x =>
      change τ (c * d) ⊗ₜ[K] φ x = τ c • (τ d ⊗ₜ[K] φ x)
      rw [map_mul, TensorProduct.smul_tmul']
      rfl

@[simp] theorem tensorTwist_tmul
    (hτ : ∀ x : K, τ (algebraMap K C x) = algebraMap K C (σ x))
    (φ : V →ₛₗ[(σ : K →+* K)] V) (c : C) (x : V) :
    tensorTwist σ τ hτ φ (c ⊗ₜ[K] x) = τ c ⊗ₜ[K] φ x := rfl

/-- The canonical scalar-extension map. -/
noncomputable def scalarExtensionMap : V →ₛₗ[(algebraMap K C)] C ⊗[K] V where
  toFun x := 1 ⊗ₜ[K] x
  map_add' := by intros; simp only [TensorProduct.tmul_add]
  map_smul' c x := by
    change 1 ⊗ₜ[K] (c • x) = algebraMap K C c • (1 ⊗ₜ[K] x)
    rw [TensorProduct.tmul_smul]
    change (c • (1 : C)) ⊗ₜ[K] x = (algebraMap K C c * 1) ⊗ₜ[K] x
    rw [Algebra.smul_def]

@[simp] theorem scalarExtensionMap_apply (x : V) :
    scalarExtensionMap (K := K) (C := C) x = 1 ⊗ₜ[K] x := rfl

/-- The canonical scalar-extension map intertwines a source semilinear map
with its actual scalar extension. -/
theorem scalarExtensionMap_semiconj
    (hτ : ∀ x : K, τ (algebraMap K C x) = algebraMap K C (σ x))
    (φ : V →ₛₗ[(σ : K →+* K)] V) :
    Function.Semiconj (scalarExtensionMap (K := K) (C := C)) φ
      (tensorTwist σ τ hτ φ) := by
  intro x
  change 1 ⊗ₜ[K] φ x = τ 1 ⊗ₜ[K] φ x
  rw [map_one]

/-- Powered form needed by Exercise 8.4.1: if `τ` extends `σ^m`, the actual
`τ`-semilinear operator on the common scalar extension is the scalar extension
of the `m`-th Frobenius iterate, and the canonical map commutes with it. -/
theorem powered_scalar_realization
    (φ : V →ₛₗ[(σ : K →+* K)] V) (m : ℕ)
    (hτ : ∀ x : K,
      τ (algebraMap K C x) = algebraMap K C ((⇑σ)^[m] x)) :
    let φm := semilinearIterate σ φ m
    let F := tensorTwist (σ ^ m) τ (by
      intro x
      simpa using hτ x) φm
    ∀ x : V,
      F (scalarExtensionMap (K := K) (C := C) x) =
        scalarExtensionMap (K := K) (C := C) ((⇑φ)^[m] x) := by
  dsimp
  intro x
  simp

end Extension

end NT0142PoweredActualScalarRealization


namespace NT0142PoweredActualScalarRealization

set_option autoImplicit false
open scoped TensorProduct

universe uQ uK uC uD

section ActualFormula

variable {Qp : Type uQ} [Field Qp]
variable {K0 : Type uK} [Field K0] [Algebra Qp K0]
variable {C : Type uC} [Field C] [Algebra Qp C] [Algebra K0 C]
variable [IsScalarTower Qp K0 C]
variable {D : Type uD} [AddCommGroup D] [Module Qp D]
variable {V : Type*} [AddCommGroup V] [Module K0 V]

/-- Under the tensor presentation of the source isocrystal, its powered scalar
extension is the actual coefficient twist followed by the scalar extension of
`T^m`.  This is the formula used to identify the common-field operator with
its generalized eigenvalue blocks. -/
theorem powered_tensor_action
    (σ : K0 ≃+* K0) (T : Module.End Qp D) (m : ℕ)
    (φ : V →ₛₗ[(σ : K0 →+* K0)] V)
    (e : V ≃ₗ[K0] (K0 ⊗[Qp] D))
    (hφ : ∀ (c : K0) (d : D),
      e (φ (e.symm (c ⊗ₜ d))) = σ c ⊗ₜ T d)
    (c : K0) (d : D) :
    e ((⇑φ)^[m] (e.symm (c ⊗ₜ d))) =
      (⇑σ)^[m] c ⊗ₜ[Qp] ((T ^ m) d) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply', pow_succ', Module.End.mul_apply]
      have hinside : (⇑φ)^[m] (e.symm (c ⊗ₜ[Qp] d)) =
          e.symm ((⇑σ)^[m] c ⊗ₜ[Qp] ((T ^ m) d)) := by
        apply e.injective
        simpa using ih
      rw [hinside, hφ]
      congr 1
      simp [Function.iterate_succ_apply']

end ActualFormula

end NT0142PoweredActualScalarRealization

/- Proof material consolidated from .workspace/tmp/NT0142CanonicalSampledProjectionComparison.lean. -/
namespace NT0142CanonicalSampledProjectionComparison

set_option autoImplicit false
open scoped Classical

variable {OC C V : Type*}
  [CommRing OC] [IsDomain OC] [IsDiscreteValuationRing OC]
  [Field C] [Algebra OC C] [IsFractionRing OC C]
  [AddCommGroup V] [Module C V] [Module.Finite C V]
  [Module OC V] [IsScalarTower OC C V]

theorem canonical_sampled_projected_slope_eq
    (τ : C ≃+* C) (τOC : OC ≃+* OC)
    (hτOC : ∀ x : OC,
      τ (algebraMap OC C x) = algebraMap OC C (τOC x))
    (F0 : V →ₛₗ[(τ : C →+* C)] V)
    (hF0inj : Function.Injective F0)
    (P : Module.End C V) (hcomm0 : ∀ x, P (F0 x) = F0 (P x))
    (L LI M : Submodule OC V)
    (hLI : (LI : Set V) = P '' (L : Set V))
    (hLIfg : LI.FG) (hLI0 : LI ≠ ⊥)
    (hMfg : M.FG)
    (hcontain : Submodule.span C (LI : Set V) ≤
      Submodule.span C (M : Set V))
    (π : OC) (hπ : Irreducible π)
    (p : C) (hp : p ≠ 0)
    (μ : C) (hμ : μ ≠ 0)
    (m d : ℕ) (hd : d ≠ 0) (z : ℤ)
    (hsource : ∀ n : ℕ,
      Submodule.span OC ((F0^[n * d]) '' (L : Set V)) =
        Submodule.span OC
          (((p ^ (((m * n : ℕ) : ℤ) * z)) • ·) '' (L : Set V)))
    (hblock : ∀ n : ℕ, (F0^[n]) '' (M : Set V) =
      ((μ ^ (m * n)) • ·) '' (M : Set V)) :
    (((m : ℤ) * z * NT0142CommonCanonicalValuation.ord (OC := OC) p : ℤ) : ℚ) /
      d =
    (((m : ℤ) * NT0142CommonCanonicalValuation.ord (OC := OC) μ : ℤ) : ℚ) := by
  let F := NT0142PoweredActualScalarRealization.semilinearIterate τ F0 d
  have hiterinj (j : ℕ) : Function.Injective ((⇑F0)^[j]) := by
    induction j with
    | zero => exact Function.injective_id
    | succ n ih =>
        intro x y hxy
        apply ih
        apply hF0inj
        simpa only [Function.iterate_succ_apply'] using hxy
  have hFinj : Function.Injective F := hiterinj d
  have hitercomm (j : ℕ) (x : V) :
      P ((⇑F0)^[j] x) = (⇑F0)^[j] (P x) := by
    induction j with
    | zero => rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply', hcomm0,
          Function.iterate_succ_apply', ih]
  have hcomm : ∀ x, P (F x) = F (P x) := by
    intro x
    change P ((⇑F0)^[d] x) = (⇑F0)^[d] (P x)
    exact hitercomm d x
  let a : C := p ^ ((m : ℤ) * z)
  have ha : a ≠ 0 := zpow_ne_zero _ hp
  have hsourceIter : ∀ n,
      Submodule.span OC (F^[n] '' (L : Set V)) =
        Submodule.span OC (((a ^ n) • ·) '' (L : Set V)) := by
    intro n
    exact NT0142SampledGrowthReindex.source_growth_reindex
      F0 L p m d z hsource n
  have hsourceOne : Submodule.span OC (F '' (L : Set V)) =
      Submodule.span OC ((a • ·) '' (L : Set V)) := by
    simpa using hsourceIter 1
  let b : ℕ → C := fun n => μ ^ (m * (d * n))
  have hb : ∀ n, b n ≠ 0 := fun n => pow_ne_zero _ hμ
  have hMgrowth : ∀ n, (⇑F)^[n] '' (M : Set V) =
      (b n • ·) '' (M : Set V) :=
    NT0142SampledGrowthReindex.block_growth_reindex F0 M μ m d hblock
  let v : V → ℤ := NT0142CanonicalIntegerAddValuation.chosenIntVectorValuation
    (OC := OC) (C := C) (V := V)
  let o : C → ℤ := NT0142CommonCanonicalValuation.ord (OC := OC)
  have hvaladd := NT0142CanonicalIntegerAddValuation.chosenIntVectorValuation_add
    (OC := OC) (C := C) (V := V)
  have hvalsmul := NT0142CanonicalIntegerAddValuation.chosenIntVectorValuation_smul
    (OC := OC) (C := C) (V := V)
  have hordtau : ∀ x : C, o ((τ ^ d) x) = o x :=
    NT0142CanonicalTauIterates.ord_invariant_iterate τ τOC hτOC d
  have hresult := NT0142RelativeSaturation.relative_projected_slope_eq
    (R := OC) (K := C) (V := V)
    (τ ^ d) F hFinj P hcomm L LI M hLI hLIfg hLI0 hMfg hcontain
    π hπ a ha hsourceOne hsourceIter b hb hMgrowth o v
    hvaladd hvalsmul
    (NT0142CommonCanonicalValuation.ord_integral_nonneg (OC := OC))
    hordtau
    (m * z * o p) (m * o μ) (o (algebraMap OC C π))
    d 1 hd (by norm_num)
    (by intro n; simpa [a, o] using
      (NT0142CanonicalGrowthOrders.source_order_formula (OC := OC) p m n z))
    (by intro n; simpa [b, o] using
      (NT0142CanonicalGrowthOrders.block_order_formula (OC := OC) μ m d n))
    (by intro n; simpa [o] using
      (NT0142CanonicalGrowthOrders.uniformizer_order_formula (OC := OC) π n))
  simpa [a, b, o, v] using hresult

end NT0142CanonicalSampledProjectionComparison

/- Proof material consolidated from .workspace/tmp/NT0142SlopeArithmeticFinish.lean. -/
namespace NT0142SlopeArithmeticFinish

set_option autoImplicit false

theorem slope_eq_of_powered_common_valuation
    (α β : ℚ) (m : ℕ) (hm : 0 < m)
    (vp : ℤ) (hvp : vp ≠ 0) (vμ : ℤ)
    (hμ : (vμ : ℚ) = (vp : ℚ) * β)
    (hgrowth : (((m : ℤ) * α.num * vp : ℤ) : ℚ) / α.den =
      (((m : ℤ) * vμ : ℤ) : ℚ)) :
    α = β := by
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  have hvpQ : (vp : ℚ) ≠ 0 := by exact_mod_cast hvp
  have hden : (α.den : ℚ) ≠ 0 := by exact_mod_cast α.den_ne_zero
  have hα : (α.num : ℚ) / α.den = α := α.num_div_den
  simp only [Int.cast_mul, Int.cast_natCast] at hgrowth
  have hratio : (α.num : ℚ) * (vp : ℚ) / α.den = α * vp := by
    calc
      _ = ((α.num : ℚ) / α.den) * vp := by ring
      _ = α * vp := by rw [hα]
  have hgrowth' : (m : ℚ) * ((α.num : ℚ) * vp / α.den) =
      (m : ℚ) * vμ := by
    convert hgrowth using 1 <;> ring
  rw [hratio, hμ] at hgrowth'
  have hprod : (m : ℚ) * vp * α = (m : ℚ) * vp * β := by
    calc
      _ = (m : ℚ) * (α * vp) := by ring
      _ = (m : ℚ) * (vp * β) := hgrowth'
      _ = (m : ℚ) * vp * β := by ring
  exact mul_left_cancel₀ (mul_ne_zero hmQ hvpQ) hprod

end NT0142SlopeArithmeticFinish

/- Proof material consolidated from .workspace/tmp/NT0142ProjectedMatchFromGrowth.lean. -/
namespace NT0142ProjectedMatchFromGrowth

set_option autoImplicit false
open scoped Classical

variable {OC C V : Type*}
  [CommRing OC] [IsDomain OC] [IsDiscreteValuationRing OC]
  [Field C] [Algebra OC C] [IsFractionRing OC C]
  [AddCommGroup V] [Module C V] [Module.Finite C V]
  [Module OC V] [IsScalarTower OC C V]

theorem slope_eq_of_projected_growth
    (α β : ℚ)
    (τ : C ≃+* C) (τOC : OC ≃+* OC)
    (hτOC : ∀ x : OC,
      τ (algebraMap OC C x) = algebraMap OC C (τOC x))
    (F0 : V →ₛₗ[(τ : C →+* C)] V)
    (hF0inj : Function.Injective F0)
    (P : Module.End C V) (hcomm0 : ∀ x, P (F0 x) = F0 (P x))
    (L LI M : Submodule OC V)
    (hLI : (LI : Set V) = P '' (L : Set V))
    (hLIfg : LI.FG) (hLI0 : LI ≠ ⊥)
    (hMfg : M.FG)
    (hcontain : Submodule.span C (LI : Set V) ≤
      Submodule.span C (M : Set V))
    (π : OC) (hπ : Irreducible π)
    (p : C) (hp : p ≠ 0)
    (vp : ℤ)
    (hvp : vp = NT0142CommonCanonicalValuation.ord (OC := OC) p)
    (hvp0 : vp ≠ 0)
    (μ : C) (hμ : μ ≠ 0)
    (hμord : (NT0142CommonCanonicalValuation.ord (OC := OC) μ : ℚ) =
      (vp : ℚ) * β)
    (m : ℕ) (hm : 0 < m)
    (hsource : ∀ n : ℕ,
      Submodule.span OC ((F0^[n * α.den]) '' (L : Set V)) =
        Submodule.span OC
          (((p ^ (((m * n : ℕ) : ℤ) * α.num)) • ·) '' (L : Set V)))
    (hblock : ∀ n : ℕ, (F0^[n]) '' (M : Set V) =
      ((μ ^ (m * n)) • ·) '' (M : Set V)) :
    α = β := by
  have hden : α.den ≠ 0 := α.den_ne_zero
  have hgrowth :=
    NT0142CanonicalSampledProjectionComparison.canonical_sampled_projected_slope_eq
      τ τOC hτOC F0 hF0inj P hcomm0 L LI M hLI hLIfg hLI0
      hMfg hcontain π hπ p hp μ hμ m α.den hden α.num hsource hblock
  have hgrowth' :
      (((m : ℤ) * α.num * vp : ℤ) : ℚ) / α.den =
        (((m : ℤ) * NT0142CommonCanonicalValuation.ord (OC := OC) μ : ℤ) : ℚ) := by
    simpa only [hvp] using hgrowth
  exact NT0142SlopeArithmeticFinish.slope_eq_of_powered_common_valuation
    α β m hm vp hvp0 (NT0142CommonCanonicalValuation.ord (OC := OC) μ)
    hμord hgrowth'

end NT0142ProjectedMatchFromGrowth

/- Proof material consolidated from .workspace/tmp/NT0142FiniteSpectrumMatchAssembly.lean. -/
namespace NT0142FiniteSpectrumMatchAssembly

set_option autoImplicit false
open scoped Classical TensorProduct

variable {Qp C OC D : Type*}
  [Field Qp] [Field C] [Algebra Qp C]
  [CommRing OC] [IsDomain OC] [IsDiscreteValuationRing OC]
  [Algebra OC C] [IsFractionRing OC C]
  [AddCommGroup D] [Module Qp D] [Module.Finite Qp D]

theorem slope_ranks_eq_of_block_growth
    (T : Module.End Qp D) (evs : Multiset C)
    (hsplit : T.charpoly.map (algebraMap Qp C) =
      (evs.map fun μ : C => Polynomial.X - Polynomial.C μ).prod)
    (hcard : evs.card = Module.finrank Qp D)
    (s : ℚ → ℕ) (hsfinite : (Function.support s).Finite)
    (hstotal : ∑ᶠ q, s q = Module.finrank Qp D)
    (τ : C ≃+* C) (τOC : OC ≃+* OC)
    (hτOC : ∀ x : OC,
      τ (algebraMap OC C x) = algebraMap OC C (τOC x))
    (F0 : (C ⊗[Qp] D) →ₛₗ[(τ : C →+* C)] (C ⊗[Qp] D))
    (hF0inj : Function.Injective F0)
    (hτevs : ∀ μ ∈ evs, τ μ = μ)
    (hFblock : ∀ μ ∈ evs, ∀ x ∈ Module.End.maxGenEigenspace
      (T.baseChange C) μ,
      F0 x ∈ Module.End.maxGenEigenspace (T.baseChange C) μ)
    (hμ0 : ∀ μ ∈ evs, μ ≠ 0)
    (m : ℕ) (hm : 0 < m)
    (p : C) (hp : p ≠ 0)
    (vp : ℤ)
    (hvp : vp = NT0142CommonCanonicalValuation.ord (OC := OC) p)
    (hvp0 : vp ≠ 0)
    (ord : C → ℚ)
    (hord : ∀ μ ∈ evs, μ ≠ 0 →
      (NT0142CommonCanonicalValuation.ord (OC := OC) μ : ℚ) =
        (vp : ℚ) * ord μ)
    (LR : ℚ → Submodule OC (C ⊗[Qp] D))
    (hLRfg : ∀ q, (LR q).FG)
    (U : ℚ → Submodule C (C ⊗[Qp] D))
    (hUspan : ∀ q, U q = Submodule.span C (LR q : Set (C ⊗[Qp] D)))
    (hUrank : ∀ q, Module.finrank C (U q) = s q)
    (hsource : ∀ q n,
      Submodule.span OC ((F0^[n * q.den]) '' (LR q : Set (C ⊗[Qp] D))) =
        Submodule.span OC
          (((p ^ (((m * n : ℕ) : ℤ) * q.num)) • ·) ''
            (LR q : Set (C ⊗[Qp] D))))
    (BM : C → Submodule OC (C ⊗[Qp] D))
    (hBMfg : ∀ μ ∈ evs, (BM μ).FG)
    (hBMspan : ∀ μ ∈ evs,
      Submodule.span C (BM μ : Set (C ⊗[Qp] D)) =
        Module.End.maxGenEigenspace (T.baseChange C) μ)
    (hBMgrowth : ∀ μ : C, μ ∈ evs → ∀ n : ℕ,
      ((⇑F0)^[n] '' (BM μ : Set _)) =
        ((fun x : C ⊗[Qp] D => (μ ^ (m * n)) • x) '' (BM μ : Set _))) :
    ∀ q, s q = (evs.filter fun μ => ord μ = q).card := by
  classical
  let B := fun μ : {μ : C // μ ∈ evs.toFinset} =>
    Module.End.maxGenEigenspace (T.baseChange C) μ.1
  obtain ⟨hind, hspan⟩ :=
    NT0142SpectralFiniteDecomposition.split_spectral_blocks_independent_spanning
      T evs hsplit hcard
  have hmatch : ∀ q (μ : {μ : C // μ ∈ evs.toFinset}),
      (∃ x ∈ U q,
        NT0142ActualProjectionRankAssembly.coordinateProjection B hind hspan μ x ≠ 0) →
      q = ord μ.1 := by
    intro q μ hx
    obtain ⟨x, hxU, hPx⟩ := hx
    let P := NT0142ActualProjectionRankAssembly.coordinateProjection B hind hspan μ
    have hμmem : μ.1 ∈ evs := Multiset.mem_toFinset.mp μ.2
    let M := BM μ.1
    have hMfg := hBMfg μ.1 hμmem
    have hMspan := hBMspan μ.1 hμmem
    have hMgrowth := hBMgrowth μ.1 hμmem
    let LI := Submodule.map (P.restrictScalars OC) (LR q)
    have hPxspan : x ∈ Submodule.span C (LR q : Set (C ⊗[Qp] D)) :=
      (hUspan q).symm ▸ hxU
    have hLI0 : LI ≠ ⊥ :=
      NT0142ProjectionFromSlopeSpan.projected_lattice_nonzero_of_slope_vector
        P (LR q) x hPxspan hPx
    have hLIimg : (LI : Set (C ⊗[Qp] D)) =
        P '' (LR q : Set (C ⊗[Qp] D)) := rfl
    have hLIfg : LI.FG := (hLRfg q).map (P.restrictScalars OC)
    have hcontain : Submodule.span C (LI : Set (C ⊗[Qp] D)) ≤
        Submodule.span C (M : Set (C ⊗[Qp] D)) := by
      rw [hMspan]
      change Submodule.span C (LI : Set _) ≤ B μ
      rw [← NT0142ActualProjectionRankAssembly.coordinateProjection_range
        B hind hspan μ]
      exact NT0142ProjectionFromSlopeSpan.projected_span_contained_in_range
        P (LR q)
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible OC
    have hcomm : ∀ y, P (F0 y) = F0 (P y) := by
      intro y
      exact NT0142ActualProjectionRankAssembly.coordinateProjection_commute
        B hind hspan F0.toAddMonoidHom
        (fun ν z hz => hFblock ν.1
          (Multiset.mem_toFinset.mp ν.2) z hz) μ y
    exact NT0142ProjectedMatchFromGrowth.slope_eq_of_projected_growth
      q (ord μ.1) τ τOC hτOC F0 hF0inj P hcomm
      (LR q) LI M hLIimg hLIfg hLI0 hMfg hcontain π hπ p hp
      vp hvp hvp0 μ.1 (hμ0 μ.1 hμmem)
      (hord μ.1 hμmem (hμ0 μ.1 hμmem))
      m hm (hsource q) hMgrowth
  exact NT0142ActualRankFromMatching.slope_ranks_eq_spectral_fibers
    T evs hsplit hcard ord s hsfinite hstotal U hUrank hmatch

end NT0142FiniteSpectrumMatchAssembly

/- Proof material consolidated from .workspace/tmp/NT0142TransportedSlopeRankBound.lean. -/
namespace NT0142TransportedSlopeRankBound

set_option autoImplicit false
open scoped Classical

variable {K C V W : Type*} [Field K] [Field C] [Algebra K C]
variable [AddCommGroup V] [Module K V] [Module.Finite K V]
variable [AddCommGroup W] [Module C W]

theorem semilinear_image_span_finrank_le
    (e : V →ₛₗ[(algebraMap K C)] W) (U : Submodule K V) :
    Module.finrank C (Submodule.span C (e '' (U : Set V))) ≤
      Module.finrank K U := by
  let ι := Module.Free.ChooseBasisIndex K U
  letI : Fintype ι := Module.Free.ChooseBasisIndex.fintype K U
  let b : Module.Basis ι K U := Module.Free.chooseBasis K U
  let A : Set V := Set.range fun i : ι => (b i : V)
  have hbspan : Submodule.span K A = U := by
    calc
      Submodule.span K A = Submodule.map U.subtype
          (Submodule.span K (Set.range b)) := by
            rw [Submodule.map_span]
            congr 1
            ext x
            simp [A]
      _ = U := by rw [b.span_eq]; simp
  have hspan := NT0142PoweredSlopeGrowthTransport.span_image_eq_of_span_eq
    (algebraMap K C) e (show Submodule.span K (U : Set V) = Submodule.span K A by
      rw [Submodule.span_eq, hbspan])
  have hle : Module.finrank C (Submodule.span C (e '' A)) ≤ Fintype.card ι := by
    let f : ι → W := fun i => e (b i : V)
    have hf : e '' A = Set.range f := by
      ext x
      simp [A, f, Set.mem_image, Set.mem_range]
    rw [hf]
    exact (finrank_span_le_card (Set.range f)).trans (by
      rw [Set.toFinset_range]
      exact Finset.card_image_le)
  rw [hspan]
  rwa [Module.finrank_eq_card_basis b]

theorem lattice_image_span_finrank_le
    (e : V →ₛₗ[(algebraMap K C)] W)
    (U : Submodule K V) (L : Set V)
    (hspan : Submodule.span K L = U) :
    Module.finrank C (Submodule.span C (e '' L)) ≤
      Module.finrank K U := by
  have hspan' := NT0142PoweredSlopeGrowthTransport.span_image_eq_of_span_eq
    (algebraMap K C) e
    (show Submodule.span K L = Submodule.span K (U : Set V) by
      rw [hspan, Submodule.span_eq])
  rw [hspan']
  exact semilinear_image_span_finrank_le e U

end NT0142TransportedSlopeRankBound

/- Proof material consolidated from .workspace/tmp/NT0142ActualIteratedSourceLatticeGrowth.lean. -/
namespace NT0142ActualIteratedSourceLatticeGrowth

set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical

universe uR uK uM uS uN

private theorem iterate_fixed_smul
    {K : Type uK} {M : Type uM} [Field K] [AddCommGroup M] [Module K M]
    (sigma : K ≃+* K) (phi : M →ₛₗ[(sigma : K →+* K)] M)
    (c : K) (hc : sigma c = c) (n : ℕ) (x : M) :
    (⇑phi)^[n] (c • x) = c • (⇑phi)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, phi.map_smulₛₗ]
      change sigma c • phi ((⇑phi)^[n] x) = _
      rw [hc, Function.iterate_succ_apply']

private theorem iterate_add
    {K : Type uK} {M : Type uM} [Semiring K] [AddCommMonoid M] [Module K M]
    {sigma : K →+* K} (phi : M →ₛₗ[sigma] M) (n : ℕ) (x y : M) :
    (⇑phi)^[n] (x + y) = (⇑phi)^[n] x + (⇑phi)^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_add]
      simpa only [Nat.succ_eq_add_one] using congrArg₂ (· + ·)
        (Function.iterate_succ_apply' (⇑phi) n x).symm
        (Function.iterate_succ_apply' (⇑phi) n y).symm

private theorem iterate_smul_source
    {R : Type uR} {K : Type uK} {M : Type uM}
    [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower R K M]
    (sigma : K ≃+* K) (sigmaR : R ≃+* R)
    (hsigmaR : ∀ r : R,
      sigma (algebraMap R K r) = algebraMap R K (sigmaR r))
    (phi : M →ₛₗ[(sigma : K →+* K)] M) (n : ℕ) (r : R) (x : M) :
    (⇑phi)^[n] (r • x) = (⇑sigmaR)^[n] r • (⇑phi)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, ← IsScalarTower.algebraMap_smul K,
        phi.map_smulₛₗ]
      change sigma (algebraMap R K ((⇑sigmaR)^[n] r)) • _ = _
      rw [hsigmaR, IsScalarTower.algebraMap_smul]
      simp only [Function.iterate_succ_apply']

private theorem iterate_maps_span
    {R : Type uR} {K : Type uK} {M : Type uM}
    [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower R K M]
    (sigma : K ≃+* K) (sigmaR : R ≃+* R)
    (hsigmaR : ∀ r : R,
      sigma (algebraMap R K r) = algebraMap R K (sigmaR r))
    (phi : M →ₛₗ[(sigma : K →+* K)] M) (n : ℕ) (A : Set M) :
    Set.MapsTo ((⇑phi)^[n]) (Submodule.span R A : Set M)
      (Submodule.span R ((⇑phi)^[n] '' A) : Set M) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero =>
      have hz : (⇑phi)^[n] 0 = 0 := by
        induction n with
        | zero => rfl
        | succ n ihn => rw [Function.iterate_succ_apply', ihn, map_zero]
      rw [hz]
      exact (Submodule.span R ((⇑phi)^[n] '' A)).zero_mem
  | add x y _ _ ihx ihy =>
      rw [iterate_add phi n x y]
      exact (Submodule.span R ((⇑phi)^[n] '' A)).add_mem ihx ihy
  | smul r x _ ih =>
      rw [iterate_smul_source sigma sigmaR hsigmaR phi n r x]
      exact (Submodule.span R ((⇑phi)^[n] '' A)).smul_mem _ ih

private theorem mem_span_smul_image
    {R : Type uR} {K : Type uK} {M : Type uM}
    [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower R K M]
    (L : Submodule R M) (c : K) {y : M}
    (hy : y ∈ Submodule.span R ((c • ·) '' (L : Set M))) :
    ∃ x ∈ L, y = c • x := by
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨x, hx, rfl⟩ := hy; exact ⟨x, hx, rfl⟩
  | zero => exact ⟨0, L.zero_mem, by simp⟩
  | add x y _ _ ihx ihy =>
      obtain ⟨x', hx', rfl⟩ := ihx
      obtain ⟨y', hy', rfl⟩ := ihy
      exact ⟨x' + y', L.add_mem hx' hy', by rw [smul_add]⟩
  | smul r x _ ih =>
      obtain ⟨x', hx', rfl⟩ := ih
      exact ⟨r • x', L.smul_mem r hx', by
        rw [← IsScalarTower.algebraMap_smul K r x', smul_comm,
          IsScalarTower.algebraMap_smul]⟩

private theorem field_smul_span_mem
    {R : Type uR} {K : Type uK} {M : Type uM}
    [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower R K M]
    (A : Set M) (P : Submodule R M) (c : K)
    (h : ∀ x ∈ A, c • x ∈ P) :
    ∀ y ∈ Submodule.span R A, c • y ∈ P := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ ihx ihy => simpa [smul_add] using P.add_mem ihx ihy
  | smul r x _ ih =>
      rw [← IsScalarTower.algebraMap_smul K r x, smul_comm,
        IsScalarTower.algebraMap_smul]
      exact P.smul_mem r ih

/-- Iterating the original source realization equality produces its genuine
`q`-fold growth law.  The source ring automorphism is the structural datum
that makes the span induction valid. -/
theorem iterated_source_lattice_growth
    {R : Type uR} {K : Type uK} {M : Type uM}
    [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower R K M]
    (sigma : K ≃+* K) (sigmaR : R ≃+* R)
    (hsigmaR : ∀ r : R,
      sigma (algebraMap R K r) = algebraMap R K (sigmaR r))
    (phi : M →ₛₗ[(sigma : K →+* K)] M)
    (L : Submodule R M) (p : K) (hp0 : p ≠ 0) (hsigmap : sigma p = p)
    (d : ℕ) (z : ℤ)
    (hbase : Submodule.span R ((⇑phi)^[d] '' (L : Set M)) =
      Submodule.span R ((p ^ z • ·) '' (L : Set M))) :
    ∀ q : ℕ, Submodule.span R ((⇑phi)^[q * d] '' (L : Set M)) =
      Submodule.span R ((p ^ ((q : ℤ) * z) • ·) '' (L : Set M)) := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
      let c : K := p ^ z
      have hc0 : c ≠ 0 := zpow_ne_zero z hp0
      have hcfix : sigma c = c := by
        dsimp [c]
        rw [map_zpow₀ sigma p z, hsigmap]
      have hcqfix : sigma (c ^ q) = c ^ q := by rw [map_pow, hcfix]
      have hpow : p ^ (((q + 1 : ℕ) : ℤ) * z) = c ^ (q + 1) := by
        calc
          p ^ (((q + 1 : ℕ) : ℤ) * z) = p ^ (z * ((q + 1 : ℕ) : ℤ)) := by
            congr 1; ring
          _ = (p ^ z) ^ ((q + 1 : ℕ) : ℤ) := zpow_mul p z _
          _ = c ^ (q + 1) := by rw [zpow_natCast]
      rw [hpow]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        have hn : (q + 1) * d = q * d + d := by rw [Nat.add_mul, one_mul]
        rw [hn, Function.iterate_add_apply]
        have hfd : (⇑phi)^[d] x ∈
            Submodule.span R ((⇑phi)^[d] '' (L : Set M)) :=
          Submodule.subset_span ⟨x, hx, rfl⟩
        rw [hbase] at hfd
        obtain ⟨y, hy, hfy⟩ := mem_span_smul_image L c hfd
        rw [hfy, iterate_fixed_smul sigma phi c hcfix]
        have hi : (⇑phi)^[q * d] y ∈
            Submodule.span R ((c ^ q • ·) '' (L : Set M)) := by
          have hcq : c ^ q = p ^ ((q : ℤ) * z) := by
            calc
              c ^ q = (p ^ z) ^ (q : ℤ) := by rw [zpow_natCast]
              _ = p ^ (z * (q : ℤ)) := (zpow_mul p z _).symm
              _ = p ^ ((q : ℤ) * z) := by congr 1; ring
          rw [hcq, ← ih]
          exact Submodule.subset_span ⟨y, hy, rfl⟩
        obtain ⟨y', hy', hiy⟩ := mem_span_smul_image L (c ^ q) hi
        rw [hiy, smul_smul, ← pow_succ']
        exact Submodule.subset_span ⟨y', hy', rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        change c ^ (q + 1) • x ∈ _
        rw [pow_succ, mul_smul]
        have hcx : c • x ∈ Submodule.span R ((⇑phi)^[d] '' (L : Set M)) := by
          rw [hbase]
          exact Submodule.subset_span ⟨x, hx, rfl⟩
        apply field_smul_span_mem ((⇑phi)^[d] '' (L : Set M))
          (Submodule.span R ((⇑phi)^[(q + 1) * d] '' (L : Set M)))
          (c ^ q) _ _ hcx
        intro y hy
        obtain ⟨x', hx', rfl⟩ := hy
        rw [← iterate_fixed_smul sigma phi (c ^ q) hcqfix d]
        have hm : c ^ q • x' ∈
            Submodule.span R ((⇑phi)^[q * d] '' (L : Set M)) := by
          rw [ih]
          have hcq : c ^ q = p ^ ((q : ℤ) * z) := by
            calc
              c ^ q = (p ^ z) ^ (q : ℤ) := by rw [zpow_natCast]
              _ = p ^ (z * (q : ℤ)) := (zpow_mul p z _).symm
              _ = p ^ ((q : ℤ) * z) := by congr 1; ring
          rw [hcq]
          exact Submodule.subset_span ⟨x', hx', rfl⟩
        have hout := iterate_maps_span sigma sigmaR hsigmaR phi d
          ((⇑phi)^[q * d] '' (L : Set M)) hm
        apply Submodule.span_mono _ hout
        rintro _ ⟨_, ⟨x0, hx0, rfl⟩, rfl⟩
        exact ⟨x0, hx0, by
          rw [← Function.iterate_add_apply]
          congr 1
          rw [Nat.add_mul, one_mul, Nat.add_comm]⟩

/-- The form used at a common Frobenius power `m`: it is obtained from the
single original realization equality, rather than assumed separately. -/
theorem powered_source_lattice_growth
    {R : Type uR} {K : Type uK} {M : Type uM}
    [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower R K M]
    (sigma : K ≃+* K) (sigmaR : R ≃+* R)
    (hsigmaR : ∀ r : R,
      sigma (algebraMap R K r) = algebraMap R K (sigmaR r))
    (phi : M →ₛₗ[(sigma : K →+* K)] M)
    (L : Submodule R M) (p : K) (hp0 : p ≠ 0) (hsigmap : sigma p = p)
    (d m n : ℕ) (z : ℤ)
    (hbase : Submodule.span R ((⇑phi)^[d] '' (L : Set M)) =
      Submodule.span R ((p ^ z • ·) '' (L : Set M))) :
    Submodule.span R ((⇑phi)^[(m * n) * d] '' (L : Set M)) =
      Submodule.span R ((p ^ (((m * n : ℕ) : ℤ) * z) • ·) ''
        (L : Set M)) :=
  iterated_source_lattice_growth sigma sigmaR hsigmaR phi L p hp0
    hsigmap d z hbase (m * n)

/-- Transport the derived powered source growth through the actual common
scalar-extension map.  The commuting squares are the concrete obligations
supplied by the tensor realization; no target growth law is an assumption. -/
theorem transported_powered_source_lattice_growth
    {R : Type uR} {K : Type uK} {M : Type uM}
    {S : Type uS} {N : Type uN}
    [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower R K M]
    [Semiring S] [AddCommMonoid N] [Module S N]
    (sigma : K ≃+* K) (sigmaR : R ≃+* R)
    (hsigmaR : ∀ r : R,
      sigma (algebraMap R K r) = algebraMap R K (sigmaR r))
    (phi : M →ₛₗ[(sigma : K →+* K)] M)
    (L : Submodule R M) (p : K) (hp0 : p ≠ 0) (hsigmap : sigma p = p)
    (d m n : ℕ) (z : ℤ)
    (hbase : Submodule.span R ((⇑phi)^[d] '' (L : Set M)) =
      Submodule.span R ((p ^ z • ·) '' (L : Set M)))
    (rho : R →+* S) (tau : S →+* S) (e : M →ₛₗ[rho] N)
    (F : N →ₛₗ[tau] N)
    (hcomm : ∀ x : M, F (e x) = e ((⇑phi)^[m] x))
    (a : N → N)
    (hscalar : ∀ x : M,
      a (e x) = e (p ^ (((m * n : ℕ) : ℤ) * z) • x)) :
    Submodule.span S ((⇑F)^[n * d] '' (e '' (L : Set M))) =
      Submodule.span S (a '' (e '' (L : Set M))) := by
  have hiter (j : ℕ) (x : M) :
      (⇑F)^[j] (e x) = e ((⇑phi)^[m * j] x) := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [Function.iterate_succ_apply', ih, hcomm]
        congr 1
        rw [Nat.mul_add, Nat.mul_one, ← Function.iterate_add_apply]
        rw [add_comm]
  rw [← Set.image_comp, ← Set.image_comp]
  have hop : (⇑F)^[n * d] ∘ e = e ∘ (⇑phi)^[(m * n) * d] := by
    funext x
    change (⇑F)^[n * d] (e x) = e ((⇑phi)^[(m * n) * d] x)
    rw [hiter]
    congr 2
    simp [Nat.mul_assoc]
  have ha : a ∘ e = e ∘ (p ^ (((m * n : ℕ) : ℤ) * z) • ·) := by
    funext x
    exact hscalar x
  rw [hop, ha]
  simp only [Set.image_comp]
  apply le_antisymm
  · rw [Submodule.span_le]
    let P := Submodule.span S
      (e '' ((p ^ (((m * n : ℕ) : ℤ) * z) • ·) '' (L : Set M)))
    have hright : Submodule.span R
        ((p ^ (((m * n : ℕ) : ℤ) * z) • ·) '' (L : Set M)) ≤ P.comap e :=
      Submodule.span_le.2 fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩
    have hleft : Submodule.span R
        ((⇑phi)^[(m * n) * d] '' (L : Set M)) ≤ P.comap e := by
      rw [powered_source_lattice_growth sigma sigmaR hsigmaR phi L p hp0
        hsigmap d m n z hbase]
      exact hright
    rintro _ ⟨x, hx, rfl⟩
    exact hleft (Submodule.subset_span hx)
  · rw [Submodule.span_le]
    let P := Submodule.span S (e '' ((⇑phi)^[(m * n) * d] '' (L : Set M)))
    have hleft : Submodule.span R
        ((⇑phi)^[(m * n) * d] '' (L : Set M)) ≤ P.comap e :=
      Submodule.span_le.2 fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩
    have hright : Submodule.span R
        ((p ^ (((m * n : ℕ) : ℤ) * z) • ·) '' (L : Set M)) ≤ P.comap e := by
      rw [← powered_source_lattice_growth sigma sigmaR hsigmaR phi L p hp0
        hsigmap d m n z hbase]
      exact hleft
    rintro _ ⟨x, hx, rfl⟩
    exact hright (Submodule.subset_span hx)

end NT0142ActualIteratedSourceLatticeGrowth

/- Proof material consolidated from .workspace/tmp/NT0142ActualSourceBaseChangeTransport.lean. -/
namespace NT0142ActualSourceBaseChangeTransport
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open scoped Classical TensorProduct

universe uQ uK uC uD uV uR uO
variable {Qp : Type uQ} [Field Qp]
variable {K0 : Type uK} [Field K0] [Algebra Qp K0]
variable {C : Type uC} [Field C] [Algebra Qp C] [Algebra K0 C]
  [IsScalarTower Qp K0 C]
variable {D : Type uD} [AddCommGroup D] [Module Qp D] [Module.Finite Qp D]
variable {V : Type uV} [AddCommGroup V] [Module K0 V]

private noncomputable def tensorCarrierEquiv
    (hcarrier : V ≃ₗ[K0] (K0 ⊗[Qp] D)) :
    C ⊗[K0] V ≃ₗ[C] C ⊗[Qp] D :=
  (LinearEquiv.baseChange K0 C V (K0 ⊗[Qp] D) hcarrier).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange Qp K0 C C D)



noncomputable def sourceMap
    (hcarrier : V ≃ₗ[K0] (K0 ⊗[Qp] D)) :
    V →ₛₗ[(algebraMap K0 C)] C ⊗[Qp] D where
  toFun x := tensorCarrierEquiv hcarrier ((1 : C) ⊗ₜ[K0] x)
  map_add' x y := by
    change tensorCarrierEquiv hcarrier ((1 : C) ⊗ₜ[K0] (x + y)) = _
    rw [TensorProduct.tmul_add, map_add]
  map_smul' k x := by
    change tensorCarrierEquiv hcarrier ((1 : C) ⊗ₜ[K0] (k • x)) =
      algebraMap K0 C k • tensorCarrierEquiv hcarrier ((1 : C) ⊗ₜ[K0] x)
    rw [TensorProduct.tmul_smul]
    rw [show k • ((1 : C) ⊗ₜ[K0] x) = algebraMap K0 C k • ((1 : C) ⊗ₜ[K0] x) by
      rw [IsScalarTower.algebraMap_smul C]]
    exact map_smul (tensorCarrierEquiv hcarrier) _ _

@[simp] theorem sourceMap_apply
    (hcarrier : V ≃ₗ[K0] (K0 ⊗[Qp] D)) (x : V) :
    sourceMap hcarrier x = tensorCarrierEquiv hcarrier ((1 : C) ⊗ₜ[K0] x) := rfl

@[simp] theorem sourceMap_pure
    (hcarrier : V ≃ₗ[K0] (K0 ⊗[Qp] D)) (k : K0) (d : D) :
    sourceMap hcarrier (hcarrier.symm (k ⊗ₜ[Qp] d)) =
      algebraMap K0 C k ⊗ₜ[Qp] d := by
  simp [sourceMap, tensorCarrierEquiv,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def]


private theorem sourceMap_powered_pure
    (σ : K0 ≃+* K0) (T : Module.End Qp D) (m : ℕ)
    (φ : V →ₛₗ[(σ : K0 →+* K0)] V)
    (hcarrier : V ≃ₗ[K0] (K0 ⊗[Qp] D))
    (hφ : ∀ (k : K0) (d : D),
      hcarrier (φ (hcarrier.symm (k ⊗ₜ[Qp] d))) = σ k ⊗ₜ[Qp] T d)
    (k : K0) (d : D) :
    sourceMap hcarrier ((⇑φ)^[m] (hcarrier.symm (k ⊗ₜ[Qp] d))) =
      algebraMap K0 C ((⇑σ)^[m] k) ⊗ₜ[Qp] ((T ^ m) d) := by
  have h := NT0142PoweredActualScalarRealization.powered_tensor_action
    σ T m φ hcarrier hφ k d
  rw [← hcarrier.symm_apply_apply ((⇑φ)^[m] (hcarrier.symm (k ⊗ₜ[Qp] d)))]
  rw [h, sourceMap_pure]

private theorem tau_fixes_Qp_powered
    (σ : K0 ≃+* K0) (τ : C ≃+* C) (m : ℕ)
    (hσ : ∀ q : Qp, σ (algebraMap Qp K0 q) = algebraMap Qp K0 q)
    (hτ : ∀ k : K0,
      τ (algebraMap K0 C k) = algebraMap K0 C ((⇑σ)^[m] k)) :
    ∀ q : Qp, τ (algebraMap Qp C q) = algebraMap Qp C q := by
  intro q
  have hfix (n : ℕ) : (⇑σ)^[n] (algebraMap Qp K0 q) = algebraMap Qp K0 q := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hσ]
  calc
    τ (algebraMap Qp C q) = τ (algebraMap K0 C (algebraMap Qp K0 q)) := by
      rw [IsScalarTower.algebraMap_apply Qp K0 C]
    _ = algebraMap K0 C ((⇑σ)^[m] (algebraMap Qp K0 q)) := hτ _
    _ = algebraMap Qp C q := by rw [hfix, IsScalarTower.algebraMap_apply Qp K0 C]

private theorem powered_commutes_sourceMap
    (σ : K0 ≃+* K0) (T : Module.End Qp D) (m : ℕ)
    (φ : V →ₛₗ[(σ : K0 →+* K0)] V)
    (hcarrier : V ≃ₗ[K0] (K0 ⊗[Qp] D))
    (hφ : ∀ (k : K0) (d : D),
      hcarrier (φ (hcarrier.symm (k ⊗ₜ[Qp] d))) = σ k ⊗ₜ[Qp] T d)
    (τ : C ≃+* C)
    (hτ : ∀ k : K0,
      τ (algebraMap K0 C k) = algebraMap K0 C ((⇑σ)^[m] k))
    (hτQp : ∀ q : Qp, τ (algebraMap Qp C q) = algebraMap Qp C q)
    (x : V) :
    NT0142ActualProjectionGrowthInstantiation.poweredSpectralFrobenius T m τ hτQp
      (sourceMap hcarrier x) = sourceMap hcarrier ((⇑φ)^[m] x) := by
  let y := hcarrier x
  have hxy : x = hcarrier.symm y := by simp [y]
  rw [hxy]
  induction y using TensorProduct.induction_on with
  | zero =>
      simp [sourceMap]
  | add y z ihy ihz =>
      rw [map_add, map_add]
      have hadd : (⇑φ)^[m] (hcarrier.symm y + hcarrier.symm z) =
          (⇑φ)^[m] (hcarrier.symm y) + (⇑φ)^[m] (hcarrier.symm z) := by
        change NT0142PoweredActualScalarRealization.semilinearIterate σ φ m _ = _
        exact map_add _ _ _
      rw [hadd, map_add]
      rw [map_add (sourceMap hcarrier)]
      exact congrArg₂ (· + ·) ihy ihz
  | tmul k d =>
      rw [sourceMap_pure]
      rw [sourceMap_powered_pure σ T m φ hcarrier hφ k d]
      change NT0142ActualJordanSemilinearBlocks.coefficientTwist τ hτQp
        ((T.baseChange C ^ m) (algebraMap K0 C k ⊗ₜ[Qp] d)) = _
      rw [← LinearMap.baseChange_pow]
      simp [hτ]




private theorem sourceMap_scalar
    (hcarrier : V ≃ₗ[K0] (K0 ⊗[Qp] D)) (c : K0) (x : V) :
    sourceMap (C := C) hcarrier (c • x) = algebraMap K0 C c • sourceMap (C := C) hcarrier x := by
  exact map_smulₛₗ (sourceMap (C := C) hcarrier) c x

private theorem sourceMap_scalar_zpow
    (hcarrier : V ≃ₗ[K0] (K0 ⊗[Qp] D))
    (p : Qp) (z : ℤ) (x : V) :
    sourceMap (C := C) hcarrier ((algebraMap Qp K0 p ^ z) • x) =
      (algebraMap Qp C p ^ z) • sourceMap (C := C) hcarrier x := by
  rw [sourceMap_scalar, map_zpow₀]
  rw [← IsScalarTower.algebraMap_apply Qp K0 C]


section ValuedSource
variable {R : Type uR} [CommRing R] [Algebra R K0]
  [Module R V] [IsScalarTower R K0 V]
variable {OC : Type uO} [CommRing OC] [Algebra OC C]

noncomputable def sourceMapR
    (hcarrier : V ≃ₗ[K0] (K0 ⊗[Qp] D))
    (rho : R →+* OC)
    (hcommon : ∀ r : R,
      algebraMap OC C (rho r) = algebraMap K0 C (algebraMap R K0 r)) :
    V →ₛₗ[rho] C ⊗[Qp] D where
  toFun := sourceMap (C := C) hcarrier
  map_add' := map_add (sourceMap (C := C) hcarrier)
  map_smul' r x := by
    change sourceMap (C := C) hcarrier (r • x) = _
    rw [← IsScalarTower.algebraMap_smul K0 r x,
      sourceMap_scalar, ← hcommon]
    exact IsScalarTower.algebraMap_smul C (rho r) (sourceMap hcarrier x)

@[simp] theorem sourceMapR_apply
    (hcarrier : V ≃ₗ[K0] (K0 ⊗[Qp] D))
    (rho : R →+* OC)
    (hcommon : ∀ r : R,
      algebraMap OC C (rho r) = algebraMap K0 C (algebraMap R K0 r))
    (x : V) : sourceMapR hcarrier rho hcommon x = sourceMap hcarrier x := rfl

end ValuedSource


section PoweredSourceGrowth
variable {R : Type uR} [CommRing R] [Algebra R K0]
  [Module R V] [IsScalarTower R K0 V]
variable {OC : Type uO} [CommRing OC] [Algebra OC C]

noncomputable def poweredSpectralFrobeniusOC
    (T : Module.End Qp D) (m : ℕ) (τ : C ≃+* C)
    (hτQp : ∀ q : Qp, τ (algebraMap Qp C q) = algebraMap Qp C q)
    (τOC : OC ≃+* OC)
    (hτOC : ∀ o : OC,
      τ (algebraMap OC C o) = algebraMap OC C (τOC o)) :
    C ⊗[Qp] D →ₛₗ[(τOC : OC →+* OC)] C ⊗[Qp] D where
  toFun := NT0142ActualProjectionGrowthInstantiation.poweredSpectralFrobenius T m τ hτQp
  map_add' := map_add _
  map_smul' o x := by
    change NT0142ActualProjectionGrowthInstantiation.poweredSpectralFrobenius T m τ hτQp
        (o • x) = τOC o • _
    rw [← IsScalarTower.algebraMap_smul C o x]
    rw [map_smulₛₗ]
    change τ (algebraMap OC C o) • _ = _
    rw [hτOC, IsScalarTower.algebraMap_smul]

@[simp] theorem poweredSpectralFrobeniusOC_apply
    (T : Module.End Qp D) (m : ℕ) (τ : C ≃+* C)
    (hτQp : ∀ q : Qp, τ (algebraMap Qp C q) = algebraMap Qp C q)
    (τOC : OC ≃+* OC)
    (hτOC : ∀ o : OC,
      τ (algebraMap OC C o) = algebraMap OC C (τOC o)) (x : C ⊗[Qp] D) :
    poweredSpectralFrobeniusOC T m τ hτQp τOC hτOC x =
      NT0142ActualProjectionGrowthInstantiation.poweredSpectralFrobenius T m τ hτQp x := rfl


/-- Actual growth of the source lattice after transport to the common field. -/
theorem actual_source_growth
    (σ : K0 ≃+* K0) (σR : R ≃+* R)
    (hσR : ∀ r : R, σ (algebraMap R K0 r) = algebraMap R K0 (σR r))
    (T : Module.End Qp D) (φ : V →ₛₗ[(σ : K0 →+* K0)] V)
    (hcarrier : V ≃ₗ[K0] (K0 ⊗[Qp] D))
    (hφ : ∀ k : K0, ∀ d : D,
      hcarrier (φ (hcarrier.symm (k ⊗ₜ[Qp] d))) = σ k ⊗ₜ[Qp] T d)
    (p : Qp) (hp : p ≠ 0)
    (hσQp : ∀ q : Qp, σ (algebraMap Qp K0 q) = algebraMap Qp K0 q)
    (L : Submodule R V) (d m n : ℕ) (z : ℤ)
    (hbase : Submodule.span R ((⇑φ)^[d] '' (L : Set V)) =
      Submodule.span R (((algebraMap Qp K0 p ^ z) • ·) '' (L : Set V)))
    (rho : R →+* OC)
    (hcommon : ∀ r : R,
      algebraMap OC C (rho r) = algebraMap K0 C (algebraMap R K0 r))
    (τ : C ≃+* C)
    (hτ : ∀ k : K0,
      τ (algebraMap K0 C k) = algebraMap K0 C ((⇑σ)^[m] k))
    (τOC : OC ≃+* OC)
    (hτOC : ∀ o : OC,
      τ (algebraMap OC C o) = algebraMap OC C (τOC o)) :
    let hτQp := tau_fixes_Qp_powered σ τ m hσQp hτ
    let e := sourceMapR hcarrier rho hcommon
    let F := poweredSpectralFrobeniusOC T m τ hτQp τOC hτOC
    Submodule.span OC ((⇑F)^[n * d] '' (e '' (L : Set V))) =
      Submodule.span OC (((algebraMap Qp C p ^ (((m * n : ℕ) : ℤ) * z)) • ·) ''
        (e '' (L : Set V))) := by
  dsimp only
  let hτQp := tau_fixes_Qp_powered σ τ m hσQp hτ
  let e := sourceMapR hcarrier rho hcommon
  let F := poweredSpectralFrobeniusOC T m τ hτQp τOC hτOC
  have hcomm : ∀ x : V, F (e x) = e ((⇑φ)^[m] x) := by
    intro x
    exact powered_commutes_sourceMap σ T m φ hcarrier hφ τ hτ hτQp x
  have hscalar : ∀ x : V,
      (algebraMap Qp C p ^ (((m * n : ℕ) : ℤ) * z)) • e x =
        e ((algebraMap Qp K0 p ^ (((m * n : ℕ) : ℤ) * z)) • x) := by
    intro x
    exact (sourceMap_scalar_zpow hcarrier p _ x).symm
  exact NT0142ActualIteratedSourceLatticeGrowth.transported_powered_source_lattice_growth
    σ σR hσR φ L (algebraMap Qp K0 p)
    ((map_ne_zero (algebraMap Qp K0)).2 hp) (hσQp p)
    d m n z hbase rho (τOC : OC →+* OC) e F hcomm
    ((algebraMap Qp C p ^ (((m * n : ℕ) : ℤ) * z)) • ·) hscalar

end PoweredSourceGrowth

end NT0142ActualSourceBaseChangeTransport

/- Proof material consolidated from .workspace/tmp/NT0142SourceMapSpanning.lean. -/
namespace NT0142SourceMapSpanning

set_option autoImplicit false
open scoped Classical TensorProduct

variable {Qp K0 C D V : Type*} [Field Qp] [Field K0] [Field C]
  [Algebra Qp K0] [Algebra Qp C] [Algebra K0 C]
  [IsScalarTower Qp K0 C]
  [AddCommGroup D] [Module Qp D]
  [AddCommGroup V] [Module K0 V]

theorem sourceMap_span_top
    (hcarrier : V ≃ₗ[K0] (K0 ⊗[Qp] D)) :
    Submodule.span C
      (Set.range (NT0142ActualSourceBaseChangeTransport.sourceMap
        (C := C) hcarrier)) = ⊤ := by
  let E : C ⊗[K0] V ≃ₗ[C] C ⊗[Qp] D :=
    (LinearEquiv.baseChange K0 C V (K0 ⊗[Qp] D) hcarrier).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange Qp K0 C C D)
  apply top_unique
  intro x _
  have hx : E (E.symm x) = x := E.apply_symm_apply x
  rw [← hx]
  induction E.symm x using TensorProduct.induction_on with
  | zero => simp
  | add y z ihy ihz =>
      rw [map_add]
      exact (Submodule.span C (Set.range _)).add_mem ihy ihz
  | tmul c y =>
      have hy : E ((1 : C) ⊗ₜ[K0] y) ∈
          Submodule.span C
            (Set.range (NT0142ActualSourceBaseChangeTransport.sourceMap
              (C := C) hcarrier)) := by
        apply Submodule.subset_span
        exact ⟨y, rfl⟩
      have hcy : c ⊗ₜ[K0] y = c • ((1 : C) ⊗ₜ[K0] y) := by
        rw [TensorProduct.smul_tmul']
        simp
      rw [hcy, map_smul]
      exact (Submodule.span C (Set.range _)).smul_mem c hy

end NT0142SourceMapSpanning

/- Proof material consolidated from .workspace/tmp/NT0142TransportedSlopeCover.lean. -/
namespace NT0142TransportedSlopeCover

set_option autoImplicit false
open scoped Classical

variable {K C V W ι : Type*} [Field K] [Field C] [Algebra K C]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module C W]

theorem transported_subspaces_span_top
    (e : V →ₛₗ[(algebraMap K C)] W)
    (U : ι → Submodule K V)
    (hU : (⨆ i, U i) = ⊤)
    (he : Submodule.span C (Set.range e) = ⊤) :
    (⨆ i, Submodule.span C (e '' (U i : Set V))) = ⊤ := by
  apply top_unique
  intro y _
  have hy : y ∈ Submodule.span C (Set.range e) := by rw [he]; trivial
  apply (Submodule.span_le.mpr ?_) hy
  intro z hz
  obtain ⟨x, rfl⟩ := hz
  have hx : x ∈ ⨆ i, U i := by rw [hU]; trivial
  refine Submodule.iSup_induction
    (motive := fun x => e x ∈
      (⨆ i, Submodule.span C (e '' (U i : Set V)))) U hx ?_ ?_ ?_
  · intro i x hx
    exact (le_iSup (fun i => Submodule.span C (e '' (U i : Set V))) i)
      (Submodule.subset_span ⟨x, hx, rfl⟩)
  · simp
  · intro x z ihx ihz
    simpa using (⨆ i, Submodule.span C (e '' (U i : Set V))).add_mem ihx ihz

end NT0142TransportedSlopeCover


namespace NT0142TransportedSlopeCover

variable {K V ι : Type*} [Field K]
variable [AddCommGroup V] [Module K V] [Module.Finite K V]
variable [Fintype ι]

theorem finrank_le_sum_finrank_of_iSup_eq_top
    (D : ι → Submodule K V) (hD : (⨆ i, D i) = ⊤) :
    Module.finrank K V ≤ ∑ i, Module.finrank K (D i) := by
  classical
  let f : ((i : ι) → D i) →ₗ[K] V :=
    (DFinsupp.lsum ℕ fun i => (D i).subtype).comp
      DFinsupp.linearEquivFunOnFintype.symm.toLinearMap
  have hf : Function.Surjective f := by
    intro x
    have hx : x ∈ ⨆ i, D i := by rw [hD]; trivial
    obtain ⟨y, hy⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp D x).mp hx
    refine ⟨(DFinsupp.linearEquivFunOnFintype (R := K)
      (M := fun i => D i)) y, ?_⟩
    simpa [f] using hy
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hf
  have hle := LinearMap.finrank_range_le f
  rw [hrange, finrank_top, Module.finrank_pi_fintype] at hle
  exact hle

end NT0142TransportedSlopeCover


namespace NT0142TransportedSlopeCover

variable {K V : Type*} [Field K]
variable [AddCommGroup V] [Module K V] [Module.Finite K V]

theorem ranks_eq_of_cover_and_upper_bounds
    (s : ℚ → ℕ) (hsfinite : (Function.support s).Finite)
    (hstotal : ∑ᶠ q, s q = Module.finrank K V)
    (U : ℚ → Submodule K V)
    (hcover : (⨆ q, U q) = ⊤)
    (hle : ∀ q, Module.finrank K (U q) ≤ s q) :
    ∀ q, Module.finrank K (U q) = s q := by
  classical
  let S : Finset ℚ := hsfinite.toFinset
  have hbot : ∀ q, q ∉ S → U q = ⊥ := by
    intro q hq
    have hsq : s q = 0 := by
      by_contra hn
      exact hq (by simpa [S, Function.mem_support] using hn)
    have hrank : Module.finrank K (U q) = 0 := Nat.eq_zero_of_le_zero (hsq ▸ hle q)
    apply le_bot_iff.mp
    intro x hx
    haveI : Subsingleton (U q) := (Module.finrank_zero_iff).mp hrank
    have hx0 : (⟨x, hx⟩ : U q) = 0 := Subsingleton.elim _ _
    exact congrArg Subtype.val hx0
  let D : S → Submodule K V := fun q => U q.1
  have hD : (⨆ q : S, D q) = ⊤ := by
    apply top_unique
    rw [← hcover]
    apply iSup_le
    intro q
    by_cases hq : q ∈ S
    · exact le_iSup_of_le ⟨q, hq⟩ le_rfl
    · rw [hbot q hq]
      exact bot_le
  have hrank := finrank_le_sum_finrank_of_iSup_eq_top D hD
  change Module.finrank K V ≤ ∑ q : S, Module.finrank K (U q.1) at hrank
  have hsum_le : (∑ q : S, Module.finrank K (U q.1)) ≤ ∑ q : S, s q.1 :=
    Finset.sum_le_sum fun q _ => hle q.1
  have hsum_s : (∑ q : S, s q.1) = Module.finrank K V := by
    have hsum : (∑ q : S, s q.1) = ∑ q ∈ S, s q :=
      Finset.sum_coe_sort S s
    rw [hsum]
    exact (finsum_eq_sum_of_support_subset s (by
      intro q hq
      simpa [S] using hq)).symm.trans hstotal
  have hsum_eq : (∑ q : S, Module.finrank K (U q.1)) = ∑ q : S, s q.1 := by
    omega
  intro q
  by_cases hq : q ∈ S
  · exact (Finset.sum_eq_sum_iff_of_le (fun x _ => hle x.1)).mp hsum_eq ⟨q, hq⟩
      (Finset.mem_univ _)
  · rw [hbot q hq, finrank_bot]
    by_contra hn
    exact hq (by simpa [S, Function.mem_support, eq_comm] using hn)

end NT0142TransportedSlopeCover

/- Proof material consolidated from .workspace/tmp/NT0142ActualTransportedSlopeRanks.lean. -/
namespace NT0142ActualTransportedSlopeRanks

set_option autoImplicit false
open scoped Classical TensorProduct

variable {Qp K0 C D V : Type*} [Field Qp] [Field K0] [Field C]
  [Algebra Qp K0] [Algebra Qp C] [Algebra K0 C]
  [IsScalarTower Qp K0 C]
  [AddCommGroup D] [Module Qp D] [Module.Finite Qp D]
  [AddCommGroup V] [Module K0 V] [Module.Finite K0 V]

theorem actual_transported_slope_ranks
    (hcarrier : V ≃ₗ[K0] (K0 ⊗[Qp] D))
    (s : ℚ → ℕ) (hsfinite : (Function.support s).Finite)
    (hstotal : ∑ᶠ q, s q = Module.finrank K0 V)
    (Dec : ℚ → Submodule K0 V)
    (hrank : ∀ q, Module.finrank K0 (Dec q) = s q)
    (hcover : (⨆ q, Dec q) = ⊤)
    (L : ℚ → Set V)
    (hL : ∀ q, Submodule.span K0 (L q) = Dec q) :
    let e := NT0142ActualSourceBaseChangeTransport.sourceMap (C := C) hcarrier
    let U := fun q => Submodule.span C (e '' L q)
    ∀ q, Module.finrank C (U q) = s q := by
  dsimp only
  let e := NT0142ActualSourceBaseChangeTransport.sourceMap (C := C) hcarrier
  let U := fun q => Submodule.span C (e '' L q)
  have hle : ∀ q, Module.finrank C (U q) ≤ s q := by
    intro q
    simpa only [U, hrank q] using
      NT0142TransportedSlopeRankBound.lattice_image_span_finrank_le e (Dec q)
        (L q) (hL q)
  have hU : (⨆ q, U q) = ⊤ := by
    have hDec := NT0142TransportedSlopeCover.transported_subspaces_span_top
      e Dec hcover (NT0142SourceMapSpanning.sourceMap_span_top hcarrier)
    have hEq : ∀ q, U q = Submodule.span C (e '' (Dec q : Set V)) := by
      intro q
      exact NT0142PoweredSlopeGrowthTransport.span_image_eq_of_span_eq
        (algebraMap K0 C) e (by rw [hL, Submodule.span_eq])
    simpa only [← hEq] using hDec
  have hdim : Module.finrank C (C ⊗[Qp] D) = Module.finrank K0 V := by
    rw [Module.finrank_baseChange]
    exact (Module.finrank_baseChange (R := K0) (S := Qp) (M' := D)).symm.trans
      (LinearEquiv.finrank_eq hcarrier).symm
  have htotal' : ∑ᶠ q, s q = Module.finrank C (C ⊗[Qp] D) :=
    hstotal.trans hdim.symm
  exact NT0142TransportedSlopeCover.ranks_eq_of_cover_and_upper_bounds
    s hsfinite htotal' U hU hle

end NT0142ActualTransportedSlopeRanks

/- Proof material consolidated from .workspace/tmp/NT0142ActualSplitOverCommon.lean. -/
namespace NT0142ActualSplitOverCommon

set_option autoImplicit false
open scoped Classical TensorProduct

variable {Qp L C D : Type*}
  [Field Qp] [Field L] [Field C]
  [Algebra Qp L] [Algebra Qp C] [Algebra L C]
  [IsScalarTower Qp L C]
  [AddCommGroup D] [Module Qp D] [Module.Finite Qp D]

theorem split_over_common
    (T : Module.End Qp D) (evs : Multiset L)
    (hsplit : T.charpoly.map (algebraMap Qp L) =
      (evs.map fun μ : L => Polynomial.X - Polynomial.C μ).prod) :
    T.charpoly.map (algebraMap Qp C) =
      ((evs.map (algebraMap L C)).map
        fun μ : C => Polynomial.X - Polynomial.C μ).prod := by
  calc
    T.charpoly.map (algebraMap Qp C) =
        (T.charpoly.map (algebraMap Qp L)).map (algebraMap L C) := by
          rw [Polynomial.map_map]
          congr 1
          exact IsScalarTower.algebraMap_eq Qp L C
    _ = ((evs.map (algebraMap L C)).map
          fun μ : C => Polynomial.X - Polynomial.C μ).prod := by
      rw [hsplit, Polynomial.map_multiset_prod, Multiset.map_map,
        Multiset.map_map]
      congr 1
      ext x
      simp

theorem mapped_evs_card
    (evs : Multiset L) (hcard : evs.card = Module.finrank Qp D) :
    (evs.map (algebraMap L C)).card = Module.finrank Qp D := by
  simpa using hcard

end NT0142ActualSplitOverCommon

/- Proof material consolidated from .workspace/tmp/NT0142SpectralValuesNonzero.lean. -/
namespace NT0142SpectralValuesNonzero

set_option autoImplicit false
open scoped Classical TensorProduct

variable {Qp L D : Type*} [Field Qp] [Field L] [Algebra Qp L]
variable [AddCommGroup D] [Module Qp D] [Module.Finite Qp D]

private theorem listed_value_is_root (evs : Multiset L) (μ : L)
    (hμ : μ ∈ evs) :
    ((evs.map fun x : L => Polynomial.X - Polynomial.C x).prod).IsRoot μ := by
  induction evs using Multiset.induction_on with
  | empty => simp at hμ
  | cons x xs ih =>
      rcases Multiset.mem_cons.mp hμ with h | h
      · subst x
        simp [Polynomial.IsRoot, Polynomial.eval_mul]
      · have hroot := ih h
        simp only [Multiset.map_cons, Multiset.prod_cons,
          Polynomial.IsRoot, Polynomial.eval_mul] at *
        rw [hroot, mul_zero]

theorem spectral_value_ne_zero
    (T : D ≃ₗ[Qp] D) (evs : Multiset L)
    (hsplit : (T : Module.End Qp D).charpoly.map (algebraMap Qp L) =
      (evs.map fun μ : L => Polynomial.X - Polynomial.C μ).prod)
    (μ : L) (hμ : μ ∈ evs) : μ ≠ 0 := by
  intro hzero
  subst μ
  have hroot : ((T : Module.End Qp D).baseChange L).charpoly.IsRoot 0 := by
    rw [LinearMap.charpoly_baseChange, hsplit]
    exact listed_value_is_root evs 0 hμ
  have heig : Module.End.HasEigenvalue ((T : Module.End Qp D).baseChange L) 0 :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr hroot
  obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
  have hinj : Function.Injective ((T : Module.End Qp D).baseChange L) :=
    (T.baseChange Qp L).injective
  exact hv.2 (hinj (by simpa using (Module.End.HasEigenvector.apply_eq_smul hv)))

end NT0142SpectralValuesNonzero

/- Proof material consolidated from .workspace/tmp/NT0142ActualPoweredFrobeniusInjective.lean. -/
namespace NT0142ActualPoweredFrobeniusInjective

set_option autoImplicit false
open scoped Classical TensorProduct

variable {Qp C D : Type*} [Field Qp] [Field C] [Algebra Qp C]
variable [AddCommGroup D] [Module Qp D] [Module.Finite Qp D]

theorem coefficientTwist_injective
    (τ : C ≃+* C)
    (hτQp : ∀ q : Qp, τ (algebraMap Qp C q) = algebraMap Qp C q) :
    Function.Injective
      (NT0142ActualJordanSemilinearBlocks.coefficientTwist τ hτQp
        (D := D)) := by
  have hτinvQp : ∀ q : Qp,
      τ.symm (algebraMap Qp C q) = algebraMap Qp C q := by
    intro q
    apply τ.injective
    simp [hτQp]
  have hid (z : C ⊗[Qp] D) :
      NT0142ActualJordanSemilinearBlocks.coefficientTwist τ.symm hτinvQp
        (NT0142ActualJordanSemilinearBlocks.coefficientTwist τ hτQp z) = z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul c x => simp
    | add x y hx hy => simp [hx, hy]
  intro x y hxy
  have := congrArg
    (NT0142ActualJordanSemilinearBlocks.coefficientTwist τ.symm hτinvQp) hxy
  simpa [hid] using this

theorem poweredSpectralFrobenius_injective
    (T : D ≃ₗ[Qp] D) (m : ℕ) (τ : C ≃+* C)
    (hτQp : ∀ q : Qp, τ (algebraMap Qp C q) = algebraMap Qp C q) :
    Function.Injective
      (NT0142ActualProjectionGrowthInstantiation.poweredSpectralFrobenius
        (T : Module.End Qp D) m τ hτQp) := by
  have hT : Function.Injective ((T : Module.End Qp D).baseChange C) := by
    exact (T.baseChange Qp C).injective
  have hTm : Function.Injective (((T : Module.End Qp D).baseChange C) ^ m) := by
    induction m with
    | zero => simpa using (Function.injective_id : Function.Injective (id : C ⊗[Qp] D → _))
    | succ n ih =>
        intro x y hxy
        apply ih
        apply hT
        simpa only [pow_succ', Module.End.mul_apply] using hxy
  exact (coefficientTwist_injective τ hτQp).comp hTm

end NT0142ActualPoweredFrobeniusInjective

/- Proof material consolidated from .workspace/tmp/NT0142ActualSourceLatticeSpanGrowth.lean. -/
namespace NT0142ActualSourceLatticeSpanGrowth

set_option autoImplicit false
open scoped Classical TensorProduct

variable {Qp K0 C D V R OC : Type*}
  [Field Qp] [Field K0] [Algebra Qp K0]
  [Field C] [Algebra Qp C] [Algebra K0 C]
  [IsScalarTower Qp K0 C]
  [AddCommGroup D] [Module Qp D] [Module.Finite Qp D]
  [AddCommGroup V] [Module K0 V]
  [CommRing R] [Algebra R K0] [Module R V] [IsScalarTower R K0 V]
  [CommRing OC] [Algebra OC C]

theorem actual_source_span_growth
    (σ : K0 ≃+* K0) (σR : R ≃+* R)
    (hσR : ∀ r : R, σ (algebraMap R K0 r) = algebraMap R K0 (σR r))
    (T : Module.End Qp D) (φ : V →ₛₗ[(σ : K0 →+* K0)] V)
    (hcarrier : V ≃ₗ[K0] (K0 ⊗[Qp] D))
    (hφ : ∀ k : K0, ∀ d : D,
      hcarrier (φ (hcarrier.symm (k ⊗ₜ[Qp] d))) = σ k ⊗ₜ[Qp] T d)
    (p : Qp) (hp : p ≠ 0)
    (hσQp : ∀ q : Qp, σ (algebraMap Qp K0 q) = algebraMap Qp K0 q)
    (L : Submodule R V) (d m n : ℕ) (z : ℤ)
    (hbase : Submodule.span R ((⇑φ)^[d] '' (L : Set V)) =
      Submodule.span R (((algebraMap Qp K0 p ^ z) • ·) '' (L : Set V)))
    (rho : R →+* OC)
    (hcommon : ∀ r : R,
      algebraMap OC C (rho r) = algebraMap K0 C (algebraMap R K0 r))
    (τ : C ≃+* C)
    (hτ : ∀ k : K0,
      τ (algebraMap K0 C k) = algebraMap K0 C ((⇑σ)^[m] k))
    (τOC : OC ≃+* OC)
    (hτOC : ∀ o : OC,
      τ (algebraMap OC C o) = algebraMap OC C (τOC o)) :
    let hτQp : ∀ q : Qp, τ (algebraMap Qp C q) = algebraMap Qp C q := by
      intro q
      have hfix (j : ℕ) : (⇑σ)^[j] (algebraMap Qp K0 q) = algebraMap Qp K0 q := by
        induction j with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply', ih, hσQp]
      calc
        τ (algebraMap Qp C q) = τ (algebraMap K0 C (algebraMap Qp K0 q)) := by
          rw [IsScalarTower.algebraMap_apply Qp K0 C]
        _ = algebraMap K0 C ((⇑σ)^[m] (algebraMap Qp K0 q)) := hτ _
        _ = algebraMap Qp C q := by rw [hfix, IsScalarTower.algebraMap_apply Qp K0 C]
    let e := NT0142ActualSourceBaseChangeTransport.sourceMapR hcarrier rho hcommon
    let F := NT0142ActualSourceBaseChangeTransport.poweredSpectralFrobeniusOC
      T m τ hτQp τOC hτOC
    let LR := Submodule.span OC (e '' (L : Set V))
    Submodule.span OC ((⇑F)^[n * d] '' (LR : Set (C ⊗[Qp] D))) =
      Submodule.span OC
        (((algebraMap Qp C p ^ (((m * n : ℕ) : ℤ) * z)) • ·) ''
          (LR : Set (C ⊗[Qp] D))) := by
  dsimp only
  let hτQp : ∀ q : Qp, τ (algebraMap Qp C q) = algebraMap Qp C q := by
    intro q
    have hfix (j : ℕ) : (⇑σ)^[j] (algebraMap Qp K0 q) = algebraMap Qp K0 q := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, hσQp]
    calc
      τ (algebraMap Qp C q) = τ (algebraMap K0 C (algebraMap Qp K0 q)) := by
        rw [IsScalarTower.algebraMap_apply Qp K0 C]
      _ = algebraMap K0 C ((⇑σ)^[m] (algebraMap Qp K0 q)) := hτ _
      _ = algebraMap Qp C q := by rw [hfix, IsScalarTower.algebraMap_apply Qp K0 C]
  let e := NT0142ActualSourceBaseChangeTransport.sourceMapR hcarrier rho hcommon
  let F := NT0142ActualSourceBaseChangeTransport.poweredSpectralFrobeniusOC
    T m τ hτQp τOC hτOC
  let LR := Submodule.span OC (e '' (L : Set V))
  let a : C := algebraMap Qp C p ^ (((m * n : ℕ) : ℤ) * z)
  have h := NT0142ActualSourceBaseChangeTransport.actual_source_growth
      σ σR hσR T φ hcarrier hφ p hp hσQp L d m n z hbase
      rho hcommon τ hτ τOC hτOC
  let Fn := NT0142PoweredActualScalarRealization.semilinearIterate τOC F (n * d)
  let A : Module.End OC (C ⊗[Qp] D) :=
    (a • (LinearMap.id : Module.End C (C ⊗[Qp] D))).restrictScalars OC
  have hFn : ∀ x, Fn x = (⇑F)^[n * d] x := fun _ => rfl
  have hA : ∀ x, A x = a • x := by intro x; simp [A]
  change Submodule.span OC (Fn '' (LR : Set _)) =
    Submodule.span OC (A '' (LR : Set _))
  rw [Submodule.span_image, Submodule.span_image]
  rw [Submodule.span_eq (p := LR)]
  dsimp [LR]
  rw [← Submodule.span_image, ← Submodule.span_image]
  exact h

end NT0142ActualSourceLatticeSpanGrowth

/- Proof material consolidated from .workspace/tmp/NT0142CorrectedPoweredValuedStatement.lean. -/
/- @problem
id:          NT-0142
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Exer.8.4.1
difficulty:  hard
status:      statement-repair
-/

namespace BrinonConrad_Exer_8_4_1

namespace PAdicHodge.Section08

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

universe u

open scoped TensorProduct

/-- An isocrystal over `K₀`: a finite-dimensional vector space with a bijective
Frobenius-semilinear endomorphism. -/
structure Isocrystal (K0 : Type*) [Field K0] (σ : K0 ≃+* K0) where
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module K0 carrier]
  [finite : Module.Finite K0 carrier]
  φ : carrier →ₛₗ[(σ : K0 →+* K0)] carrier
  bij : Function.Bijective φ

attribute [instance] Isocrystal.addCommGroup Isocrystal.module Isocrystal.finite

/-- Abstract slope multiplicities for an isocrystal. -/
structure SlopeData {K0 : Type*} [Field K0] {σ : K0 ≃+* K0}
    (D : Isocrystal K0 σ) where
  mult : ℚ → ℕ
  finiteSupport : (Function.support mult).Finite
  total : ∑ᶠ α : ℚ, mult α = Module.finrank K0 D.carrier

/-- Dieudonné–Manin lattice data realizing abstract slope multiplicities. -/
structure SlopeRealization {K0 : Type*} [Field K0] {σ : K0 ≃+* K0}
    (Δ : Isocrystal K0 σ) (s : SlopeData Δ)
    (R : Type*) [CommRing R] [Algebra R K0] [Module R Δ.carrier]
    [IsScalarTower R K0 Δ.carrier] (p : K0) where
  Dec : ℚ → Submodule K0 Δ.carrier
  rank_eq : ∀ α : ℚ, Module.finrank K0 (Dec α) = s.mult α
  spanning : (⨆ α : ℚ, Dec α) = ⊤
  indep : iSupIndep Dec
  phi_stable : ∀ (α : ℚ) (x : Δ.carrier), x ∈ Dec α → Δ.φ x ∈ Dec α
  latt : ℚ → Submodule R Δ.carrier
  latt_fg : ∀ α : ℚ, (latt α).FG
  latt_le : ∀ α : ℚ, (latt α : Set Δ.carrier) ⊆ (Dec α : Set Δ.carrier)
  latt_span : ∀ α : ℚ, Submodule.span K0 (latt α : Set Δ.carrier) = Dec α
  phi_pow_eq : ∀ α : ℚ,
    Submodule.span R ((⇑Δ.φ)^[α.den] '' (latt α : Set Δ.carrier)) =
      Submodule.span R ((p ^ α.num • ·) '' (latt α : Set Δ.carrier))

open scoped Classical

/-- Corrected source-faithful statement of Exercise 8.4.1.

The common valued overfield `C` forces the source DVR `R` and splitting DVR `RL` to
describe the same place.  For a positive integer `m`, the automorphism `τ` extends `σ^m`, fixes `L`, and is induced by
an automorphism `τOC` of the common valuation ring.  These are structural compatibility
conditions; the positive power allows a common unramified intersection of the two fields. No slope equality or equivalent spectral conclusion is assumed. -/
theorem exer_8_4_1
    {Qp : Type*} [Field Qp]
    {K0 : Type*} [Field K0] (σ : K0 ≃+* K0) [Algebra Qp K0]
    {D : Type*} [AddCommGroup D] [Module Qp D] [Module.Finite Qp D]
    (T : D ≃ₗ[Qp] D)
    (pQ : Qp) (hpQ : pQ ≠ 0)
    (hsigmaQp : ∀ x : Qp,
      σ (algebraMap Qp K0 x) = algebraMap Qp K0 x)
    (Diso : Isocrystal K0 σ)
    (hcarrier : Diso.carrier ≃ₗ[K0] (K0 ⊗[Qp] D))
    (hφact : ∀ (c : K0) (d : D),
      hcarrier (Diso.φ (hcarrier.symm (c ⊗ₜ d))) = (σ c) ⊗ₜ (T d))
    (s : SlopeData Diso)
    (L : Type*) [Field L] [Algebra Qp L]
    (ordL : L → ℚ)
    (hordL_mul : ∀ x y : L, x ≠ 0 → y ≠ 0 → ordL (x * y) = ordL x + ordL y)
    (hordL_p : ordL (algebraMap Qp L pQ) = 1)
    (RL : Type*) [CommRing RL] [IsDomain RL] [IsDiscreteValuationRing RL]
    [Algebra RL L] [IsFractionRing RL L]
    (hordL_int : ∀ x : L, x ≠ 0 →
      (0 ≤ ordL x ↔ ∃ y : RL, algebraMap RL L y = x))
    (πL : RL) (hπL : Irreducible πL)
    (hordL_unif : ∀ x : L, x ≠ 0 → ∃ (n : ℤ) (u : RL), IsUnit u ∧
      x = (algebraMap RL L πL) ^ n * algebraMap RL L u ∧
      ordL x = n * ordL (algebraMap RL L πL))
    (evs : Multiset L)
    (heig_card : Multiset.card evs = Module.finrank Qp D)
    (hsplit : (LinearMap.charpoly (T : D →ₗ[Qp] D)).map (algebraMap Qp L) =
      (evs.map fun μ : L => Polynomial.X - Polynomial.C μ).prod)
    (eigMult : ℚ → ℕ)
    (heigMult : ∀ α : ℚ,
      eigMult α = Multiset.card (evs.filter fun μ : L => ordL μ = α))
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R K0] [IsFractionRing R K0]
    [Module R Diso.carrier] [IsScalarTower R K0 Diso.carrier]
    -- The source DVR carries the actual integral Frobenius automorphism.
    (σR : R ≃+* R)
    (hσR : ∀ r : R,
      σ (algebraMap R K0 r) = algebraMap R K0 (σR r))
    (hpR : ∃ π : R, Irreducible π ∧
      algebraMap R K0 π = algebraMap Qp K0 pQ)
    (real : SlopeRealization Diso s R (algebraMap Qp K0 pQ))
    -- A single common valued field containing both coefficient fields.
    (C : Type*) [Field C]
    [Algebra Qp C] [Algebra K0 C] [Algebra L C]
    [IsScalarTower Qp K0 C] [IsScalarTower Qp L C]
    (OC : Type*) [CommRing OC] [IsDomain OC] [IsDiscreteValuationRing OC]
    [Algebra OC C] [IsFractionRing OC C]
    (sourceToCommon : R →+* OC) (splitToCommon : RL →+* OC)
    [IsLocalHom sourceToCommon] [IsLocalHom splitToCommon]
    (hsource_common : ∀ x : R,
      algebraMap OC C (sourceToCommon x) =
        algebraMap K0 C (algebraMap R K0 x))
    (hsplit_common : ∀ x : RL,
      algebraMap OC C (splitToCommon x) =
        algebraMap L C (algebraMap RL L x))
    -- Frobenius on the common field, preserving its valuation ring in both directions.
    (m : ℕ) (hm : 0 < m)
    (τ : C ≃+* C) (τOC : OC ≃+* OC)
    (hτOC : ∀ x : OC,
      τ (algebraMap OC C x) = algebraMap OC C (τOC x))
    (hτ_K0 : ∀ x : K0,
      τ (algebraMap K0 C x) = algebraMap K0 C ((⇑σ)^[m] x))
    (hτ_L : ∀ x : L,
      τ (algebraMap L C x) = algebraMap L C x) :
    ∀ α : ℚ, s.mult α = eigMult α := by
  classical
  let T0 : Module.End Qp D := T
  let evsC : Multiset C := evs.map (algebraMap L C)
  let pC : C := algebraMap Qp C pQ
  let e := NT0142ActualSourceBaseChangeTransport.sourceMapR
    (C := C) hcarrier sourceToCommon hsource_common
  let LR : ℚ → Submodule OC (C ⊗[Qp] D) := fun q =>
    Submodule.span OC (e '' (real.latt q : Set Diso.carrier))
  let U : ℚ → Submodule C (C ⊗[Qp] D) := fun q =>
    Submodule.span C (LR q : Set (C ⊗[Qp] D))
  have hτQp : ∀ q : Qp, τ (algebraMap Qp C q) = algebraMap Qp C q := by
    intro q
    have hfix (j : ℕ) : (⇑σ)^[j] (algebraMap Qp K0 q) =
        algebraMap Qp K0 q := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, hsigmaQp]
    calc
      τ (algebraMap Qp C q) =
          τ (algebraMap K0 C (algebraMap Qp K0 q)) := by
            rw [IsScalarTower.algebraMap_apply Qp K0 C]
      _ = algebraMap K0 C ((⇑σ)^[m] (algebraMap Qp K0 q)) := hτ_K0 _
      _ = algebraMap Qp C q := by
        rw [hfix, IsScalarTower.algebraMap_apply Qp K0 C]
  let F := NT0142ActualProjectionGrowthInstantiation.poweredSpectralFrobenius
    T0 m τ hτQp
  have hUspan (q : ℚ) : U q = Submodule.span C (LR q : Set _) := rfl
  have hUrank : ∀ q, Module.finrank C (U q) = s.mult q := by
    have h := NT0142ActualTransportedSlopeRanks.actual_transported_slope_ranks
      (C := C) hcarrier s.mult s.finiteSupport s.total real.Dec
      real.rank_eq real.spanning
      (fun q => (real.latt q : Set Diso.carrier)) real.latt_span
    intro q
    have hspan : Submodule.span C (LR q : Set _) =
        Submodule.span C (e '' (real.latt q : Set Diso.carrier)) := by
      simpa [LR] using (Submodule.span_span_of_tower OC C
        (e '' (real.latt q : Set Diso.carrier)))
    rw [hUspan, hspan]
    exact h q
  have hLRfg : ∀ q, (LR q).FG := by
    intro q
    exact NT0142TransportedLatticeFinite.finite_span_semilinear_image
      sourceToCommon e (real.latt q) (real.latt_fg q)
  have hsplitC := NT0142ActualSplitOverCommon.split_over_common
    (C := C) T0 evs hsplit
  have hcardC := NT0142ActualSplitOverCommon.mapped_evs_card
    (C := C) evs heig_card
  have hFblock : ∀ μ ∈ evsC, ∀ x ∈
      Module.End.maxGenEigenspace (T0.baseChange C) μ,
      F x ∈ Module.End.maxGenEigenspace (T0.baseChange C) μ := by
    intro μ hμ x hx
    obtain ⟨ν, _, rfl⟩ := Multiset.mem_map.mp hμ
    exact NT0142ActualProjectionGrowthInstantiation.poweredSpectralFrobenius_mem_block
      T0 m τ hτQp _ (hτ_L ν) x hx
  have hμ0 : ∀ μ ∈ evsC, μ ≠ 0 := by
    intro μ hμ
    obtain ⟨ν, hν, rfl⟩ := Multiset.mem_map.mp hμ
    simpa using (FaithfulSMul.algebraMap_injective L C).ne
      (NT0142SpectralValuesNonzero.spectral_value_ne_zero T evs hsplit ν hν)
  have hBMexist : ∀ μ ∈ evsC, ∃ M : Submodule OC (C ⊗[Qp] D),
      M.FG ∧ Submodule.span C (M : Set _) =
        Module.End.maxGenEigenspace (T0.baseChange C) μ ∧
      ∀ n : ℕ, (⇑F)^[n] '' (M : Set _) =
        ((μ ^ (m * n)) • ·) '' (M : Set _) := by
    intro μ hμ
    obtain ⟨ν, hν, rfl⟩ := Multiset.mem_map.mp hμ
    exact NT0142ActualAmbientBlockGrowth.exists_ambient_block_growth
      T0 evs hsplit ν
      (NT0142SpectralValuesNonzero.spectral_value_ne_zero T evs hsplit ν hν)
      τ τOC hτOC hτQp hτ_L m
  let BM : C → Submodule OC (C ⊗[Qp] D) := fun μ =>
    if h : μ ∈ evsC then Classical.choose (hBMexist μ h) else ⊥
  have hBMfg : ∀ μ ∈ evsC, (BM μ).FG := by
    intro μ hμ
    simpa [BM, hμ] using (Classical.choose_spec (hBMexist μ hμ)).1
  have hBMspan : ∀ μ ∈ evsC,
      Submodule.span C (BM μ : Set _) =
        Module.End.maxGenEigenspace (T0.baseChange C) μ := by
    intro μ hμ
    simpa [BM, hμ] using (Classical.choose_spec (hBMexist μ hμ)).2.1
  have hBMgrowth : ∀ μ, μ ∈ evsC → ∀ n : ℕ,
      (⇑F)^[n] '' (BM μ : Set _) =
        ((μ ^ (m * n)) • ·) '' (BM μ : Set _) := by
    intro μ hμ n
    simpa [BM, hμ] using (Classical.choose_spec (hBMexist μ hμ)).2.2 n
  obtain ⟨πR, hπR, hpRπ⟩ := hpR
  let vp : ℤ := NT0142CommonCanonicalValuation.ord (OC := OC) pC
  let ordC : C → ℚ := fun μ =>
    (NT0142CommonCanonicalValuation.ord (OC := OC) μ : ℚ) / (vp : ℚ)
  have hvp0 : vp ≠ 0 :=
    NT0142CommonCanonicalValuation.canonical_ord_p_nonzero
      sourceToCommon hsource_common πR hπR pQ hpRπ
  have hordRaw : ∀ μ ∈ evsC, μ ≠ 0 →
      (NT0142CommonCanonicalValuation.ord (OC := OC) μ : ℚ) =
        (vp : ℚ) * ordC μ := by
    intro μ _ _
    dsimp [ordC]
    rw [mul_div_cancel₀]
    exact_mod_cast hvp0
  have hordMapped : ∀ ν : L, ν ≠ 0 →
      ordC (algebraMap L C ν) = ordL ν := by
    intro ν hν
    have h := NT0142CommonCanonicalValuation.canonical_ord_restricts_to_splitting_field
      splitToCommon hsplit_common ordL πL hπL hordL_unif pQ hpQ hordL_p ν hν
    dsimp [ordC]
    rw [h]
    exact mul_div_cancel_left₀ (ordL ν) (by exact_mod_cast hvp0)
  have hsource : ∀ q n,
      Submodule.span OC ((F^[n * q.den]) '' (LR q : Set _)) =
        Submodule.span OC
          (((pC ^ (((m * n : ℕ) : ℤ) * q.num)) • ·) '' (LR q : Set _)) := by
    intro q n
    exact NT0142ActualSourceLatticeSpanGrowth.actual_source_span_growth
      σ σR hσR T0 Diso.φ hcarrier hφact pQ hpQ hsigmaQp
      (real.latt q) q.den m n q.num (real.phi_pow_eq q)
      sourceToCommon hsource_common τ hτ_K0 τOC hτOC
  have hdim : Module.finrank K0 Diso.carrier = Module.finrank Qp D := by
    rw [LinearEquiv.finrank_eq hcarrier, Module.finrank_baseChange]
  have hEq := NT0142FiniteSpectrumMatchAssembly.slope_ranks_eq_of_block_growth
    T0 evsC hsplitC hcardC s.mult s.finiteSupport
    (s.total.trans hdim)
    τ τOC hτOC F
    (NT0142ActualPoweredFrobeniusInjective.poweredSpectralFrobenius_injective
      T m τ hτQp)
    (by intro μ hμ; obtain ⟨ν, _, rfl⟩ := Multiset.mem_map.mp hμ; exact hτ_L ν)
    hFblock hμ0 m hm pC
    (by dsimp [pC]; simpa only [map_zero] using
      (FaithfulSMul.algebraMap_injective Qp C).ne hpQ)
    vp rfl hvp0 ordC hordRaw LR hLRfg U hUspan hUrank hsource
    BM hBMfg hBMspan hBMgrowth
  intro q
  rw [hEq q, heigMult]
  simp only [evsC, Multiset.filter_map, Multiset.card_map]
  apply congrArg Multiset.card
  apply Multiset.filter_congr
  intro ν hν
  change ordC (algebraMap L C ν) = q ↔ ordL ν = q
  rw [hordMapped ν
    (NT0142SpectralValuesNonzero.spectral_value_ne_zero T evs hsplit ν hν)]

end PAdicHodge.Section08

end BrinonConrad_Exer_8_4_1

/- Power-boundedness proof material from NT0142PowerBoundedComplete.lean. -/
/- @problem
id:          NT-0142
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Exer.8.4.1
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/BrinonConrad_Exer_8_4_1.lean
status:      in-review
targets:     exer_8_4_1, exer_8_4_1_pb
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/152
upstream:
reviewed_by:
defects:
-/

private theorem iterate_smul_exists
    {R K V : Type*} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    (σ : K ≃+* K) (hσR : ∀ r : R, ∃ r' : R,
      σ (algebraMap R K r) = algebraMap R K r')
    (f : V →ₛₗ[(σ : K →+* K)] V) (n : ℕ) :
    ∀ (r : R) (x : V), ∃ r' : R, (⇑f)^[n] (r • x) = r' • (⇑f)^[n] x := by
  induction n with
  | zero => exact fun r x => ⟨r, rfl⟩
  | succ n ih =>
      intro r x
      obtain ⟨r', hr'⟩ := hσR r
      obtain ⟨r'', hr''⟩ := ih r' (f x)
      refine ⟨r'', ?_⟩
      rw [Function.iterate_succ_apply]
      rw [← algebraMap_smul K r x, f.map_smulₛₗ]
      change (⇑f)^[n] (σ (algebraMap R K r) • f x) = _
      rw [hr', algebraMap_smul, hr'']
      rw [Function.iterate_succ_apply]

private theorem iterate_add {M : Type*} [AddMonoid M] (f : M →+ M) (n : ℕ) :
    ∀ x y, (⇑f)^[n] (x + y) = (⇑f)^[n] x + (⇑f)^[n] y := by
  induction n with
  | zero => simp
  | succ n ih =>
      intro x y
      rw [Function.iterate_succ_apply']
      rw [ih, f.map_add]
      simpa only [Nat.succ_eq_add_one] using congrArg₂ (· + ·)
        (Function.iterate_succ_apply' (⇑f) n x).symm
        (Function.iterate_succ_apply' (⇑f) n y).symm

private theorem iterate_zero {M : Type*} [AddMonoid M] (f : M →+ M) (n : ℕ) :
    (⇑f)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, f.map_zero]


private theorem semilinear_iterate_add
    {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    {σ : K →+* K} (f : V →ₛₗ[σ] V) (n : ℕ) :
    ∀ x y, (⇑f)^[n] (x + y) = (⇑f)^[n] x + (⇑f)^[n] y := by
  induction n with
  | zero => simp
  | succ n ih =>
      intro x y
      rw [Function.iterate_succ_apply', ih, f.map_add]
      simpa only [Nat.succ_eq_add_one] using congrArg₂ (· + ·)
        (Function.iterate_succ_apply' (⇑f) n x).symm
        (Function.iterate_succ_apply' (⇑f) n y).symm

private theorem span_iterate_image_fg
    {R K V : Type*} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    (σ : K ≃+* K) (hσR : ∀ r : R, ∃ r' : R,
      σ (algebraMap R K r) = algebraMap R K r')
    (f : V →ₛₗ[(σ : K →+* K)] V) (n : ℕ)
    (L : Submodule R V) (hL : L.FG) :
    (Submodule.span R ((⇑f)^[n] '' (L : Set V))).FG := by
  classical
  obtain ⟨t, ht⟩ := hL
  have heq : Submodule.span R ((⇑f)^[n] '' (L : Set V)) =
      Submodule.span R ((⇑f)^[n] '' (t : Set V)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      rw [← ht] at hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
      | zero => simpa [iterate_zero f.toAddMonoidHom n] using
          (Submodule.span R ((⇑f)^[n] '' (t : Set V))).zero_mem
      | add x y hx hy ihx ihy =>
          rw [semilinear_iterate_add f n x y]
          exact (Submodule.span R ((⇑f)^[n] '' (t : Set V))).add_mem ihx ihy
      | smul r x hx ih =>
          obtain ⟨r', hr'⟩ := iterate_smul_exists σ hσR f n r x
          rw [hr']
          exact (Submodule.span R ((⇑f)^[n] '' (t : Set V))).smul_mem r' ih
    · apply Submodule.span_mono
      exact Set.image_mono (by rw [← ht]; exact Submodule.subset_span)
  rw [heq]
  exact Submodule.fg_span (t.finite_toSet.image _)
private theorem finite_common_denominator
    {R K V : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] [AddCommGroup V] [Module R V] [Module K V]
    [IsScalarTower R K V]
    (L M : Submodule R V) (hL : L.FG)
    (hspan : (L : Set V) ⊆ Submodule.span K (M : Set V)) :
    ∃ d : R, d ≠ 0 ∧ ∀ x ∈ L, (algebraMap R K d) • x ∈ M := by
  classical
  obtain ⟨t, ht⟩ := hL
  let S := nonZeroDivisors R
  haveI : IsLocalization S K := inferInstance
  haveI : IsLocalizedModule S (.id : V →ₗ[R] V) := isLocalizedModule_id S V K
  have hgen : ∀ x ∈ t, ∃ d : R, d ≠ 0 ∧ (algebraMap R K d) • x ∈ M := by
    intro x hx
    have hxspan : x ∈ Submodule.span K (M : Set V) := hspan (by rw [← ht]; exact Submodule.subset_span hx)
    have hxspan' : x ∈ Submodule.span K ((⇑(.id : V →ₗ[R] V)) '' (M : Set V)) := by simpa using hxspan
    rw [← Submodule.localized'_eq_span K S (.id : V →ₗ[R] V) M] at hxspan'
    obtain ⟨m, hm, den, hden⟩ := hxspan'
    refine ⟨den, (mem_nonZeroDivisors_iff_ne_zero.mp den.property), ?_⟩
    rw [← hden]
    have hc := IsLocalizedModule.mk'_cancel' (.id : V →ₗ[R] V) m den
    simpa only [Submonoid.smul_def, algebraMap_smul, LinearMap.id_apply] using hc.symm ▸ hm
  let den : {x // x ∈ t} → R := fun x => (hgen x.1 x.2).choose
  have hden0 : ∀ x : {x // x ∈ t}, den x ≠ 0 := fun x => (hgen x.1 x.2).choose_spec.1
  have hdmem : ∀ x : {x // x ∈ t}, (algebraMap R K (den x)) • x.1 ∈ M := fun x => (hgen x.1 x.2).choose_spec.2
  let d : R := ∏ x, den x
  refine ⟨d, Finset.prod_ne_zero_iff.mpr (fun x _ => hden0 x), ?_⟩
  intro x hx
  rw [← ht] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      let xi : {y // y ∈ t} := ⟨x, hx⟩
      let rest : R := ∏ y ∈ Finset.univ.erase xi, den y
      have hd : d = rest * den xi := by
        rw [show d = ∏ y : {y // y ∈ t}, den y from rfl, ← Finset.prod_erase_mul _ _ (Finset.mem_univ xi)]
      rw [hd, map_mul, mul_smul, algebraMap_smul]
      exact M.smul_mem rest (hdmem xi)
  | zero => simp
  | add x y hx hy ihx ihy => simpa only [smul_add] using M.add_mem ihx ihy
  | smul r x hx ih =>
      simpa only [algebraMap_smul, smul_comm r d] using M.smul_mem r ih


private theorem dvr_lattice_separated
    {R V : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [AddCommGroup V] [Module R V] [Module.IsTorsionFree R V]
    (L : Submodule R V) (hL : L.FG) (π : R) (hπ : Irreducible π)
    (x : V) (hxL : x ∈ L)
    (hx : ∀ n : ℕ, ∃ y ∈ L, x = (π ^ n) • y) : x = 0 := by
  let xL : L := ⟨x, hxL⟩
  letI : Module.Finite R L := Module.Finite.iff_fg.mpr hL
  have hpow : ∀ n : ℕ, xL ∈ (Ideal.span {π}) ^ n • (⊤ : Submodule R L) := by
    intro n
    obtain ⟨y, hyL, hxy⟩ := hx n
    have hm := Submodule.smul_mem_smul
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self π) n)
      (show (⟨y, hyL⟩ : L) ∈ (⊤ : Submodule R L) by simp)
    have heq : xL = (π ^ n) • (⟨y, hyL⟩ : L) := by
      apply Subtype.ext
      simpa using hxy
    exact heq.symm ▸ hm
  have hinter : (⨅ n : ℕ, (Ideal.span {π}) ^ n • (⊤ : Submodule R L)) = ⊥ :=
    Ideal.iInf_pow_smul_eq_bot_of_isTorsionFree (I := Ideal.span {π}) (M := L) (Ideal.span_singleton_eq_top.not.mpr hπ.not_isUnit)
  have : xL ∈ (⊥ : Submodule R L) := by
    rw [← hinter]
    exact (Submodule.mem_iInf _).mpr hpow
  exact congrArg Subtype.val ((Submodule.mem_bot R).mp this)



private theorem mem_span_smul_image
    {R K V : Type*} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    (L : Submodule R V) (c : K) {y : V}
    (hy : y ∈ Submodule.span R ((c • ·) '' (L : Set V))) :
    ∃ x ∈ L, y = c • x := by
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨x, hx, rfl⟩ := hy; exact ⟨x, hx, rfl⟩
  | zero => exact ⟨0, L.zero_mem, by simp⟩
  | add x y hx hy ihx ihy =>
      obtain ⟨x', hx', rfl⟩ := ihx
      obtain ⟨y', hy', rfl⟩ := ihy
      exact ⟨x' + y', L.add_mem hx' hy', by rw [smul_add]⟩
  | smul r x hx ih =>
      obtain ⟨x', hx', rfl⟩ := ih
      exact ⟨r • x', L.smul_mem r hx', by
        rw [← algebraMap_smul K r x', smul_comm, algebraMap_smul]⟩

private theorem iterate_fixed_smul
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (σ : K ≃+* K) (f : V →ₛₗ[(σ : K →+* K)] V)
    (c : K) (hc : σ c = c) (n : ℕ) (x : V) :
    (⇑f)^[n] (c • x) = c • (⇑f)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, f.map_smulₛₗ]
      change σ c • f ((⇑f)^[n] x) = _
      rw [hc, Function.iterate_succ_apply']

private theorem iterate_maps_span
    {R K V : Type*} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    (σ : K ≃+* K) (hσR : ∀ r : R, ∃ r' : R,
      σ (algebraMap R K r) = algebraMap R K r')
    (f : V →ₛₗ[(σ : K →+* K)] V) (n : ℕ) (S : Set V) :
    Set.MapsTo ((⇑f)^[n]) (Submodule.span R S : Set V)
      (Submodule.span R ((⇑f)^[n] '' S) : Set V) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simpa [iterate_zero f.toAddMonoidHom n] using
      (Submodule.span R ((⇑f)^[n] '' S)).zero_mem
  | add x y hx hy ihx ihy =>
      rw [semilinear_iterate_add f n]
      exact (Submodule.span R ((⇑f)^[n] '' S)).add_mem ihx ihy
  | smul r x hx ih =>
      obtain ⟨r', hr'⟩ := iterate_smul_exists σ hσR f n r x
      rw [hr']
      exact (Submodule.span R ((⇑f)^[n] '' S)).smul_mem r' ih

private theorem field_smul_span_mem
    {R K V : Type*} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    (S : Set V) (N : Submodule R V) (c : K)
    (h : ∀ x ∈ S, c • x ∈ N) :
    ∀ y ∈ Submodule.span R S, c • y ∈ N := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y hx hy ihx ihy => simpa [smul_add] using N.add_mem ihx ihy
  | smul r x hx ihx =>
      rw [← algebraMap_smul K r x, smul_comm, algebraMap_smul]
      exact N.smul_mem r ihx

set_option maxHeartbeats 800000 in
private theorem iterate_block_span_eq
    {R K V : Type*} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    (σ : K ≃+* K) (hσR : ∀ r : R, ∃ r' : R,
      σ (algebraMap R K r) = algebraMap R K r')
    (f : V →ₛₗ[(σ : K →+* K)] V)
    (L : Submodule R V) (p : K) (hp0 : p ≠ 0) (hpfix : σ p = p)
    (d : ℕ) (z : ℤ)
    (hblock : Submodule.span R ((⇑f)^[d] '' (L : Set V)) =
      Submodule.span R ((p ^ z • ·) '' (L : Set V))) :
    ∀ q : ℕ, Submodule.span R ((⇑f)^[q * d] '' (L : Set V)) =
      Submodule.span R ((p ^ ((q : ℤ) * z) • ·) '' (L : Set V)) := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
      let c : K := p ^ z
      have hc0 : c ≠ 0 := zpow_ne_zero z hp0
      have hcfix : σ c = c := by
        dsimp [c]
        rw [map_zpow₀ σ p z, hpfix]
      have hcqfix : σ (c ^ q) = c ^ q := by rw [map_pow, hcfix]
      have hpow : p ^ (((q + 1 : ℕ) : ℤ) * z) = c ^ (q + 1) := by
        calc
          p ^ (((q + 1 : ℕ) : ℤ) * z) = p ^ (z * ((q + 1 : ℕ) : ℤ)) := by
            congr 1; ring
          _ = (p ^ z) ^ ((q + 1 : ℕ) : ℤ) := zpow_mul p z _
          _ = c ^ (q + 1) := by rw [zpow_natCast]
      rw [hpow]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        have hn : (q + 1) * d = q * d + d := by rw [Nat.add_mul, one_mul]
        rw [hn, Function.iterate_add_apply]
        have hfd : (⇑f)^[d] x ∈ Submodule.span R ((⇑f)^[d] '' (L : Set V)) :=
          Submodule.subset_span ⟨x, hx, rfl⟩
        rw [hblock] at hfd
        obtain ⟨y, hy, hfy⟩ := mem_span_smul_image L c hfd
        rw [hfy, iterate_fixed_smul σ f c hcfix]
        have hi : (⇑f)^[q * d] y ∈
            Submodule.span R ((c ^ q • ·) '' (L : Set V)) := by
          have hcq : c ^ q = p ^ ((q : ℤ) * z) := by
            calc
              c ^ q = (p ^ z) ^ (q : ℤ) := by rw [zpow_natCast]
              _ = p ^ (z * (q : ℤ)) := (zpow_mul p z _).symm
              _ = p ^ ((q : ℤ) * z) := by congr 1; ring_nf
          rw [hcq, ← ih]
          exact Submodule.subset_span ⟨y, hy, rfl⟩
        obtain ⟨y', hy', hiy⟩ := mem_span_smul_image L (c ^ q) hi
        rw [hiy, smul_smul, ← pow_succ']
        exact Submodule.subset_span ⟨y', hy', rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        change c ^ (q + 1) • x ∈ _
        rw [pow_succ]
        rw [mul_smul]
        have hcx : c • x ∈ Submodule.span R ((⇑f)^[d] '' (L : Set V)) := by
          rw [hblock]
          exact Submodule.subset_span ⟨x, hx, rfl⟩
        apply field_smul_span_mem ((⇑f)^[d] '' (L : Set V))
          (Submodule.span R ((⇑f)^[(q + 1) * d] '' (L : Set V))) (c ^ q) _ _ hcx
        intro y hy
        obtain ⟨x', hx', rfl⟩ := hy
        rw [← iterate_fixed_smul σ f (c ^ q) hcqfix d]
        have hm : c ^ q • x' ∈ Submodule.span R ((⇑f)^[q * d] '' (L : Set V)) := by
          rw [ih]
          have hcq : c ^ q = p ^ ((q : ℤ) * z) := by
            calc
              c ^ q = (p ^ z) ^ (q : ℤ) := by rw [zpow_natCast]
              _ = p ^ (z * (q : ℤ)) := (zpow_mul p z _).symm
              _ = p ^ ((q : ℤ) * z) := by congr 1; ring_nf
          rw [hcq]
          exact Submodule.subset_span ⟨x', hx', rfl⟩
        have hmap := iterate_maps_span σ hσR f d ((⇑f)^[q * d] '' (L : Set V))
        have hout := hmap hm
        apply Submodule.span_mono _ hout
        rintro _ ⟨_, ⟨x0, hx0, rfl⟩, rfl⟩
        exact ⟨x0, hx0, by rw [← Function.iterate_add_apply]; congr 1; rw [Nat.add_mul, one_mul, Nat.add_comm]⟩

private theorem finite_uniformizer_power
    {R K V : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    (L M : Submodule R V) (hL : L.FG)
    (hspan : (L : Set V) ⊆ Submodule.span K (M : Set V))
    (π : R) (hπ : Irreducible π) :
    ∃ e : ℕ, ∀ x ∈ L, (π ^ e) • x ∈ M := by
  obtain ⟨a, ha0, ha⟩ := finite_common_denominator L M hL hspan
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hπ
  refine ⟨e, ?_⟩
  intro x hx
  have hm := ha x hx
  rw [hu, map_mul, mul_smul, algebraMap_smul] at hm
  have := M.smul_mem (↑(u⁻¹) : R) hm
  rw [← algebraMap_smul K (π ^ e) x]
  simpa [smul_smul] using this

private theorem negative_zpow_lattice_separated
    {R K V : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    [Module.IsTorsionFree R V]
    (L : Submodule R V) (hL : L.FG) (π : R) (hπ : Irreducible π)
    (p : K) (hp : algebraMap R K π = p)
    (a : ℕ) (z : ℤ) (hz : z < 0) (x : V)
    (hx : ∀ q : ℕ, (π ^ a) • ((p ^ ((q : ℤ) * z)) • x) ∈ L) : x = 0 := by
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hp0 : p ≠ 0 := hp ▸ fun h => hπ0 (IsFractionRing.injective R K (by simpa using h))
  let k := z.natAbs
  have hkpos : 0 < k := Int.natAbs_pos.mpr (ne_of_lt hz)
  have hzk : z = -(k : ℤ) := by
    have habs : (k : ℤ) = -z := by
      dsimp [k]
      rw [Int.natCast_natAbs, abs_of_neg hz]
    omega
  have hpowneg (q : ℕ) : p ^ ((q : ℤ) * z) = (p ^ (q * k))⁻¹ := by
    rw [hzk]
    have he : (q : ℤ) * (-(k : ℤ)) = -((q * k : ℕ) : ℤ) := by push_cast; ring
    rw [he, zpow_neg, zpow_natCast]
  have hmap_pow (n : ℕ) : algebraMap R K (π ^ n) = p ^ n := by rw [map_pow, hp]
  apply dvr_lattice_separated L hL π hπ x (by
    have hm := hx a
    have hka : a ≤ a * k := by nlinarith
    have hcoef : (algebraMap R K (π ^ (a * k - a))) *
        (algebraMap R K (π ^ a)) * p ^ ((a : ℤ) * z) = 1 := by
      rw [hmap_pow, hmap_pow, hpowneg]
      field_simp [hp0]
      rw [← pow_add, Nat.sub_add_cancel hka]
    have : x = (π ^ (a * k - a)) •
        ((π ^ a) • ((p ^ ((a : ℤ) * z)) • x)) := by
      rw [← algebraMap_smul K (π ^ (a * k - a)),
        ← algebraMap_smul K (π ^ a), smul_smul, smul_smul, hcoef, one_smul]
    rw [this]
    exact L.smul_mem _ hm)
  intro n
  let q := n + a
  have hkq : n + a ≤ q * k := by
    dsimp [q]
    nlinarith
  let y := (π ^ (q * k - (n + a))) •
    ((π ^ a) • ((p ^ ((q : ℤ) * z)) • x))
  refine ⟨y, L.smul_mem _ (hx q), ?_⟩
  have hcoef : (algebraMap R K (π ^ n)) *
      (algebraMap R K (π ^ (q * k - (n + a)))) *
      (algebraMap R K (π ^ a)) * p ^ ((q : ℤ) * z) = 1 := by
    rw [hmap_pow, hmap_pow, hmap_pow, hpowneg]
    field_simp [hp0]
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  dsimp [y]
  rw [← algebraMap_smul K (π ^ n),
    ← algebraMap_smul K (π ^ (q * k - (n + a))),
    ← algebraMap_smul K (π ^ a),
    smul_smul, smul_smul, smul_smul, hcoef, one_smul]



private theorem span_zsmul_le
    {R K V : Type*} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    (L : Submodule R V) (π : R) (p : K) (hp : algebraMap R K π = p)
    (z : ℤ) (hz : 0 ≤ z) :
    Submodule.span R ((p ^ z • ·) '' (L : Set V)) ≤ L := by
  rw [Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
  simpa only [zpow_natCast, ← hp, ← map_pow, algebraMap_smul] using L.smul_mem (π ^ n) hx

private theorem cyclic_iterates_bounded
    {R K V : Type*} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    (σ : K ≃+* K) (f : V →ₛₗ[(σ : K →+* K)] V)
    (L : Submodule R V) (π : R) (p : K) (hp : algebraMap R K π = p)
    (d : ℕ) (hd : 0 < d) (z : ℤ) (hz : 0 ≤ z)
    (hblock : Submodule.span R ((⇑f)^[d] '' (L : Set V)) =
      Submodule.span R ((p ^ z • ·) '' (L : Set V))) :
    ∀ n x, x ∈ L → (⇑f)^[n] x ∈
      ⨆ r : Fin d, Submodule.span R ((⇑f)^[r.1] '' (L : Set V)) := by
  have hstable : Set.MapsTo ((⇑f)^[d]) (L : Set V) (L : Set V) := by
    intro x hx
    have : (⇑f)^[d] x ∈ Submodule.span R ((⇑f)^[d] '' (L : Set V)) :=
      Submodule.subset_span ⟨x, hx, rfl⟩
    rw [hblock] at this
    exact span_zsmul_le L π p hp z hz this
  intro n x hx
  let r : Fin d := ⟨n % d, Nat.mod_lt _ hd⟩
  have hq : ((⇑f)^[d])^[n / d] x ∈ L := hstable.iterate (n / d) hx
  have hdecomp : n = n % d + d * (n / d) := (Nat.mod_add_div n d).symm
  have heq : (⇑f)^[n] x = (⇑f)^[r.1] (((⇑f)^[d])^[n / d] x) := by
    calc
      (⇑f)^[n] x = (⇑f)^[n % d + d * (n / d)] x := congrArg (fun m => (⇑f)^[m] x) hdecomp
      _ = _ := by rw [Function.iterate_add_apply, Function.iterate_mul]
  rw [heq]
  apply Submodule.mem_iSup_of_mem r
  exact Submodule.subset_span ⟨_, hq, rfl⟩

private theorem finite_family_power_bound
    {R K V A : Type*} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    [Fintype A]
    (σ : K ≃+* K) (hσR : ∀ r : R, ∃ r' : R,
      σ (algebraMap R K r) = algebraMap R K r')
    (f : V →ₛₗ[(σ : K →+* K)] V)
    (L : A → Submodule R V) (hLfg : ∀ a, (L a).FG)
    (B : A → Submodule R V) (hBfg : ∀ a, (B a).FG)
    (hbound : ∀ a n x, x ∈ L a → (⇑f)^[n] x ∈ B a) :
    ∀ n x, x ∈ (⨆ a, L a) → (⇑f)^[n] x ∈ (⨆ a, B a) := by
  intro n x hx
  refine Submodule.iSup_induction (p := L) (motive := fun y => (⇑f)^[n] y ∈ (⨆ a, B a)) hx ?_ ?_ ?_
  · intro a x hx
    exact Submodule.mem_iSup_of_mem a (hbound a n x hx)
  · simpa using (⨆ a, B a).zero_mem
  · intro x y ihx ihy
    rw [semilinear_iterate_add f n]
    exact (⨆ a, B a).add_mem ihx ihy

namespace BrinonConrad_Exer_8_4_1
namespace PAdicHodge.Section08
def SlopeData.slopes {K0 : Type*} [Field K0] {σ : K0 ≃+* K0}
    {D : Isocrystal K0 σ} (s : SlopeData D) : Set ℚ := Function.support s.mult

def SlopeData.IsIsoclinic {K0 : Type*} [Field K0] {σ : K0 ≃+* K0}
    {D : Isocrystal K0 σ} (s : SlopeData D) (α0 : ℚ) : Prop :=
  1 ≤ s.mult α0 ∧ ∀ α : ℚ, α ≠ α0 → s.mult α = 0

/-- [exer:8.4.1(4)] An isocrystal `(Δ, φ)` is **power-bounded** if there is a `W(k)`-lattice
`Λ ⊆ Δ` such that all `φⁿ(Λ)` (`n ≥ 0`) are contained in a common `W(k)`-lattice. We model a
`W(k)`-lattice abstractly as a finitely-generated `R`-submodule (`R` = ring of integers,
`[Algebra R K0]`) that spans `Δ` over `K₀`, and "bounded" as containment in a common
finitely-generated `R`-submodule. The claim is this property is independent of the chosen
`φ`-stable lattice, equivalently it holds for all lattices once it holds for one. -/
def IsPowerBounded {K0 : Type*} [Field K0] {σ : K0 ≃+* K0} (Δ : Isocrystal K0 σ)
    {R : Type*} [CommRing R] [Algebra R K0] [Module R Δ.carrier]
    [IsScalarTower R K0 Δ.carrier] : Prop :=
  ∃ Λ : Submodule R Δ.carrier, Λ.FG ∧ (Submodule.span K0 (Λ : Set Δ.carrier) = ⊤) ∧
    ∃ M : Submodule R Δ.carrier, M.FG ∧
      -- all iterates `φⁿ(Λ)` are contained in the common lattice `M`:
      ∀ n : ℕ, (⇑(Δ.φ))^[n] '' (Λ : Set Δ.carrier) ⊆ (M : Set Δ.carrier)

set_option maxHeartbeats 2000000

/-- [exer:8.4.1(4)] Power-boundedness is well-defined and a nonzero isocrystal is
power-bounded iff all its slopes are `≥ 0`. The coefficient ring `R` is pinned to be the
ring of integers of `K₀` (a DVR with fraction field `K₀`, with `p` the image of a
uniformizer), `σ` is required to restrict to `R` and fix `p` (a genuine Frobenius, so
`φ` carries `R`-lattices to `R`-lattices), and the slope datum `s` is pinned to `φ` by a
`SlopeRealization`.
(Repaired: previously `R` was an arbitrary commutative ring — e.g. `R = K₀` trivializes
all lattice conditions — and `s` was unlinked to `φ`, making the `↔` false. Deviation:
the lattice-independence clause of the exercise is subsumed in the pinned `↔` and not
stated separately.) -/
theorem exer_8_4_1_pb {K0 : Type*} [Field K0] (σ : K0 ≃+* K0) (Δ : Isocrystal K0 σ)
    (hΔ : Nontrivial Δ.carrier) (s : SlopeData Δ)
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R K0] [IsFractionRing R K0]
    [Module R Δ.carrier] [IsScalarTower R K0 Δ.carrier]
    (p : K0) (hpR : ∃ π : R, Irreducible π ∧ algebraMap R K0 π = p)
    -- `σ` is a genuine Frobenius: it restricts to the ring of integers `R` and fixes
    -- (the image of) the uniformizer `p`:
    (hσR : ∀ r : R, ∃ r' : R, σ (algebraMap R K0 r) = algebraMap R K0 r')
    (hσp : σ p = p)
    (real : SlopeRealization Δ s R p) :
    IsPowerBounded Δ (R := R) ↔ (∀ α ∈ s.slopes, 0 ≤ α) := by
  constructor
  · intro hpb
    obtain ⟨π, hπ, hp⟩ := hpR
    haveI : Module.IsTorsionFree R Δ.carrier :=
      Module.IsTorsionFree.trans_faithfulSMul R K0 Δ.carrier
    obtain ⟨Λ, hΛfg, hΛspan, M, hMfg, hbound⟩ := hpb
    intro α hα
    by_contra hnonneg
    have hαneg : α < 0 := lt_of_not_ge hnonneg
    let E : Submodule R Δ.carrier := (real.Dec α).restrictScalars R
    let N : Submodule R Δ.carrier := M ⊓ E
    have hNfg : N.FG := hMfg.of_le inf_le_left
    have hEsp : Submodule.span K0 (E : Set Δ.carrier) = real.Dec α := by
      simpa [E, Submodule.coe_restrictScalars] using real.latt_span α
    obtain ⟨a, ha⟩ := finite_uniformizer_power (real.latt α) Λ (real.latt_fg α)
      (by
        intro x hx
        rw [hΛspan]
        exact Submodule.mem_top) π hπ
    obtain ⟨b, hb⟩ := finite_uniformizer_power N (real.latt α) hNfg
      (by
        intro x hx
        have hxE : x ∈ E := hx.2
        change x ∈ real.Dec α at hxE
        rw [real.latt_span α]
        exact hxE) π hπ
    have hp0 : p ≠ 0 := hp ▸ fun h => hπ.ne_zero
      (IsFractionRing.injective R K0 (by simpa using h))
    have hiter := iterate_block_span_eq σ hσR Δ.φ (real.latt α) p hp0 hσp
      α.den α.num (real.phi_pow_eq α)
    have hzneg : α.num < 0 := Rat.num_neg.mpr hαneg
    have hpafix : σ (p ^ a) = p ^ a := by rw [map_pow, hσp]
    have hsep (x : Δ.carrier) (hx : x ∈ real.latt α) : x = 0 := by
      apply negative_zpow_lattice_separated (real.latt α) (real.latt_fg α)
        π hπ p hp (a + b) α.num hzneg x
      intro q
      have him : p ^ a • (⇑Δ.φ)^[q * α.den] x ∈ M := by
        rw [← iterate_fixed_smul σ Δ.φ (p ^ a) hpafix]
        have hpa : p ^ a • x = (π ^ a) • x := by
          rw [← hp, ← map_pow, algebraMap_smul]
        rw [hpa]
        exact hbound (q * α.den) ⟨(π ^ a) • x, ha x hx, rfl⟩
      have hdec : p ^ a • (⇑Δ.φ)^[q * α.den] x ∈ real.Dec α := by
        exact (real.Dec α).smul_mem (p ^ a)
          ((Set.MapsTo.iterate (fun y hy => real.phi_stable α y hy)
            (q * α.den)) (real.latt_le α hx))
      have hiN : p ^ a • (⇑Δ.φ)^[q * α.den] x ∈ N := ⟨him, hdec⟩
      have hslope : p ^ ((q : ℤ) * α.num) • x ∈
          Submodule.span R ((⇑Δ.φ)^[q * α.den] '' (real.latt α : Set Δ.carrier)) := by
        rw [hiter]
        exact Submodule.subset_span ⟨x, hx, rfl⟩
      have hscaled : p ^ a • (p ^ ((q : ℤ) * α.num) • x) ∈ N := by
        apply field_smul_span_mem
          ((⇑Δ.φ)^[q * α.den] '' (real.latt α : Set Δ.carrier)) N (p ^ a) _ _ hslope
        intro v hv
        obtain ⟨y, hy, rfl⟩ := hv
        exact ⟨by
          rw [← iterate_fixed_smul σ Δ.φ (p ^ a) hpafix]
          have hpa : p ^ a • y = (π ^ a) • y := by
            rw [← hp, ← map_pow, algebraMap_smul]
          rw [hpa]
          exact hbound (q * α.den) ⟨(π ^ a) • y, ha y hy, rfl⟩,
          (real.Dec α).smul_mem (p ^ a)
            ((Set.MapsTo.iterate (fun v hv => real.phi_stable α v hv)
              (q * α.den)) (real.latt_le α hy))⟩
      have hlatt := hb _ hscaled
      rw [show (π ^ (a + b)) • (p ^ ((q : ℤ) * α.num) • x) =
          (π ^ b) • (p ^ a • (p ^ ((q : ℤ) * α.num) • x)) by
        rw [Nat.add_comm a b, pow_add, mul_smul]
        congr 1
        rw [← hp, ← map_pow, algebraMap_smul]]
      exact hlatt
    have hzero : real.latt α = ⊥ := by
      rw [Submodule.eq_bot_iff]
      exact fun x hx => hsep x hx
    have : real.Dec α = ⊥ := by
      rw [← real.latt_span α, hzero]
      simp
    have hrank : s.mult α = 0 := by rw [← real.rank_eq α, this, finrank_bot]
    exact hα (by simpa [SlopeData.slopes, Function.mem_support] using hrank)
  · intro hnonneg
    obtain ⟨π, hπ, hp⟩ := hpR
    let A := s.slopes
    letI : Fintype A := s.finiteSupport.fintype
    let LA : A → Submodule R Δ.carrier := fun a => real.latt a.1
    let BA : A → Submodule R Δ.carrier := fun a =>
      ⨆ r : Fin a.1.den, Submodule.span R ((⇑Δ.φ)^[r.1] '' (real.latt a.1 : Set Δ.carrier))
    have hden (a : A) : 0 < a.1.den := Rat.den_pos a.1
    have hbound (a : A) : ∀ n x, x ∈ LA a → (⇑Δ.φ)^[n] x ∈ BA a :=
      cyclic_iterates_bounded σ Δ.φ (real.latt a.1) π p hp a.1.den (hden a)
        a.1.num (Rat.num_nonneg.mpr (hnonneg a.1 a.2)) (real.phi_pow_eq a.1)
    refine ⟨⨆ a, LA a, Submodule.fg_iSup LA (fun a => real.latt_fg a.1), ?_,
      ⨆ a, BA a, Submodule.fg_iSup BA ?_, ?_⟩
    · have hdec0 : ∀ a : ℚ, a ∉ s.slopes → real.Dec a = ⊥ := by
        intro a ha
        rw [Submodule.eq_bot_iff]
        intro x hx
        have hs : Subsingleton (real.Dec a) := Module.finrank_zero_iff.mp (by
          rw [real.rank_eq]
          exact not_ne_iff.mp ha)
        exact congrArg Subtype.val (Subsingleton.elim ⟨x, hx⟩ 0)
      have hsupp : (⨆ a : A, real.Dec a.1) = ⊤ := by
        rw [← real.spanning]
        apply le_antisymm
        · exact iSup_le fun a => le_iSup_of_le a.1 le_rfl
        · apply iSup_le
          intro a
          by_cases ha : a ∈ s.slopes
          · exact le_iSup_of_le (⟨a, ha⟩ : A) le_rfl
          · rw [hdec0 a ha]
            exact bot_le
      apply top_unique
      rw [← hsupp]
      apply iSup_le
      intro a
      rw [← real.latt_span a.1]
      apply Submodule.span_mono
      exact fun x hx => (le_iSup LA a) hx
    · intro a
      exact Submodule.fg_iSup (fun r : Fin a.1.den =>
        Submodule.span R ((⇑Δ.φ)^[r.1] '' (real.latt a.1 : Set Δ.carrier)))
        (fun r => span_iterate_image_fg σ hσR Δ.φ r.1 (real.latt a.1) (real.latt_fg a.1))
    · intro n x hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact finite_family_power_bound σ hσR Δ.φ LA
        (fun a => real.latt_fg a.1) BA (by
          intro a
          exact Submodule.fg_iSup (fun r : Fin a.1.den =>
            Submodule.span R ((⇑Δ.φ)^[r.1] '' (real.latt a.1 : Set Δ.carrier)))
            (fun r => span_iterate_image_fg σ hσR Δ.φ r.1 (real.latt a.1) (real.latt_fg a.1)))
        (fun a => hbound a) n y hy

end PAdicHodge.Section08

end BrinonConrad_Exer_8_4_1

#print axioms BrinonConrad_Exer_8_4_1.PAdicHodge.Section08.exer_8_4_1
#print axioms BrinonConrad_Exer_8_4_1.PAdicHodge.Section08.exer_8_4_1_pb
