/- @problem
id:          NT-0072
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex19
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/AtiyahMacdonald_Ch3_Ex19.lean
status:      staging
targets:     statement_a, statement_b, statement_c, statement_d, statement_e, statement_f, statement_g, statement_h
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/81
upstream:
reviewed_by:
defects:
-/
import Mathlib



/- ═══════════════ [AM 3.19] the support of a module, (a)–(h) ═══════════════ -/

namespace AM_3_ex19

open PrimeSpectrum TensorProduct

/- The book defines `Supp(M) = {𝔭 prime : M_𝔭 ≠ 0}`; this is exactly Mathlib's
`Module.support A M = {𝔭 : Nontrivial (LocalizedModule 𝔭.asIdeal.primeCompl M)}`,
and `V(𝔞)` is `PrimeSpectrum.zeroLocus 𝔞`. -/

variable {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]

/-- **A&M Ch 3, Ex 19(a).** "`M ≠ 0 ⟺ Supp(M) ≠ ∅`." -/
theorem statement_a : Nontrivial M ↔ Module.support A M ≠ ∅ := by
    rw [← Set.nonempty_iff_ne_empty, Module.nonempty_support_iff]

/-- **A&M Ch 3, Ex 19(b).** "`V(𝔞) = Supp(A/𝔞)`." -/
theorem statement_b (𝔞 : Ideal A) :
    zeroLocus (𝔞 : Set A) = Module.support A (A ⧸ 𝔞) := by
    rw [Module.support_eq_zeroLocus]
    simp [Ideal.annihilator_quotient]

/-- **A&M Ch 3, Ex 19(c).** "If `0 → M' → M → M'' → 0` is an exact sequence, then
`Supp(M) = Supp(M') ∪ Supp(M'')`." -/
theorem statement_c {M' M'' : Type*} [AddCommGroup M'] [Module A M']
    [AddCommGroup M''] [Module A M'']
    (f : M' →ₗ[A] M) (g : M →ₗ[A] M'')
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) :
    Module.support A M = Module.support A M' ∪ Module.support A M'' := by
    exact Module.support_of_exact hfg hf hg

/-- **A&M Ch 3, Ex 19(d).** "If `M = Σ Mᵢ`, then `Supp(M) = ⋃ Supp(Mᵢ)`."
(`M` is the sum of a family of submodules `Mᵢ`.) -/
theorem statement_d {ι : Type*} (N : ι → Submodule A M) (hN : ⨆ i, N i = ⊤) :
    Module.support A M = ⋃ i, Module.support A (N i) := by
    classical
    apply Set.Subset.antisymm
    · intro p hp
      have hspan : Submodule.span A (⋃ i, (N i : Set M)) = ⊤ := by
        rw [← Submodule.iSup_eq_span]
        exact hN
      obtain ⟨m, hm, hmp⟩ := (Module.mem_support_iff_of_span_eq_top (p := p) hspan).mp hp
      rcases Set.mem_iUnion.mp hm with ⟨i, hmi⟩
      apply Set.mem_iUnion.mpr
      refine ⟨i, ?_⟩
      rw [Module.mem_support_iff']
      refine ⟨⟨m, hmi⟩, ?_⟩
      intro r hr he
      apply hr
      exact hmp ((Submodule.mem_annihilator_span_singleton _ _).mpr (congrArg Subtype.val he))
    · intro p hp
      rcases Set.mem_iUnion.mp hp with ⟨i, hi⟩
      exact Module.support_subset_of_injective (N i).subtype Subtype.val_injective hi

/-- **A&M Ch 3, Ex 19(e).** "If `M` is finitely generated, then
`Supp(M) = V(Ann(M))` (and is therefore a closed subset of `Spec(A)`)." -/
theorem statement_e [Module.Finite A M] :
    Module.support A M = zeroLocus (Module.annihilator A M : Set A) ∧
      IsClosed (Module.support A M) := by
    exact ⟨Module.support_eq_zeroLocus, Module.isClosed_support⟩

private theorem tensor_nontrivial_iff {K X Y : Type*} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] :
    Nontrivial (X ⊗[K] Y) ↔ Nontrivial X ∧ Nontrivial Y := by
  constructor
  · intro h
    constructor
    · by_contra hx
      letI : Subsingleton X := not_nontrivial_iff_subsingleton.mp hx
      exact (not_nontrivial_iff_subsingleton.mpr (inferInstance : Subsingleton (X ⊗[K] Y))) h
    · by_contra hy
      letI : Subsingleton Y := not_nontrivial_iff_subsingleton.mp hy
      exact (not_nontrivial_iff_subsingleton.mpr (inferInstance : Subsingleton (X ⊗[K] Y))) h
  · rintro ⟨hx, hy⟩
    letI : Nontrivial X := hx
    letI : Module.Free K X := Module.Free.of_divisionRing K X
    letI : Module.FaithfullyFlat K X := inferInstance
    exact Module.FaithfullyFlat.lTensor_nontrivial K X Y


/-- **A&M Ch 3, Ex 19(f).** "If `M`, `N` are finitely generated, then
`Supp(M ⊗_A N) = Supp(M) ∩ Supp(N)`." -/
theorem statement_f {N : Type*} [AddCommGroup N] [Module A N]
    [Module.Finite A M] [Module.Finite A N] :
    Module.support A (M ⊗[A] N) = Module.support A M ∩ Module.support A N := by
    ext p
    rw [Set.mem_inter_iff,
      Module.mem_support_iff_nontrivial_residueField_tensorProduct,
      Module.mem_support_iff_nontrivial_residueField_tensorProduct,
      Module.mem_support_iff_nontrivial_residueField_tensorProduct]
    let k := p.asIdeal.ResidueField
    have hbase := (TensorProduct.AlgebraTensorModule.distribBaseChange A k M N).toEquiv
    have hEquiv : Nontrivial (k ⊗[A] (M ⊗[A] N)) ↔
        Nontrivial ((k ⊗[A] M) ⊗[k] (k ⊗[A] N)) := by
      constructor
      · intro h
        letI : Nontrivial (k ⊗[A] (M ⊗[A] N)) := h
        obtain ⟨x, y, hxy⟩ := Nontrivial.exists_pair_ne (α := k ⊗[A] (M ⊗[A] N))
        exact ⟨hbase x, hbase y, fun he => hxy (hbase.injective he)⟩
      · intro h
        letI : Nontrivial ((k ⊗[A] M) ⊗[k] (k ⊗[A] N)) := h
        obtain ⟨x, y, hxy⟩ := Nontrivial.exists_pair_ne (α := (k ⊗[A] M) ⊗[k] (k ⊗[A] N))
        exact ⟨hbase.symm x, hbase.symm y, fun he => hxy (hbase.symm.injective he)⟩
    rw [hEquiv, tensor_nontrivial_iff]

/-- **A&M Ch 3, Ex 19(g).** "If `M` is finitely generated and `𝔞` is an ideal of `A`,
then `Supp(M/𝔞M) = V(𝔞 + Ann(M))`." -/
theorem statement_g [Module.Finite A M] (𝔞 : Ideal A) :
    Module.support A (M ⧸ (𝔞 • ⊤ : Submodule A M)) =
      zeroLocus ((𝔞 ⊔ Module.annihilator A M : Ideal A) : Set A) := by
    rw [Module.support_quotient, Module.support_eq_zeroLocus (R := A) (M := M)]
    rw [← PrimeSpectrum.zeroLocus_sup]
    rw [sup_comm]

private theorem nontrivial_iff_of_equiv {X Y : Type*} (e : X ≃ Y) :
    Nontrivial X ↔ Nontrivial Y := by
  constructor
  · intro h
    letI : Nontrivial X := h
    obtain ⟨x, y, hxy⟩ := Nontrivial.exists_pair_ne (α := X)
    exact ⟨e x, e y, fun he => hxy (e.injective he)⟩
  · intro h
    letI : Nontrivial Y := h
    obtain ⟨x, y, hxy⟩ := Nontrivial.exists_pair_ne (α := Y)
    exact ⟨e.symm x, e.symm y, fun he => hxy (e.symm.injective he)⟩


/-- **A&M Ch 3, Ex 19(h).** "If `f : A → B` is a ring homomorphism and `M` is a finitely
generated `A`-module, then `Supp(B ⊗_A M) = f*⁻¹(Supp(M))`."

The ring homomorphism `f` is encoded as an algebra structure `[Algebra A B]`
(`f = algebraMap A B`), and `f* : Spec(B) → Spec(A)` is `PrimeSpectrum.comap f`. -/
theorem statement_h {B : Type*} [CommRing B] [Algebra A B] [Module.Finite A M] :
    Module.support B (B ⊗[A] M) =
      PrimeSpectrum.comap (algebraMap A B) ⁻¹' Module.support A M := by
    ext q
    rw [Set.mem_preimage,
      Module.mem_support_iff_nontrivial_residueField_tensorProduct,
      Module.mem_support_iff_nontrivial_residueField_tensorProduct]
    let Q := q.asIdeal
    let P : PrimeSpectrum A := PrimeSpectrum.comap (algebraMap A B) q
    let K := P.asIdeal.ResidueField
    let L := Q.ResidueField
    let f : A →ₐ[A] B := Algebra.ofId A B
    let fRes : K →ₐ[A] L := Ideal.ResidueField.mapₐ P.asIdeal Q f (by
      change P.asIdeal = Q.comap (algebraMap A B)
      rfl)
    letI : Algebra K L := fRes.toRingHom.toAlgebra
    letI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun a => (fRes.commutes a).symm
    letI : Algebra L L := Algebra.id L
    letI : Module K L := fRes.toRingHom.toAlgebra.toModule
    letI : Module L L := (Algebra.id L).toModule
    letI : IsScalarTower K L L := ⟨fun x y z => by
      change (algebraMap K L x * y) * z = algebraMap K L x * (y * z)
      ring⟩
    letI : SMulCommClass K L L := ⟨fun x y z => by
      change algebraMap K L x * (y * z) = y * (algebraMap K L x * z)
      ring⟩
    let e1 := TensorProduct.AlgebraTensorModule.cancelBaseChange A B L L M
    let e2 := TensorProduct.AlgebraTensorModule.cancelBaseChange A K L L M
    letI : Module.Free K L := Module.Free.of_divisionRing K L
    letI : Module.FaithfullyFlat K L := inferInstance
    have h3 : Nontrivial (L ⊗[K] (K ⊗[A] M)) ↔ Nontrivial (K ⊗[A] M) :=
      Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right K L
    exact (nontrivial_iff_of_equiv e1.toEquiv).trans <| (nontrivial_iff_of_equiv e2.toEquiv).symm.trans h3

end AM_3_ex19
