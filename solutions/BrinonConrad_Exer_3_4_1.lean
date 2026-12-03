/- @problem
id:          NT-0108
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Exer.3.4.1
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/BrinonConrad_Exer_3_4_1.lean
status:      in-review
targets:     exer_3_4_1, exer_3_4_1_6
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/117
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Exer_3_4_1


namespace PAdicHodge.Section03

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false

open scoped TensorProduct

/-- A `φ`-semilinear endomorphism of an `R`-module `M`, where `φ : R → R` is a ring
endomorphism: an additive map `T : M → M` with `T (c • m) = φ c • T m`. This is the
basic notion used throughout §3 (Definition 3.1.1 and the Cohen-ring analogues). -/
structure SemilinearEnd (R : Type*) [CommRing R] (φ : R →+* R)
    (M : Type*) [AddCommGroup M] [Module R M] where
  toFun : M → M
  map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul' : ∀ (c : R) (m : M), toFun (c • m) = φ c • toFun m

section pTorsion

variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]

/-- `φ_E : E → E`, the `p`-power Frobenius endomorphism `x ↦ x^p`. -/
noncomputable def frobE : E →+* E := frobenius E p

end pTorsion

section Exercises

section BrinonConrad_3_4_1

/-- [exer:3.4.1] (Twisted matrix transformation law.) Let `R` be a ring with an
endomorphism `φ : R → R`. For `R`-modules `M', M`, a `φ`-semilinear `T : M' → M`
satisfies `T (c • m') = φ c • T m'`; linearization gives `Hom^φ_R(M', M) ≃
Hom_R(φ^*(M'), M)`, and on free modules the associated matrix transforms under a change
of bases `P` by the twisted law `[T]_new = P · [T]_old · φ(P)⁻¹` (apply `φ` to entries).
In particular `det([T])` is well-defined only up to a factor `u/φ(u)` for `u ∈ R^×`
(so characteristic polynomial / trace / determinant are not invariant when `φ ≠ id`).
We state the well-definedness up to `u/φ(u)`: matrices `A`, `B` of a single
`φ`-semilinear endomorphism in two bases (`B = P · A · φ(P)⁻¹`) have determinants
differing by such a unit factor. -/
theorem exer_3_4_1
    (R : Type*) [CommRing R] (φ : R →+* R) (d : ℕ)
    (A B : Matrix (Fin d) (Fin d) R)
    (P : Matrix (Fin d) (Fin d) R) (hP : IsUnit P.det)
    (hrel : B = P * A * (P.map φ)⁻¹) :
    -- det is well-defined up to a factor `u / φ(u)`: there is a unit `u` with
    -- `φ(u) · det B = u · det A`.
    ∃ u : Rˣ, φ (u : R) * B.det = (u : R) * A.det := by
  obtain ⟨u,hu⟩ := hP
  refine ⟨u,?_⟩
  rw [hrel,Matrix.det_mul,Matrix.det_mul,Matrix.det_nonsing_inv]
  have hdet : (P.map φ).det=φ P.det := (φ.map_det P).symm
  rw [hdet,← hu]
  have hi := Ring.inverse_mul_cancel (φ (u:R)) (u.isUnit.map φ)
  calc
    φ (u:R) * ((u:R) * A.det * Ring.inverse (φ (u:R))) =
      (Ring.inverse (φ (u:R)) * φ (u:R)) * ((u:R)*A.det) := by ring
    _ = (u:R)*A.det := by rw [hi,one_mul]

private noncomputable def semiLinearMap
    {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    [CharP (LaurentSeries k) p]
    {M : Type*} [AddCommGroup M] [Module (LaurentSeries k) M]
    (T : SemilinearEnd (LaurentSeries k) (frobE p (LaurentSeries k)) M) :
    M →ₛₗ[frobE p (LaurentSeries k)] M where
  toFun := T.toFun
  map_add' := T.map_add'
  map_smul' := T.map_smul'

private theorem basis_lattice_spans
    {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module (LaurentSeries k) M]
    [Module (PowerSeries k) M] [IsScalarTower (PowerSeries k) (LaurentSeries k) M]
    {ι : Type*} (b : Module.Basis ι (LaurentSeries k) M) :
    Submodule.span (LaurentSeries k) (Submodule.span (PowerSeries k) (Set.range b) : Set M)=⊤ := by
  apply top_unique
  rw [← b.span_eq]
  exact Submodule.span_mono (Submodule.subset_span)

private theorem stable_lattice
    (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    [CharP (LaurentSeries k) p]
    (M : Type*) [AddCommGroup M] [Module (LaurentSeries k) M]
    [Module.Finite (LaurentSeries k) M]
    [Module (PowerSeries k) M] [IsScalarTower (PowerSeries k) (LaurentSeries k) M]
    (T : SemilinearEnd (LaurentSeries k) (frobE p (LaurentSeries k)) M) :
    ∃ L : Submodule (PowerSeries k) M, L.FG ∧ (∀ x ∈ L, T.toFun x ∈ L) ∧
      Submodule.span (LaurentSeries k) (L : Set M)=⊤ := by
  classical
  let b := Module.finBasis (LaurentSeries k) M
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (PowerSeries k)) (fun ij : Fin (Module.finrank (LaurentSeries k) M) × Fin (Module.finrank (LaurentSeries k) M) => b.repr (T.toFun (b ij.1)) ij.2)
  let a : LaurentSeries k := algebraMap (PowerSeries k) (LaurentSeries k) d.1
  have ha : a≠0 := by
    simpa [a] using (IsFractionRing.injective (PowerSeries k) (LaurentSeries k)).ne
      (nonZeroDivisors.ne_zero d.2)
  let b' := b.isUnitSMul (fun _ => isUnit_iff_ne_zero.mpr ha)
  let L := Submodule.span (PowerSeries k) (Set.range b')
  have hgen (i) : T.toFun (b' i) ∈ L := by
    rw [Module.Basis.mem_span_iff_repr_mem]
    intro j
    obtain ⟨r,hr⟩ := hd (i,j)
    refine ⟨d.1^(p-2)*r,?_⟩
    dsimp [b']
    rw [Module.Basis.repr_isUnitSMul]
    simp only [Module.Basis.isUnitSMul_apply,T.map_smul',map_smulₛₗ,Finsupp.smul_apply]
    simp only [Units.smul_def,Units.val_inv_eq_inv_val,IsUnit.unit_spec,RingHom.id_apply,frobE,frobenius_def,smul_eq_mul]
    change algebraMap (PowerSeries k) (LaurentSeries k) (d.1^(p-2)*r)=a⁻¹*(a^p*b.repr (T.toFun (b i)) j)
    rw [map_mul,map_pow,hr]
    change a^(p-2)*(a*b.repr (T.toFun (b i)) j)=_
    have hp : p=(p-2)+2 := by have := (Fact.out : p.Prime).two_le; omega
    have hpow : a^p=a^(p-2)*a^2 := by rw [congrArg (fun e : ℕ => a^e) hp,pow_add]
    rw [hpow]
    field_simp
  refine ⟨L,?_,?_,basis_lattice_spans b'⟩
  · exact Submodule.fg_span (Set.finite_range b')
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact hgen i
    | zero => rw [show T.toFun 0=0 from (semiLinearMap T).map_zero]; exact L.zero_mem
    | add x y hx hy ihx ihy => rw [T.map_add']; exact L.add_mem ihx ihy
    | smul r x hx ih =>
      have heq : T.toFun (r • x) = r^p • T.toFun x := by
        rw [← IsScalarTower.algebraMap_smul (LaurentSeries k) r x,T.map_smul']
        simp only [frobE,frobenius_def,map_pow]
        simpa only [map_pow] using IsScalarTower.algebraMap_smul (LaurentSeries k) (r^p) (T.toFun x)
      rw [heq]
      exact L.smul_mem _ ih

private theorem negative_not_integer
    {k : Type*} [Field k] (c : LaurentSeries k) (hc : c≠0) (t : ℤ)
    (ht : c.order+t < 0) :
    HahnSeries.single t 1*c ∉ Set.range (algebraMap (PowerSeries k) (LaurentSeries k)) := by
  rintro ⟨r,hr⟩
  have hh := congrArg (fun z : LaurentSeries k => z.coeff (c.order+t)) hr
  dsimp only at hh
  rw [HahnSeries.coeff_single_mul_add,one_mul] at hh
  have hz : (algebraMap (PowerSeries k) (LaurentSeries k) r).coeff (c.order+t)=0 := by
    change (HahnSeries.ofPowerSeries ℤ k r).coeff _=0
    rw [HahnSeries.ofPowerSeries_apply,HahnSeries.embDomain_notin_range]
    rintro ⟨a,ha⟩
    have : 0 ≤ c.order+t := by rw [← ha]; exact Int.natCast_nonneg a
    omega
  exact hc (HahnSeries.coeff_order_eq_zero.mp (hh.symm.trans hz))

private theorem unstable_lattice
    (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    [CharP (LaurentSeries k) p]
    (M : Type*) [AddCommGroup M] [Module (LaurentSeries k) M]
    [Module.Finite (LaurentSeries k) M]
    [Module (PowerSeries k) M] [IsScalarTower (PowerSeries k) (LaurentSeries k) M]
    (T : SemilinearEnd (LaurentSeries k) (frobE p (LaurentSeries k)) M)
    (hT : ∃ m, T.toFun m≠0) :
    ∃ L : Submodule (PowerSeries k) M, L.FG ∧
      Submodule.span (LaurentSeries k) (L : Set M)=⊤ ∧ ¬ (∀ x ∈ L,T.toFun x ∈ L) := by
  classical
  let b := Module.finBasis (LaurentSeries k) M
  have hbi : ∃ i, T.toFun (b i)≠0 := by
    by_contra h
    push Not at h
    obtain ⟨m,hm⟩ := hT
    apply hm
    rw [← b.sum_repr m]
    change (semiLinearMap T) (∑ i,(b.repr m) i • b i)=0
    rw [map_sum]
    simp only [map_smulₛₗ]
    change (∑ i,(frobE p (LaurentSeries k)) ((b.repr m) i) • T.toFun (b i))=0
    simp [h]
  obtain ⟨i,hi⟩ := hbi
  have hc : ∃ j, b.repr (T.toFun (b i)) j≠0 := by
    by_contra h
    push Not at h
    apply hi
    apply b.repr.injective
    apply Finsupp.ext
    intro j
    simpa using h j
  obtain ⟨j,hj⟩ := hc
  let c := b.repr (T.toFun (b i)) j
  let t : ℤ := -(|c.order|+1)
  let a : LaurentSeries k := HahnSeries.single t 1
  have ha : a≠0 := HahnSeries.single_ne_zero one_ne_zero
  let b' := b.isUnitSMul (fun _ => isUnit_iff_ne_zero.mpr ha)
  let L := Submodule.span (PowerSeries k) (Set.range b')
  refine ⟨L,Submodule.fg_span (Set.finite_range b'),basis_lattice_spans b',?_⟩
  intro hs
  have hm := hs (b' i) (Submodule.subset_span (Set.mem_range_self i))
  have hcoord := (b'.mem_span_iff_repr_mem (PowerSeries k) _).mp hm j
  have heq : b'.repr (T.toFun (b' i)) j=HahnSeries.single (((p:ℤ)-1)*t) 1*c := by
    dsimp [b']
    rw [Module.Basis.repr_isUnitSMul]
    simp only [Module.Basis.isUnitSMul_apply,T.map_smul',map_smulₛₗ,Finsupp.smul_apply,
      Units.smul_def,Units.val_inv_eq_inv_val,IsUnit.unit_spec,RingHom.id_apply,frobE,frobenius_def,smul_eq_mul]
    change a⁻¹*(a^p*c)=_
    rw [← mul_assoc]
    dsimp [a]
    rw [HahnSeries.inv_single,HahnSeries.single_pow,HahnSeries.single_mul_single]
    simp only [inv_one,one_pow,one_mul,nsmul_eq_mul]
    congr 2
    ring
  rw [heq] at hcoord
  apply negative_not_integer c hj (((p:ℤ)-1)*t) ?_ hcoord
  have hp : (2:ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have habs := le_abs_self c.order
  have hnon := abs_nonneg c.order
  dsimp [t]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (by omega : 0 ≤ |c.order|+1)]

/-- [exer:3.4.1(6)] For `E = k((u))` with `k` perfect of characteristic `p`, and
`(M, φ_M)` a `φ`-module of dimension `d` over `E`: (a) there is *always* a
`φ_M`-stable `k[[u]]`-lattice in `M` — a finitely generated `k[[u]]`-submodule,
stable under `φ_M`, spanning `M` over `E` (equivalently, a basis whose matrix for
`φ_M` lies in `Mat_d(k[[u]])`); and (b) assuming `φ_M ≠ 0`, there is also a
`k[[u]]`-lattice that is NOT `φ_M`-stable (the book: a basis whose matrix does not
lie in `Mat_d(k[[u]])`). Concretely `E := LaurentSeries k` with its standard
`PowerSeries k`-algebra structure; the `PowerSeries k`-module structure on `M` is
restriction of scalars, carried as an instance with `IsScalarTower`; the
`CharP (LaurentSeries k) p` instance is carried as a hypothesis. -/
theorem exer_3_4_1_6
    (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
    [CharP (LaurentSeries k) p]
    (M : Type*) [AddCommGroup M] [Module (LaurentSeries k) M]
    [Module.Finite (LaurentSeries k) M]
    [Module (PowerSeries k) M] [IsScalarTower (PowerSeries k) (LaurentSeries k) M]
    (φM : SemilinearEnd (LaurentSeries k) (frobE p (LaurentSeries k)) M) :
    (∃ L : Submodule (PowerSeries k) M, L.FG ∧ (∀ x ∈ L, φM.toFun x ∈ L) ∧
      Submodule.span (LaurentSeries k) (L : Set M) = ⊤) ∧
    ((∃ m : M, φM.toFun m ≠ 0) →
      ∃ L' : Submodule (PowerSeries k) M, L'.FG ∧
        Submodule.span (LaurentSeries k) (L' : Set M) = ⊤ ∧
        ¬ (∀ x ∈ L', φM.toFun x ∈ L')) := by
  exact ⟨stable_lattice p k M φM,unstable_lattice p k M φM⟩

end BrinonConrad_3_4_1

end Exercises

end PAdicHodge.Section03

end BrinonConrad_Exer_3_4_1
