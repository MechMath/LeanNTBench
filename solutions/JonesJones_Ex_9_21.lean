import Mathlib

namespace JonesJones_Ex_9_21
namespace ENT_9_ex21

open Filter Topology
open scoped BigOperators
open Module

private theorem pow_lseries_term (j n : ℕ) (s : ℂ) :
    LSeries.term (fun m => ((ArithmeticFunction.pow j m : ℕ) : ℂ)) s n =
      LSeries.term (fun _ => (1 : ℂ)) (s - (j : ℂ)) n := by
  by_cases hn : n = 0
  · subst n
    simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    simp only [ArithmeticFunction.pow_apply]
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hpow : ((if j = 0 ∧ n = 0 then 0 else n ^ j : ℕ) : ℂ) = (n : ℂ) ^ j := by
      simp [hn]
    rw [hpow, Complex.cpow_sub _ _ hnC, Complex.cpow_natCast]
    field_simp

private theorem pow_lseries (j : ℕ) (s : ℂ) (hs : 1 < (s - (j : ℂ)).re) :
    LSeries (fun m => ((ArithmeticFunction.pow j m : ℕ) : ℂ)) s =
      riemannZeta (s - (j : ℂ)) := by
  calc
    _ = LSeries (fun _ => (1 : ℂ)) (s - (j : ℂ)) := by
      unfold LSeries
      exact tsum_congr (pow_lseries_term j · s)
    _ = _ := LSeries_one_eq_riemannZeta hs

private theorem pow_lseries_summable (j : ℕ) (s : ℂ)
    (hs : 1 < (s - (j : ℂ)).re) :
    LSeriesSummable (fun m => ((ArithmeticFunction.pow j m : ℕ) : ℂ)) s := by
  apply (LSeriesSummable_one_iff.mpr hs).congr
  intro n
  exact (pow_lseries_term j n s).symm

private noncomputable def prodAF (k : ℕ) : ArithmeticFunction ℂ :=
  ∏ j ∈ Finset.range k, ((ArithmeticFunction.pow j : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)

private theorem prodAF_succ (k : ℕ) :
    prodAF (k + 1) = prodAF k *
      ((ArithmeticFunction.pow k : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) := by
  simp only [prodAF, Finset.prod_range_succ]

private theorem prodAF_zero : prodAF 0 = 1 := by
  simp [prodAF]

private theorem prodAF_summable (k : ℕ) (s : ℂ) (hs : (k : ℝ) < s.re) :
    LSeriesSummable (fun n => prodAF k n) s := by
  induction k with
  | zero =>
      rw [prodAF_zero]
      change Summable (LSeries.term (fun n => (1 : ArithmeticFunction ℂ) n) s)
      rw [ArithmeticFunction.one_eq_delta]
      apply summable_of_ne_finset_zero (s := {1})
      intro n hn
      have hn1 : n ≠ 1 := by simpa using hn
      simp [LSeries.term_delta, hn1]
  | succ k ih =>
      rw [prodAF_succ]
      apply ArithmeticFunction.LSeriesSummable_mul
      · apply ih
        exact lt_trans (by exact_mod_cast Nat.lt_succ_self k) hs
      · apply pow_lseries_summable
        simp only [Complex.sub_re, Complex.natCast_re]
        have : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        linarith

private theorem prodAF_lseries (k : ℕ) (s : ℂ) (hs : (k : ℝ) < s.re) :
    LSeries (fun n => prodAF k n) s =
      ∏ j ∈ Finset.range k, riemannZeta (s - (j : ℂ)) := by
  induction k with
  | zero =>
      rw [prodAF_zero]
      simp [ArithmeticFunction.one_eq_delta, LSeries_delta]
  | succ k ih =>
      have hsk : (k : ℝ) < s.re :=
        lt_trans (by exact_mod_cast Nat.lt_succ_self k) hs
      have hpow : 1 < (s - (k : ℂ)).re := by
        simp only [Complex.sub_re, Complex.natCast_re]
        have : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        linarith
      calc
        LSeries (fun n => prodAF (k + 1) n) s =
            LSeries (fun n => (prodAF k *
              ((ArithmeticFunction.pow k : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)) n) s := by
          rw [prodAF_succ]
        _ = LSeries (fun n => prodAF k n) s *
            LSeries (fun n => ((ArithmeticFunction.pow k n : ℕ) : ℂ)) s :=
          ArithmeticFunction.LSeries_mul' (prodAF_summable k s hsk)
            (pow_lseries_summable k s hpow)
        _ = (∏ j ∈ Finset.range k, riemannZeta (s - (j : ℂ))) *
            riemannZeta (s - (k : ℂ)) := by rw [ih hsk, pow_lseries k s hpow]
        _ = ∏ j ∈ Finset.range (k + 1), riemannZeta (s - (j : ℂ)) := by
          rw [Finset.prod_range_succ]

-- Counting lemmas adapted from the NT-0269 reference proof.
private theorem card_linearMaps_of_equiv (k d : ℕ) {K : Type*}
    [AddCommGroup K] [Module ℤ K] (e : K ≃ₗ[ℤ] (Fin k → ℤ)) :
    Nat.card (K →ₗ[ℤ] ZMod d) = d ^ k := by
  let b : Basis (Fin k) ℤ K := (Pi.basisFun ℤ (Fin k)).map e.symm
  calc
    Nat.card (K →ₗ[ℤ] ZMod d) = Nat.card (Fin k → ZMod d) :=
      Nat.card_congr (b.constr ℤ).symm.toEquiv
    _ = d ^ k := by
      rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]

private theorem card_linearMaps_of_finiteIndex (k d : ℕ)
    (K : AddSubgroup (Fin k → ℤ)) (hK : K.index ≠ 0) :
    Nat.card (K →ₗ[ℤ] ZMod d) = d ^ k := by
  obtain ⟨e⟩ := (Int.addSubgroup_index_ne_zero_iff (H := K)).mp hK
  exact card_linearMaps_of_equiv k d e.toIntLinearEquiv

private def subgroupFromData {A : Type*} [AddCommGroup A]
    (K : AddSubgroup A) (d : ℕ) (φ : K →ₗ[ℤ] ZMod d) : AddSubgroup (A × ℤ) where
  carrier := {xz | ∃ hx : xz.1 ∈ K, φ ⟨xz.1, hx⟩ = (xz.2 : ZMod d)}
  zero_mem' := by
    refine ⟨K.zero_mem, ?_⟩
    simpa only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero] using (map_zero φ)
  add_mem' := by
    rintro ⟨x, z⟩ ⟨y, w⟩ ⟨hx, hφx⟩ ⟨hy, hφy⟩
    refine ⟨K.add_mem hx hy, ?_⟩
    calc
      φ ⟨x + y, K.add_mem hx hy⟩ = φ ⟨x, hx⟩ + φ ⟨y, hy⟩ := by
        exact map_add φ ⟨x, hx⟩ ⟨y, hy⟩
      _ = ((z + w : ℤ) : ZMod d) := by rw [hφx, hφy, Int.cast_add]
  neg_mem' := by
    rintro ⟨x, z⟩ ⟨hx, hφx⟩
    refine ⟨K.neg_mem hx, ?_⟩
    change φ (-⟨x, hx⟩) = ((-z : ℤ) : ZMod d)
    simpa only [map_neg, Int.cast_neg] using congrArg Neg.neg hφx

private theorem subgroupFromData_mem {A : Type*} [AddCommGroup A]
    (K : AddSubgroup A) (d : ℕ) (φ : K →ₗ[ℤ] ZMod d) (x : A) (z : ℤ) :
    (x, z) ∈ subgroupFromData K d φ ↔
      ∃ hx : x ∈ K, φ ⟨x, hx⟩ = (z : ZMod d) := Iff.rfl

private theorem subgroupFromData_projection {A : Type*} [AddCommGroup A]
    (K : AddSubgroup A) (d : ℕ) (φ : K →ₗ[ℤ] ZMod d) :
    (subgroupFromData K d φ).map (AddMonoidHom.fst A ℤ) = K := by
  ext x
  constructor
  · rintro ⟨⟨y, z⟩, ⟨hy, -⟩, rfl⟩
    exact hy
  · intro hx
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (φ ⟨x, hx⟩)
    exact ⟨(x, z), ⟨hx, hz.symm⟩, rfl⟩

private theorem subgroupFromData_vertical {A : Type*} [AddCommGroup A]
    (K : AddSubgroup A) (d : ℕ) (φ : K →ₗ[ℤ] ZMod d) (z : ℤ) :
    (0, z) ∈ subgroupFromData K d φ ↔ (z : ZMod d) = 0 := by
  rw [subgroupFromData_mem]
  constructor
  · rintro ⟨_, h⟩
    change φ (0 : K) = (z : ZMod d) at h
    simpa only [map_zero] using h.symm
  · intro hz
    refine ⟨K.zero_mem, ?_⟩
    change φ (0 : K) = (z : ZMod d)
    simpa only [map_zero] using hz.symm

private def projection {A : Type*} [AddCommGroup A]
    (H : AddSubgroup (A × ℤ)) : AddSubgroup A :=
  H.map (AddMonoidHom.fst A ℤ)

private def vertical {A : Type*} [AddCommGroup A]
    (H : AddSubgroup (A × ℤ)) : AddSubgroup ℤ :=
  H.comap (AddMonoidHom.inr A ℤ)

private theorem vertical_eq_zmultiples_index {A : Type*} [AddCommGroup A]
    (H : AddSubgroup (A × ℤ)) :
    vertical H = AddSubgroup.zmultiples ((vertical H).index : ℤ) := by
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic (vertical H)
  have ha' : vertical H = AddSubgroup.zmultiples a := by
    simpa only [AddSubgroup.zmultiples_eq_closure] using ha
  calc
    vertical H = AddSubgroup.zmultiples a := ha'
    _ = AddSubgroup.zmultiples (a.natAbs : ℤ) := (Int.zmultiples_natAbs a).symm
    _ = AddSubgroup.zmultiples ((vertical H).index : ℤ) := by
      rw [ha', Int.index_zmultiples]

private theorem exists_height {A : Type*} [AddCommGroup A]
    (H : AddSubgroup (A × ℤ)) (x : projection H) :
    ∃ z : ℤ, (x.1, z) ∈ H := by
  rcases x.2 with ⟨⟨y, z⟩, hyz, hxy⟩
  change y = x.1 at hxy
  exact ⟨z, by simpa only [hxy] using hyz⟩

private noncomputable def chosenHeight {A : Type*} [AddCommGroup A]
    (H : AddSubgroup (A × ℤ)) (x : projection H) : ℤ :=
  Classical.choose (exists_height H x)

private theorem chosenHeight_mem {A : Type*} [AddCommGroup A]
    (H : AddSubgroup (A × ℤ)) (x : projection H) :
    (x.1, chosenHeight H x) ∈ H :=
  Classical.choose_spec (exists_height H x)

private theorem height_cast_eq {A : Type*} [AddCommGroup A]
    (H : AddSubgroup (A × ℤ)) (x : projection H) (z : ℤ)
    (hz : (x.1, z) ∈ H) :
    (z : ZMod (vertical H).index) = (chosenHeight H x : ZMod (vertical H).index) := by
  have hdiff : z - chosenHeight H x ∈ vertical H := by
    change (0, z - chosenHeight H x) ∈ H
    convert H.sub_mem hz (chosenHeight_mem H x) using 1
    ext <;> simp
  rw [vertical_eq_zmultiples_index H] at hdiff
  have hzero : ((z - chosenHeight H x : ℤ) : ZMod (vertical H).index) = 0 := by
    exact (AddMonoidHom.mem_ker.mp (show z - chosenHeight H x ∈
      (Int.castAddHom (ZMod (vertical H).index)).ker by
        simpa only [ZMod.ker_intCastAddHom] using hdiff))
  simpa only [Int.cast_sub, sub_eq_zero] using hzero

private noncomputable def heightHom {A : Type*} [AddCommGroup A]
    (H : AddSubgroup (A × ℤ)) :
    projection H →ₗ[ℤ] ZMod (vertical H).index :=
  (AddMonoidHom.toIntLinearMap {
    toFun := fun x => (chosenHeight H x : ZMod (vertical H).index)
    map_zero' := by
      have h := height_cast_eq H (0 : projection H) 0 (by
        change (0 : A × ℤ) ∈ H
        exact H.zero_mem)
      simpa only [Int.cast_zero] using h.symm
    map_add' := by
      intro x y
      have hmem : (x.1 + y.1, chosenHeight H x + chosenHeight H y) ∈ H := by
        simpa only [Prod.fst_add, Prod.snd_add] using
          H.add_mem (chosenHeight_mem H x) (chosenHeight_mem H y)
      have h := height_cast_eq H (x + y) (chosenHeight H x + chosenHeight H y)
        (by simpa only [AddSubgroup.coe_add] using hmem)
      simpa only [Int.cast_add] using h.symm
  })

private theorem heightHom_mem_iff {A : Type*} [AddCommGroup A]
    (H : AddSubgroup (A × ℤ)) (x : A) (z : ℤ) (hx : x ∈ projection H) :
    (x, z) ∈ H ↔ heightHom H ⟨x, hx⟩ = (z : ZMod (vertical H).index) := by
  constructor
  · intro h
    exact (height_cast_eq H ⟨x, hx⟩ z h).symm
  · intro h
    have hzero : ((z - chosenHeight H ⟨x, hx⟩ : ℤ) : ZMod (vertical H).index) = 0 := by
      simpa only [Int.cast_sub, sub_eq_zero] using h.symm
    have hdiff : z - chosenHeight H ⟨x, hx⟩ ∈ vertical H := by
      rw [vertical_eq_zmultiples_index H]
      rw [← ZMod.ker_intCastAddHom]
      exact AddMonoidHom.mem_ker.mpr hzero
    have hmem := H.add_mem (chosenHeight_mem H ⟨x, hx⟩)
      (show (0, z - chosenHeight H ⟨x, hx⟩) ∈ H from hdiff)
    convert hmem using 1
    congr 1
    · simp
    · change z = chosenHeight H ⟨x, hx⟩ + (z - chosenHeight H ⟨x, hx⟩)
      omega

private theorem subgroupFromData_heightHom {A : Type*} [AddCommGroup A]
    (H : AddSubgroup (A × ℤ)) :
    subgroupFromData (projection H) (vertical H).index (heightHom H) = H := by
  ext ⟨x, z⟩
  simp only [subgroupFromData_mem]
  constructor
  · rintro ⟨hx, hφ⟩
    exact (heightHom_mem_iff H x z hx).mpr hφ
  · intro h
    have hx : x ∈ projection H := ⟨(x, z), h, rfl⟩
    exact ⟨hx, (heightHom_mem_iff H x z hx).mp h⟩

private theorem subgroupFromData_vertical_eq {A : Type*} [AddCommGroup A]
    (K : AddSubgroup A) (d : ℕ) (φ : K →ₗ[ℤ] ZMod d) :
    vertical (subgroupFromData K d φ) = AddSubgroup.zmultiples (d : ℤ) := by
  ext z
  rw [← ZMod.ker_intCastAddHom]
  simpa only [AddMonoidHom.mem_ker] using subgroupFromData_vertical K d φ z

private theorem subgroupFromData_vertical_index {A : Type*} [AddCommGroup A]
    (K : AddSubgroup A) (d : ℕ) (φ : K →ₗ[ℤ] ZMod d) :
    (vertical (subgroupFromData K d φ)).index = d := by
  rw [subgroupFromData_vertical_eq K d φ, Int.index_zmultiples]
  simp

private def ambient (A : Type*) [AddCommGroup A] (K : AddSubgroup A) :
    AddSubgroup (A × ℤ) := K.prod ⊤

private theorem subgroupFromData_le_ambient {A : Type*} [AddCommGroup A]
    (K : AddSubgroup A) (d : ℕ) (φ : K →ₗ[ℤ] ZMod d) :
    subgroupFromData K d φ ≤ ambient A K := by
  rintro ⟨x, z⟩ ⟨hx, -⟩
  exact ⟨hx, trivial⟩

private def heightDifference {A : Type*} [AddCommGroup A]
    (K : AddSubgroup A) (d : ℕ) (φ : K →ₗ[ℤ] ZMod d) :
    ambient A K →+ ZMod d where
  toFun s := φ ⟨s.1.1, s.2.1⟩ - (s.1.2 : ZMod d)
  map_zero' := by
    simpa only [AddSubgroup.coe_zero, Prod.fst_zero, Prod.snd_zero,
      Int.cast_zero, sub_zero] using (map_zero φ)
  map_add' := by
    intro x y
    have hφ : φ ⟨x.1.1 + y.1.1, K.add_mem x.2.1 y.2.1⟩ =
        φ ⟨x.1.1, x.2.1⟩ + φ ⟨y.1.1, y.2.1⟩ :=
      map_add φ ⟨x.1.1, x.2.1⟩ ⟨y.1.1, y.2.1⟩
    simp only [AddSubgroup.coe_add, Prod.fst_add, Prod.snd_add,
      Int.cast_add]
    rw [hφ]
    abel

private theorem heightDifference_surjective {A : Type*} [AddCommGroup A]
    (K : AddSubgroup A) (d : ℕ) (φ : K →ₗ[ℤ] ZMod d) :
    Function.Surjective (heightDifference K d φ) := by
  intro q
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (-q)
  refine ⟨⟨(0, z), ⟨K.zero_mem, trivial⟩⟩, ?_⟩
  change φ (0 : K) - (z : ZMod d) = q
  simp [hz]

private theorem heightDifference_ker {A : Type*} [AddCommGroup A]
    (K : AddSubgroup A) (d : ℕ) (φ : K →ₗ[ℤ] ZMod d) :
    (heightDifference K d φ).ker =
      (subgroupFromData K d φ).addSubgroupOf (ambient A K) := by
  ext s
  change φ ⟨s.1.1, s.2.1⟩ - (s.1.2 : ZMod d) = 0 ↔
    ∃ hx : s.1.1 ∈ K, φ ⟨s.1.1, hx⟩ = (s.1.2 : ZMod d)
  constructor
  · intro h
    exact ⟨s.2.1, sub_eq_zero.mp h⟩
  · rintro ⟨_, h⟩
    exact sub_eq_zero.mpr h

private theorem subgroupFromData_index {A : Type*} [AddCommGroup A]
    (K : AddSubgroup A) (d : ℕ) (φ : K →ₗ[ℤ] ZMod d) :
    (subgroupFromData K d φ).index = K.index * d := by
  let S := ambient A K
  have hle : subgroupFromData K d φ ≤ S := subgroupFromData_le_ambient K d φ
  have hrel : (subgroupFromData K d φ).relIndex S = d := by
    rw [AddSubgroup.relIndex, ← heightDifference_ker K d φ]
    rw [AddSubgroup.index_ker,
      AddMonoidHom.range_eq_top.mpr (heightDifference_surjective K d φ)]
    exact (Nat.card_congr (AddSubgroup.topEquiv :
      (⊤ : AddSubgroup (ZMod d)) ≃+ ZMod d)).trans (Nat.card_zmod d)
  have hS : S.index = K.index := by
    change (K.prod (⊤ : AddSubgroup ℤ)).index = K.index
    simp
  calc
    (subgroupFromData K d φ).index =
        (subgroupFromData K d φ).relIndex S * S.index :=
      (AddSubgroup.relIndex_mul_index hle).symm
    _ = K.index * d := by rw [hrel, hS, mul_comm]

private theorem index_projection_mul_vertical {A : Type*} [AddCommGroup A]
    (H : AddSubgroup (A × ℤ)) :
    H.index = (projection H).index * (vertical H).index := by
  conv_lhs => rw [← subgroupFromData_heightHom H]
  exact subgroupFromData_index _ _ _

private abbrev LatticeData (A : Type*) [AddCommGroup A] :=
  Σ K : AddSubgroup A, Σ d : ℕ, K →ₗ[ℤ] ZMod d

private def encode {A : Type*} [AddCommGroup A]
    (v : LatticeData A) : AddSubgroup (A × ℤ) :=
  subgroupFromData v.1 v.2.1 v.2.2

private noncomputable def decode {A : Type*} [AddCommGroup A]
    (H : AddSubgroup (A × ℤ)) : LatticeData A :=
  ⟨projection H, (vertical H).index, heightHom H⟩

private theorem encode_decode {A : Type*} [AddCommGroup A]
    (H : AddSubgroup (A × ℤ)) : encode (decode H) = H :=
  subgroupFromData_heightHom H

private theorem encode_injective {A : Type*} [AddCommGroup A] :
    Function.Injective (encode (A := A)) := by
  rintro ⟨K, d, φ⟩ ⟨L, e, ψ⟩ h
  have hK : K = L := by
    calc
      K = projection (subgroupFromData K d φ) := (subgroupFromData_projection K d φ).symm
      _ = projection (subgroupFromData L e ψ) := congrArg projection h
      _ = L := subgroupFromData_projection L e ψ
  cases hK
  have hd : d = e := by
    calc
      d = (vertical (subgroupFromData K d φ)).index :=
        (subgroupFromData_vertical_index K d φ).symm
      _ = (vertical (subgroupFromData K e ψ)).index :=
        congrArg (fun H => (vertical H).index) h
      _ = e := subgroupFromData_vertical_index K e ψ
  cases hd
  have hφ : φ = ψ := by
    apply LinearMap.ext
    intro x
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (φ x)
    have hmem : (x.1, z) ∈ subgroupFromData K d φ := ⟨x.2, hz.symm⟩
    change subgroupFromData K d φ = subgroupFromData K d ψ at h
    rw [h] at hmem
    obtain ⟨_, hψ⟩ := hmem
    change ψ x = (z : ZMod d) at hψ
    exact hz.symm.trans hψ.symm
  cases hφ
  rfl

private noncomputable def subgroupDataEquiv {A : Type*} [AddCommGroup A] :
    LatticeData A ≃ AddSubgroup (A × ℤ) :=
  Equiv.ofBijective encode ⟨encode_injective, fun H => ⟨decode H, encode_decode H⟩⟩

private def splitCoordinates (k : ℕ) :
    (Fin (k + 1) → ℤ) ≃+ (Fin k → ℤ) × ℤ :=
  ((LinearEquiv.piCongrLeft ℤ (fun _ => ℤ) (finSuccEquiv k)) ≪≫ₗ
    (LinearEquiv.piOptionEquivProd ℤ) ≪≫ₗ LinearEquiv.prodComm ℤ ℤ (Fin k → ℤ)).toAddEquiv

private abbrev Lattices (k n : ℕ) :=
  {H : AddSubgroup (Fin k → ℤ) // H.index = n}

private def splitLattices (k n : ℕ) :
    Lattices (k + 1) n ≃
      {H : AddSubgroup ((Fin k → ℤ) × ℤ) // H.index = n} := by
  let e := splitCoordinates k
  refine {
    toFun := fun H => ⟨H.1.map e.toAddMonoidHom, by
      exact (H.1.index_map_equiv e).trans H.2⟩
    invFun := fun H => ⟨H.1.map e.symm.toAddMonoidHom, by
      exact (H.1.index_map_equiv e.symm).trans H.2⟩
    left_inv := ?_
    right_inv := ?_
  }
  · intro H
    apply Subtype.ext
    ext x
    simp only [AddSubgroup.mem_map]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, hxy⟩
      change e.symm (e z) = x at hxy
      have hzx : z = x := by simpa only [e.symm_apply_apply] using hxy
      exact hzx ▸ hz
    · intro hx
      exact ⟨e x, ⟨x, hx, rfl⟩, by simp⟩
  · intro H
    apply Subtype.ext
    ext x
    simp only [AddSubgroup.mem_map]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, hxy⟩
      simpa using hxy ▸ hz
    · intro hx
      exact ⟨e.symm x, ⟨x, hx, by simp⟩, by simp⟩

private example : Subsingleton (AddSubgroup (Fin 0 → ℤ)) := by infer_instance
private example (n : ℕ) : Finite (Lattices 0 n) := by infer_instance

private abbrev FactoredLattices (k n : ℕ) :=
  Σ p : {p : ℕ × ℕ // p ∈ n.divisorsAntidiagonal},
    Σ K : Lattices k p.1.1, K.1 →ₗ[ℤ] ZMod p.1.2

private def factorEncode (k n : ℕ) (v : FactoredLattices k n) : Lattices (k + 1) n :=
  (splitLattices k n).symm ⟨subgroupFromData v.2.1.1 v.1.1.2 v.2.2, by
    rw [subgroupFromData_index]
    calc
      v.2.1.1.index * v.1.1.2 = v.1.1.1 * v.1.1.2 := by rw [v.2.1.2]
      _ = n := (Nat.mem_divisorsAntidiagonal.mp v.1.2).1⟩

private theorem factorEncode_surjective (k n : ℕ) (hn : n ≠ 0) :
    Function.Surjective (factorEncode k n) := by
  intro H
  let J := (splitLattices k n) H
  let K := projection J.1
  let d := (vertical J.1).index
  have hp : (K.index, d) ∈ n.divisorsAntidiagonal := by
    apply Nat.mem_divisorsAntidiagonal.mpr
    exact ⟨(index_projection_mul_vertical J.1).symm.trans J.2, hn⟩
  let v : FactoredLattices k n :=
    ⟨⟨(K.index, d), hp⟩, ⟨⟨K, rfl⟩, heightHom J.1⟩⟩
  refine ⟨v, ?_⟩
  apply (splitLattices k n).injective
  apply Subtype.ext
  simpa [factorEncode, v, J, K, d] using subgroupFromData_heightHom J.1

private theorem factorEncode_injective (k n : ℕ) :
    Function.Injective (factorEncode k n) := by
  rintro ⟨⟨p, hp⟩, ⟨⟨K, hK⟩, φ⟩⟩
    ⟨⟨q, hq⟩, ⟨⟨L, hL⟩, ψ⟩⟩ h
  have he : subgroupFromData K p.2 φ = subgroupFromData L q.2 ψ := by
    have := congrArg (splitLattices k n) h
    simpa [factorEncode] using congrArg Subtype.val this
  have hKL : K = L := by
    calc
      K = projection (subgroupFromData K p.2 φ) :=
        (subgroupFromData_projection K p.2 φ).symm
      _ = projection (subgroupFromData L q.2 ψ) := congrArg projection he
      _ = L := subgroupFromData_projection L q.2 ψ
  have hd : p.2 = q.2 := by
    calc
      p.2 = (vertical (subgroupFromData K p.2 φ)).index :=
        (subgroupFromData_vertical_index K p.2 φ).symm
      _ = (vertical (subgroupFromData L q.2 ψ)).index :=
        congrArg (fun H => (vertical H).index) he
      _ = q.2 := subgroupFromData_vertical_index L q.2 ψ
  have hpq : p = q := by
    apply Prod.ext
    · exact hK.symm.trans ((congrArg AddSubgroup.index hKL).trans hL)
    · exact hd
  cases hpq
  have hKK : (⟨K, hK⟩ : Lattices k p.1) = ⟨L, hL⟩ := Subtype.ext hKL
  cases hKK
  have hφ : φ = ψ := by
    apply LinearMap.ext
    intro x
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (φ x)
    have hmem : (x.1, z) ∈ subgroupFromData K p.2 φ := ⟨x.2, hz.symm⟩
    rw [he] at hmem
    obtain ⟨_, hψ⟩ := hmem
    change ψ x = (z : ZMod p.2) at hψ
    exact hz.symm.trans hψ.symm
  cases hφ
  rfl

private noncomputable def factoredEquiv (k n : ℕ) (hn : n ≠ 0) :
    FactoredLattices k n ≃ Lattices (k + 1) n :=
  Equiv.ofBijective (factorEncode k n)
    ⟨factorEncode_injective k n, factorEncode_surjective k n hn⟩

private theorem factoredFinite (k n : ℕ)
    (hfinite : ∀ m, m ≠ 0 → Finite (Lattices k m)) :
    Finite (FactoredLattices k n) := by
  letI (p : {p : ℕ × ℕ // p ∈ n.divisorsAntidiagonal}) :
      Finite (Lattices k p.1.1) :=
    hfinite p.1.1 (Nat.left_ne_zero_of_mem_divisorsAntidiagonal p.2)
  letI (p : {p : ℕ × ℕ // p ∈ n.divisorsAntidiagonal}) :
      Fintype (Lattices k p.1.1) := Fintype.ofFinite _
  letI (p : {p : ℕ × ℕ // p ∈ n.divisorsAntidiagonal})
      (K : Lattices k p.1.1) : Finite (K.1 →ₗ[ℤ] ZMod p.1.2) := by
    have hK : K.1.index ≠ 0 := by
      rw [K.2]
      exact Nat.left_ne_zero_of_mem_divisorsAntidiagonal p.2
    obtain ⟨e⟩ := (Int.addSubgroup_index_ne_zero_iff (H := K.1)).mp hK
    let b : Basis (Fin k) ℤ K.1 := (Pi.basisFun ℤ (Fin k)).map e.toIntLinearEquiv.symm
    have hd : p.1.2 ≠ 0 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal p.2
    letI : NeZero p.1.2 := ⟨hd⟩
    exact Finite.of_equiv (Fin k → ZMod p.1.2) (b.constr ℤ).toEquiv
  infer_instance

private theorem factoredCard (k n : ℕ)
    (hfinite : ∀ m, m ≠ 0 → Finite (Lattices k m)) :
    Nat.card (FactoredLattices k n) =
      ∑ p ∈ n.divisorsAntidiagonal, Nat.card (Lattices k p.1) * p.2 ^ k := by
  letI (p : {p : ℕ × ℕ // p ∈ n.divisorsAntidiagonal}) :
      Finite (Lattices k p.1.1) :=
    hfinite p.1.1 (Nat.left_ne_zero_of_mem_divisorsAntidiagonal p.2)
  letI (p : {p : ℕ × ℕ // p ∈ n.divisorsAntidiagonal}) :
      Fintype (Lattices k p.1.1) := Fintype.ofFinite _
  letI (p : {p : ℕ × ℕ // p ∈ n.divisorsAntidiagonal})
      (K : Lattices k p.1.1) : Finite (K.1 →ₗ[ℤ] ZMod p.1.2) := by
    have hK : K.1.index ≠ 0 := by
      rw [K.2]
      exact Nat.left_ne_zero_of_mem_divisorsAntidiagonal p.2
    obtain ⟨e⟩ := (Int.addSubgroup_index_ne_zero_iff (H := K.1)).mp hK
    let b : Basis (Fin k) ℤ K.1 := (Pi.basisFun ℤ (Fin k)).map e.toIntLinearEquiv.symm
    letI : NeZero p.1.2 := ⟨Nat.right_ne_zero_of_mem_divisorsAntidiagonal p.2⟩
    exact Finite.of_equiv (Fin k → ZMod p.1.2) (b.constr ℤ).toEquiv
  rw [Nat.card_sigma]
  simp_rw [Nat.card_sigma]
  calc
    (∑ x : {p : ℕ × ℕ // p ∈ n.divisorsAntidiagonal},
      ∑ a : Lattices k x.1.1, Nat.card (a.1 →ₗ[ℤ] ZMod x.1.2)) =
        ∑ x : {p : ℕ × ℕ // p ∈ n.divisorsAntidiagonal},
          Nat.card (Lattices k x.1.1) * x.1.2 ^ k := by
      apply Finset.sum_congr rfl
      intro x _
      have hcard (a : Lattices k x.1.1) :
          Nat.card (a.1 →ₗ[ℤ] ZMod x.1.2) = x.1.2 ^ k := by
        apply card_linearMaps_of_finiteIndex
        rw [a.2]
        exact Nat.left_ne_zero_of_mem_divisorsAntidiagonal x.2
      simp_rw [hcard]
      simp [Finset.sum_const, Nat.card_eq_fintype_card]
    _ = ∑ p ∈ n.divisorsAntidiagonal, Nat.card (Lattices k p.1) * p.2 ^ k := by
      simpa only [Finset.attach_eq_univ] using
        (Finset.sum_attach (s := n.divisorsAntidiagonal)
          (f := fun p => Nat.card (Lattices k p.1) * p.2 ^ k))

private theorem finiteLattices (k : ℕ) :
    ∀ n, n ≠ 0 → Finite (Lattices k n) := by
  induction k with
  | zero =>
      intro n _
      infer_instance
  | succ k ih =>
      intro n hn
      letI := factoredFinite k n ih
      exact Finite.of_equiv (FactoredLattices k n) (factoredEquiv k n hn)

private theorem latticeCount_succ (k n : ℕ) (hn : n ≠ 0) :
    Nat.card (Lattices (k + 1) n) =
      ∑ p ∈ n.divisorsAntidiagonal, Nat.card (Lattices k p.1) * p.2 ^ k := by
  calc
    Nat.card (Lattices (k + 1) n) = Nat.card (FactoredLattices k n) :=
      Nat.card_congr (factoredEquiv k n hn).symm
    _ = _ := factoredCard k n (finiteLattices k)

private noncomputable def latticeCountAF (k : ℕ) : ArithmeticFunction ℕ :=
  ⟨fun n => if n = 0 then 0 else Nat.card (Lattices k n), by simp⟩

private theorem latticeCountAF_succ (k : ℕ) :
    latticeCountAF (k + 1) = latticeCountAF k * ArithmeticFunction.pow k := by
  ext n
  by_cases hn : n = 0
  · subst n
    simp [latticeCountAF]
  · rw [ArithmeticFunction.mul_apply]
    change (if n = 0 then 0 else Nat.card (Lattices (k + 1) n)) =
      ∑ p ∈ n.divisorsAntidiagonal,
        latticeCountAF k p.1 * ArithmeticFunction.pow k p.2
    rw [if_neg hn]
    rw [latticeCount_succ k n hn]
    apply Finset.sum_congr rfl
    intro p hp
    have hp₁ : p.1 ≠ 0 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp
    have hp₂ : p.2 ≠ 0 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp
    simp [latticeCountAF, hp₁, hp₂, ArithmeticFunction.pow_apply]

private theorem latticeCount_zero (n : ℕ) :
    Nat.card (Lattices 0 n) = if n = 1 then 1 else 0 := by
  by_cases hn : n = 1
  · subst n
    have hnonempty : Nonempty (Lattices 0 1) :=
      ⟨⟨⊤, by simp⟩⟩
    haveI : Unique (Lattices 0 1) :=
      { default := hnonempty.some
        uniq := fun H => Subtype.ext (Subsingleton.elim _ _) }
    simp
  · have hempty : IsEmpty (Lattices 0 n) := by
      refine ⟨fun H => hn ?_⟩
      have hH : H.1 = ⊤ := Subsingleton.elim _ _
      simpa [hH] using H.2.symm
    simp [hn]

private theorem latticeCountAF_zero : latticeCountAF 0 = 1 := by
  ext n
  by_cases hn : n = 0
  · subst n
    simp [latticeCountAF]
  · change (if n = 0 then 0 else Nat.card (Lattices 0 n)) =
      (1 : ArithmeticFunction ℕ) n
    rw [if_neg hn, latticeCount_zero]
    simp [ArithmeticFunction.one_apply]

private theorem latticeCountAF_eq_prod (k : ℕ) :
    latticeCountAF k = ∏ j ∈ Finset.range k, ArithmeticFunction.pow j := by
  induction k with
  | zero =>
      simpa only [Finset.range_zero, Finset.prod_empty] using latticeCountAF_zero
  | succ k ih =>
      rw [latticeCountAF_succ, Finset.prod_range_succ, ih]

noncomputable def f (k n : ℕ) : ℕ :=
  Nat.card {H : AddSubgroup (Fin k → ℤ) // H.index = n}

private theorem prodAF_eq_count (k : ℕ) :
    prodAF k = (latticeCountAF k : ArithmeticFunction ℂ) := by
  induction k with
  | zero =>
      rw [prodAF_zero, latticeCountAF_zero]
      simp
  | succ k ih =>
      rw [prodAF_succ, latticeCountAF_succ, ih]
      simp

theorem statement (k : ℕ) (s : ℂ) (hs : (k : ℝ) < s.re) :
    LSeries (fun n => (f k n : ℂ)) s
      = ∏ j ∈ Finset.range k, riemannZeta (s - (j : ℂ)) := by
  calc
    LSeries (fun n => (f k n : ℂ)) s = LSeries (fun n => prodAF k n) s := by
      apply LSeries_congr
      intro n hn
      rw [prodAF_eq_count]
      simp [latticeCountAF, f, hn]
    _ = _ := prodAF_lseries k s hs

end ENT_9_ex21
end JonesJones_Ex_9_21
