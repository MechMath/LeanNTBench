/- @problem
id:          NT-0170
book:        Cox
source:      Cox, Primes of the Form x^2+ny^2, P2.2
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Cox_P2_2.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/180
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Cox_P2_2

open Polynomial NumberField

noncomputable abbrev f : ℚ[X] := X ^ 2 + 3

instance : Fact (Irreducible f) where
  out := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · have hd : f.natDegree = 2 := by
        rw [f, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by norm_num)]
        simp
      simp [hd]
    · intro x hx
      simp [f, Polynomial.IsRoot.def] at hx
      nlinarith [sq_nonneg x]

noncomputable abbrev K := AdjoinRoot f
noncomputable def ζ : K := (AdjoinRoot.root f - 1) / 2

private theorem root_relation : (AdjoinRoot.root f) ^ 2 + 3 = 0 := by
  have h := AdjoinRoot.eval₂_root f
  simpa [f] using h

theorem zeta_relation : ζ ^ 2 + ζ + 1 = 0 := by
  dsimp [ζ]
  linear_combination (1 / 4 : K) * root_relation

private theorem zeta_primitive : IsPrimitiveRoot ζ 3 := by
  have hp : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * zeta_relation
  have hn : ζ ≠ 1 := by
    intro h
    have hh := zeta_relation
    rw [h] at hh
    norm_num at hh
  apply IsPrimitiveRoot.iff_orderOf.mpr
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one hp) with h | h
  · exact (hn (orderOf_eq_one_iff.mp h)).elim
  · exact h

private instance cyclotomic : IsCyclotomicExtension {3} ℚ K := by
  apply (IsCyclotomicExtension.iff_adjoin_eq_top {3} ℚ K).mpr
  refine ⟨?_, ?_⟩
  · intro n hn _
    have hn3 : n = 3 := by simpa using hn
    subst n
    exact ⟨ζ, zeta_primitive⟩
  · apply top_unique
    apply le_trans (le_of_eq (AdjoinRoot.adjoinRoot_eq_top (f := f)).symm)
    apply Algebra.adjoin_le
    intro x hx
    have hxroot : x = AdjoinRoot.root f := by simpa using hx
    subst x
    let S := Algebra.adjoin ℚ {b : K | ∃ n : ℕ, n ∈ ({3} : Set ℕ) ∧ n ≠ 0 ∧ b ^ n = 1}
    have hz : ζ ∈ S := Algebra.subset_adjoin ⟨3, by simp, by norm_num, zeta_primitive.pow_eq_one⟩
    have hh : (2 : K) * ζ + 1 ∈ S := S.add_mem
      (S.mul_mem (by exact S.algebraMap_mem (2 : ℚ)) hz)
      (by exact S.algebraMap_mem (1 : ℚ))
    convert hh using 1
    dsimp [ζ]
    field_simp
    ring

noncomputable def pb : PowerBasis ℤ (𝓞 K) := zeta_primitive.integralPowerBasis


theorem pb_gen : pb.gen = zeta_primitive.toInteger :=
  zeta_primitive.integralPowerBasis_gen

private theorem integer_coordinates (x : 𝓞 K) :
    ∃ a b : ℤ, x = (a : 𝓞 K) + (b : 𝓞 K) * zeta_primitive.toInteger := by
  have hdim : pb.dim = 2 := by
    rw [show pb.dim = Nat.totient 3 by simp [pb]]
    decide
  let a : ℤ := pb.basis.repr x ⟨0, by simpa [hdim]⟩
  let b : ℤ := pb.basis.repr x ⟨1, by simpa [hdim]⟩
  refine ⟨a, b, ?_⟩
  have hu : (Finset.univ : Finset (Fin pb.dim)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hi : i.val < 2 := by simpa [hdim] using i.isLt
    interval_cases hv : i.val
    · left; exact Fin.ext hv
    · right; exact Fin.ext hv
  have hs := pb.basis.sum_repr x
  rw [hu, Finset.sum_pair (by simp)] at hs
  simp only [PowerBasis.basis_eq_pow, pow_zero, pow_one, one_smul] at hs
  rw [Algebra.smul_def, pb_gen] at hs
  simpa [a, b] using hs.symm

private theorem zeta_integer_relation :
    zeta_primitive.toInteger ^ 2 + zeta_primitive.toInteger + 1 = 0 := by
  apply RingOfIntegers.coe_injective
  change ζ ^ 2 + ζ + 1 = 0
  exact zeta_relation

private theorem semiprimary_expand (c d : ℤ) :
    (-1 : 𝓞 K) + ((c : 𝓞 K) + (d : 𝓞 K) * zeta_primitive.toInteger) *
      (zeta_primitive.toInteger - 1) ^ 2 =
    ((-1 + 3 * d : ℤ) : 𝓞 K) +
      ((3 * (d - c) : ℤ) : 𝓞 K) * zeta_primitive.toInteger := by
  push_cast
  linear_combination
    ((c : 𝓞 K) + (d : 𝓞 K) * (zeta_primitive.toInteger - 3)) *
      zeta_integer_relation

private theorem jacobi_coordinates_O (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1)
    (χ : MulChar (ZMod p) (𝓞 K)) (hχ : orderOf χ = 3) :
    ∃ a b : ℤ, 3 ∣ a + 1 ∧ 3 ∣ b ∧
      jacobiSum χ χ = (a : 𝓞 K) + (b : 𝓞 K) * zeta_primitive.toInteger := by
  have hdiv : 3 ∣ p - 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  have hχpow : χ ^ 3 = 1 := by rw [← hχ, pow_orderOf_eq_one]
  obtain ⟨z, hz, hJ⟩ := exists_jacobiSum_eq_neg_one_add (n := 3) (by omega)
    hχpow hχpow (by simpa [ZMod.card] using hdiv)
    zeta_primitive.toInteger_isPrimitiveRoot
  obtain ⟨c,d,hzcd⟩ := integer_coordinates z
  subst z
  refine ⟨-1 + 3 * d, 3 * (d - c), ⟨d, by ring⟩, ⟨d-c,rfl⟩, ?_⟩
  rw [hJ]
  exact semiprimary_expand c d

noncomputable def sigma : K →ₐ[ℚ] K :=
  AdjoinRoot.liftHom f (-(AdjoinRoot.root f)) (by
    simp only [f, map_add, map_pow, aeval_X, map_ofNat]
    convert root_relation using 1 <;> ring)

private theorem sigma_zeta : sigma ζ = ζ ^ 2 := by
  have hroot : sigma (AdjoinRoot.root f) = -(AdjoinRoot.root f) :=
    AdjoinRoot.liftHom_root _ _
  have hh : sigma ζ = -ζ - 1 := by
    dsimp [ζ]
    rw [map_div₀, map_sub, hroot, map_ofNat]
    simp
    ring
  rw [hh]
  linear_combination zeta_relation.symm

private theorem sigma_coordinate (a b : ℤ) :
    sigma ((a : K) + (b : K) * ζ) =
      ((a - b : ℤ) : K) - (b : K) * ζ := by
  rw [map_add, map_mul, map_intCast, map_intCast, sigma_zeta]
  push_cast
  linear_combination (b : K) * zeta_relation

private theorem sigma_char (p : ℕ) [Fact p.Prime]
    (χ : MulChar (ZMod p) K) (hχ : χ ^ 3 = 1) (x : ZMod p) :
    sigma (χ x) = χ⁻¹ x := by
  by_cases hx : x = 0
  · subst x
    simp only [MulChar.map_zero, map_zero, MulChar.inv_apply_eq_inv', inv_zero]
  · obtain ⟨k, -, hk⟩ := MulChar.exists_apply_eq_pow hχ zeta_primitive hx
    rw [hk, map_pow, sigma_zeta, MulChar.inv_apply_eq_inv', hk]
    have hzin : ζ ^ 2 = ζ⁻¹ :=
      eq_inv_of_mul_eq_one_left (by
        simpa [pow_succ, mul_comm] using zeta_primitive.pow_eq_one)
    rw [hzin, inv_pow]

private theorem jacobi_coordinate_norm_O (p : ℕ) [Fact p.Prime]
    (χ : MulChar (ZMod p) (𝓞 K)) (hχ : orderOf χ = 3)
    (a b : ℤ) (hJ : jacobiSum χ χ =
      (a : 𝓞 K) + (b : 𝓞 K) * zeta_primitive.toInteger) :
    (p : ℤ) = a ^ 2 - a * b + b ^ 2 := by
  let χK : MulChar (ZMod p) K := χ.ringHomComp (algebraMap (𝓞 K) K)
  have hχK : orderOf χK = 3 := by
    let fχ : MulChar (ZMod p) (𝓞 K) →* MulChar (ZMod p) K :=
      { toFun := fun ψ => ψ.ringHomComp (algebraMap (𝓞 K) K)
        map_one' := by simp
        map_mul' := fun ψ φ => MulChar.ringHomComp_mul ψ φ _ }
    have he : orderOf χK = orderOf χ :=
      orderOf_injective fχ
        (MulChar.injective_ringHomComp RingOfIntegers.coe_injective) χ
    exact he.trans hχ
  have hJK : jacobiSum χK χK = (a : K) + (b : K) * ζ := by
    rw [jacobiSum_ringHomComp, hJ]
    simp [χK, zeta_primitive.coe_toInteger]
  have hχne : χK ≠ 1 := by intro he; simp [he] at hχK
  have hχsq : χK * χK ≠ 1 := by
    simpa only [pow_two] using
      (pow_ne_one_of_lt_orderOf (by omega : 2 ≠ 0)
        (by simpa [hχK] : 2 < orderOf χK))
  have hchar : ringChar K ≠ ringChar (ZMod p) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact (Fact.out : p.Prime).ne_zero.symm
  have hJprod := jacobiSum_mul_jacobiSum_inv hchar hχne hχne hχsq
  have hconj : jacobiSum χK⁻¹ χK⁻¹ = sigma (jacobiSum χK χK) := by
    have he : χK.ringHomComp sigma.toRingHom = χK⁻¹ := by
      ext x
      exact sigma_char p χK (by rw [← hχK, pow_orderOf_eq_one]) x
    rw [← he]
    exact jacobiSum_ringHomComp χK χK sigma.toRingHom
  rw [hconj, ZMod.card, hJK, sigma_coordinate] at hJprod
  have he : ((a : K) + (b : K) * ζ) *
      (((a - b : ℤ) : K) - (b : K) * ζ) =
      ((a ^ 2 - a * b + b ^ 2 : ℤ) : K) := by
    push_cast
    linear_combination -(b : K) ^ 2 * zeta_relation
  rw [he] at hJprod
  exact_mod_cast hJprod.symm

private theorem char_value_generator (p m : ℕ) [Fact p.Prime]
    (χ : MulChar (ZMod p) (𝓞 K)) (hχ : orderOf χ = m)
    (g : (ZMod p)ˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    orderOf (χ g) = m := by
  apply Nat.dvd_antisymm
  · rw [← hχ]
    exact orderOf_dvd_of_pow_eq_one (by
      rw [← χ.pow_apply' χ.orderOf_pos.ne', pow_orderOf_eq_one, MulChar.one_apply_coe])
  · rw [← hχ]
    apply orderOf_dvd_of_pow_eq_one
    apply (MulChar.eq_iff hg _ _).mpr
    rw [MulChar.one_apply_coe]
    by_cases hn : orderOf (χ g) = 0
    · simp [hn]
    · rw [χ.pow_apply' hn, pow_orderOf_eq_one]

private theorem char_kernel_cube (p : ℕ) [Fact p.Prime]
    (χ : MulChar (ZMod p) (𝓞 K)) (hχ : orderOf χ = 3)
    (a : (ZMod p)ˣ) : χ a = 1 ↔ ∃ b : (ZMod p)ˣ, b ^ 3 = a := by
  classical
  obtain ⟨g,hg⟩ := (inferInstance : IsCyclic (ZMod p)ˣ).exists_generator
  obtain ⟨k,hk⟩ := hg a
  change g ^ k = a at hk
  have hord := char_value_generator p 3 χ hχ g hg
  constructor
  · intro ha
    have hu : (χ.toUnitHom g) ^ k = 1 := by
      rw [← map_zpow, hk]
      apply Units.ext
      exact ha
    have hd : (3 : ℤ) ∣ k := by
      have ho : orderOf (χ.toUnitHom g) = 3 := by
        rw [← orderOf_units]
        exact hord
      have hd' := orderOf_dvd_iff_zpow_eq_one.mpr hu
      change ((orderOf ((MulChar.equivToUnitHom χ) g) : ℕ) : ℤ) ∣ k at hd'
      rw [show orderOf ((MulChar.equivToUnitHom χ) g) = 3 from ho] at hd'
      exact hd'
    obtain ⟨l,hl⟩ := hd
    refine ⟨g ^ l, ?_⟩
    rw [← hk, hl, ← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  · rintro ⟨b,rfl⟩
    rw [Units.val_pow_eq_pow_val, map_pow, ← χ.pow_apply' (by decide : 3 ≠ 0),
      ← hχ, pow_orderOf_eq_one, MulChar.one_apply_coe]

theorem pb_minpoly : minpoly ℤ pb.gen = X ^ 2 + X + 1 := by
  rw [← RingOfIntegers.minpoly_coe pb.gen]
  change minpoly ℤ (pb.gen : K) = _
  rw [pb_gen]
  change minpoly ℤ ζ = _
  simpa [cyclotomic_three] using
    (cyclotomic_eq_minpoly (K := K) (μ := ζ) zeta_primitive (by decide)).symm

variable {R : Type*} [Field R]

noncomputable def reduce (u : R) (hu : u ^ 2 + u + 1 = 0) : 𝓞 K →+* R :=
  (pb.lift u (by simpa [pb_minpoly] using hu)).toRingHom

theorem reduce_zeta (u : R) (hu : u ^ 2 + u + 1 = 0) :
    reduce u hu zeta_primitive.toInteger = u := by
  rw [← pb_gen]
  exact PowerBasis.lift_gen pb u (by simpa [pb_minpoly] using hu)

noncomputable abbrev g : (ZMod 2)[X] := X ^ 2 + X + 1

private theorem g_irreducible : Irreducible g := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have h1 : (X ^ 2 + X : (ZMod 2)[X]).natDegree = 2 := by
      rw [natDegree_add_eq_left_of_natDegree_lt (by simp)]
      simp
    have hd : g.natDegree = 2 := by
      rw [g, natDegree_add_eq_left_of_natDegree_lt (by simp [h1])]
      exact h1
    simp [hd]
  · intro x hx
    fin_cases x
    · simp only [Polynomial.IsRoot.def, g, eval_add, eval_pow, eval_X, eval_one] at hx
      have hx' : (0 : ZMod 2) ^ 2 + 0 + 1 = 0 := by
        convert hx using 1 <;> decide
      have he : (0 : ZMod 2) ^ 2 + 0 + 1 = 1 := by ring
      rw [he] at hx'
      exact one_ne_zero hx'
    · simp only [Polynomial.IsRoot.def, g, eval_add, eval_pow, eval_X, eval_one] at hx
      exact (show (3 : ZMod 2) ≠ 0 by decide) (by norm_num at hx ⊢; exact hx)

instance : Fact (Irreducible g) := ⟨g_irreducible⟩

abbrev F4 := AdjoinRoot g

private theorem g_monic : g.Monic := by
  rw [g, add_assoc]
  exact monic_X_pow_add (by compute_degree!)

instance : Module.Finite (ZMod 2) F4 := g_monic.finite_adjoinRoot
instance : Finite F4 := Module.finite_of_finite (ZMod 2)
noncomputable instance : Fintype F4 := Fintype.ofFinite F4
instance : CharP F4 2 :=
  CharP.of_ringHom_of_ne_zero (algebraMap (ZMod 2) F4) 2 (by decide)
noncomputable def ω : F4 := AdjoinRoot.root g

theorem omega_relation : ω ^ 2 + ω + 1 = 0 := by
  have h := AdjoinRoot.eval₂_root g
  simpa [g, ω] using h

noncomputable def reduce4 : 𝓞 K →+* F4 := reduce ω omega_relation

theorem reduce4_zeta : reduce4 zeta_primitive.toInteger = ω :=
  reduce_zeta ω omega_relation

private theorem cast_sq (a : ℤ) : (a : F4) ^ 2 = (a : F4) := by
  rw [show (a : F4) = ((a % 2 : ℤ) : F4) from CharP.intCast_eq_intCast_mod F4 2]
  rcases Int.emod_two_eq_zero_or_one a with h | h <;> rw [h] <;> norm_num

private theorem omega_sq_sub : ω ^ 2 - ω = 1 := by
  have htwo : (2 : F4) = 0 := CharP.cast_eq_zero F4 2
  linear_combination omega_relation - htwo * ω - htwo

private theorem omega_ne_one : ω ≠ 1 := by
  intro h
  have hh := omega_relation
  rw [h] at hh
  have htwo : (2 : F4) = 0 := CharP.cast_eq_zero F4 2
  have hthree : (3 : F4) = 1 := by linear_combination htwo
  norm_num at hh
  rw [hthree] at hh
  exact one_ne_zero hh

private theorem omega_primitive : IsPrimitiveRoot ω 3 := by
  have hp : ω ^ 3 = 1 := by linear_combination (ω - 1) * omega_relation
  apply IsPrimitiveRoot.iff_orderOf.mpr
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp
    (orderOf_dvd_of_pow_eq_one hp) with h | h
  · exact (omega_ne_one (orderOf_eq_one_iff.mp h)).elim
  · exact h

private theorem reduce_character_one (p : ℕ) [Fact p.Prime] [NeZero (2 : ZMod p)]
    (χ : MulChar (ZMod p) (𝓞 K)) (hχ : orderOf χ = 3) :
    reduce4 (χ (2 : ZMod p)) = 1 ↔ χ (2 : ZMod p) = 1 := by
  have hpow : χ ^ 3 = 1 := by rw [← hχ, pow_orderOf_eq_one]
  obtain ⟨k, hk, hv⟩ := MulChar.exists_apply_eq_pow hpow
    zeta_primitive.toInteger_isPrimitiveRoot (NeZero.ne (2 : ZMod p))
  rw [hv, map_pow, reduce4_zeta]
  constructor
  · intro h
    have hd : 3 ∣ k := (omega_primitive.pow_eq_one_iff_dvd k).mp h
    have hk0 : k = 0 := by omega
    simp [hk0]
  · intro h
    simpa [map_pow, reduce4_zeta] using congrArg reduce4 h

private theorem coordinate_eq_one_implies_even_b (a b : ℤ)
    (h : (a : F4) + (b : F4) * ω = 1) : 2 ∣ b := by
  have hsq := congrArg (fun x : F4 => x ^ 2) h
  have hb : (b : F4) * (ω ^ 2 - ω) = 0 := by
    change ((a : F4) + (b : F4) * ω) ^ 2 = 1 ^ 2 at hsq
    rw [add_pow_two, mul_pow, cast_sq, cast_sq] at hsq
    have htwo : (2 : F4) = 0 := CharP.cast_eq_zero F4 2
    simp only [htwo, zero_mul, zero_add, one_pow] at hsq
    linear_combination hsq - h
  rw [omega_sq_sub, mul_one] at hb
  exact (CharP.intCast_eq_zero_iff F4 2 b).mp hb

private theorem coordinate_eq_one_iff_even_b (p : ℕ) (hodd : Odd p) (a b : ℤ)
    (hnorm : (p : ℤ) = a ^ 2 - a * b + b ^ 2) :
    (a : F4) + (b : F4) * ω = 1 ↔ 2 ∣ b := by
  constructor
  · exact coordinate_eq_one_implies_even_b a b
  · intro hb
    have hb0 : (b : F4) = 0 := (CharP.intCast_eq_zero_iff F4 2 b).mpr hb
    have hpmod : p % 2 = 1 := by
      obtain ⟨k, hk⟩ := hodd
      omega
    have hp1 : (p : F4) = 1 := by
      rw [CharP.natCast_eq_natCast_mod F4 2 p, hpmod]
      norm_num
    have hh := congrArg (fun x : ℤ => (x : F4)) hnorm
    push_cast at hh
    simp only [hb0, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hh
    rw [hp1] at hh
    rw [cast_sq] at hh
    simpa [hb0] using hh.symm

private theorem jacobi_sum_char_two {F R : Type*} [Field F] [Fintype F]
    [Field R] [CharP R 2] [NeZero (2 : F)]
    (χ : MulChar F R) (hχ : χ ^ 3 = 1) :
    jacobiSum χ χ = χ (2 : F) := by
  classical
  let t₀ : F := (2 : F)⁻¹
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have hfixed : 1 - t₀ = t₀ := by
    dsimp [t₀]
    field_simp
    ring
  have hsum : (∑ t ∈ (Finset.univ : Finset F).erase t₀,
      χ t * χ (1 - t)) = 0 := by
    apply Finset.sum_involution (fun t _ => 1 - t)
    · intro t ht
      rw [show (1 - (1 - t) : F) = t by ring]
      simpa [htwo] using
        (show χ t * χ (1 - t) + χ (1 - t) * χ t =
            (2 : R) * (χ t * χ (1 - t)) by ring)
    · intro t ht _
      have hne : t ≠ t₀ := Finset.ne_of_mem_erase ht
      intro he
      apply hne
      have ht2 : (2 : F) * t = 1 := by linear_combination he.symm
      calc
        t = t * ((2 : F) * t₀) := by simp [t₀, NeZero.ne (2 : F)]
        _ = ((2 : F) * t) * t₀ := by ring
        _ = t₀ := by rw [ht2, one_mul]
    · intro t ht
      ring
    · intro t ht
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ht ⊢
      intro he
      apply ht
      calc
        t = 1 - (1 - t) := by ring
        _ = 1 - t₀ := congrArg (1 - ·) he
        _ = t₀ := hfixed
  rw [jacobiSum]
  rw [← Finset.sum_erase_add (Finset.univ : Finset F)
    (fun t => χ t * χ (1 - t)) (Finset.mem_univ t₀), hsum, zero_add]
  rw [hfixed]
  have hval : χ t₀ * χ t₀ = χ (2 : F) := by
    have hpow : χ (2 : F) ^ 3 = 1 := by
      have hh := congrArg (fun f : MulChar F R => f (2 : F)) hχ
      simpa only [χ.pow_apply' (by decide : 3 ≠ 0),
        MulChar.one_apply (isUnit_iff_ne_zero.mpr (NeZero.ne (2 : F)))] using hh
    rw [← pow_two, show χ t₀ = (χ (2 : F))⁻¹ by
      simpa [t₀] using (MulChar.inv_apply' χ (2 : F)).symm.trans
        (MulChar.inv_apply_eq_inv' χ (2 : F))]
    calc
      (χ (2 : F))⁻¹ ^ 2 = (χ (2 : F))⁻¹ ^ 2 * χ (2 : F) ^ 3 := by
        rw [hpow, mul_one]
      _ = χ (2 : F) := by
        have hc : χ (2 : F) ≠ 0 := by
          intro hz
          rw [hz] at hpow
          norm_num at hpow
        field_simp
  exact hval

private theorem jacobi_reduced (p : ℕ) [Fact p.Prime] [NeZero (2 : ZMod p)]
    (χ : MulChar (ZMod p) (𝓞 K)) (hχ : χ ^ 3 = 1) :
    reduce4 (jacobiSum χ χ) = reduce4 (χ (2 : ZMod p)) := by
  have hχ' : (χ.ringHomComp reduce4) ^ 3 = 1 := by
    rw [MulChar.ringHomComp_pow, hχ, MulChar.ringHomComp_one]
  rw [← jacobiSum_ringHomComp]
  exact jacobi_sum_char_two (χ.ringHomComp reduce4) hχ'

private theorem jacobi_even_b_iff_cube (p : ℕ) [Fact p.Prime]
    (hodd : Odd p) (χ : MulChar (ZMod p) (𝓞 K)) (hχ : orderOf χ = 3)
    (a b : ℤ)
    (hJ : jacobiSum χ χ = (a : 𝓞 K) +
      (b : 𝓞 K) * zeta_primitive.toInteger) :
    2 ∣ b ↔ ∃ z : ZMod p, z ^ 3 = 2 := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have hp2 : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    have hnot : p ≠ 2 := by
      intro he
      subst p
      exact (by decide : ¬ Odd 2) hodd
    have hpmin : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  letI : NeZero (2 : ZMod p) := ⟨htwo⟩
  have hnorm := jacobi_coordinate_norm_O p χ hχ a b hJ
  have hred : reduce4 (jacobiSum χ χ) = (a : F4) + (b : F4) * ω := by
    rw [hJ]
    simp only [map_add, map_mul, map_intCast, reduce4_zeta]
  have hχpow : χ ^ 3 = 1 := by rw [← hχ, pow_orderOf_eq_one]
  have hsum : reduce4 (jacobiSum χ χ) = reduce4 (χ (2 : ZMod p)) :=
    jacobi_reduced p χ hχpow
  have hchar : χ (2 : ZMod p) = 1 ↔ ∃ z : ZMod p, z ^ 3 = 2 := by
    constructor
    · intro hh
      obtain ⟨z,hz⟩ := (char_kernel_cube p χ hχ (Units.mk0 2 htwo)).mp hh
      exact ⟨z.val, congrArg Units.val hz⟩
    · rintro ⟨z,hz⟩
      have hz0 : z ≠ 0 := by
        intro he
        rw [he] at hz
        norm_num at hz
        exact htwo hz.symm
      apply (char_kernel_cube p χ hχ (Units.mk0 2 htwo)).mpr
      exact ⟨Units.mk0 z hz0, Units.ext hz⟩
  rw [← hchar, ← reduce_character_one p χ hχ,
    ← hsum, hred, coordinate_eq_one_iff_even_b p hodd a b hnorm]

-- Adapted from `solutions/SilvermanTate_Thm4_2.lean` (NT-0431).
private theorem rep_unique (p : ℕ) (hp : p.Prime) (A B A' B' : ℤ)
    (h : 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2)
    (h' : 4 * (p : ℤ) = A' ^ 2 + 27 * B' ^ 2) :
    (A' = A ∨ A' = -A) ∧ (B' = B ∨ B' = -B) := by
  have pp : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hprod : (A * B' - A' * B) * (A * B' + A' * B) =
      4 * (p : ℤ) * (B' ^ 2 - B ^ 2) := by
    calc
      _ = (A ^ 2 + 27 * B ^ 2) * B' ^ 2 -
          (A' ^ 2 + 27 * B' ^ 2) * B ^ 2 := by ring
      _ = 4 * (p : ℤ) * (B' ^ 2 - B ^ 2) := by rw [←h, ←h']; ring
  have hd : (p : ℤ) ∣ A * B' - A' * B ∨ (p : ℤ) ∣ A * B' + A' * B := by
    have hh : (p : ℤ) ∣ (A * B' - A' * B) * (A * B' + A' * B) := by
      rw [hprod]
      exact ⟨4 * (B' ^ 2 - B ^ 2), by ring⟩
    exact (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hh
  have hidminus : 27 * (A * B' - A' * B) ^ 2 +
      (A * A' + 27 * B * B') ^ 2 = 16 * (p : ℤ) ^ 2 := by
    calc
      _ = (A ^ 2 + 27 * B ^ 2) * (A' ^ 2 + 27 * B' ^ 2) := by ring
      _ = 16 * (p : ℤ) ^ 2 := by rw [←h, ←h']; ring
  have hidplus : 27 * (A * B' + A' * B) ^ 2 +
      (A * A' - 27 * B * B') ^ 2 = 16 * (p : ℤ) ^ 2 := by
    calc
      _ = (A ^ 2 + 27 * B ^ 2) * (A' ^ 2 + 27 * B' ^ 2) := by ring
      _ = 16 * (p : ℤ) ^ 2 := by rw [←h, ←h']; ring
  have pp2 : (0 : ℤ) < (p : ℤ) ^ 2 := sq_pos_of_pos pp
  have hsmallminus : -(p : ℤ) < A * B' - A' * B ∧ A * B' - A' * B < p := by
    constructor
    · by_contra hh
      have hm : 0 ≤ ((p : ℤ) - (A * B' - A' * B)) *
          (-(A * B' - A' * B) - (p : ℤ)) := mul_nonneg (by omega) (by omega)
      nlinarith [sq_nonneg (A * A' + 27 * B * B')]
    · by_contra hh
      have hm : 0 ≤ ((A * B' - A' * B) - (p : ℤ)) *
          ((A * B' - A' * B) + (p : ℤ)) := mul_nonneg (by omega) (by omega)
      nlinarith [sq_nonneg (A * A' + 27 * B * B')]
  have hsmallplus : -(p : ℤ) < A * B' + A' * B ∧ A * B' + A' * B < p := by
    constructor
    · by_contra hh
      have hm : 0 ≤ ((p : ℤ) - (A * B' + A' * B)) *
          (-(A * B' + A' * B) - (p : ℤ)) := mul_nonneg (by omega) (by omega)
      nlinarith [sq_nonneg (A * A' - 27 * B * B')]
    · by_contra hh
      have hm : 0 ≤ ((A * B' + A' * B) - (p : ℤ)) *
          ((A * B' + A' * B) + (p : ℤ)) := mul_nonneg (by omega) (by omega)
      nlinarith [sq_nonneg (A * A' - 27 * B * B')]
  have zero_of_dvd_small {x : ℤ} (hx : -(p : ℤ) < x ∧ x < p) (hd : (p : ℤ) ∣ x) : x = 0 := by
    obtain ⟨k, hk⟩ := hd
    have hk0 : k = 0 := by
      by_contra hh
      rcases lt_or_gt_of_ne hh with hh | hh
      · have hm : k ≤ -1 := by omega
        nlinarith
      · have hm : 1 ≤ k := by omega
        nlinarith
    simp [hk0] at hk ⊢
    exact hk
  have hor : A * B' - A' * B = 0 ∨ A * B' + A' * B = 0 :=
    hd.elim (fun h => Or.inl (zero_of_dvd_small hsmallminus h))
      (fun h => Or.inr (zero_of_dvd_small hsmallplus h))
  rcases hor with hzero | hzero
  · have he : B' ^ 2 - B ^ 2 = 0 := by
      have he : 4 * (p : ℤ) * (B' ^ 2 - B ^ 2) = 0 := by rw [← hprod, hzero, zero_mul]
      exact (mul_eq_zero.mp he).resolve_left (by positivity)
    have hs : A ^ 2 = A' ^ 2 ∧ B ^ 2 = B' ^ 2 := by constructor <;> nlinarith
    constructor
    · rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hs.1 with he | he
      · exact Or.inl he.symm
      · exact Or.inr (by omega)
    · rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hs.2 with he | he
      · exact Or.inl he.symm
      · exact Or.inr (by omega)
  · have he : B' ^ 2 - B ^ 2 = 0 := by
      have he : 4 * (p : ℤ) * (B' ^ 2 - B ^ 2) = 0 := by rw [← hprod, hzero, mul_zero]
      exact (mul_eq_zero.mp he).resolve_left (by positivity)
    have hs : A ^ 2 = A' ^ 2 ∧ B ^ 2 = B' ^ 2 := by constructor <;> nlinarith
    constructor
    · rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hs.1 with he | he
      · exact Or.inl he.symm
      · exact Or.inr (by omega)
    · rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hs.2 with he | he
      · exact Or.inl he.symm
      · exact Or.inr (by omega)

private theorem A_even_iff_B_even (p : ℕ) (A B : ℤ)
    (h : 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2) :
    2 ∣ A ↔ 2 ∣ B := by
  have hz : ((A : ZMod 2) ^ 2 + (B : ZMod 2) ^ 2) = 0 := by
    have hh := congrArg (fun n : ℤ => (n : ZMod 2)) h
    push_cast at hh
    change (4 : ZMod 2) * (p : ZMod 2) =
      (A : ZMod 2) ^ 2 + (27 : ZMod 2) * (B : ZMod 2) ^ 2 at hh
    rw [show (4 : ZMod 2) = 0 by decide,
      show (27 : ZMod 2) = 1 by decide] at hh
    simpa using hh.symm
  constructor
  · intro hA
    have ha : (A : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hA
    rw [ha] at hz
    have hb : (B : ZMod 2) = 0 := by simpa using hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
  · intro hB
    have hb : (B : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hB
    rw [hb] at hz
    have ha : (A : ZMod 2) = 0 := by simpa using hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha

private theorem even_three_mul_iff (B : ℤ) : 2 ∣ 3 * B ↔ 2 ∣ B := by
  constructor
  · intro h
    have hz : (((3 * B : ℤ) : ZMod 2)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    have hb : (B : ZMod 2) = 0 := by
      push_cast at hz
      rw [show (3 : ZMod 2) = 1 by decide] at hz
      simpa using hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
  · intro h
    exact dvd_mul_of_dvd_right h 3

private theorem rep_four_of_norm (p : ℕ) (a b : ℤ)
    (hnorm : (p : ℤ) = a ^ 2 - a * b + b ^ 2) (hb : 3 ∣ b) :
    ∃ A B : ℤ, 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2 ∧
      (2 ∣ B ↔ 2 ∣ b) := by
  obtain ⟨B, rfl⟩ := hb
  refine ⟨2 * a - 3 * B, B, ?_, ?_⟩
  · nlinarith [hnorm]
  · simpa only [even_three_mul_iff]

private theorem rep_one_of_even_four (p : ℕ) (A B : ℤ)
    (h : 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2)
    (hA : 2 ∣ A) (hB : 2 ∣ B) :
    ∃ x y : ℤ, (p : ℤ) = x ^ 2 + 27 * y ^ 2 := by
  obtain ⟨x, rfl⟩ := hA
  obtain ⟨y, rfl⟩ := hB
  refine ⟨x, y, ?_⟩
  nlinarith [h]

private theorem rep_one_mod_three (p : ℕ) (hp : p.Prime) (x y : ℤ)
    (hrep : (p : ℤ) = x ^ 2 + 27 * y ^ 2) : p % 3 = 1 := by
  have hp3 : p ≠ 3 := by
    intro he
    subst p
    have hy0 : y = 0 := by
      by_contra hy
      have hypos : 0 < y ^ 2 := sq_pos_of_ne_zero hy
      have hyone : 1 ≤ y ^ 2 := by omega
      have hxnonneg : 0 ≤ x ^ 2 := sq_nonneg x
      omega
    have hx3 : x ^ 2 = 3 := by simpa [hy0] using hrep.symm
    have hxmod : (x : ZMod 4) ^ 2 = 3 := by
      have hh := congrArg (fun n : ℤ => (n : ZMod 4)) hx3
      simpa using hh
    have hno : ∀ t : ZMod 4, t ^ 2 ≠ 3 := by decide
    exact hno x hxmod
  have hc : (p : ZMod 3) = (x : ZMod 3) ^ 2 := by
    have hh := congrArg (fun n : ℤ => (n : ZMod 3)) hrep
    push_cast at hh
    simpa [show (27 : ZMod 3) = 0 by decide] using hh
  have hs : ∀ t : ZMod 3, t ^ 2 = 0 ∨ t ^ 2 = 1 := by decide
  rcases hs (x : ZMod 3) with hx0 | hx1
  · have hp0 : (p : ZMod 3) = 0 := hc.trans hx0
    have hdiv : 3 ∣ p := (ZMod.natCast_eq_zero_iff p 3).mp hp0
    exact (hp3 ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hp).mp hdiv).symm).elim
  · have hp1 : (p : ZMod 3) = 1 := hc.trans hx1
    exact (ZMod.natCast_eq_natCast_iff' p 1 3).mp hp1

private theorem criterion_of_mod_three (p : ℕ) (hp : p.Prime) (hodd : Odd p)
    (hpmod : p % 3 = 1) :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 27 * y ^ 2) ↔
      ∃ z : ZMod p, z ^ 3 = 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hdiv : 3 ∣ p - 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have hp2 : 2 ≤ p := hp.two_le
    omega
  obtain ⟨χ,hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod p)
    (by simpa using hdiv) zeta_primitive.toInteger_isPrimitiveRoot
  obtain ⟨a,b,_,hb,hJ⟩ := jacobi_coordinates_O p hpmod χ hχ
  have hnorm := jacobi_coordinate_norm_O p χ hχ a b hJ
  obtain ⟨A,B,hfour,hBiff⟩ := rep_four_of_norm p a b hnorm hb
  have hcubeb : 2 ∣ b ↔ ∃ z : ZMod p, z ^ 3 = 2 :=
    jacobi_even_b_iff_cube p hodd χ hχ a b hJ
  constructor
  · rintro ⟨x,y,hrep⟩
    have hfour' : 4 * (p : ℤ) = (2 * x) ^ 2 + 27 * (2 * y) ^ 2 := by
      nlinarith [hrep]
    obtain ⟨-, hBeq | hBeq⟩ := rep_unique p hp A B (2 * x) (2 * y) hfour hfour'
    · have hB : 2 ∣ B := by
        rw [← hBeq]
        exact ⟨y, by ring⟩
      exact hcubeb.mp (hBiff.mp hB)
    · have hB : 2 ∣ B := by
        rw [← neg_neg B, ← hBeq]
        exact ⟨-y, by ring⟩
      exact hcubeb.mp (hBiff.mp hB)
  · intro hcube
    have hB : 2 ∣ B := hBiff.mpr (hcubeb.mpr hcube)
    have hA : 2 ∣ A := (A_even_iff_B_even p A B hfour).mpr hB
    exact rep_one_of_even_four p A B hfour hA hB

/-- Cox, [P2-2]. Let `p` be an odd prime. The equation `p = x² + 27y²` has an integer
solution if and only if `p ≡ 1 (mod 3)` and `2` is a cubic residue modulo `p`. -/
theorem statement (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 27 * y ^ 2) ↔
      (p % 3 = 1 ∧ ∃ z : ZMod p, z ^ 3 = 2) := by
  constructor
  · intro hrep
    obtain ⟨x,y,hxy⟩ := hrep
    have hpmod := rep_one_mod_three p hp x y hxy
    exact ⟨hpmod, (criterion_of_mod_three p hp hodd hpmod).mp ⟨x,y,hxy⟩⟩
  · rintro ⟨hpmod,hcube⟩
    exact (criterion_of_mod_three p hp hodd hpmod).mpr hcube

#print axioms statement

end Cox_P2_2
