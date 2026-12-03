/- @problem
id:          NT-9032
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 6.5.24 (corrected using Baker, Algebraic Number Theory, Exercise 5)
difficulty:  unrated
origin:      LeanANT@043bb01:LeanANT/AlgNTex_6_5_24.lean
status:      in-review
targets:     instance#1, algNTex_6_5_24
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/19 https://github.com/ahhwuhu/LeanANT/pull/134
reviewed_by:
defects:
-/
import Mathlib

namespace NT9032MaxOrder
open Polynomial NumberField Algebra UniqueFactorizationMonoid

variable (p : ℕ) [Fact p.Prime]

noncomputable abbrev f : ℚ[X] := X ^ 2 + C (p : ℚ)
noncomputable abbrev F : ℤ[X] := X ^ 2 + C (p : ℤ)
noncomputable abbrev G : ℤ[X] := X ^ 2 - 2 * X + C ((p : ℤ) + 1)

private theorem f_monic : (f p).Monic := by
  simpa [f] using (monic_X_pow_add_C (a := (p : ℚ)) (by decide : 2 ≠ 0))

private theorem f_irreducible : Irreducible (f p) := by
  rw [show f p = X ^ 2 - C (-(p : ℚ)) by simp [f]]
  apply X_pow_sub_C_irreducible_of_prime (by norm_num : Nat.Prime 2)
  intro b hb
  have hp : (0 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  nlinarith [sq_nonneg b]

instance : Fact (Irreducible (f p)) := ⟨f_irreducible p⟩

noncomputable abbrev K := AdjoinRoot (f p)
noncomputable abbrev B : PowerBasis ℚ (K p) := AdjoinRoot.powerBasis (f_monic p).ne_zero

private theorem F_map : (F p).map (algebraMap ℤ ℚ) = f p := by simp [F, f]

private theorem root_integral : IsIntegral ℤ (AdjoinRoot.root (f p)) := by
  refine ⟨F p, by simpa [F] using (monic_X_pow_add_C (a := (p : ℤ)) (by decide : 2 ≠ 0)), ?_⟩
  change aeval (AdjoinRoot.root (f p)) (F p) = 0
  rw [← Polynomial.aeval_map_algebraMap (A := ℚ) (AdjoinRoot.root (f p)) (F p), F_map]
  exact AdjoinRoot.eval₂_root (f p)

private theorem minpoly_root : minpoly ℚ (AdjoinRoot.root (f p)) = f p := by
  exact (minpoly.eq_of_irreducible_of_monic (f_irreducible p)
    (by exact AdjoinRoot.eval₂_root (f p)) (f_monic p)).symm

private theorem minpoly_root_int : minpoly ℤ (AdjoinRoot.root (f p)) = F p := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  simpa only [F_map] using
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (root_integral p)).symm.trans
      (minpoly_root p)

private theorem G_map : (G p).map (algebraMap ℤ ℚ) = (f p).comp (X - C 1) := by
  simp [G, f]
  ring

private theorem root_shift_integral : IsIntegral ℤ (AdjoinRoot.root (f p) + 1) := by
  exact (root_integral p).add isIntegral_one

private theorem minpoly_root_shift :
    minpoly ℚ (AdjoinRoot.root (f p) + 1) = (G p).map (algebraMap ℤ ℚ) := by
  rw [show (1 : K p) = algebraMap ℚ (K p) 1 by simp, minpoly.add_algebraMap,
    minpoly_root]
  exact (G_map p).symm

private theorem minpoly_root_shift_int :
    minpoly ℤ (AdjoinRoot.root (f p) + 1) = G p := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  exact (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ
    (root_shift_integral p)).symm.trans (minpoly_root_shift p)

private theorem F_eisenstein : (F p).IsEisensteinAt (Ideal.span {(p : ℤ)}) := by
  apply (show (F p).Monic by simpa [F] using
    (monic_X_pow_add_C (a := (p : ℤ)) (by decide : 2 ≠ 0))).isEisensteinAt_of_mem_of_notMem
  · exact (Ideal.span_singleton_ne_top (by
      simpa [Int.isUnit_iff] using (Fact.out : p.Prime).ne_one))
  · intro n hn
    have hn' : n < 2 := by
      simpa [F, natDegree_add_eq_left_of_natDegree_lt] using hn
    interval_cases n <;> simp [F, Ideal.mem_span_singleton]
  · simp only [F, Ideal.mem_span_singleton, Ideal.span_singleton_pow]
    simp only [coeff_add, coeff_X_pow, coeff_C_zero]
    norm_num
    intro h
    have hnat : p ^ 2 ∣ p := by exact_mod_cast h
    have hle := Nat.le_of_dvd (Fact.out : p.Prime).pos hnat
    have htwo := (Fact.out : p.Prime).two_le
    nlinarith

private theorem G_eisenstein (hpmod : p % 12 = 5) :
    (G p).IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
  apply (show (G p).Monic by simpa [G] using
    (isMonicOfDegree_sub_add_two (2 : ℤ) ((p : ℤ) + 1)).monic).isEisensteinAt_of_mem_of_notMem
  · exact (Ideal.span_singleton_ne_top (by norm_num [Int.isUnit_iff] : ¬ IsUnit (2 : ℤ)))
  · intro n hn
    have hdeg : (G p).natDegree = 2 := by
      simpa [G] using (isMonicOfDegree_sub_add_two (2 : ℤ) ((p : ℤ) + 1)).natDegree_eq
    have hn' : n < 2 := hdeg ▸ hn
    interval_cases n <;> simp [G, Ideal.mem_span_singleton, show 2 ∣ (p : ℤ) + 1 from by
      have : p % 2 = 1 := by omega
      omega, coeff_one]
  · simp only [G, coeff_add, coeff_sub, coeff_X_pow, coeff_mul, coeff_X, coeff_C_zero]
    simp [Ideal.mem_span_singleton, Ideal.span_singleton_pow]
    omega

private theorem discr_B : discr ℚ (B p).basis = -(4 * p : ℤ) := by
  rw [Algebra.discr_powerBasis_eq_norm]
  rw [show (B p).gen = AdjoinRoot.root (f p) by rfl, minpoly_root]
  have hderiv : aeval (AdjoinRoot.root (f p)) (f p).derivative =
      2 * AdjoinRoot.root (f p) := by
    simp [f, Polynomial.derivative_add, Polynomial.derivative_pow]
  rw [hderiv, map_mul]
  have hdim : (B p).dim = 2 := by
    simp [B, f, AdjoinRoot.powerBasis_dim, natDegree_add_eq_left_of_natDegree_lt]
  have hrnorm : Algebra.norm ℚ (AdjoinRoot.root (f p)) = p := by
    rw [← show (B p).gen = AdjoinRoot.root (f p) by rfl,
      (B p).norm_gen_eq_coeff_zero_minpoly]
    simp [minpoly_root, f, natDegree_add_eq_left_of_natDegree_lt]
  rw [show (2 : K p) = algebraMap ℚ (K p) 2 by simp, Algebra.norm_algebraMap]
  rw [(B p).finrank]
  simp [hrnorm, f, natDegree_add_eq_left_of_natDegree_lt]
  norm_num

private theorem adjoin_root_shift :
    Algebra.adjoin ℚ {AdjoinRoot.root (f p) + 1} = ⊤ := by
  apply (B p).adjoin_eq_top_of_gen_mem_adjoin
  change AdjoinRoot.root (f p) ∈ Algebra.adjoin ℚ {AdjoinRoot.root (f p) + 1}
  convert (Algebra.adjoin ℚ {AdjoinRoot.root (f p) + 1}).sub_mem
    (Algebra.subset_adjoin (Set.mem_singleton _))
    (Algebra.adjoin ℚ {AdjoinRoot.root (f p) + 1}).one_mem using 1
  ring

noncomputable abbrev B2 : PowerBasis ℚ (K p) :=
  PowerBasis.ofAdjoinEqTop (root_shift_integral p).tower_top (adjoin_root_shift p)

private theorem B2_gen : (B2 p).gen = AdjoinRoot.root (f p) + 1 := by
  exact PowerBasis.ofAdjoinEqTop_gen (root_shift_integral p).tower_top
    (adjoin_root_shift p)

private theorem adjoin_shift_eq :
    Algebra.adjoin ℤ {AdjoinRoot.root (f p) + 1} =
      Algebra.adjoin ℤ {AdjoinRoot.root (f p)} := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    simp only [Set.singleton_subset_iff]
    exact (Algebra.adjoin ℤ {AdjoinRoot.root (f p)}).add_mem
      (Algebra.subset_adjoin (Set.mem_singleton _))
      (Algebra.adjoin ℤ {AdjoinRoot.root (f p)}).one_mem
  · refine Algebra.adjoin_le ?_
    simp only [Set.singleton_subset_iff]
    convert (Algebra.adjoin ℤ {AdjoinRoot.root (f p) + 1}).sub_mem
      (Algebra.subset_adjoin (Set.mem_singleton _))
      (Algebra.adjoin ℤ {AdjoinRoot.root (f p) + 1}).one_mem using 1
    ring

private theorem integral_mem_adjoin (hpmod : p % 12 = 5)
    (z : K p) (hz : IsIntegral ℤ z) :
    z ∈ Algebra.adjoin ℤ {AdjoinRoot.root (f p)} := by
  have Hraw := Algebra.discr_mul_isIntegral_mem_adjoin ℚ
    (B := B p) (root_integral p) hz
  have H4p : ((4 * p : ℤ)) • z ∈ Algebra.adjoin ℤ {AdjoinRoot.root (f p)} := by
    rw [discr_B p] at Hraw
    have Hneg : (-(4 * p : ℤ)) • z ∈ Algebra.adjoin ℤ {AdjoinRoot.root (f p)} := by
      simpa [B, zsmul_eq_mul, Algebra.smul_def] using Hraw
    simpa using (Algebra.adjoin ℤ {AdjoinRoot.root (f p)}).neg_mem Hneg
  have H4 : (4 : ℤ) • z ∈ Algebra.adjoin ℤ {AdjoinRoot.root (f p)} := by
    have h : (p : ℤ) ^ 1 • ((4 : ℤ) • z) ∈ Algebra.adjoin ℤ {(B p).gen} := by
      convert H4p using 1
      simp [zsmul_eq_mul, Algebra.smul_def]
      ring
    exact mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt
      (B := B p) (p := (p : ℤ)) (n := 1)
      (Nat.prime_iff_prime_int.1 (Fact.out : p.Prime))
      (root_integral p) (hz.smul _) h
      (by simpa [B, minpoly_root_int] using F_eisenstein p)
  have H4' : (4 : ℤ) • z ∈ Algebra.adjoin ℤ {(B2 p).gen} := by
    rw [B2_gen, adjoin_shift_eq]
    exact H4
  have H2 : z ∈ Algebra.adjoin ℤ {(B2 p).gen} := by
    have h2 : (2 : ℤ) ^ 2 • z ∈ Algebra.adjoin ℤ {(B2 p).gen} := by
      norm_num only [show (2 : ℤ) ^ 2 = 4 by norm_num]
      exact H4'
    exact mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt
      (B := B2 p) (p := (2 : ℤ)) (n := 2)
      (Nat.prime_iff_prime_int.1 (by norm_num : Nat.Prime 2))
      (by simpa [B2_gen] using root_shift_integral p) hz h2
      (by simpa [B2_gen, minpoly_root_shift_int] using G_eisenstein p hpmod)
  simpa [B2_gen, adjoin_shift_eq] using H2

theorem max_order (hpmod : p % 12 = 5) :
    integralClosure ℤ (K p) = Algebra.adjoin ℤ {AdjoinRoot.root (f p)} := by
  apply le_antisymm
  · intro z hz
    exact integral_mem_adjoin p hpmod z hz
  · exact adjoin_le_integralClosure (root_integral p)

noncomputable abbrev theta : 𝓞 (K p) := ⟨AdjoinRoot.root (f p), root_integral p⟩

private theorem theta_adjoin_eq_top (hpmod : p % 12 = 5) :
    Algebra.adjoin ℤ {theta p} = ⊤ := by
  letI : IsScalarTower ℤ (𝓞 (K p)) (K p) :=
    IsScalarTower.of_algebraMap_eq (fun x => by simp)
  let e : 𝓞 (K p) →ₐ[ℤ] K p :=
    { toRingHom := algebraMap (𝓞 (K p)) (K p)
      commutes' := fun x => by simp }
  apply Algebra.eq_top_iff.mpr
  intro x
  have hx : (e x) ∈ Algebra.adjoin ℤ {AdjoinRoot.root (f p)} := by
    rw [← max_order p hpmod]
    exact x.property
  change e x ∈ Algebra.adjoin ℤ {e (theta p)} at hx
  rw [← AlgHom.map_adjoin_singleton e (theta p)] at hx
  obtain ⟨y, hy, he⟩ := (Subalgebra.mem_map).mp hx
  have hxy : x = y := RingOfIntegers.coe_injective he.symm
  exact hxy ▸ hy

private theorem theta_exponent_eq_one (hpmod : p % 12 = 5) :
    RingOfIntegers.exponent (theta p) = 1 := by
  exact RingOfIntegers.exponent_eq_one_iff.mpr (theta_adjoin_eq_top p hpmod)

private theorem minpoly_theta : minpoly ℤ (theta p) = F p := by
  rw [← RingOfIntegers.minpoly_coe]
  exact minpoly_root_int p

private theorem mod_three_factor (hpmod : p % 12 = 5) :
    (minpoly ℤ (theta p)).map (Int.castRingHom (ZMod 3)) =
      (X - C (1 : ZMod 3)) * (X + C (1 : ZMod 3)) := by
  have hp3 : p % 3 = 2 := by omega
  have hcast : (p : ZMod 3) = 2 := by
    rw [← ZMod.natCast_mod, hp3]
    norm_num
  rw [minpoly_theta]
  simp only [F, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
  change X ^ 2 + C (p : ZMod 3) = _
  rw [hcast]
  rw [show (2 : ZMod 3) = -1 by decide]
  simp only [map_neg, map_one]
  ring

set_option maxHeartbeats 1000000 in
private theorem left_factor_mem (hpmod : p % 12 = 5) :
    X - C (1 : ZMod 3) ∈ RingOfIntegers.monicFactorsMod (theta p) 3 := by
  letI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  change X - C (1 : ZMod 3) ∈
    (normalizedFactors ((minpoly ℤ (theta p)).map (Int.castRingHom (ZMod 3)))).toFinset
  rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff]
  · refine ⟨irreducible_X_sub_C _, monic_X_sub_C _, ?_⟩
    rw [mod_three_factor p hpmod]
    exact dvd_mul_right _ _
  · rw [mod_three_factor p hpmod]
    apply mul_ne_zero (X_sub_C_ne_zero _)
    convert X_sub_C_ne_zero (-1 : ZMod 3) using 1
    simp

end NT9032MaxOrder

namespace NT9032Equiv
open Polynomial NumberField Algebra

variable (p : ℕ) [Fact p.Prime]
noncomputable abbrev f : ℚ[X] := X ^ 2 + C (p : ℚ)

private theorem f_irreducible : Irreducible (f p) := by
  rw [show f p = X ^ 2 - C (-(p : ℚ)) by simp [f]]
  apply X_pow_sub_C_irreducible_of_prime (by norm_num : Nat.Prime 2)
  intro b hb
  have hp : (0 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  nlinarith [sq_nonneg b]

instance : Fact (Irreducible (f p)) := ⟨f_irreducible p⟩
noncomputable abbrev K := AdjoinRoot (f p)

private theorem root_integral : IsIntegral ℤ (AdjoinRoot.root (f p)) := by
  let F : ℤ[X] := X ^ 2 + C (p : ℤ)
  refine ⟨F, by simpa [F] using (monic_X_pow_add_C (a := (p : ℤ)) (by decide : 2 ≠ 0)), ?_⟩
  change aeval (AdjoinRoot.root (f p)) F = 0
  rw [← Polynomial.aeval_map_algebraMap (A := ℚ) (AdjoinRoot.root (f p)) F]
  simpa [F, f] using AdjoinRoot.eval₂_root (f p)

private theorem root_sq : (AdjoinRoot.root (f p) : K p) ^ 2 = -(p : K p) := by
  have h := AdjoinRoot.eval₂_root (f p)
  simp only [f, eval₂_add, eval₂_pow, eval₂_X, eval₂_C] at h
  have hcast : (AdjoinRoot.of (f p)) (p : ℚ) = (p : K p) := by simp
  rw [hcast] at h
  linear_combination h

noncomputable def rootO : 𝓞 (K p) := ⟨AdjoinRoot.root (f p), root_integral p⟩

private theorem rootO_sq : (rootO p) ^ 2 = -(p : 𝓞 (K p)) := by
  apply NumberField.RingOfIntegers.coe_injective
  simpa [rootO] using root_sq p

noncomputable def toO : ℤ√(-(p : ℤ)) →+* 𝓞 (K p) :=
  Zsqrtd.lift ⟨rootO p, by
    rw [← pow_two]
    simpa using rootO_sq p⟩

private theorem toO_injective : Function.Injective (toO p) := by
  apply Zsqrtd.lift_injective
  intro n hn
  have hp : 0 < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  nlinarith [sq_nonneg n]

theorem toO_surjective
    (hmax : integralClosure ℤ (K p) = Algebra.adjoin ℤ {AdjoinRoot.root (f p)}) :
    Function.Surjective (toO p) := by
  intro z
  have hz : (z : K p) ∈ Algebra.adjoin ℤ {AdjoinRoot.root (f p)} := by
    rw [← hmax]
    exact z.property
  have aux : ∀ x (hx : x ∈ Algebra.adjoin ℤ {AdjoinRoot.root (f p)}),
      ∀ w : 𝓞 (K p), (w : K p) = x → ∃ a, toO p a = w := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
        intro w hw
        obtain rfl := Set.mem_singleton_iff.mp hx
        refine ⟨Zsqrtd.sqrtd, ?_⟩
        apply NumberField.RingOfIntegers.coe_injective
        simpa [toO, rootO] using hw.symm
    | algebraMap n =>
        intro w hw
        refine ⟨(n : ℤ√(-(p : ℤ))), ?_⟩
        apply NumberField.RingOfIntegers.coe_injective
        simpa [toO] using hw.symm
    | add x y hx hy ihx ihy =>
        intro w hw
        let u : 𝓞 (K p) := ⟨x, (le_of_eq hmax.symm) hx⟩
        let v : 𝓞 (K p) := ⟨y, (le_of_eq hmax.symm) hy⟩
        obtain ⟨a, ha⟩ := ihx u rfl
        obtain ⟨b, hb⟩ := ihy v rfl
        have hw' : w = u + v := by
          apply NumberField.RingOfIntegers.coe_injective
          simpa [u, v] using hw
        exact ⟨a + b, by rw [map_add, ha, hb, hw']⟩
    | mul x y hx hy ihx ihy =>
        intro w hw
        let u : 𝓞 (K p) := ⟨x, (le_of_eq hmax.symm) hx⟩
        let v : 𝓞 (K p) := ⟨y, (le_of_eq hmax.symm) hy⟩
        obtain ⟨a, ha⟩ := ihx u rfl
        obtain ⟨b, hb⟩ := ihy v rfl
        have hw' : w = u * v := by
          apply NumberField.RingOfIntegers.coe_injective
          simpa [u, v] using hw
        exact ⟨a * b, by rw [map_mul, ha, hb, hw']⟩
  exact aux _ hz z rfl

noncomputable def equivO
    (hmax : integralClosure ℤ (K p) = Algebra.adjoin ℤ {AdjoinRoot.root (f p)}) :
    ℤ√(-(p : ℤ)) ≃+* 𝓞 (K p) :=
  RingEquiv.ofBijective (toO p) ⟨toO_injective p, toO_surjective p hmax⟩

end NT9032Equiv

namespace NT9032Split

variable (p : ℕ) (hp12 : p % 12 = 5)
include hp12

private theorem p_mod_three : p % 3 = 2 := by
  calc
    p % 3 = (p % 12) % 3 := (Nat.mod_mod_of_dvd p (by decide : 3 ∣ 12)).symm
    _ = 2 := by simpa [hp12]

private theorem cast_p : (p : ZMod 3) = 2 := by
  have h := p_mod_three p hp12
  calc
    (p : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod p 3).symm
    _ = 2 := by rw [h]; norm_num

noncomputable def evalPlus : ℤ√(-(p : ℤ)) →+* ZMod 3 :=
  Zsqrtd.lift ⟨1, by simpa [cast_p p hp12] using (show (1 : ZMod 3) = -2 by decide)⟩

noncomputable def evalMinus : ℤ√(-(p : ℤ)) →+* ZMod 3 :=
  Zsqrtd.lift ⟨-1, by simpa [cast_p p hp12] using (show (1 : ZMod 3) = -2 by decide)⟩

noncomputable def P : Ideal (ℤ√(-(p : ℤ))) := RingHom.ker (evalPlus p hp12)
noncomputable def Q : Ideal (ℤ√(-(p : ℤ))) := RingHom.ker (evalMinus p hp12)

private theorem plus_surjective : Function.Surjective (evalPlus p hp12) := by
  intro x
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
  exact ⟨(n : ℤ√(-(p : ℤ))), by simp [evalPlus]⟩

private theorem minus_surjective : Function.Surjective (evalMinus p hp12) := by
  intro x
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
  exact ⟨(n : ℤ√(-(p : ℤ))), by simp [evalMinus]⟩

theorem card_quot_P : Nat.card (ℤ√(-(p : ℤ)) ⧸ P p hp12) = 3 := by
  let e := RingHom.quotientKerEquivOfSurjective (plus_surjective p hp12)
  calc
    Nat.card (ℤ√(-(p : ℤ)) ⧸ P p hp12) = Nat.card (ZMod 3) :=
      Nat.card_congr e.toEquiv
    _ = 3 := by simp

theorem card_quot_Q : Nat.card (ℤ√(-(p : ℤ)) ⧸ Q p hp12) = 3 := by
  let e := RingHom.quotientKerEquivOfSurjective (minus_surjective p hp12)
  calc
    Nat.card (ℤ√(-(p : ℤ)) ⧸ Q p hp12) = Nat.card (ZMod 3) :=
      Nat.card_congr e.toEquiv
    _ = 3 := by simp

theorem P_ne_Q : P p hp12 ≠ Q p hp12 := by
  intro h
  have hm : Zsqrtd.sqrtd - 1 ∈ Q p hp12 := by
    rw [← h]
    simp [P, evalPlus]
  have : (-1 + -1 : ZMod 3) = 0 := by simpa [Q, evalMinus] using hm
  exact (by decide : (-1 + -1 : ZMod 3) ≠ 0) this

theorem P_isMaximal : (P p hp12).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (evalPlus p hp12) (plus_surjective p hp12)

theorem Q_isMaximal : (Q p hp12).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (evalMinus p hp12) (minus_surjective p hp12)

theorem P_isPrime : (P p hp12).IsPrime := RingHom.ker_isPrime (evalPlus p hp12)
theorem Q_isPrime : (Q p hp12).IsPrime := RingHom.ker_isPrime (evalMinus p hp12)

theorem P_coprime_Q : IsCoprime (P p hp12) (Q p hp12) := by
  let θ : ℤ√(-(p : ℤ)) := Zsqrtd.sqrtd
  have hp3 : (3 : ℤ√(-(p : ℤ))) ∈ P p hp12 := by
    simp [P, evalPlus]
    decide
  have hpm : θ - 1 ∈ P p hp12 := by
    simp [P, evalPlus, θ]
  have hqp : θ + 1 ∈ Q p hp12 := by
    simp [Q, evalMinus, θ]
  refine Ideal.isCoprime_iff_exists.mpr ⟨3 + (θ - 1),
    (P p hp12).add_mem hp3 hpm, -(θ + 1), (Q p hp12).neg_mem hqp, ?_⟩
  ring

theorem P_inf_Q_eq_span_three : P p hp12 ⊓ Q p hp12 =
    Ideal.span {(3 : ℤ√(-(p : ℤ)))} := by
  apply le_antisymm
  · intro x hx
    have hp : x ∈ P p hp12 := hx.1
    have hq : x ∈ Q p hp12 := hx.2
    have hplus : ((x.re : ZMod 3) + x.im) = 0 := by
      simpa [P, evalPlus] using hp
    have hminus : ((x.re : ZMod 3) + -x.im) = 0 := by
      simpa [Q, evalMinus] using hq
    have him : (x.im : ZMod 3) = 0 := by
      have h2 : (2 : ZMod 3) * x.im = 0 := by linear_combination hplus - hminus
      exact (mul_eq_zero.mp h2).resolve_left (by decide)
    have hre : (x.re : ZMod 3) = 0 := by linear_combination hplus - him
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.re 3).mp hre
    obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.im 3).mp him
    rw [Ideal.mem_span_singleton]
    refine ⟨⟨a, b⟩, ?_⟩
    apply Zsqrtd.ext <;> simp [ha, hb, mul_comm]
  · have hP3 : (3 : ℤ√(-(p : ℤ))) ∈ P p hp12 := by
      simp [P, evalPlus]
      decide
    have hQ3 : (3 : ℤ√(-(p : ℤ))) ∈ Q p hp12 := by
      simp [Q, evalMinus]
      decide
    intro x hx
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨y, rfl⟩ := hx
    constructor
    · simpa [mul_comm] using (P p hp12).mul_mem_left y hP3
    · simpa [mul_comm] using (Q p hp12).mul_mem_left y hQ3

theorem P_mul_Q_eq_span_three : P p hp12 * Q p hp12 =
    Ideal.span {(3 : ℤ√(-(p : ℤ)))} := by
  rw [Ideal.mul_eq_inf_of_isCoprime (P_coprime_Q p hp12)]
  exact P_inf_Q_eq_span_three p hp12

end NT9032Split

namespace NT9032Aux

theorem im_eq_zero_of_norm_lt_p {p : ℕ} (hp : 0 < p)
    (z : ℤ√(-(p : ℤ))) (hz : z.norm < p) : z.im = 0 := by
  rw [Zsqrtd.norm_def] at hz
  by_contra hne
  have hsq : 1 ≤ z.im * z.im := by
    have h : z.im ≤ -1 ∨ 1 ≤ z.im := by omega
    rcases h with h | h <;> nlinarith
  have hre : 0 ≤ z.re * z.re := mul_self_nonneg _
  have hp' : 0 < (p : ℤ) := by exact_mod_cast hp
  nlinarith

theorem norm_eq_sq_of_norm_lt_p {p : ℕ} (hp : 0 < p)
    (z : ℤ√(-(p : ℤ))) (hz : z.norm < p) : z.norm = z.re ^ 2 := by
  have him := im_eq_zero_of_norm_lt_p hp z hz
  simp [Zsqrtd.norm_def, him, pow_two]

theorem norm_three_pow_is_square {p k n : ℕ} (hp : 0 < p) (hk : k ≤ n)
    (hpn : 3 ^ n < p) (z : ℤ√(-(p : ℤ)))
    (hz : z.norm = (3 : ℤ) ^ k) : (3 : ℤ) ^ k = z.re ^ 2 := by
  have hlt : z.norm < p := by
    rw [hz]
    exact_mod_cast lt_of_le_of_lt (pow_le_pow_right₀ (by omega) hk) hpn
  exact hz.symm.trans (norm_eq_sq_of_norm_lt_p hp z hlt)

theorem order_gt_of_powers_ne_one {G : Type*} [Group G] [Finite G] (g : G) (n : ℕ)
    (h : ∀ k : ℕ, 0 < k → k ≤ n → g ^ k ≠ 1) : n < orderOf g := by
  by_contra hn
  have hle : orderOf g ≤ n := by omega
  have hpos : 0 < orderOf g := orderOf_pos g
  exact h (orderOf g) hpos hle (pow_orderOf_eq_one g)

theorem three_dvd_of_norm_eq_three_pow {p k n : ℕ}
    (hk : 0 < k) (hkn : k ≤ n) (hpn : 3 ^ n < p)
    (z : ℤ√(-(p : ℤ))) (hz : z.norm.natAbs = 3 ^ k) :
    (3 : ℤ√(-(p : ℤ))) ∣ z := by
  have hp : 0 < p := by
    have h3 : 0 < 3 ^ n := pow_pos (by decide : (0 : ℕ) < 3) n
    omega
  have hnorm_nonneg : 0 ≤ z.norm := by
    exact Zsqrtd.norm_nonneg (by omega : -(p : ℤ) ≤ 0) z
  have hnorm : z.norm = (3 : ℤ) ^ k := by
    calc
      z.norm = (z.norm.natAbs : ℤ) := (Int.natAbs_of_nonneg hnorm_nonneg).symm
      _ = (3 : ℤ) ^ k := by exact_mod_cast hz
  have him := im_eq_zero_of_norm_lt_p hp z (by
    rw [hnorm]
    exact_mod_cast lt_of_le_of_lt (pow_le_pow_right₀ (by omega) hkn) hpn)
  have hsquare : z.re ^ 2 = (3 : ℤ) ^ k := by
    simpa [Zsqrtd.norm_def, him, pow_two] using hnorm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h3sq : (3 : ℤ) ∣ z.re ^ 2 := by
    rw [hsquare, pow_succ]
    exact ⟨(3 : ℤ) ^ j, by ring⟩
  have h3re : (3 : ℤ) ∣ z.re :=
    (Nat.prime_iff_prime_int.1 (by norm_num : Nat.Prime 3)).dvd_of_dvd_pow h3sq
  obtain ⟨a, ha⟩ := h3re
  refine ⟨(⟨a, 0⟩ : ℤ√(-(p : ℤ))), ?_⟩
  apply Zsqrtd.ext <;> simp [ha, him, mul_comm]

end NT9032Aux

namespace NT9032Norm

noncomputable def quadEquiv (d : ℤ) : ℤ√d ≃+* QuadraticAlgebra ℤ d 0 where
  toFun z := ⟨z.re, z.im⟩
  invFun z := ⟨z.re, z.im⟩
  left_inv z := by cases z; rfl
  right_inv z := by cases z; rfl
  map_mul' x y := by
    apply QuadraticAlgebra.ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
  map_add' x y := by
    apply QuadraticAlgebra.ext <;> simp

theorem norm_quad (d : ℤ) (z : ℤ√d) :
    Algebra.norm ℤ (quadEquiv d z) = z.norm := by
  rw [Algebra.norm_apply]
  change (DistribSMul.toLinearMap ℤ (QuadraticAlgebra ℤ d 0) (quadEquiv d z)).det = z.norm
  rw [QuadraticAlgebra.det_toLinearMap_eq_norm]
  simp [QuadraticAlgebra.norm, quadEquiv, Zsqrtd.norm_def]

theorem algebra_norm_zsqrtd (d : ℤ) (z : ℤ√d) : Algebra.norm ℤ z = z.norm := by
  let e : ℤ√d ≃ₐ[ℤ] QuadraticAlgebra ℤ d 0 :=
    AlgEquiv.ofRingEquiv (f := quadEquiv d) (by
      intro x
      apply QuadraticAlgebra.ext <;> simp [quadEquiv])
  calc
    Algebra.norm ℤ z = Algebra.norm ℤ (e z) :=
      (Algebra.norm_eq_of_algEquiv e z).symm
    _ = z.norm := norm_quad d z

theorem norm_via_equiv {S : Type*} [CommRing S] [Algebra ℤ S]
    (d : ℤ) (e : ℤ√d ≃+* S)
    (he : ∀ n : ℤ, e (algebraMap ℤ (ℤ√d) n) = algebraMap ℤ S n)
    (z : ℤ√d) : Algebra.norm ℤ (e z) = z.norm := by
  let ae : ℤ√d ≃ₐ[ℤ] S := AlgEquiv.ofRingEquiv (f := e) he
  exact (Algebra.norm_eq_of_algEquiv ae z).trans (algebra_norm_zsqrtd d z)

end NT9032Norm

namespace NT9032Hgen

theorem generator_divisible_by_three
    {S : Type*} [CommRing S] [Nontrivial S] [IsDedekindDomain S]
    [Module.Free ℤ S] [Module.Finite ℤ S]
    {p n : ℕ} (hpn : 3 ^ n < p)
    (e : ℤ√(-(p : ℤ)) ≃+* S)
    (he : ∀ m : ℤ, e (algebraMap ℤ (ℤ√(-(p : ℤ))) m) = algebraMap ℤ S m)
    (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) (a : S)
    (ha : Ideal.absNorm (Ideal.span {a}) = 3 ^ k) : (3 : S) ∣ a := by
  let z : ℤ√(-(p : ℤ)) := e.symm a
  have hnorm : z.norm.natAbs = 3 ^ k := by
    have htransfer := NT9032Norm.norm_via_equiv (-(p : ℤ)) e he z
    have habs : (Algebra.norm ℤ a).natAbs = 3 ^ k := by
      simpa [Ideal.absNorm_span_singleton] using ha
    simpa [z] using (congrArg Int.natAbs htransfer.symm).trans
      (by simpa [z] using habs)
  obtain ⟨u, hu⟩ := NT9032Aux.three_dvd_of_norm_eq_three_pow hk hkn hpn z hnorm
  refine ⟨e u, ?_⟩
  have hmap := congrArg e hu
  have h3 : e (3 : ℤ√(-(p : ℤ))) = (3 : S) := by
    simpa using he 3
  simpa [z, map_mul, h3] using hmap

end NT9032Hgen

namespace NT9032Transfer

variable {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (P Q : Ideal R)

private def P' : Ideal S := P.map e
private def Q' : Ideal S := Q.map e

theorem mapped_product (h : P * Q = Ideal.span {(3 : R)}) :
    P' e P * Q' e Q = Ideal.span {(3 : S)} := by
  change (P.map e) * (Q.map e) = _
  rw [← Ideal.map_mul, h, Ideal.map_span]
  simp only [Set.image_singleton]
  rw [map_ofNat]

theorem mapped_distinct (h : P ≠ Q) : P' e P ≠ Q' e Q := by
  intro he
  apply h
  ext x
  calc
    x ∈ P ↔ e x ∈ P.map e := (Ideal.apply_mem_of_equiv_iff).symm
    _ ↔ e x ∈ Q.map e := by rw [show P.map e = Q.map e from he]
    _ ↔ x ∈ Q := Ideal.apply_mem_of_equiv_iff

theorem mapped_maximal (h : P.IsMaximal) : (P' e P).IsMaximal := by
  letI : P.IsMaximal := h
  exact Ideal.map_isMaximal_of_equiv e

theorem mapped_prime (h : Q.IsPrime) : (Q' e Q).IsPrime := by
  letI : Q.IsPrime := h
  exact Ideal.map_isPrime_of_equiv e

theorem mapped_card (h : Nat.card (R ⧸ P) = 3) :
    Nat.card (S ⧸ P' e P) = 3 := by
  have he : R ⧸ P ≃+* S ⧸ P' e P := Ideal.quotientEquiv P (P' e P) e rfl
  rw [← Nat.card_congr he.toEquiv]
  exact h

end NT9032Transfer

namespace NT9032IdealObstruction
open scoped nonZeroDivisors

private theorem order_gt_of_powers_ne_one {G : Type*} [Group G] [Finite G]
    (g : G) (n : ℕ)
    (h : ∀ k : ℕ, 0 < k → k ≤ n → g ^ k ≠ 1) : n < orderOf g := by
  by_contra hn
  have hle : orderOf g ≤ n := by omega
  exact h (orderOf g) (orderOf_pos g) hle (pow_orderOf_eq_one g)

theorem not_power_span_of_dvd_three
    {R : Type*} [CommRing R] (P Q : Ideal R)
    (hP : P.IsMaximal) (hQ : Q.IsPrime) (hne : P ≠ Q)
    (hPQ : P * Q = Ideal.span {(3 : R)})
    {k : ℕ} (hk : 0 < k) {a : R}
    (hpow : P ^ k = Ideal.span {a}) (h3a : (3 : R) ∣ a) : False := by
  have hspan : Ideal.span {a} ≤ Ideal.span {(3 : R)} := by
    exact (Ideal.span_singleton_le_iff_mem (Ideal.span {(3 : R)})).2
      (Ideal.mem_span_singleton.mpr h3a)
  have hpowQ : P ^ k ≤ Q := by
    calc
      P ^ k = Ideal.span {a} := hpow
      _ ≤ Ideal.span {(3 : R)} := hspan
      _ = P * Q := hPQ.symm
      _ ≤ Q := Ideal.mul_le_left
  letI : Q.IsPrime := hQ
  have hle : P ≤ Q := Ideal.IsPrime.le_of_pow_le hpowQ
  exact hne (hP.eq_of_le hQ.ne_top hle)

theorem class_order_gt_of_generator_divisibility
    {R : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R]
    [CharZero R] [Finite (ClassGroup R)]
    (P Q : Ideal R) (hP : P.IsMaximal) (hQ : Q.IsPrime)
    (hne : P ≠ Q) (hPQ : P * Q = Ideal.span {(3 : R)})
    (hNorm : Ideal.absNorm P = 3) (n : ℕ)
    (hgen : ∀ (k : ℕ) (hk : 0 < k), k ≤ n → ∀ a : R,
      Ideal.absNorm (Ideal.span {a}) = 3 ^ k → (3 : R) ∣ a) :
    ∃ g : ClassGroup R, n < orderOf g := by
  have hP0 : P ≠ ⊥ := by
    intro hz
    have h3 : (3 : R) = 0 := Ideal.span_singleton_eq_bot.mp (by
      rw [hz, Ideal.bot_mul] at hPQ
      exact hPQ.symm)
    norm_num at h3
  have hPnz : P ∈ (Ideal R)⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr hP0
  let g : ClassGroup R := ClassGroup.mk0 ⟨P, hPnz⟩
  refine ⟨g, ?_⟩
  apply order_gt_of_powers_ne_one g n
  intro k hk hkn hpow
  have hPk : (⟨P, hPnz⟩ : (Ideal R)⁰) ^ k =
      ⟨P ^ k, (pow_mem hPnz k)⟩ := rfl
  have hprinc : (P ^ k).IsPrincipal := by
    apply (ClassGroup.mk0_eq_one_iff (pow_mem hPnz k)).mp
    simpa only [g, ← map_pow, hPk] using hpow
  letI : (P ^ k).IsPrincipal := hprinc
  let a : R := Submodule.IsPrincipal.generator (P ^ k)
  have ha : P ^ k = Ideal.span {a} :=
    (Submodule.IsPrincipal.span_singleton_generator (P ^ k)).symm
  have hnorm : Ideal.absNorm (Ideal.span {a}) = 3 ^ k := by
    rw [← ha]
    simpa [hNorm] using (map_pow Ideal.absNorm P k)
  exact not_power_span_of_dvd_three P Q hP hQ hne hPQ hk ha
    (hgen k hk hkn a hnorm)

end NT9032IdealObstruction

namespace NT9032Assembly
open Polynomial NumberField

variable {p : ℕ} [Fact p.Prime]

private noncomputable def e (hp : p % 12 = 5) :
    ℤ√(-(p : ℤ)) ≃+* 𝓞 (NT9032MaxOrder.K p) :=
  NT9032Equiv.equivO p (NT9032MaxOrder.max_order p hp)

private noncomputable def P (hp : p % 12 = 5) : Ideal (𝓞 (NT9032MaxOrder.K p)) :=
  (NT9032Split.P p hp).map (e hp)

private noncomputable def Q (hp : p % 12 = 5) : Ideal (𝓞 (NT9032MaxOrder.K p)) :=
  (NT9032Split.Q p hp).map (e hp)

private theorem split_product (hp : p % 12 = 5) :
    P hp * Q hp = Ideal.span {(3 : 𝓞 (NT9032MaxOrder.K p))} := by
  exact NT9032Transfer.mapped_product (e hp) (NT9032Split.P p hp)
    (NT9032Split.Q p hp) (NT9032Split.P_mul_Q_eq_span_three p hp)

private theorem split_distinct (hp : p % 12 = 5) : P hp ≠ Q hp := by
  exact NT9032Transfer.mapped_distinct (e hp) (NT9032Split.P p hp)
    (NT9032Split.Q p hp) (NT9032Split.P_ne_Q p hp)

private theorem P_maximal (hp : p % 12 = 5) : (P hp).IsMaximal := by
  exact NT9032Transfer.mapped_maximal (e hp) (NT9032Split.P p hp)
    (NT9032Split.P_isMaximal p hp)

private theorem Q_prime (hp : p % 12 = 5) : (Q hp).IsPrime := by
  exact NT9032Transfer.mapped_prime (e hp) (NT9032Split.Q p hp)
    (NT9032Split.Q_isPrime p hp)

private theorem P_norm (hp : p % 12 = 5) : Ideal.absNorm (P hp) = 3 := by
  change Nat.card (𝓞 (NT9032MaxOrder.K p) ⧸ P hp) = 3
  exact NT9032Transfer.mapped_card (e hp) (NT9032Split.P p hp)
    (NT9032Split.card_quot_P p hp)

theorem exact_of_hgen (hp : p % 12 = 5) {n : ℕ}
    (hgen : ∀ (k : ℕ), 0 < k → k ≤ n → ∀ a : 𝓞 (NT9032MaxOrder.K p),
      Ideal.absNorm (Ideal.span {a}) = 3 ^ k →
        (3 : 𝓞 (NT9032MaxOrder.K p)) ∣ a) :
    ∃ g : ClassGroup (𝓞 (NT9032MaxOrder.K p)), n < orderOf g := by
  exact NT9032IdealObstruction.class_order_gt_of_generator_divisibility
    (P hp) (Q hp) (P_maximal hp) (Q_prime hp) (split_distinct hp)
    (split_product hp) (P_norm hp) n hgen

theorem algNTex_6_5_24 (hp : p % 12 = 5) {n : ℕ} (hpn : 3 ^ n < p) :
    ∃ g : ClassGroup (𝓞 (NT9032MaxOrder.K p)), n < orderOf g := by
  apply exact_of_hgen hp
  intro k hk hkn a ha
  exact NT9032Hgen.generator_divisible_by_three hpn (e hp)
    (by intro m; simp) k hk hkn a ha

end NT9032Assembly

namespace AlgNTex_6_5_24

open NumberField Polynomial

variable {p : ℕ} [Fact p.Prime]

instance : Fact (Irreducible (X ^ 2 + C (p : ℚ))) where
  out := by
    rw [show (X : ℚ[X]) ^ 2 + C (p : ℚ) = X ^ 2 - C (-(p : ℚ)) by simp]
    apply X_pow_sub_C_irreducible_of_prime (by norm_num : Nat.Prime 2)
    intro b hb
    have hp : (0 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    nlinarith [sq_nonneg b]

/-- Corrected version of Murty and Esmonde, Exercise 6.5.24. -/
theorem algNTex_6_5_24 (hp : p % 12 = 5) {n : ℕ} (hpn : 3 ^ n < p) :
    ∃ g : ClassGroup <| 𝓞 <| AdjoinRoot <| X ^ 2 + C (p : ℚ), n < orderOf g :=
  NT9032Assembly.algNTex_6_5_24 hp hpn

end AlgNTex_6_5_24

