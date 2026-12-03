import Mathlib

/-
Proof of NT-9028. The integral-basis argument follows the earlier NT-9027
quadratic-basis development; the norm and split-ideal arguments adapt NT-9032.
All auxiliary results are kept here for this standalone solution.
-/

namespace NT9028CoordinateArithmetic
lemma mod4_coordinates (a c d : ZMod 4) (hd : d=1 ∨ d=2)
    (h : a^2+d*c^2=0) :
    ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) a = 0 ∧
    ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) c = 0 := by
  rcases hd with rfl | rfl <;> fin_cases a <;> fin_cases c <;>
    (first | decide | (exfalso; exact absurd h (by decide)))
lemma integral_coordinates_of_trace_norm (k : ℤ) (hk : 0 < k) (hsq : Squarefree k)
    (hmod : k % 4 = 1 ∨ k % 4 = 2) (a b : ℚ)
    (htr : ∃ A : ℤ, (A : ℚ)=2*a)
    (htrtheta : ∃ B : ℤ, (B : ℚ)=2*k*b)
    (hnorm : ∃ N : ℤ, (N : ℚ)=a^2+k*b^2) :
    ∃ u v : ℤ, a=u ∧ b=v := by
  obtain ⟨A,hA⟩ := htr
  obtain ⟨B,hB⟩ := htrtheta
  obtain ⟨N,hN⟩ := hnorm
  have he : 4*k*N=k*A^2+B^2 := by
    have hh : (4:ℚ)*k*N=k*A^2+B^2 := by rw [hN,hA,hB]; ring
    exact_mod_cast hh
  have hkB : k ∣ B := by
    apply (hsq.dvd_pow_iff_dvd (by decide : 2≠0)).mp
    exact ⟨4*N-A^2, by nlinarith⟩
  obtain ⟨C,hC⟩ := hkB
  have he4 : 4*N=A^2+k*C^2 := by
    rw [hC] at he
    have hh : k*(4*N-(A^2+k*C^2))=0 := by nlinarith
    have hz := (mul_eq_zero.mp hh).resolve_left (by omega)
    linarith
  have hd : (k:ZMod 4)=1 ∨ (k:ZMod 4)=2 := by
    have hh : ((k%4 : ℤ):ZMod 4)=(k:ZMod 4) := by
      exact ZMod.intCast_mod k 4
    rcases hmod with h | h
    · left; rw [h] at hh; exact hh.symm
    · right; rw [h] at hh; exact hh.symm
  have hz : (4:ZMod 4)*(N:ZMod 4)=(A:ZMod 4)^2+(k:ZMod 4)*(C:ZMod 4)^2 := by
    simpa only [map_mul,map_add,map_pow,map_ofNat] using congrArg (Int.castRingHom (ZMod 4)) he4
  have hm : (A:ZMod 4)^2+(k:ZMod 4)*(C:ZMod 4)^2=0 := by
    simpa only [show (4:ZMod 4)=0 from rfl,zero_mul] using hz.symm
  have hev := mod4_coordinates (A:ZMod 4) (C:ZMod 4) (k:ZMod 4) hd hm
  have hAe : (2:ℤ) ∣ A := (ZMod.intCast_zmod_eq_zero_iff_dvd A 2).mp (by simpa using hev.1)
  have hCe : (2:ℤ) ∣ C := (ZMod.intCast_zmod_eq_zero_iff_dvd C 2).mp (by simpa using hev.2)
  obtain ⟨u,hu⟩ := hAe
  obtain ⟨v,hv⟩ := hCe
  refine ⟨u,v,?_,?_⟩
  · rw [hu] at hA
    push_cast at hA
    linarith
  · have hkp : (0:ℚ)<k := by exact_mod_cast hk
    rw [hC,hv] at hB
    push_cast at hB
    nlinarith
end NT9028CoordinateArithmetic

set_option backward.isDefEq.respectTransparency false
namespace NT9028QuadraticBasis
variable (k : ℕ) [NeZero k]
open Polynomial Module NumberField
noncomputable abbrev f : ℚ[X] := X^2+C (k : ℚ)
instance : Fact (Irreducible (f k)) := ⟨by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have hd : (f k).natDegree = 2 := by
      rw [f, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by norm_num)]; simp
    simp [hd]
  · intro x hx
    simp [f, Polynomial.IsRoot.def] at hx
    have hk : (0:ℚ)<k := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne k))
    nlinarith [sq_nonneg x]⟩
noncomputable abbrev K := AdjoinRoot (f k)
noncomputable abbrev θ : (K k) := AdjoinRoot.root (f k)
lemma f_monic : (f k).Monic := by unfold f; monicity <;> norm_num
lemma f_degree : (f k).natDegree = 2 := by unfold f; compute_degree <;> norm_num
lemma root_relation : (θ k)^2+(k : (K k))=0 := by
  simpa [f] using AdjoinRoot.eval₂_root (f k)
lemma theta_integral : IsIntegral ℤ (θ k) := by
  refine ⟨X^2+C (k : ℤ), ?_, ?_⟩
  · monicity <;> norm_num
  · simpa using (root_relation k)
noncomputable abbrev pb : PowerBasis ℚ (K k) where
  gen := (θ k)
  dim := 2
  basis := (AdjoinRoot.powerBasis (f_monic k).ne_zero).basis.reindex (finCongr (f_degree k))
  basis_eq_pow i := by
    rw [Basis.reindex_apply, (AdjoinRoot.powerBasis (f_monic k).ne_zero).basis_eq_pow]
    rfl
lemma pb_minpoly : (pb k).minpolyGen = (f k) := by
  rw [PowerBasis.minpolyGen_eq]
  exact AdjoinRoot.minpoly_powerBasis_gen_of_monic (f_monic k)
lemma theta_matrix : Algebra.leftMulMatrix (pb k).basis (θ k) =
    !![0,-(k : ℚ);1,0] := by
  change Algebra.leftMulMatrix (pb k).basis (pb k).gen = _
  rw [PowerBasis.leftMulMatrix, (pb_minpoly k)]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [f, pb, Polynomial.coeff_X]
lemma trace_theta_pow (n : ℕ) : Algebra.trace ℚ (K k) ((θ k)^n) =
    Matrix.trace ((!![0,-(k : ℚ);1,0] : Matrix (Fin 2) (Fin 2) ℚ)^n) := by
  rw [Algebra.trace_eq_matrix_trace (pb k).basis, map_pow, (theta_matrix k)]
lemma trace_values : Algebra.trace ℚ (K k) 1 = 2 ∧ Algebra.trace ℚ (K k) (θ k) = 0 ∧
    Algebra.trace ℚ (K k) ((θ k)^2) = -2*(k : ℚ) := by
  have h0 := (trace_theta_pow k) 0
  have h1 := (trace_theta_pow k) 1
  have h2 := (trace_theta_pow k) 2
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_succ, pow_succ,
    Matrix.mul_apply, Matrix.one_apply] at h0 h1 h2
  refine ⟨h0,h1,?_⟩
  rw [show (θ k)^2=(θ k)*(θ k) from pow_two _,h2]
  ring

lemma representation (x : (K k)) : ∃ a b : ℚ, x = a • (1 : (K k)) + b • (θ k) := by
  refine ⟨(pb k).basis.repr x 0, (pb k).basis.repr x 1, ?_⟩
  have h := (pb k).basis.sum_repr x
  simpa [Fin.sum_univ_two, (pb k).basis_eq_pow, pb] using h.symm
lemma trace_form (a b : ℚ) : Algebra.trace ℚ (K k) (a • (1:(K k)) + b • (θ k)) = 2*a := by
  obtain ⟨h0,h1,h2⟩ := (trace_values k)
  rw [map_add, map_smul, map_smul, h0,h1]
  simp; ring
lemma norm_form (a b : ℚ) : Algebra.norm ℚ (a • (1:(K k))+b • (θ k)) = a^2+(k : ℚ)*b^2 := by
  rw [Algebra.norm_eq_matrix_det (pb k).basis, map_add, map_smul, map_smul, map_one, (theta_matrix k)]
  change Matrix.det (a • (1 : Matrix (Fin 2) (Fin 2) ℚ)+b • !![0,-(k : ℚ);1,0]) = _
  simp [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
  ring
lemma trace_mul_theta (a b : ℚ) :
    Algebra.trace ℚ (K k) ((a • (1:(K k))+b • (θ k))*(θ k)) = -2*(k : ℚ)*b := by
  obtain ⟨h0,h1,h2⟩ := (trace_values k)
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, ← pow_two,
    map_add, map_smul, map_smul, h1,h2]
  simp; ring


lemma integral_coordinates (hsq : Squarefree k) (hmod : k%4=1 ∨ k%4=2)
    (x : K k) (hx : IsIntegral ℤ x) :
    ∃ a b : ℤ, x = (a : K k) + (b : K k)*(θ k) := by
  obtain ⟨a,b,rfl⟩ := representation k x
  obtain ⟨A,hA⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) hx)
  obtain ⟨B,hB⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_trace (L := ℚ) (hx.mul (theta_integral k)))
  obtain ⟨N,hN⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hx)
  rw [trace_form] at hA
  rw [trace_mul_theta] at hB
  rw [norm_form] at hN
  change (A : ℚ) = 2*a at hA
  change (B : ℚ) = -2*(k:ℚ)*b at hB
  change (N : ℚ) = a^2+(k:ℚ)*b^2 at hN
  have hkpos : (0:ℤ)<k := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne k))
  have hsqi : Squarefree (k : ℤ) := Int.squarefree_natCast.mpr hsq
  have hmodi : (k:ℤ)%4=1 ∨ (k:ℤ)%4=2 := by exact_mod_cast hmod
  obtain ⟨u,v,hu,hv⟩ := NT9028CoordinateArithmetic.integral_coordinates_of_trace_norm
    (k:ℤ) hkpos hsqi hmodi a b ⟨A,hA⟩ ⟨-B,by push_cast; linarith⟩ ⟨N,by simpa using hN⟩
  refine ⟨u,v,?_⟩
  rw [hu,hv]
  simp [Algebra.smul_def]
noncomputable def intVectors : Fin 2 → 𝓞 (K k) := ![1, ⟨θ k,theta_integral k⟩]
lemma intVectors_basis (hsq : Squarefree k) (hmod : k%4=1 ∨ k%4=2) :
    Function.Bijective (Finsupp.linearCombination ℤ (intVectors k)) := by
  constructor
  · change LinearIndependent ℤ (intVectors k)
    apply LinearIndependent.of_comp ((algebraMap (𝓞 (K k)) (K k)).toIntLinearMap)
    have hi := (pb k).basis.linearIndependent.restrict_scalars' ℤ
    convert hi using 1
    ext i
    fin_cases i <;> simp [intVectors, (pb k).basis_eq_pow, pb]
  · intro x
    obtain ⟨a,b,h⟩ := integral_coordinates k hsq hmod (x : K k) x.property
    refine ⟨Finsupp.single 0 a + Finsupp.single 1 b, ?_⟩
    apply Subtype.ext
    change (((Finsupp.linearCombination ℤ (intVectors k))
      (Finsupp.single 0 a + Finsupp.single 1 b) : 𝓞 (K k)) : K k) = (x : K k)
    rw [map_add,Finsupp.linearCombination_single,Finsupp.linearCombination_single]
    change (algebraMap (𝓞 (K k)) (K k)) (a • intVectors k 0 + b • intVectors k 1) = (x : K k)
    rw [map_add,map_zsmul,map_zsmul]
    simpa [intVectors,zsmul_eq_mul] using h.symm

end NT9028QuadraticBasis


namespace NT9028Equiv

open NumberField Polynomial

variable (d : ℕ) [NeZero d]

noncomputable abbrev K := NT9028QuadraticBasis.K d
noncomputable abbrev θ := NT9028QuadraticBasis.θ d

noncomputable def rootO : 𝓞 (K d) := ⟨θ d, NT9028QuadraticBasis.theta_integral d⟩

private theorem rootO_sq : (rootO d) ^ 2 = -(d : 𝓞 (K d)) := by
  apply NumberField.RingOfIntegers.coe_injective
  have h := NT9028QuadraticBasis.root_relation d
  change (θ d) ^ 2 + (d : K d) = 0 at h
  simpa [rootO] using eq_neg_of_add_eq_zero_left h

noncomputable def toO : ℤ√(-(d : ℤ)) →+* 𝓞 (K d) :=
  Zsqrtd.lift ⟨rootO d, by
    rw [← pow_two]
    simpa using rootO_sq d⟩

private theorem toO_injective : Function.Injective (toO d) := by
  apply Zsqrtd.lift_injective
  intro n hn
  have hd : 0 < (d : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  nlinarith [sq_nonneg n]

theorem toO_surjective (hsq : Squarefree d) (hmod : d % 4 = 1 ∨ d % 4 = 2) :
    Function.Surjective (toO d) := by
  intro z
  obtain ⟨a,b,h⟩ := NT9028QuadraticBasis.integral_coordinates d hsq hmod
    (z : K d) z.property
  refine ⟨⟨a,b⟩, ?_⟩
  apply NumberField.RingOfIntegers.coe_injective
  change (a : K d) + (b : K d) * θ d = (z : K d)
  exact h.symm

noncomputable def equivO (hsq : Squarefree d) (hmod : d % 4 = 1 ∨ d % 4 = 2) :
    ℤ√(-(d : ℤ)) ≃+* 𝓞 (K d) :=
  RingEquiv.ofBijective (toO d) ⟨toO_injective d, toO_surjective d hsq hmod⟩

end NT9028Equiv


namespace NT9028Arithmetic

theorem three_not_dvd_x (d g : ℕ) (x : ℤ) (hg_odd : Odd g) (hg_gt1 : 1 < g)
    (hd_eq : (d : ℤ) = 3 ^ g - x ^ 2) (hd_sqfree : Squarefree d) :
    ¬ (3 : ℤ) ∣ x := by
  intro hx
  have hg3 : 3 ≤ g := by
    rcases hg_odd with ⟨k, hk⟩
    omega
  have h9g : (9 : ℤ) ∣ 3 ^ g := by
    have hpow : (3 : ℤ) ^ 2 ∣ 3 ^ g := pow_dvd_pow 3 (by omega : 2 ≤ g)
    simpa using hpow
  have h9x : (9 : ℤ) ∣ x ^ 2 := by
    obtain ⟨y, rfl⟩ := hx
    refine ⟨y ^ 2, ?_⟩
    ring
  have h9d : (9 : ℤ) ∣ d := by
    rw [hd_eq]
    exact dvd_sub h9g h9x
  have h9dn : 9 ∣ d := by exact_mod_cast h9d
  exact (Nat.squarefree_iff_prime_squarefree.mp hd_sqfree 3 (by norm_num))
    (by simpa using h9dn)

theorem d_mod_four (d g : ℕ) (x : ℤ) (hg_odd : Odd g) (hx_odd : Odd x)
    (hd_eq : (d : ℤ) = 3 ^ g - x ^ 2) : d % 4 = 2 := by
  have h3 : (3 : ℤ) ^ g % 4 = 3 := by
    obtain ⟨n, rfl⟩ := hg_odd
    rw [pow_add, pow_mul]
    have h9 : ∀ n : ℕ, (9 : ℤ) ^ n % 4 = 1 := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ih =>
        rw [pow_succ, Int.mul_emod, ih]
        norm_num
    change ((9 : ℤ) ^ n * 3) % 4 = 3
    rw [Int.mul_emod, h9]
    norm_num
  have hx : x ^ 2 % 4 = 1 := Int.sq_mod_four_eq_one_of_odd hx_odd
  have hi : (d : ℤ) % 4 = 2 := by
    rw [hd_eq, Int.sub_emod, h3, hx]
    decide
  exact_mod_cast hi

end NT9028Arithmetic


namespace NT9028Split

variable (d g : ℕ) (x : ℤ) (hgpos : 0 < g)
  (hd_eq : (d : ℤ) = 3 ^ g - x ^ 2)

noncomputable def evalPlus : ℤ√(-(d : ℤ)) →+* ZMod 3 :=
  Zsqrtd.lift ⟨(x : ZMod 3), by
    have h : (x : ZMod 3)^2 = ((-(d : ℤ)) : ZMod 3) := by
      have he := congrArg (Int.castRingHom (ZMod 3)) hd_eq
      change ((d : ℤ) : ZMod 3) = ((3 ^ g - x ^ 2 : ℤ) : ZMod 3) at he
      have h3 : ((3 : ℤ) : ZMod 3) = 0 := by decide
      have he' : (d : ZMod 3) = -(x : ZMod 3)^2 := by
        simpa [Int.cast_sub, Int.cast_pow, h3, show (3 : ZMod 3) = 0 by decide,
          hgpos.ne'] using he
      simpa only [Int.cast_neg, Int.cast_natCast] using
        (show (x : ZMod 3)^2 = -(d : ZMod 3) by linear_combination he')
    simpa only [Int.cast_neg, pow_two] using h⟩

noncomputable def evalMinus : ℤ√(-(d : ℤ)) →+* ZMod 3 :=
  Zsqrtd.lift ⟨-(x : ZMod 3), by
    have h : (x : ZMod 3)^2 = ((-(d : ℤ)) : ZMod 3) := by
      have he := congrArg (Int.castRingHom (ZMod 3)) hd_eq
      change ((d : ℤ) : ZMod 3) = ((3 ^ g - x ^ 2 : ℤ) : ZMod 3) at he
      have h3 : ((3 : ℤ) : ZMod 3) = 0 := by decide
      have he' : (d : ZMod 3) = -(x : ZMod 3)^2 := by
        simpa [Int.cast_sub, Int.cast_pow, h3, show (3 : ZMod 3) = 0 by decide,
          hgpos.ne'] using he
      simpa only [Int.cast_neg, Int.cast_natCast] using
        (show (x : ZMod 3)^2 = -(d : ZMod 3) by linear_combination he')
    simpa only [Int.cast_neg, neg_mul_neg, pow_two] using h⟩

noncomputable def P : Ideal (ℤ√(-(d : ℤ))) :=
  RingHom.ker (evalPlus d g x hgpos hd_eq)

noncomputable def Q : Ideal (ℤ√(-(d : ℤ))) :=
  RingHom.ker (evalMinus d g x hgpos hd_eq)

theorem plus_surjective : Function.Surjective (evalPlus d g x hgpos hd_eq) := by
  intro y
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective y
  exact ⟨(n : ℤ√(-(d : ℤ))), by simp [evalPlus]⟩

theorem minus_surjective : Function.Surjective (evalMinus d g x hgpos hd_eq) := by
  intro y
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective y
  exact ⟨(n : ℤ√(-(d : ℤ))), by simp [evalMinus]⟩

theorem card_quot_P : Nat.card (ℤ√(-(d : ℤ)) ⧸ P d g x hgpos hd_eq) = 3 := by
  let e := RingHom.quotientKerEquivOfSurjective
    (plus_surjective d g x hgpos hd_eq)
  calc
    Nat.card (ℤ√(-(d : ℤ)) ⧸ P d g x hgpos hd_eq) = Nat.card (ZMod 3) :=
      Nat.card_congr e.toEquiv
    _ = 3 := by simp

theorem P_isMaximal : (P d g x hgpos hd_eq).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (evalPlus d g x hgpos hd_eq)
    (plus_surjective d g x hgpos hd_eq)

theorem Q_isMaximal : (Q d g x hgpos hd_eq).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (evalMinus d g x hgpos hd_eq)
    (minus_surjective d g x hgpos hd_eq)

theorem P_ne_Q (hx3 : ¬ (3 : ℤ) ∣ x) :
    P d g x hgpos hd_eq ≠ Q d g x hgpos hd_eq := by
  intro h
  have hm : Zsqrtd.sqrtd - (x : ℤ√(-(d : ℤ))) ∈ P d g x hgpos hd_eq := by
    simp [P, evalPlus]
  rw [h] at hm
  have hz : (x : ZMod 3) = 0 := by
    have h2 : (2 : ZMod 3) * (x : ZMod 3) = 0 := by
      have hh : -(x : ZMod 3) + -x = 0 := by
        simpa [Q, evalMinus] using hm
      linear_combination -hh
    exact (mul_eq_zero.mp h2).resolve_left (by decide)
  exact hx3 ((ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp hz)

theorem P_coprime_Q (hx3 : ¬ (3 : ℤ) ∣ x) :
    IsCoprime (P d g x hgpos hd_eq) (Q d g x hgpos hd_eq) := by
  apply Ideal.isCoprime_iff_codisjoint.mpr
  exact codisjoint_iff.mpr ((P_isMaximal d g x hgpos hd_eq).coprime_of_ne
    (Q_isMaximal d g x hgpos hd_eq) (P_ne_Q d g x hgpos hd_eq hx3))

theorem P_inf_Q_eq_span_three (hx3 : ¬ (3 : ℤ) ∣ x) :
    P d g x hgpos hd_eq ⊓ Q d g x hgpos hd_eq =
      Ideal.span {(3 : ℤ√(-(d : ℤ)))} := by
  have hxz : (x : ZMod 3) ≠ 0 := by
    intro h
    exact hx3 ((ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp h)
  apply le_antisymm
  · intro y hy
    have hp : y ∈ P d g x hgpos hd_eq := hy.1
    have hq : y ∈ Q d g x hgpos hd_eq := hy.2
    have hplus : (y.re : ZMod 3) + y.im * x = 0 := by
      simpa [P, evalPlus, mul_comm] using hp
    have hminus : (y.re : ZMod 3) + y.im * (-x) = 0 := by
      simpa [Q, evalMinus, mul_comm] using hq
    have him : (y.im : ZMod 3) = 0 := by
      have h2 : ((2 : ZMod 3) * (x : ZMod 3)) * y.im = 0 := by
        linear_combination hplus - hminus
      exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by decide) hxz)
    have hre : (y.re : ZMod 3) = 0 := by linear_combination hplus - him * x
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y.re 3).mp hre
    obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y.im 3).mp him
    rw [Ideal.mem_span_singleton]
    refine ⟨⟨a, b⟩, ?_⟩
    apply Zsqrtd.ext <;> simp [ha, hb, mul_comm]
  · have hP3 : (3 : ℤ√(-(d : ℤ))) ∈ P d g x hgpos hd_eq := by
      simp [P, evalPlus]
      decide
    have hQ3 : (3 : ℤ√(-(d : ℤ))) ∈ Q d g x hgpos hd_eq := by
      simp [Q, evalMinus]
      decide
    intro y hy
    rw [Ideal.mem_span_singleton] at hy
    obtain ⟨z, rfl⟩ := hy
    constructor
    · simpa [mul_comm] using (P d g x hgpos hd_eq).mul_mem_left z hP3
    · simpa [mul_comm] using (Q d g x hgpos hd_eq).mul_mem_left z hQ3

theorem P_mul_Q_eq_span_three (hx3 : ¬ (3 : ℤ) ∣ x) :
    P d g x hgpos hd_eq * Q d g x hgpos hd_eq =
      Ideal.span {(3 : ℤ√(-(d : ℤ)))} := by
  rw [Ideal.mul_eq_inf_of_isCoprime (P_coprime_Q d g x hgpos hd_eq hx3)]
  exact P_inf_Q_eq_span_three d g x hgpos hd_eq hx3

def A : ℤ√(-(d : ℤ)) := (x : ℤ√(-(d : ℤ))) - Zsqrtd.sqrtd
def B : ℤ√(-(d : ℤ)) := (x : ℤ√(-(d : ℤ))) + Zsqrtd.sqrtd

include hd_eq in
theorem A_mul_B : A d x * B d x = (3 : ℤ√(-(d : ℤ))) ^ g := by
  have he : (d : ℤ√(-(d : ℤ))) = (3 : ℤ√(-(d : ℤ))) ^ g -
      (x : ℤ√(-(d : ℤ))) ^ 2 := by
    exact_mod_cast hd_eq
  have hs : (Zsqrtd.sqrtd : ℤ√(-(d : ℤ))) ^ 2 = -(d : ℤ√(-(d : ℤ))) := by
    rw [pow_two, Zsqrtd.dmuld]
    norm_cast
  unfold A B
  calc
    _ = (x : ℤ√(-(d : ℤ))) ^ 2 - (Zsqrtd.sqrtd : ℤ√(-(d : ℤ))) ^ 2 := by ring
    _ = (x : ℤ√(-(d : ℤ))) ^ 2 + d := by rw [hs]; ring
    _ = (3 : ℤ√(-(d : ℤ))) ^ g := by linear_combination he

include hd_eq in
theorem span_A_mul_span_B :
    Ideal.span {A d x} * Ideal.span {B d x} =
      (Ideal.span {(3 : ℤ√(-(d : ℤ)))}) ^ g := by
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_pow,
    A_mul_B d g x hd_eq]

theorem A_mem_P : A d x ∈ P d g x hgpos hd_eq := by
  simp [A, P, evalPlus]

theorem B_mem_Q : B d x ∈ Q d g x hgpos hd_eq := by
  simp [B, Q, evalMinus]

theorem B_not_mem_P (hx3 : ¬ (3 : ℤ) ∣ x) :
    B d x ∉ P d g x hgpos hd_eq := by
  intro h
  have h2 : (2 : ZMod 3) * (x : ZMod 3) = 0 := by
    simpa [B, P, evalPlus, two_mul] using h
  have hxz : (x : ZMod 3) = 0 :=
    (mul_eq_zero.mp h2).resolve_left (by decide)
  exact hx3 ((ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp hxz)

theorem P_coprime_span_B (hx3 : ¬ (3 : ℤ) ∣ x) :
    IsCoprime (P d g x hgpos hd_eq) (Ideal.span {B d x}) := by
  apply Ideal.isCoprime_iff_sup_eq.mpr
  by_contra htop
  have he : P d g x hgpos hd_eq =
      P d g x hgpos hd_eq ⊔ Ideal.span {B d x} :=
    (P_isMaximal d g x hgpos hd_eq).eq_of_le htop le_sup_left
  have hb : B d x ∈ P d g x hgpos hd_eq ⊔ Ideal.span {B d x} :=
    (le_sup_right : Ideal.span {B d x} ≤
      P d g x hgpos hd_eq ⊔ Ideal.span {B d x})
      (Ideal.subset_span (Set.mem_singleton _))
  exact B_not_mem_P d g x hgpos hd_eq hx3 (he.symm ▸ hb)

theorem A_not_mem_Q (hx3 : ¬ (3 : ℤ) ∣ x) :
    A d x ∉ Q d g x hgpos hd_eq := by
  intro h
  have h2 : (2 : ZMod 3) * (x : ZMod 3) = 0 := by
    have hh : (x : ZMod 3) - -x = 0 := by
      simpa [A, Q, evalMinus] using h
    linear_combination hh
  have hxz : (x : ZMod 3) = 0 :=
    (mul_eq_zero.mp h2).resolve_left (by decide)
  exact hx3 ((ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp hxz)

theorem Q_coprime_span_A (hx3 : ¬ (3 : ℤ) ∣ x) :
    IsCoprime (Q d g x hgpos hd_eq) (Ideal.span {A d x}) := by
  apply Ideal.isCoprime_iff_sup_eq.mpr
  by_contra htop
  have he : Q d g x hgpos hd_eq =
      Q d g x hgpos hd_eq ⊔ Ideal.span {A d x} :=
    (Q_isMaximal d g x hgpos hd_eq).eq_of_le htop le_sup_left
  have ha : A d x ∈ Q d g x hgpos hd_eq ⊔ Ideal.span {A d x} :=
    (le_sup_right : Ideal.span {A d x} ≤
      Q d g x hgpos hd_eq ⊔ Ideal.span {A d x})
      (Ideal.subset_span (Set.mem_singleton _))
  exact A_not_mem_Q d g x hgpos hd_eq hx3 (he.symm ▸ ha)

theorem P_power_le_span_A (hx3 : ¬ (3 : ℤ) ∣ x) :
    (P d g x hgpos hd_eq) ^ g ≤ Ideal.span {A d x} := by
  have hprod : Ideal.span {A d x} * Ideal.span {B d x} =
      (P d g x hgpos hd_eq) ^ g * (Q d g x hgpos hd_eq) ^ g := by
    rw [span_A_mul_span_B d g x hd_eq,
      ← P_mul_Q_eq_span_three d g x hgpos hd_eq hx3, mul_pow]
  have hdiv : Ideal.span {A d x} ∣ (P d g x hgpos hd_eq) ^ g *
      (Q d g x hgpos hd_eq) ^ g := by
    rw [← hprod]
    exact dvd_mul_right _ _
  have hc : IsCoprime (Ideal.span {A d x})
      ((Q d g x hgpos hd_eq) ^ g) :=
    (Q_coprime_span_A d g x hgpos hd_eq hx3).symm.pow_right
  obtain ⟨J, hJ⟩ := hc.dvd_of_dvd_mul_right hdiv
  rw [hJ]
  exact Ideal.mul_le_right (I := Ideal.span {A d x}) (J := J)

theorem Q_power_le_span_B (hx3 : ¬ (3 : ℤ) ∣ x) :
    (Q d g x hgpos hd_eq) ^ g ≤ Ideal.span {B d x} := by
  have hprod : Ideal.span {A d x} * Ideal.span {B d x} =
      (P d g x hgpos hd_eq) ^ g * (Q d g x hgpos hd_eq) ^ g := by
    rw [span_A_mul_span_B d g x hd_eq,
      ← P_mul_Q_eq_span_three d g x hgpos hd_eq hx3, mul_pow]
  have hdiv : Ideal.span {B d x} ∣ (P d g x hgpos hd_eq) ^ g *
      (Q d g x hgpos hd_eq) ^ g := by
    rw [← hprod]
    exact dvd_mul_left _ _
  have hc : IsCoprime (Ideal.span {B d x})
      ((P d g x hgpos hd_eq) ^ g) :=
    (P_coprime_span_B d g x hgpos hd_eq hx3).symm.pow_right
  obtain ⟨J, hJ⟩ := hc.dvd_of_dvd_mul_left hdiv
  rw [hJ]
  exact Ideal.mul_le_right (I := Ideal.span {B d x}) (J := J)

end NT9028Split


namespace NT9028Transfer

open NumberField

variable (d g : ℕ) [NeZero d] (x : ℤ)
  (hgpos : 0 < g) (hd_eq : (d : ℤ) = 3 ^ g - x ^ 2)
  (hsq : Squarefree d) (hmod : d % 4 = 1 ∨ d % 4 = 2)

abbrev K := NT9028Equiv.K d
noncomputable def e := NT9028Equiv.equivO d hsq hmod
noncomputable def P : Ideal (𝓞 (K d)) :=
  (NT9028Split.P d g x hgpos hd_eq).map (e d hsq hmod)
noncomputable def Q : Ideal (𝓞 (K d)) :=
  (NT9028Split.Q d g x hgpos hd_eq).map (e d hsq hmod)
noncomputable def A : 𝓞 (K d) := e d hsq hmod (NT9028Split.A d x)
noncomputable def B : 𝓞 (K d) := e d hsq hmod (NT9028Split.B d x)

theorem P_norm : Ideal.absNorm (P d g x hgpos hd_eq hsq hmod) = 3 := by
  change Nat.card (𝓞 (K d) ⧸ P d g x hgpos hd_eq hsq hmod) = 3
  have he : ℤ√(-(d : ℤ)) ⧸ NT9028Split.P d g x hgpos hd_eq ≃+*
      𝓞 (K d) ⧸ P d g x hgpos hd_eq hsq hmod :=
    Ideal.quotientEquiv _ _ (e d hsq hmod) rfl
  rw [← Nat.card_congr he.toEquiv]
  exact NT9028Split.card_quot_P d g x hgpos hd_eq

theorem P_mul_Q (hx3 : ¬ (3 : ℤ) ∣ x) :
    P d g x hgpos hd_eq hsq hmod * Q d g x hgpos hd_eq hsq hmod =
      Ideal.span {(3 : 𝓞 (K d))} := by
  unfold P Q
  rw [← Ideal.map_mul, NT9028Split.P_mul_Q_eq_span_three d g x hgpos hd_eq hx3,
    Ideal.map_span]
  simp only [Set.image_singleton]
  rw [map_ofNat]

include hd_eq in
theorem span_A_mul_span_B :
    Ideal.span {A d x hsq hmod} *
      Ideal.span {B d x hsq hmod} =
      Ideal.span {(3 : 𝓞 (K d))} ^ g := by
  rw [Ideal.span_singleton_mul_span_singleton]
  simp only [A, B, ← map_mul]
  change Ideal.span {(e d hsq hmod)
    (NT9028Split.A d x * NT9028Split.B d x)} = _
  rw [NT9028Split.A_mul_B d g x hd_eq, map_pow, map_ofNat,
    ← Ideal.span_singleton_pow]

theorem P_power_le_span_A (hx3 : ¬ (3 : ℤ) ∣ x) :
    P d g x hgpos hd_eq hsq hmod ^ g ≤
      Ideal.span {A d x hsq hmod} := by
  unfold P A
  rw [← Ideal.map_pow]
  rw [show Ideal.span {(e d hsq hmod) (NT9028Split.A d x)} =
      Ideal.map (e d hsq hmod) (Ideal.span {NT9028Split.A d x}) by
    rw [Ideal.map_span]; simp]
  exact Ideal.map_mono (NT9028Split.P_power_le_span_A d g x hgpos hd_eq hx3)

theorem Q_power_le_span_B (hx3 : ¬ (3 : ℤ) ∣ x) :
    Q d g x hgpos hd_eq hsq hmod ^ g ≤
      Ideal.span {B d x hsq hmod} := by
  unfold Q B
  rw [← Ideal.map_pow]
  rw [show Ideal.span {(e d hsq hmod) (NT9028Split.B d x)} =
      Ideal.map (e d hsq hmod) (Ideal.span {NT9028Split.B d x}) by
    rw [Ideal.map_span]; simp]
  exact Ideal.map_mono (NT9028Split.Q_power_le_span_B d g x hgpos hd_eq hx3)

theorem product_eq (hx3 : ¬ (3 : ℤ) ∣ x) :
    P d g x hgpos hd_eq hsq hmod ^ g * Q d g x hgpos hd_eq hsq hmod ^ g =
      Ideal.span {A d x hsq hmod} * Ideal.span {B d x hsq hmod} := by
  rw [← mul_pow, P_mul_Q d g x hgpos hd_eq hsq hmod hx3,
    span_A_mul_span_B d g x hd_eq hsq hmod]

private theorem eq_of_le_of_mul_eq {R : Type*} [CommRing R] [IsDedekindDomain R]
    (I J A B : Ideal R) (hI : I ≤ A) (hJ : J ≤ B)
    (hprod : I * J = A * B) (hA : A ≠ ⊥) (hB : B ≠ ⊥) : I = A := by
  obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.mpr hI
  obtain ⟨D, hD⟩ := Ideal.dvd_iff_le.mpr hJ
  have hAB : A * B ≠ ⊥ := mul_ne_zero hA hB
  have hCD : C * D = 1 := by
    apply mul_left_cancel₀ hAB
    calc
      (A * B) * (C * D) = (A * C) * (B * D) := by ac_rfl
      _ = I * J := by rw [hC, hD]
      _ = A * B := hprod
      _ = (A * B) * 1 := by simp
  have hCtop : C = ⊤ := by
    apply top_unique
    rw [← Ideal.one_eq_top, ← hCD]
    exact Ideal.mul_le_right
  rw [hC, hCtop, Ideal.mul_top]

theorem P_power_eq_span_A (hx3 : ¬ (3 : ℤ) ∣ x) :
    P d g x hgpos hd_eq hsq hmod ^ g =
      Ideal.span {A d x hsq hmod} := by
  let IA := Ideal.span {A d x hsq hmod}
  let IB := Ideal.span {B d x hsq hmod}
  have h3 : Ideal.span {(3 : 𝓞 (K d))} ≠ ⊥ := by
    intro h
    have hz : (3 : 𝓞 (K d)) = 0 := Ideal.span_singleton_eq_bot.mp h
    norm_num at hz
  have hprod : IA * IB ≠ ⊥ := by
    rw [span_A_mul_span_B d g x hd_eq hsq hmod]
    exact pow_ne_zero g h3
  have hA : IA ≠ ⊥ := by
    intro h
    apply hprod
    rw [h, Ideal.bot_mul]
  have hB : IB ≠ ⊥ := by
    intro h
    apply hprod
    rw [h, Ideal.mul_bot]
  exact eq_of_le_of_mul_eq _ _ _ _
    (P_power_le_span_A d g x hgpos hd_eq hsq hmod hx3)
    (Q_power_le_span_B d g x hgpos hd_eq hsq hmod hx3)
    (product_eq d g x hgpos hd_eq hsq hmod hx3) hA hB

end NT9028Transfer


namespace NT9028Norm

open NumberField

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

theorem norm_generator (d : ℕ) [NeZero d] (hsq : Squarefree d)
    (hmod : d % 4 = 1 ∨ d % 4 = 2) (a : 𝓞 (NT9028Equiv.K d)) :
    Algebra.norm ℤ a = ((NT9028Equiv.equivO d hsq hmod).symm a).norm := by
  let e := NT9028Equiv.equivO d hsq hmod
  have he : ∀ n : ℤ, e (algebraMap ℤ (ℤ√(-(d : ℤ))) n) =
      algebraMap ℤ (𝓞 (NT9028Equiv.K d)) n := by
    intro n
    exact map_intCast e n
  have h := norm_via_equiv (-(d : ℤ)) e he (e.symm a)
  simpa [e] using h

theorem d_gt_power (d g : ℕ) (x : ℤ) (hg : 1 < g)
    (hd : (d : ℤ) = 3 ^ g - x ^ 2) (hx : 2 * x ^ 2 < (3 : ℤ) ^ g) :
    3 ^ (g - 1) < d := by
  have he : g = (g - 1) + 1 := by omega
  have hpow : (3 : ℤ) ^ g = (3 : ℤ) ^ (g - 1) * 3 := by
    conv_lhs => rw [he]
    rw [pow_succ]
  rw [hpow] at hd hx
  exact_mod_cast (show (3 : ℤ) ^ (g - 1) < d by
    nlinarith [sq_nonneg x, pow_pos (by norm_num : (0 : ℤ) < 3) (g - 1)])

private theorem im_eq_zero_of_norm_lt_d {d : ℕ} (hd : 0 < d)
    (z : ℤ√(-(d : ℤ))) (hz : z.norm < d) : z.im = 0 := by
  rw [Zsqrtd.norm_def] at hz
  by_contra hne
  have hsq : 1 ≤ z.im * z.im := by
    have h : z.im ≤ -1 ∨ 1 ≤ z.im := by omega
    rcases h with h | h <;> nlinarith
  have hre : 0 ≤ z.re * z.re := mul_self_nonneg _
  have hd' : 0 < (d : ℤ) := by exact_mod_cast hd
  nlinarith

theorem generator_divisible_by_three (d g k : ℕ) [NeZero d]
    (hsq : Squarefree d) (hmod : d % 4 = 1 ∨ d % 4 = 2)
    (hk : 0 < k) (hkg : k < g) (hlarge : 3 ^ (g - 1) < d)
    (a : 𝓞 (NT9028Equiv.K d))
    (ha : Ideal.absNorm (Ideal.span {a}) = 3 ^ k) :
    (3 : 𝓞 (NT9028Equiv.K d)) ∣ a := by
  let e := NT9028Equiv.equivO d hsq hmod
  let z : ℤ√(-(d : ℤ)) := e.symm a
  have hnorm : z.norm.natAbs = 3 ^ k := by
    have habs : (Algebra.norm ℤ a).natAbs = 3 ^ k := by
      simpa [Ideal.absNorm_span_singleton] using ha
    simpa [z, e] using (congrArg Int.natAbs (norm_generator d hsq hmod a)).symm.trans habs
  have hsmall : k ≤ g - 1 := by omega
  have hp : 3 ^ (g - 1) < d := hlarge
  have hnorm_nonneg : 0 ≤ z.norm :=
    Zsqrtd.norm_nonneg (by omega : -(d : ℤ) ≤ 0) z
  have hnorm_eq : z.norm = (3 : ℤ) ^ k := by
    calc
      z.norm = (z.norm.natAbs : ℤ) := (Int.natAbs_of_nonneg hnorm_nonneg).symm
      _ = (3 : ℤ) ^ k := by exact_mod_cast hnorm
  have him : z.im = 0 := by
    apply im_eq_zero_of_norm_lt_d (by omega : 0 < d) z
    rw [hnorm_eq]
    exact_mod_cast lt_of_le_of_lt (pow_le_pow_right₀ (by omega) hsmall) hp
  have hsquare : z.re ^ 2 = (3 : ℤ) ^ k := by
    simpa [Zsqrtd.norm_def, him, pow_two] using hnorm_eq
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h3sq : (3 : ℤ) ∣ z.re ^ 2 := by
    rw [hsquare, pow_succ]
    exact ⟨(3 : ℤ) ^ j, by ring⟩
  have h3re : (3 : ℤ) ∣ z.re :=
    (Nat.prime_iff_prime_int.1 (by norm_num : Nat.Prime 3)).dvd_of_dvd_pow h3sq
  obtain ⟨u, hu⟩ := h3re
  have hdiv : (3 : ℤ√(-(d : ℤ))) ∣ z := by
    refine ⟨(⟨u, 0⟩ : ℤ√(-(d : ℤ))), ?_⟩
    apply Zsqrtd.ext <;> simp [hu, him, mul_comm]
  obtain ⟨w, hw⟩ := hdiv
  refine ⟨e w, ?_⟩
  have hmap := congrArg e hw
  simpa [z, map_mul, map_ofNat] using hmap

end NT9028Norm


namespace NT9028Class

open NumberField
open scoped nonZeroDivisors

variable (d g : ℕ) [NeZero d] (x : ℤ)
  (hgpos : 0 < g) (hd_eq : (d : ℤ) = 3 ^ g - x ^ 2)
  (hsq : Squarefree d) (hmod : d % 4 = 1 ∨ d % 4 = 2)

private noncomputable def e := NT9028Transfer.e d hsq hmod
private noncomputable def P := NT9028Transfer.P d g x hgpos hd_eq hsq hmod
private noncomputable def Q := NT9028Transfer.Q d g x hgpos hd_eq hsq hmod

private theorem P_maximal : (P d g x hgpos hd_eq hsq hmod).IsMaximal := by
  unfold P NT9028Transfer.P
  letI : (NT9028Split.P d g x hgpos hd_eq).IsMaximal :=
    NT9028Split.P_isMaximal d g x hgpos hd_eq
  exact Ideal.map_isMaximal_of_equiv (e d hsq hmod)

private theorem Q_prime : (Q d g x hgpos hd_eq hsq hmod).IsPrime := by
  unfold Q NT9028Transfer.Q
  letI : (NT9028Split.Q d g x hgpos hd_eq).IsPrime :=
    (NT9028Split.Q_isMaximal d g x hgpos hd_eq).isPrime
  exact Ideal.map_isPrime_of_equiv (e d hsq hmod)

private theorem P_ne_Q (hx3 : ¬ (3 : ℤ) ∣ x) :
    P d g x hgpos hd_eq hsq hmod ≠ Q d g x hgpos hd_eq hsq hmod := by
  intro he
  apply NT9028Split.P_ne_Q d g x hgpos hd_eq hx3
  ext y
  calc
    y ∈ NT9028Split.P d g x hgpos hd_eq ↔
      (e d hsq hmod) y ∈ P d g x hgpos hd_eq hsq hmod :=
        (Ideal.apply_mem_of_equiv_iff).symm
    _ ↔ (e d hsq hmod) y ∈ Q d g x hgpos hd_eq hsq hmod := by rw [he]
    _ ↔ y ∈ NT9028Split.Q d g x hgpos hd_eq := Ideal.apply_mem_of_equiv_iff

private theorem not_principal_small (hx3 : ¬ (3 : ℤ) ∣ x)
    (hlarge : 3 ^ (g - 1) < d)
    (k : ℕ) (hk : 0 < k) (hkg : k < g) :
    ¬ (P d g x hgpos hd_eq hsq hmod ^ k).IsPrincipal := by
  intro hprincipal
  letI : (P d g x hgpos hd_eq hsq hmod ^ k).IsPrincipal := hprincipal
  let a : 𝓞 (NT9028Equiv.K d) :=
    Submodule.IsPrincipal.generator (P d g x hgpos hd_eq hsq hmod ^ k)
  have ha : P d g x hgpos hd_eq hsq hmod ^ k = Ideal.span {a} :=
    (Submodule.IsPrincipal.span_singleton_generator _).symm
  have hnorm : Ideal.absNorm (Ideal.span {a}) = 3 ^ k := by
    rw [← ha]
    simpa [P, NT9028Transfer.P_norm d g x hgpos hd_eq hsq hmod] using
      (map_pow Ideal.absNorm (P d g x hgpos hd_eq hsq hmod) k)
  have h3a := NT9028Norm.generator_divisible_by_three d g k hsq hmod hk hkg hlarge a hnorm
  have hspan : Ideal.span {a} ≤ Ideal.span {(3 : 𝓞 (NT9028Equiv.K d))} :=
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton.mpr h3a)
  have hpowQ : P d g x hgpos hd_eq hsq hmod ^ k ≤
      Q d g x hgpos hd_eq hsq hmod := by
    calc
      _ = Ideal.span {a} := ha
      _ ≤ Ideal.span {(3 : 𝓞 (NT9028Equiv.K d))} := hspan
      _ = P d g x hgpos hd_eq hsq hmod * Q d g x hgpos hd_eq hsq hmod :=
        (NT9028Transfer.P_mul_Q d g x hgpos hd_eq hsq hmod hx3).symm
      _ ≤ Q d g x hgpos hd_eq hsq hmod := Ideal.mul_le_left
  letI : (Q d g x hgpos hd_eq hsq hmod).IsPrime := Q_prime d g x hgpos hd_eq hsq hmod
  have hle : P d g x hgpos hd_eq hsq hmod ≤
      Q d g x hgpos hd_eq hsq hmod := Ideal.IsPrime.le_of_pow_le hpowQ
  exact P_ne_Q d g x hgpos hd_eq hsq hmod hx3
    ((P_maximal d g x hgpos hd_eq hsq hmod).eq_of_le
      (Q_prime d g x hgpos hd_eq hsq hmod).ne_top hle)

theorem exact_order (hgpos : 0 < g) (hd_eq : (d : ℤ) = 3 ^ g - x ^ 2)
    (hsq : Squarefree d) (hmod : d % 4 = 1 ∨ d % 4 = 2)
    (hx3 : ¬ (3 : ℤ) ∣ x)
    (hlarge : 3 ^ (g - 1) < d) :
    ∃ y : ClassGroup (𝓞 (NT9028Equiv.K d)), orderOf y = g := by
  let PI := P d g x hgpos hd_eq hsq hmod
  have hP0 : PI ≠ ⊥ := by
    intro hz
    have h3 : (3 : 𝓞 (NT9028Equiv.K d)) = 0 := Ideal.span_singleton_eq_bot.mp (by
      calc
        Ideal.span {(3 : 𝓞 (NT9028Equiv.K d))} =
            P d g x hgpos hd_eq hsq hmod * Q d g x hgpos hd_eq hsq hmod :=
          (NT9028Transfer.P_mul_Q d g x hgpos hd_eq hsq hmod hx3).symm
        _ = PI * Q d g x hgpos hd_eq hsq hmod := rfl
        _ = ⊥ := by rw [hz, Ideal.bot_mul])
    norm_num at h3
  have hPnz : PI ∈ (Ideal (𝓞 (NT9028Equiv.K d)))⁰ :=
    mem_nonZeroDivisors_iff_ne_zero.mpr hP0
  let y : ClassGroup (𝓞 (NT9028Equiv.K d)) := ClassGroup.mk0 ⟨PI, hPnz⟩
  refine ⟨y, ?_⟩
  have hpow : y ^ g = 1 := by
    have hprinc : (PI ^ g).IsPrincipal := by
      rw [show PI ^ g = Ideal.span {NT9028Transfer.A d x hsq hmod} from
        NT9028Transfer.P_power_eq_span_A d g x hgpos hd_eq hsq hmod hx3]
      infer_instance
    simpa only [y, ← map_pow] using
      ((ClassGroup.mk0_eq_one_iff (pow_mem hPnz g)).mpr hprinc)
  have hupper : orderOf y ≤ g := by
    exact Nat.le_of_dvd hgpos (orderOf_dvd_iff_pow_eq_one.mpr hpow)
  have hlower : g ≤ orderOf y := by
    by_contra hn
    have hsmall : orderOf y < g := by omega
    have hpos : 0 < orderOf y := orderOf_pos y
    have hprinc : (PI ^ orderOf y).IsPrincipal := by
      apply (ClassGroup.mk0_eq_one_iff (pow_mem hPnz (orderOf y))).mp
      simpa only [y, ← map_pow] using pow_orderOf_eq_one y
    exact not_principal_small d g x hgpos hd_eq hsq hmod hx3 hlarge
      (orderOf y) hpos hsmall hprinc
  omega

end NT9028Class


namespace AlgNTex_6_4_2

open NumberField Polynomial

variable (d : ℕ) [NeZero d]

instance instIrreducible : Fact (Irreducible (X ^ 2 + C (d : ℚ))) := by
  change Fact (Irreducible (NT9028QuadraticBasis.f d))
  infer_instance

theorem algNTex_6_4_2 (g : ℕ) (hg_odd : Odd g) (hg_gt1 : 1 < g) (x : ℤ) (hx_odd : Odd x)
  (hd_eq : d = 3 ^ g - x ^ 2) (hx_bound : 2 * x ^ 2 < 3 ^ g) (hd_sqfree : Squarefree d) :
    ∃ y : (ClassGroup <| 𝓞 <| AdjoinRoot <| X ^ 2 + C (d : ℚ)), orderOf y = g := by
  have hgpos : 0 < g := by omega
  have hx3 := NT9028Arithmetic.three_not_dvd_x d g x hg_odd hg_gt1 hd_eq hd_sqfree
  have hmod : d % 4 = 1 ∨ d % 4 = 2 :=
    Or.inr (NT9028Arithmetic.d_mod_four d g x hg_odd hx_odd hd_eq)
  have hlarge := NT9028Norm.d_gt_power d g x hg_gt1 hd_eq hx_bound
  exact NT9028Class.exact_order d g x hgpos hd_eq hd_sqfree hmod hx3 hlarge

end AlgNTex_6_4_2

