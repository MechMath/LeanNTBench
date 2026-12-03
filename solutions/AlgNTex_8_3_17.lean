import Mathlib


/-! NT-9041. The quadratic integral-basis construction is adapted from
`solutions/ProofSupport/NT9041QuadraticBasis.lean`; the ideal cancellation and norm
transfer patterns follow `solutions/AlgNTex_6_4_2.lean` (NT-9028). -/

namespace NT9041CoordinateArithmetic
lemma mod4_coordinates (a c d : ZMod 4) (hd : d=1 ∨ d=2)
    (h : a^2+d*c^2=0) :
    ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) a = 0 ∧
    ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) c = 0 := by
  rcases hd with rfl | rfl <;> fin_cases a <;> fin_cases c <;>
    (first | decide | (exfalso; exact absurd h (by decide)))
lemma integral_coordinates_of_trace_norm (k : ℤ) (hk : k ≠ 0) (hsq : Squarefree k)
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
  · have hkp : (k:ℚ)≠0 := by exact_mod_cast hk
    rw [hC,hv] at hB
    push_cast at hB
    have heq : (2*(k:ℚ))*(b-v)=0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (mul_ne_zero (by norm_num) hkp))
end NT9041CoordinateArithmetic

set_option backward.isDefEq.respectTransparency false
namespace NT9041QuadraticBasis
variable (k : ℤ)
open Polynomial Module NumberField
noncomputable abbrev f : ℚ[X] := X^2+C (k : ℚ)
variable [Fact (Irreducible (f k))]
noncomputable abbrev K := AdjoinRoot (f k)
noncomputable abbrev θ : (K k) := AdjoinRoot.root (f k)
lemma f_monic : (f k).Monic := by unfold f; monicity <;> norm_num
lemma f_degree : (f k).natDegree = 2 := by unfold f; compute_degree <;> norm_num
lemma root_relation : (θ k)^2+(k : (K k))=0 := by
  have h := AdjoinRoot.eval₂_root (f k)
  simp only [f, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X] at h
  change (θ k)^2 + (Polynomial.eval₂RingHom (AdjoinRoot.of (f k)) (θ k)) (k : ℚ[X]) = 0 at h
  simpa only [map_intCast] using h
lemma theta_integral : IsIntegral ℤ (θ k) := by
  refine ⟨X^2+C (k : ℤ), ?_, ?_⟩
  · monicity <;> norm_num
  · simpa only [Polynomial.eval₂_add,Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_C, map_intCast] using (root_relation k)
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
  simp only [← Polynomial.C_eq_intCast, Polynomial.coeff_C, show (1:ℕ)≠0 from by decide, if_false]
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


lemma integral_coordinates (hk : k ≠ 0) (hsq : Squarefree k) (hmod : k%4=1 ∨ k%4=2)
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
  obtain ⟨u,v,hu,hv⟩ := NT9041CoordinateArithmetic.integral_coordinates_of_trace_norm
    k hk hsq hmod a b ⟨A,hA⟩ ⟨-B,by push_cast; linarith⟩ ⟨N,by simpa using hN⟩
  refine ⟨u,v,?_⟩
  rw [hu,hv]
  simp [Algebra.smul_def]
noncomputable def intVectors : Fin 2 → 𝓞 (K k) := ![1, ⟨θ k,theta_integral k⟩]
lemma intVectors_basis (hk : k ≠ 0) (hsq : Squarefree k) (hmod : k%4=1 ∨ k%4=2) :
    Function.Bijective (Finsupp.linearCombination ℤ (intVectors k)) := by
  constructor
  · change LinearIndependent ℤ (intVectors k)
    apply LinearIndependent.of_comp ((algebraMap (𝓞 (K k)) (K k)).toIntLinearMap)
    have hi := (pb k).basis.linearIndependent.restrict_scalars' ℤ
    convert hi using 1
    ext i
    fin_cases i <;> simp [intVectors, (pb k).basis_eq_pow, pb]
  · intro x
    obtain ⟨a,b,h⟩ := integral_coordinates k hk hsq hmod (x : K k) x.property
    refine ⟨Finsupp.single 0 a + Finsupp.single 1 b, ?_⟩
    apply Subtype.ext
    change (((Finsupp.linearCombination ℤ (intVectors k))
      (Finsupp.single 0 a + Finsupp.single 1 b) : 𝓞 (K k)) : K k) = (x : K k)
    rw [map_add,Finsupp.linearCombination_single,Finsupp.linearCombination_single]
    change (algebraMap (𝓞 (K k)) (K k)) (a • intVectors k 0 + b • intVectors k 1) = (x : K k)
    rw [map_add,map_zsmul,map_zsmul]
    simpa [intVectors,zsmul_eq_mul] using h.symm

noncomputable def rootO : 𝓞 (K k) := ⟨θ k, theta_integral k⟩
lemma rootO_sq : (rootO k)^2 = -(k : 𝓞 (K k)) := by
  apply NumberField.RingOfIntegers.coe_injective
  change (θ k)^2 = -(k : K k)
  exact eq_neg_of_add_eq_zero_left (root_relation k)
noncomputable def toO : ℤ√(-k) →+* 𝓞 (K k) :=
  Zsqrtd.lift ⟨rootO k, by rw [← pow_two]; simpa using rootO_sq k⟩
lemma toO_injective : Function.Injective (toO k) := by
  apply Zsqrtd.lift_injective
  intro n hn
  have hr := (Fact.out : Irreducible (f k)).not_isRoot_of_natDegree_ne_one
    (by rw [f_degree]; decide) (x := (n:ℚ))
  apply hr
  change Polynomial.eval (n:ℚ) (X^2+C (k:ℚ))=0
  simp only [eval_add,eval_pow,eval_X,eval_C]
  have hh : (n:ℚ)*(n:ℚ)=-(k:ℚ) := by exact_mod_cast hn.symm
  nlinarith
lemma toO_surjective (hk : k ≠ 0) (hsq : Squarefree k) (hmod : k%4=1 ∨ k%4=2) :
    Function.Surjective (toO k) := by
  intro z
  obtain ⟨a,b,h⟩ := integral_coordinates k hk hsq hmod (z:K k) z.property
  refine ⟨⟨a,b⟩, ?_⟩
  apply NumberField.RingOfIntegers.coe_injective
  change (a:K k)+(b:K k)*θ k=(z:K k)
  exact h.symm
noncomputable def equivO (hk : k ≠ 0) (hsq : Squarefree k) (hmod : k%4=1 ∨ k%4=2) :
    ℤ√(-k) ≃+* 𝓞 (K k) :=
  RingEquiv.ofBijective (toO k) ⟨toO_injective k, toO_surjective k hk hsq hmod⟩

end NT9041QuadraticBasis

namespace NT9041RealQuadratic
open Polynomial NumberField
lemma not_isSquare (d : ℕ) (hd : 1 < d) (hsq : Squarefree d) : ¬ IsSquare (d : ℚ) := by
  intro h
  obtain ⟨a, ha⟩ := Rat.isSquare_natCast_iff.mp h
  have hu := hsq a (by rw [ha])
  have ha1 : a = 1 := Nat.isUnit_iff.mp hu
  simp [ha1] at ha
  omega
lemma irreducible (d : ℕ) (hd : 1 < d) (hsq : Squarefree d) :
    Irreducible (X^2-C (d : ℚ)) := by
  apply X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 2)
  intro b hb
  exact not_isSquare d hd hsq ⟨b, by rw [← hb, pow_two]⟩
lemma negative_squarefree (d : ℕ) (hsq : Squarefree d) : Squarefree (-(d:ℤ)) := by
  intro a ha
  exact Int.squarefree_natCast.mpr hsq a (dvd_neg.mp ha)
lemma negative_mod4 (d : ℕ) (hmod : d % 4 = 2) : (-(d:ℤ)) % 4 = 2 := by
  have : (d:ℤ)%4=2 := by exact_mod_cast hmod
  omega

variable (d : ℕ) [Fact (1 < d)] [Fact (Squarefree d)]
instance : Fact (Irreducible (NT9041QuadraticBasis.f (-(d:ℤ)))) := ⟨by
  simpa [NT9041QuadraticBasis.f, sub_eq_add_neg] using
    irreducible d (Fact.out : 1 < d) (Fact.out : Squarefree d)⟩
noncomputable def equivO (hmod : d%4=2) :
    ℤ√(d:ℤ) ≃+* 𝓞 (NT9041QuadraticBasis.K (-(d:ℤ))) := by
  have hk : -(d:ℤ) ≠ 0 := by
    have hd := (Fact.out : 1 < d)
    omega
  convert NT9041QuadraticBasis.equivO (-(d:ℤ)) hk
    (negative_squarefree d Fact.out) (Or.inr (negative_mod4 d hmod)) using 1 <;> congr 2 <;> simp only [neg_neg]
end NT9041RealQuadratic



namespace NT9041NormGap

private lemma descent_bounds (m A B : ℤ) (hm : 5 ≤ m) (hA : 0 ≤ A) (hB : 0 < B)
    (hN : |A ^ 2 - (m ^ 2 + 1) * B ^ 2| ≤ m) :
    (m - 1) * B < A ∧ A < (m + 1) * B := by
  have hlo : -m ≤ A ^ 2 - (m ^ 2 + 1) * B ^ 2 := (abs_le.mp hN).1
  have hhi : A ^ 2 - (m ^ 2 + 1) * B ^ 2 ≤ m := (abs_le.mp hN).2
  have hBsq : 1 ≤ B ^ 2 := by nlinarith
  constructor
  · by_contra h
    have hA' : A ≤ (m - 1) * B := by omega
    have hs : A ^ 2 ≤ ((m - 1) * B) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hA')
        (add_nonneg hA (by nlinarith))]
    nlinarith [mul_nonneg (show 0 ≤ m by omega) (sub_nonneg.mpr hBsq)]
  · by_contra h
    have hA' : (m + 1) * B ≤ A := by omega
    have hpos : 0 ≤ (m + 1) * B := mul_nonneg (by omega) (by omega)
    have hs : ((m + 1) * B) ^ 2 ≤ A ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hA')
        (add_nonneg hA hpos)]
    nlinarith [mul_nonneg (show 0 ≤ m by omega) (sub_nonneg.mpr hBsq)]

private lemma descent_abs_lt (m a b : ℤ) (hm : 5 ≤ m) (hb : b ≠ 0)
    (hN : |a ^ 2 - (m ^ 2 + 1) * b ^ 2| ≤ m) :
    abs (m * abs b - abs a) < abs b := by
  have hB : 0 < |b| := abs_pos.mpr hb
  have hA : 0 ≤ |a| := abs_nonneg a
  have hN' : abs (abs a ^ 2 - (m ^ 2 + 1) * abs b ^ 2) ≤ m := by
    simpa only [sq_abs] using hN
  obtain ⟨hlo, hhi⟩ := descent_bounds m |a| |b| hm hA hB hN'
  apply abs_lt.mpr
  constructor <;> nlinarith

theorem small_norm_common_factor (m : ℤ) (hm : 5 ≤ m) (a b : ℤ)
    (hN : abs (a ^ 2 - (m ^ 2 + 1) * b ^ 2) ≤ m) :
    ∃ c : ℤ, abs (a ^ 2 - (m ^ 2 + 1) * b ^ 2) = c ^ 2 ∧ c ∣ a ∧ c ∣ b := by
  suffices H : ∀ t : ℕ, ∀ a b : ℤ, b.natAbs = t →
      abs (a ^ 2 - (m ^ 2 + 1) * b ^ 2) ≤ m →
      ∃ c : ℤ, abs (a ^ 2 - (m ^ 2 + 1) * b ^ 2) = c ^ 2 ∧ c ∣ a ∧ c ∣ b from
    H b.natAbs a b rfl hN
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro a b hbt hN
    by_cases hb : b = 0
    · subst b
      exact ⟨a, by simp [abs_of_nonneg (sq_nonneg a)]⟩
    · let A := abs a
      let B := abs b
      let a' := m * A - (m ^ 2 + 1) * B
      let b' := m * B - A
      have hnorm : a' ^ 2 - (m ^ 2 + 1) * b' ^ 2 =
          -(a ^ 2 - (m ^ 2 + 1) * b ^ 2) := by
        calc
          _ = -(abs a ^ 2 - (m ^ 2 + 1) * abs b ^ 2) := by dsimp [a', b', A, B]; ring
          _ = _ := by rw [sq_abs, sq_abs]
      have hdec : b'.natAbs < t := by
        rw [← hbt]
        have h := descent_abs_lt m a b hm hb hN
        dsimp [b', A, B]
        have h' : ((m * abs b - abs a).natAbs : ℤ) < (b.natAbs : ℤ) := by
          simpa only [Int.abs_eq_natAbs] using h
        exact_mod_cast h'
      have hN' : abs (a' ^ 2 - (m ^ 2 + 1) * b' ^ 2) ≤ m := by
        rw [hnorm, abs_neg]
        exact hN
      obtain ⟨c, hc, hca, hcb⟩ := ih b'.natAbs hdec a' b' rfl hN'
      have hB : c ∣ B := by
        have heq : B = -a' - m * b' := by dsimp [a', b', A, B]; ring
        rw [heq]
        exact dvd_add (dvd_neg.mpr hca) (dvd_neg.mpr (dvd_mul_of_dvd_right hcb m))
      have hA : c ∣ A := by
        have heq : A = m * B - b' := by dsimp [b', A, B]; ring
        rw [heq]
        exact dvd_sub (dvd_mul_of_dvd_right hB m) hcb
      refine ⟨c, ?_, (dvd_abs c a).mp hA, (dvd_abs c b).mp hB⟩
      rw [hnorm, abs_neg] at hc
      exact hc

theorem small_norm_square (m : ℤ) (hm : 5 ≤ m) (a b : ℤ)
    (hN : abs (a ^ 2 - (m ^ 2 + 1) * b ^ 2) ≤ m) :
    ∃ c : ℤ, abs (a ^ 2 - (m ^ 2 + 1) * b ^ 2) = c ^ 2 := by
  obtain ⟨c, hc, _, _⟩ := small_norm_common_factor m hm a b hN
  exact ⟨c, hc⟩

end NT9041NormGap




namespace NT9041Split

variable (n d g : ℕ) (hn : 5 ≤ n) (hg : 0 < g) (hd : d = n ^ (2 * g) + 1)

include hn hg hd in
private lemma d_cast : (d : ZMod n) = 1 := by
  rw [hd]
  push_cast
  simp [show 2 * g ≠ 0 by omega]

noncomputable def evalP : ℤ√(d : ℤ) →+* ZMod n :=
  Zsqrtd.lift ⟨(-1 : ZMod n), by
    have h := d_cast n d g hn hg hd
    simpa [sq] using h.symm⟩

noncomputable def evalQ : ℤ√(d : ℤ) →+* ZMod n :=
  Zsqrtd.lift ⟨(1 : ZMod n), by
    have h := d_cast n d g hn hg hd
    simpa [sq] using h.symm⟩

noncomputable def P : Ideal (ℤ√(d : ℤ)) := RingHom.ker (evalP n d g hn hg hd)
noncomputable def Q : Ideal (ℤ√(d : ℤ)) := RingHom.ker (evalQ n d g hn hg hd)

theorem evalP_surjective : Function.Surjective (evalP n d g hn hg hd) := by
  intro y
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective y
  exact ⟨(a : ℤ√(d : ℤ)), by simp [evalP]⟩

theorem card_quot_P : Nat.card (ℤ√(d : ℤ) ⧸ P n d g hn hg hd) = n := by
  let e := RingHom.quotientKerEquivOfSurjective (evalP_surjective n d g hn hg hd)
  calc
    Nat.card (ℤ√(d : ℤ) ⧸ P n d g hn hg hd) = Nat.card (ZMod n) :=
      Nat.card_congr e.toEquiv
    _ = n := by simp [Nat.card_zmod]

def A : ℤ√(d : ℤ) := 1 + Zsqrtd.sqrtd
def B : ℤ√(d : ℤ) := 1 - Zsqrtd.sqrtd

include hd in
theorem A_mul_B : A d * B d = -(n : ℤ√(d : ℤ)) ^ (2 * g) := by
  have h : (d : ℤ√(d : ℤ)) = (n : ℤ√(d : ℤ)) ^ (2 * g) + 1 := by
    exact_mod_cast hd
  have hs : (Zsqrtd.sqrtd : ℤ√(d : ℤ)) ^ 2 = (d : ℤ√(d : ℤ)) := by
    rw [pow_two, Zsqrtd.dmuld]
    norm_cast
  dsimp [A, B]
  linear_combination -hs - h

theorem A_mem_P : A d ∈ P n d g hn hg hd := by
  simp [A, P, evalP]

theorem B_mem_Q : B d ∈ Q n d g hn hg hd := by
  simp [B, Q, evalQ]

theorem P_coprime_Q (hodd : Odd n) :
    IsCoprime (P n d g hn hg hd) (Q n d g hn hg hd) := by
  obtain ⟨k, hk⟩ := hodd
  apply Ideal.isCoprime_iff_exists.mpr
  refine ⟨(n : ℤ√(d : ℤ)) - (k : ℤ√(d : ℤ)) * A d, ?_,
    -((k : ℤ√(d : ℤ)) * B d), ?_, ?_⟩
  · have hnP : (n : ℤ√(d : ℤ)) ∈ P n d g hn hg hd := by
      simp [P, evalP]
    exact (P n d g hn hg hd).sub_mem hnP
      ((P n d g hn hg hd).mul_mem_left _ (A_mem_P n d g hn hg hd))
  · exact (Q n d g hn hg hd).neg_mem
      ((Q n d g hn hg hd).mul_mem_left _ (B_mem_Q n d g hn hg hd))
  · have hcast : (n : ℤ√(d : ℤ)) = (2 : ℤ√(d : ℤ)) * k + 1 := by
      exact_mod_cast hk
    dsimp [A, B]
    linear_combination hcast

theorem P_inf_Q_eq_span_n (hodd : Odd n) :
    P n d g hn hg hd ⊓ Q n d g hn hg hd =
      Ideal.span {(n : ℤ√(d : ℤ))} := by
  apply le_antisymm
  · intro y hy
    have hp : (y.re : ZMod n) - y.im = 0 := by
      simpa [P, evalP, sub_eq_add_neg] using hy.1
    have hq : (y.re : ZMod n) + y.im = 0 := by
      simpa [Q, evalQ] using hy.2
    have hunit : IsUnit (2 : ZMod n) :=
      (ZMod.isUnit_iff_coprime 2 n).mpr hodd.coprime_two_left
    have h2 : (2 : ZMod n) * y.im = 0 := by
      linear_combination hq - hp
    have him : (y.im : ZMod n) = 0 := by
      apply hunit.mul_left_inj.mp
      simpa [mul_comm] using h2
    have hre : (y.re : ZMod n) = 0 := by
      linear_combination hq - him
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y.re n).mp hre
    obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y.im n).mp him
    rw [Ideal.mem_span_singleton]
    refine ⟨⟨a, b⟩, ?_⟩
    apply Zsqrtd.ext <;> simp [ha, hb, mul_comm]
  · have hnP : (n : ℤ√(d : ℤ)) ∈ P n d g hn hg hd := by simp [P, evalP]
    have hnQ : (n : ℤ√(d : ℤ)) ∈ Q n d g hn hg hd := by simp [Q, evalQ]
    intro y hy
    rw [Ideal.mem_span_singleton] at hy
    obtain ⟨z, rfl⟩ := hy
    constructor
    · simpa [mul_comm] using (P n d g hn hg hd).mul_mem_left z hnP
    · simpa [mul_comm] using (Q n d g hn hg hd).mul_mem_left z hnQ

theorem P_mul_Q_eq_span_n (hodd : Odd n) :
    P n d g hn hg hd * Q n d g hn hg hd =
      Ideal.span {(n : ℤ√(d : ℤ))} := by
  rw [Ideal.mul_eq_inf_of_isCoprime (P_coprime_Q n d g hn hg hd hodd)]
  exact P_inf_Q_eq_span_n n d g hn hg hd hodd

theorem P_coprime_span_B (hodd : Odd n) :
    IsCoprime (P n d g hn hg hd) (Ideal.span {B d}) := by
  obtain ⟨k, hk⟩ := hodd
  apply Ideal.isCoprime_iff_exists.mpr
  refine ⟨(n : ℤ√(d : ℤ)) - (k : ℤ√(d : ℤ)) * A d, ?_,
    -((k : ℤ√(d : ℤ)) * B d), ?_, ?_⟩
  · have hnP : (n : ℤ√(d : ℤ)) ∈ P n d g hn hg hd := by simp [P, evalP]
    exact (P n d g hn hg hd).sub_mem hnP
      ((P n d g hn hg hd).mul_mem_left _ (A_mem_P n d g hn hg hd))
  · rw [Ideal.mem_span_singleton]
    exact ⟨-k, by ring⟩
  · have hcast : (n : ℤ√(d : ℤ)) = (2 : ℤ√(d : ℤ)) * k + 1 := by
      exact_mod_cast hk
    dsimp [A, B]
    linear_combination hcast

theorem Q_coprime_span_A (hodd : Odd n) :
    IsCoprime (Q n d g hn hg hd) (Ideal.span {A d}) := by
  obtain ⟨k, hk⟩ := hodd
  apply Ideal.isCoprime_iff_exists.mpr
  refine ⟨(n : ℤ√(d : ℤ)) - (k : ℤ√(d : ℤ)) * B d, ?_,
    -((k : ℤ√(d : ℤ)) * A d), ?_, ?_⟩
  · have hnQ : (n : ℤ√(d : ℤ)) ∈ Q n d g hn hg hd := by simp [Q, evalQ]
    exact (Q n d g hn hg hd).sub_mem hnQ
      ((Q n d g hn hg hd).mul_mem_left _ (B_mem_Q n d g hn hg hd))
  · rw [Ideal.mem_span_singleton]
    exact ⟨-k, by ring⟩
  · have hcast : (n : ℤ√(d : ℤ)) = (2 : ℤ√(d : ℤ)) * k + 1 := by
      exact_mod_cast hk
    dsimp [A, B]
    linear_combination hcast

include hd in
theorem span_A_mul_span_B :
    Ideal.span {A d} * Ideal.span {B d} =
      (Ideal.span {(n : ℤ√(d : ℤ))}) ^ (2 * g) := by
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_pow,
    A_mul_B n d g hd]
  simp

theorem P_power_le_span_A (hodd : Odd n) :
    (P n d g hn hg hd) ^ (2 * g) ≤ Ideal.span {A d} := by
  have hprod : Ideal.span {A d} * Ideal.span {B d} =
      (P n d g hn hg hd) ^ (2 * g) * (Q n d g hn hg hd) ^ (2 * g) := by
    rw [span_A_mul_span_B n d g hd,
      ← P_mul_Q_eq_span_n n d g hn hg hd hodd, mul_pow]
  have hdiv : Ideal.span {A d} ∣ (P n d g hn hg hd) ^ (2 * g) *
      (Q n d g hn hg hd) ^ (2 * g) := by
    rw [← hprod]
    exact dvd_mul_right _ _
  have hc : IsCoprime (Ideal.span {A d}) ((Q n d g hn hg hd) ^ (2 * g)) :=
    (Q_coprime_span_A n d g hn hg hd hodd).symm.pow_right
  obtain ⟨J, hJ⟩ := hc.dvd_of_dvd_mul_right hdiv
  rw [hJ]
  exact Ideal.mul_le_right

theorem Q_power_le_span_B (hodd : Odd n) :
    (Q n d g hn hg hd) ^ (2 * g) ≤ Ideal.span {B d} := by
  have hprod : Ideal.span {A d} * Ideal.span {B d} =
      (P n d g hn hg hd) ^ (2 * g) * (Q n d g hn hg hd) ^ (2 * g) := by
    rw [span_A_mul_span_B n d g hd,
      ← P_mul_Q_eq_span_n n d g hn hg hd hodd, mul_pow]
  have hdiv : Ideal.span {B d} ∣ (P n d g hn hg hd) ^ (2 * g) *
      (Q n d g hn hg hd) ^ (2 * g) := by
    rw [← hprod]
    exact dvd_mul_left _ _
  have hc : IsCoprime (Ideal.span {B d}) ((P n d g hn hg hd) ^ (2 * g)) :=
    (P_coprime_span_B n d g hn hg hd hodd).symm.pow_right
  obtain ⟨J, hJ⟩ := hc.dvd_of_dvd_mul_left hdiv
  rw [hJ]
  exact Ideal.mul_le_right

end NT9041Split

namespace NT9041Transfer

open NumberField

variable (n d g : ℕ) [Fact (1 < d)] [Fact (Squarefree d)]
  (hn : 5 ≤ n) (hg : 0 < g) (hd : d = n ^ (2 * g) + 1)
  (hodd : Odd n) (hmod : d % 4 = 2)

abbrev S := 𝓞 (NT9041QuadraticBasis.K (-(d : ℤ)))
noncomputable def e : ℤ√(d : ℤ) ≃+* S d := NT9041RealQuadratic.equivO d hmod
noncomputable def P : Ideal (S d) := (NT9041Split.P n d g hn hg hd).map (e d hmod)
noncomputable def Q : Ideal (S d) := (NT9041Split.Q n d g hn hg hd).map (e d hmod)
noncomputable def A : S d := e d hmod (NT9041Split.A d)
noncomputable def B : S d := e d hmod (NT9041Split.B d)

theorem P_norm : Ideal.absNorm (P n d g hn hg hd hmod) = n := by
  change Nat.card (S d ⧸ P n d g hn hg hd hmod) = n
  have he : ℤ√(d : ℤ) ⧸ NT9041Split.P n d g hn hg hd ≃+*
      S d ⧸ P n d g hn hg hd hmod :=
    Ideal.quotientEquiv _ _ (e d hmod) rfl
  rw [← Nat.card_congr he.toEquiv]
  exact NT9041Split.card_quot_P n d g hn hg hd

include hodd in
theorem P_mul_Q :
    P n d g hn hg hd hmod * Q n d g hn hg hd hmod =
      Ideal.span {(n : S d)} := by
  unfold P Q
  rw [← Ideal.map_mul, NT9041Split.P_mul_Q_eq_span_n n d g hn hg hd hodd,
    Ideal.map_span]
  simp only [Set.image_singleton]
  rw [map_natCast]

include hd in
theorem span_A_mul_span_B :
    Ideal.span {A d hmod} * Ideal.span {B d hmod} =
      Ideal.span {(n : S d)} ^ (2 * g) := by
  rw [Ideal.span_singleton_mul_span_singleton]
  simp only [A, B, ← map_mul]
  change Ideal.span {(e d hmod)
    (NT9041Split.A d * NT9041Split.B d)} = _
  rw [NT9041Split.A_mul_B n d g hd, map_neg, map_pow, map_natCast,
    Ideal.span_singleton_neg, ← Ideal.span_singleton_pow]

include hodd in
theorem P_power_le_span_A :
    P n d g hn hg hd hmod ^ (2 * g) ≤ Ideal.span {A d hmod} := by
  unfold P A
  rw [← Ideal.map_pow]
  rw [show Ideal.span {(e d hmod) (NT9041Split.A d)} =
      Ideal.map (e d hmod) (Ideal.span {NT9041Split.A d}) by
    rw [Ideal.map_span]; simp]
  exact Ideal.map_mono (NT9041Split.P_power_le_span_A n d g hn hg hd hodd)

include hodd in
theorem Q_power_le_span_B :
    Q n d g hn hg hd hmod ^ (2 * g) ≤ Ideal.span {B d hmod} := by
  unfold Q B
  rw [← Ideal.map_pow]
  rw [show Ideal.span {(e d hmod) (NT9041Split.B d)} =
      Ideal.map (e d hmod) (Ideal.span {NT9041Split.B d}) by
    rw [Ideal.map_span]; simp]
  exact Ideal.map_mono (NT9041Split.Q_power_le_span_B n d g hn hg hd hodd)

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

include hodd in
theorem P_power_eq_span_A :
    P n d g hn hg hd hmod ^ (2 * g) = Ideal.span {A d hmod} := by
  let IA := Ideal.span {A d hmod}
  let IB := Ideal.span {B d hmod}
  have hn0 : Ideal.span {(n : S d)} ≠ ⊥ := by
    intro h
    have hz : (n : S d) = 0 := Ideal.span_singleton_eq_bot.mp h
    norm_num at hz
    omega
  have hprod : IA * IB ≠ ⊥ := by
    rw [span_A_mul_span_B n d g hd hmod]
    exact pow_ne_zero (2 * g) hn0
  have hA : IA ≠ ⊥ := by
    intro h
    apply hprod
    rw [h, Ideal.bot_mul]
  have hB : IB ≠ ⊥ := by
    intro h
    apply hprod
    rw [h, Ideal.mul_bot]
  have hprod_eq : P n d g hn hg hd hmod ^ (2 * g) *
      Q n d g hn hg hd hmod ^ (2 * g) = IA * IB := by
    rw [← mul_pow, P_mul_Q n d g hn hg hd hodd hmod,
      span_A_mul_span_B n d g hd hmod]
  exact eq_of_le_of_mul_eq _ _ _ _
    (P_power_le_span_A n d g hn hg hd hodd hmod)
    (Q_power_le_span_B n d g hn hg hd hodd hmod)
    hprod_eq hA hB

end NT9041Transfer

namespace NT9041NormTransfer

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

theorem norm_generator (d : ℕ) [Fact (1 < d)] [Fact (Squarefree d)]
    (hmod : d % 4 = 2) (a : NT9041Transfer.S d) :
    Algebra.norm ℤ a = ((NT9041Transfer.e d hmod).symm a).norm := by
  let e := NT9041Transfer.e d hmod
  have he : ∀ n : ℤ, e (algebraMap ℤ (ℤ√(d : ℤ)) n) =
      algebraMap ℤ (NT9041Transfer.S d) n := by
    intro n
    exact map_intCast e n
  have h := norm_via_equiv (d : ℤ) e he (e.symm a)
  simpa [e] using h

theorem small_norm_generator_dvd (n d g k : ℕ)
    [Fact (1 < d)] [Fact (Squarefree d)]
    (hn : 5 ≤ n) (hg : 0 < g) (hd : d = n ^ (2 * g) + 1) (hmod : d % 4 = 2)
    (hkg : k ≤ g) (a : NT9041Transfer.S d)
    (ha : Ideal.absNorm (Ideal.span {a}) = n ^ k) :
    ∃ c : ℤ, c ^ 2 = (n : ℤ) ^ k ∧ (c : NT9041Transfer.S d) ∣ a := by
  let e := NT9041Transfer.e d hmod
  let z : ℤ√(d : ℤ) := e.symm a
  have hnorm : z.norm.natAbs = n ^ k := by
    have habs : (Algebra.norm ℤ a).natAbs = n ^ k := by
      simpa [Ideal.absNorm_span_singleton] using ha
    simpa [z, e] using
      (congrArg Int.natAbs (norm_generator d hmod a)).symm.trans habs
  have hdcast : (d : ℤ) = ((n : ℤ) ^ g) ^ 2 + 1 := by
    rw [hd]
    push_cast
    ring
  have hnorm' : abs (z.re ^ 2 - (((n : ℤ) ^ g) ^ 2 + 1) * z.im ^ 2) =
      (n : ℤ) ^ k := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) hnorm
    change ((z.re * z.re - (d : ℤ) * z.im * z.im).natAbs : ℤ) = ↑(n ^ k) at h
    rw [Int.natCast_natAbs, Nat.cast_pow] at h
    calc
      _ = abs (z.re * z.re - (d : ℤ) * z.im * z.im) := by
        congr 1
        linear_combination (z.im ^ 2) * hdcast
      _ = _ := h
  have hN : abs (z.re ^ 2 - (((n : ℤ) ^ g) ^ 2 + 1) * z.im ^ 2) ≤
      (n : ℤ) ^ g := by
    rw [hnorm']
    exact_mod_cast Nat.pow_le_pow_right (by omega : n > 0) hkg
  obtain ⟨c, hc, hcre, hcim⟩ :=
    NT9041NormGap.small_norm_common_factor ((n : ℤ) ^ g)
      (by
        have hn5 : (5 : ℤ) ≤ n := by exact_mod_cast hn
        have hpow : (5 : ℤ) ≤ (n : ℤ) ^ g := by
          calc
            (5 : ℤ) ≤ (n : ℤ) := hn5
            _ ≤ (n : ℤ) ^ g := by
              have hh : n ≤ n ^ g := Nat.le_pow hg
              exact_mod_cast hh
        nlinarith)
      z.re z.im hN
  have hc2 : c ^ 2 = (n : ℤ) ^ k := by
    exact hc.symm.trans hnorm'
  obtain ⟨u, hu⟩ := hcre
  obtain ⟨v, hv⟩ := hcim
  have hdiv : (c : ℤ√(d : ℤ)) ∣ z := by
    refine ⟨⟨u, v⟩, ?_⟩
    apply Zsqrtd.ext <;> simp [hu, hv, mul_comm]
  obtain ⟨w, hw⟩ := hdiv
  refine ⟨c, hc2, e w, ?_⟩
  have hh := congrArg e hw
  simpa [z, e, map_mul] using hh

end NT9041NormTransfer

namespace NT9041Class

open NumberField
open scoped nonZeroDivisors

variable (n d g : ℕ) [Fact (1 < d)] [Fact (Squarefree d)]
  (hn : 5 ≤ n) (hg : 0 < g) (hd : d = n ^ (2 * g) + 1)
  (hodd : Odd n) (hmod : d % 4 = 2)


include hodd in
private theorem not_principal_small (k : ℕ) (hk : 0 < k) (hkg : k ≤ g) :
    ¬ (NT9041Transfer.P n d g hn hg hd hmod ^ k).IsPrincipal := by
  intro hprincipal
  let PI := NT9041Transfer.P n d g hn hg hd hmod
  letI : (PI ^ k).IsPrincipal := hprincipal
  let a : NT9041Transfer.S d := Submodule.IsPrincipal.generator (PI ^ k)
  have ha : PI ^ k = Ideal.span {a} :=
    (Submodule.IsPrincipal.span_singleton_generator _).symm
  have hnorm : Ideal.absNorm (Ideal.span {a}) = n ^ k := by
    rw [← ha]
    simpa [PI, NT9041Transfer.P_norm n d g hn hg hd hmod] using
      (map_pow Ideal.absNorm PI k)
  obtain ⟨c, hc2, hca⟩ :=
    NT9041NormTransfer.small_norm_generator_dvd n d g k hn hg hd hmod hkg a hnorm
  have hspan : Ideal.span {a} ≤ Ideal.span {(c : NT9041Transfer.S d)} :=
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton.mpr hca)
  have hA : NT9041Transfer.A d hmod ∈ PI ^ (2 * g) := by
    rw [NT9041Transfer.P_power_eq_span_A n d g hn hg hd hodd hmod]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hk2 : k ≤ 2 * g := by omega
  have hAspan : NT9041Transfer.A d hmod ∈ Ideal.span {(c : NT9041Transfer.S d)} := by
    exact hspan (ha ▸ (Ideal.pow_le_pow_right hk2 hA))
  have hcA : (c : NT9041Transfer.S d) ∣ NT9041Transfer.A d hmod :=
    Ideal.mem_span_singleton.mp hAspan
  let e := NT9041Transfer.e d hmod
  obtain ⟨w, hw⟩ := hcA
  have hw' : (c : ℤ√(d : ℤ)) * e.symm w = NT9041Split.A d := by
    have hh := congrArg e.symm hw
    simpa [e, NT9041Transfer.A, map_mul] using hh.symm
  have hc1 : c ∣ (1 : ℤ) := by
    have him := congrArg Zsqrtd.im hw'
    refine ⟨(e.symm w).im, ?_⟩
    simpa [NT9041Split.A, Zsqrtd.im_mul] using him.symm
  have hcunit : IsUnit c := isUnit_iff_dvd_one.mpr hc1
  have hsq : c ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp hcunit with h | h <;> simp [h]
  have hn1 : 1 < n ^ k := by
    have h1 : 1 < n := by omega
    exact one_lt_pow₀ h1 (by omega)
  have hn1' : (1 : ℤ) < (n : ℤ) ^ k := by exact_mod_cast hn1
  omega

include hn hg hd hodd hmod in
theorem exact_order :
    ∃ y : ClassGroup (NT9041Transfer.S d), orderOf y = 2 * g := by
  let PI := NT9041Transfer.P n d g hn hg hd hmod
  have hP0 : PI ≠ ⊥ := by
    intro hz
    have hnorm := NT9041Transfer.P_norm n d g hn hg hd hmod
    change Ideal.absNorm PI = n at hnorm
    rw [hz] at hnorm
    simp only [Ideal.absNorm_bot] at hnorm
    omega
  have hPnz : PI ∈ (Ideal (NT9041Transfer.S d))⁰ :=
    mem_nonZeroDivisors_iff_ne_zero.mpr hP0
  let y : ClassGroup (NT9041Transfer.S d) := ClassGroup.mk0 ⟨PI, hPnz⟩
  refine ⟨y, ?_⟩
  have hpow : y ^ (2 * g) = 1 := by
    have hprincipal : (PI ^ (2 * g)).IsPrincipal := by
      rw [NT9041Transfer.P_power_eq_span_A n d g hn hg hd hodd hmod]
      infer_instance
    simpa only [y, ← map_pow] using
      ((ClassGroup.mk0_eq_one_iff (pow_mem hPnz (2 * g))).mpr hprincipal)
  have hupper : orderOf y ∣ 2 * g := orderOf_dvd_iff_pow_eq_one.mpr hpow
  have hpos : 0 < orderOf y := orderOf_pos y
  by_contra hne
  have hlt : orderOf y < 2 * g := by
    have hle := Nat.le_of_dvd (by omega : 0 < 2 * g) hupper
    omega
  have hsmall : orderOf y ≤ g := by
    obtain ⟨t, ht⟩ := hupper
    have htpos : 0 < t := by
      by_contra hh
      have hz : t = 0 := by omega
      simp [hz] at ht
      omega
    have ht2 : 2 ≤ t := by
      by_contra hh
      have he : t = 1 := by omega
      simp [he] at ht
      omega
    have htwice : 2 * orderOf y ≤ 2 * g := by
      calc
        2 * orderOf y ≤ t * orderOf y := Nat.mul_le_mul_right _ ht2
        _ = 2 * g := by simpa [mul_comm] using ht.symm
    omega
  have hprincipal : (PI ^ orderOf y).IsPrincipal := by
    apply (ClassGroup.mk0_eq_one_iff (pow_mem hPnz (orderOf y))).mp
    simpa only [y, ← map_pow] using pow_orderOf_eq_one y
  exact not_principal_small n d g hn hg hd hodd hmod (orderOf y) hpos hsmall hprincipal

end NT9041Class

open NumberField Polynomial

private theorem NT9041_poly_transport {f q : ℚ[X]}
    [Fact (Irreducible f)] [Fact (Irreducible q)] (h : f = q) (m : ℕ)
    (H : ∃ x : ClassGroup (𝓞 (AdjoinRoot f)), orderOf x = m) :
    ∃ x : ClassGroup (𝓞 (AdjoinRoot q)), orderOf x = m := by
  subst q
  exact H

namespace AlgNTex_8_3_17

open NumberField Polynomial

variable (d : ℕ) [Fact (1 < d)] [Fact (Squarefree d)]

instance : Fact (Irreducible (X ^ 2 - C (d : ℚ))) where
  out := NT9041RealQuadratic.irreducible d Fact.out Fact.out

private theorem d_mod_four (n d g : ℕ) (hn_odd : Odd n) (hg_pos : 0 < g)
    (heq : n ^ (2 * g) + 1 = d) : d % 4 = 2 := by
  have hnmod : n % 4 = 1 ∨ n % 4 = 3 :=
    Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hn_odd)
  have hn2 : n ^ 2 % 4 = 1 := by
    rcases hnmod with h | h <;> simp [Nat.pow_mod, h]
  have hp : n ^ (2 * g) % 4 = 1 := by
    rw [pow_mul]
    calc
      (n ^ 2) ^ g % 4 = ((n ^ 2) % 4) ^ g % 4 := Nat.pow_mod _ _ _
      _ = 1 := by simp [hn2]
  rw [← heq, Nat.add_mod]
  omega

/-- Suppose that $n$ is odd, $n \ge 5$, and that $n^{2g} + 1 = d$ is squarefree.
Show that the class group of $\mathbb{Q}(\sqrt{d})$ has an element of order $2g$. -/
theorem algNTex_8_3_17 (n : ℕ) (hn_ge5 : 5 ≤ n) (hn_odd : Odd n) (g : ℕ)
    (hg_pos : 0 < g) (heq : n ^ (2 * g) + 1 = d) :
    ∃ x : ClassGroup <| 𝓞 <| AdjoinRoot (X ^ 2 - C (d : ℚ)),
      orderOf x = 2 * g := by
  have hmod := d_mod_four n d g hn_odd hg_pos heq
  have hf : NT9041QuadraticBasis.f (-(d : ℤ)) =
      (X ^ 2 - C (d : ℚ) : ℚ[X]) := by
    simp [NT9041QuadraticBasis.f, sub_eq_add_neg]
  exact NT9041_poly_transport hf (2 * g)
    (NT9041Class.exact_order n d g hn_ge5 hg_pos heq.symm hn_odd hmod)

end AlgNTex_8_3_17
