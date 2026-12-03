import Mathlib

/-! Signed quadratic integral bases, including the real quadratic field in NT-9041.
Proof support only: the full ideal-class order theorem is still pending. -/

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
