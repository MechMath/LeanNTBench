import Mathlib
namespace NT9027CoordinateArithmetic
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
end NT9027CoordinateArithmetic

set_option backward.isDefEq.respectTransparency false
namespace NT9027QuadraticBasis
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
  obtain ⟨u,v,hu,hv⟩ := NT9027CoordinateArithmetic.integral_coordinates_of_trace_norm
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

end NT9027QuadraticBasis
