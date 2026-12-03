import Mathlib

namespace AlgNTex_4_5_2

open Module
open NumberField
open scoped NumberField

universe u

private theorem trace_sq_mod_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) :
    ((Matrix.trace (M ^ 2) : ℤ) : ZMod 2) =
      ((Matrix.trace M : ℤ) : ZMod 2) ^ 2 := by
  have h := ZMod.trace_pow_card (n := ι) (p := 2) (M.map (Int.castRingHom (ZMod 2)))
  rw [← Matrix.map_pow] at h
  simpa [Matrix.trace, Matrix.map_apply] using h

private theorem algebra_trace_sq_mod_two {A ι : Type*} [CommRing A] [Algebra ℤ A]
    [Fintype ι] [DecidableEq ι]
    (b : @Basis ι ℤ A _ _ (Algebra.toModule)) (x : A) :
    ((Algebra.trace ℤ A (x ^ 2) : ℤ) : ZMod 2) =
      ((Algebra.trace ℤ A x : ℤ) : ZMod 2) ^ 2 := by
  rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace b]
  simpa only [map_pow] using trace_sq_mod_two (Algebra.leftMulMatrix b x)

private theorem number_field_trace_matrix_diag_mod_two (K : Type*)
    [Field K] [NumberField K] (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) :
    (((Algebra.traceMatrix ℤ (RingOfIntegers.basis K)) i i : ℤ) : ZMod 2) =
      ((Algebra.trace ℤ (𝓞 K) ((RingOfIntegers.basis K) i) : ℤ) : ZMod 2) ^ 2 := by
  classical
  rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
  simpa only [pow_two] using
    algebra_trace_sq_mod_two (RingOfIntegers.basis K) ((RingOfIntegers.basis K) i)

private theorem one_block_schur_even_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Matrix (Fin 1) ι ℤ) (D : Matrix ι ι ℤ)
    (h : ∀ i, Even (D i i - (v 0 i) ^ 2)) :
    (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) v v.transpose D).det =
      (D - v.transpose * v).det ∧
        ∀ i, Even ((D - v.transpose * v) i i) := by
  constructor
  · exact Matrix.det_fromBlocks_one₁₁ v v.transpose D
  · intro i
    simpa [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.univ_unique, Fin.default_eq_zero, pow_two] using h i

private theorem even_diag_det_fin_two (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hs : M.transpose = M) (hd : ∀ i, Even (M i i)) :
    ((M.det : ℤ) : ZMod 4) = -(((M 0 1 : ℤ) : ZMod 4) ^ 2) := by
  obtain ⟨a, ha⟩ := hd 0
  obtain ⟨d, hd'⟩ := hd 1
  have hsym : M 1 0 = M 0 1 := by
    have h := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℤ => N 0 1) hs
    simpa using h
  rw [Matrix.det_fin_two, hsym, ha, hd']
  push_cast
  have h4 : (4 : ZMod 4) = 0 := by decide
  calc
    (↑a + ↑a) * (↑d + ↑d) - (↑(M 0 1) : ZMod 4) * ↑(M 0 1) =
        (4 : ZMod 4) * ↑a * ↑d - ↑(M 0 1) ^ 2 := by ring
    _ = -↑(M 0 1) ^ 2 := by rw [h4]; ring

private theorem odd_square_mod_four (z : ℤ) (hz : Odd z) :
    ((z : ZMod 4) ^ 2) = 1 := by
  obtain ⟨k, hk⟩ := hz
  rw [hk]
  push_cast
  have h4 : (4 : ZMod 4) = 0 := by decide
  calc
    ((2 : ZMod 4) * ↑k + 1) ^ 2 = (4 : ZMod 4) * ↑k ^ 2 + 4 * ↑k + 1 := by ring
    _ = 1 := by rw [h4]; ring

private theorem even_diag_fin_two_unit (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hs : M.transpose = M) (hd : ∀ i, Even (M i i)) (ho : Odd (M 0 1)) :
    IsUnit ((M.det : ℤ) : ZMod 4) := by
  rw [even_diag_det_fin_two M hs hd, odd_square_mod_four _ ho]
  decide

private def parityHom : ZMod 4 →+* ZMod 2 :=
  ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

private def exchangeTwo : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  !![0, 1; 1, 0]

private theorem exchangeTwo_sq : exchangeTwo * exchangeTwo = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private theorem pivot_inverse_parity (P : Matrix (Fin 2) (Fin 2) (ZMod 4))
    [Invertible P] (h : P.map parityHom = exchangeTwo) :
    (⅟P).map parityHom = exchangeTwo := by
  have hi : (P.map parityHom) * ((⅟P).map parityHom) = 1 := by
    rw [← Matrix.map_mul, mul_invOf_self]
    ext i j
    simp [parityHom, Matrix.one_apply]
  rw [h] at hi
  calc
    (⅟P).map parityHom = (exchangeTwo * exchangeTwo) * (⅟P).map parityHom := by
      rw [exchangeTwo_sq, Matrix.one_mul]
    _ = exchangeTwo := by rw [Matrix.mul_assoc, hi, Matrix.mul_one]

private theorem exchangeTwo_quadratic_zero (v : Matrix (Fin 1) (Fin 2) (ZMod 2)) :
    (v * exchangeTwo * v.transpose) 0 0 = 0 := by
  simp [Matrix.mul_apply, Matrix.transpose_apply, exchangeTwo, Fin.sum_univ_two]
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc
    v 0 1 * v 0 0 + v 0 0 * v 0 1 = v 0 1 * v 0 0 * (2 : ZMod 2) := by ring
    _ = 0 := by rw [h2, mul_zero]

private theorem pivot_schur_diagonal_parity {ι : Type*} [Fintype ι]
    [DecidableEq ι] (P : Matrix (Fin 2) (Fin 2) (ZMod 4))
    (B : Matrix ι (Fin 2) (ZMod 4)) [Invertible P]
    (hP : P.map parityHom = exchangeTwo) (i : ι) :
    parityHom ((B * ⅟P * B.transpose) i i) = 0 := by
  have hinv := pivot_inverse_parity P hP
  have hmap : parityHom ((B * ⅟P * B.transpose) i i) =
      ((B.map parityHom) * exchangeTwo * (B.map parityHom).transpose) i i := by
    rw [← hinv, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]
    rfl
  rw [hmap]
  simp [Matrix.mul_apply, Matrix.transpose_apply, exchangeTwo, Fin.sum_univ_two]
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc
    B.map parityHom i 1 * B.map parityHom i 0 +
        B.map parityHom i 0 * B.map parityHom i 1 =
        B.map parityHom i 1 * B.map parityHom i 0 * (2 : ZMod 2) := by ring
    _ = 0 := by rw [h2, mul_zero]

private theorem pivot_inverse_symmetric {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : Matrix κ κ (ZMod 4))
    [Invertible P] (hP : P.transpose = P) :
    (⅟P).transpose = ⅟P := by
  have hright : P * (⅟P).transpose = 1 := by
    have h := congrArg Matrix.transpose (invOf_mul_self P)
    simpa only [Matrix.transpose_mul, Matrix.transpose_one, hP] using h
  exact (invOf_eq_right_inv hright).symm

private theorem pivot_schur_symmetric {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (P : Matrix κ κ (ZMod 4))
    (B : Matrix ι κ (ZMod 4)) (D : Matrix ι ι (ZMod 4))
    [Invertible P] (hP : P.transpose = P) (hD : D.transpose = D) :
    (D - B * ⅟P * B.transpose).transpose = D - B * ⅟P * B.transpose := by
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
    pivot_inverse_symmetric P hP, hD]
  rw [Matrix.mul_assoc]

private theorem pivot_schur_conditions {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix (Fin 2) (Fin 2) (ZMod 4))
    (B : Matrix ι (Fin 2) (ZMod 4)) (D : Matrix ι ι (ZMod 4))
    [Invertible P] (hP : P.transpose = P)
    (hP2 : P.map parityHom = exchangeTwo)
    (hD : D.transpose = D) (hD2 : ∀ i, parityHom (D i i) = 0) :
    (D - B * ⅟P * B.transpose).transpose = D - B * ⅟P * B.transpose ∧
      ∀ i, parityHom ((D - B * ⅟P * B.transpose) i i) = 0 := by
  constructor
  · exact pivot_schur_symmetric P B D hP hD
  · intro i
    simp only [Matrix.sub_apply, map_sub, hD2 i,
      pivot_schur_diagonal_parity P B hP2 i, sub_self]

private theorem two_point_block_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (ZMod 4)) (a b : ι) :
    A.det =
      (Matrix.fromBlocks
        (Matrix.toBlock A (fun x => x = a ∨ x = b) (fun x => x = a ∨ x = b))
        (Matrix.toBlock A (fun x => x = a ∨ x = b) (fun x => ¬(x = a ∨ x = b)))
        (Matrix.toBlock A (fun x => ¬(x = a ∨ x = b)) (fun x => x = a ∨ x = b))
        (Matrix.toBlock A (fun x => ¬(x = a ∨ x = b))
          (fun x => ¬(x = a ∨ x = b)))).det := by
  exact Matrix.det_toBlock A (fun x => x = a ∨ x = b)

private noncomputable def twoPointEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι} (hab : a ≠ b) : Fin 2 ≃ {x : ι // x = a ∨ x = b} :=
  (Fintype.equivFinOfCardEq (Fintype.card_subtype_eq_or_eq_of_ne hab)).symm

private theorem parity_two_point_reindex {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : Matrix κ κ (ZMod 4)) (e : Fin 2 ≃ κ)
    (hdiag : ∀ i, parityHom (P i i) = 0)
    (hoff : ∀ i j, i ≠ j → parityHom (P i j) = 1) :
    (Matrix.reindex e.symm e.symm P).map parityHom = exchangeTwo := by
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [Matrix.reindex_apply, Matrix.submatrix_apply, exchangeTwo] using hdiag (e 0)
  · have hij : e 0 ≠ e 1 := fun h => by have := e.injective h; contradiction
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply, exchangeTwo] using
      hoff (e 0) (e 1) hij
  · have hij : e 1 ≠ e 0 := fun h => by have := e.injective h; contradiction
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply, exchangeTwo] using
      hoff (e 1) (e 0) hij
  · simpa [Matrix.reindex_apply, Matrix.submatrix_apply, exchangeTwo] using hdiag (e 1)

private theorem parity_zero_cases (x : ZMod 4) (h : parityHom x = 0) :
    x = 0 ∨ x = 2 := by
  fin_cases x
  · exact Or.inl rfl
  · change ZMod.cast (1 : ZMod 4) = (0 : ZMod 2) at h
    norm_num at h
  · exact Or.inr rfl
  · change ZMod.cast (3 : ZMod 4) = (0 : ZMod 2) at h
    have h3 : ZMod.cast (3 : ZMod 4) = (1 : ZMod 2) := by decide
    rw [h3] at h
    exact (one_ne_zero h).elim

private theorem parity_one_cases (x : ZMod 4) (h : parityHom x = 1) :
    x = 1 ∨ x = 3 := by
  fin_cases x
  · change ZMod.cast (0 : ZMod 4) = (1 : ZMod 2) at h
    norm_num at h
  · exact Or.inl rfl
  · change ZMod.cast (2 : ZMod 4) = (1 : ZMod 2) at h
    rw [ZMod.cast_eq_val] at h
    norm_num at h
  · exact Or.inr rfl

private theorem finite_pivot_det (P : Matrix (Fin 2) (Fin 2) (ZMod 4))
    (hs : P.transpose = P) (hp : P.map parityHom = exchangeTwo) :
    P.det = 3 := by
  have h00 : parityHom (P 0 0) = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) => M 0 0) hp
    simpa [exchangeTwo] using h
  have h11 : parityHom (P 1 1) = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) => M 1 1) hp
    simpa [exchangeTwo] using h
  have h01 : parityHom (P 0 1) = 1 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) => M 0 1) hp
    simpa [exchangeTwo] using h
  have hsym : P 1 0 = P 0 1 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 4) => M 0 1) hs
    simpa using h
  rcases parity_zero_cases _ h00 with h00 | h00 <;>
    rcases parity_zero_cases _ h11 with h11 | h11 <;>
    rcases parity_one_cases _ h01 with h01 | h01 <;>
    simp only [Matrix.det_fin_two, h00, h11, h01, hsym] <;> decide

private theorem parity_zero_even_factor (x : ZMod 4) (h : parityHom x = 0) :
    ∃ y : ZMod 4, x = 2 * y := by
  rcases parity_zero_cases x h with rfl | rfl
  · exact ⟨0, by ring⟩
  · exact ⟨1, by ring⟩

private theorem even_matrix_det_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (ZMod 4)) (h : ∀ i j, parityHom (M i j) = 0)
    (hcard : 2 ≤ Fintype.card ι) : M.det = 0 := by
  classical
  choose B hB using fun i j => parity_zero_even_factor (M i j) (h i j)
  have hM : M = (2 : ZMod 4) • (Matrix.of B : Matrix ι ι (ZMod 4)) := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact hB i j
  rw [hM, Matrix.det_smul]
  have h2 : (2 : ZMod 4) ^ Fintype.card ι = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hcard
    rw [hk, pow_add]
    have h4 : (4 : ZMod 4) = 0 := by decide
    change (4 : ZMod 4) * 2 ^ k = 0
    rw [h4, zero_mul]
  rw [h2, zero_mul]

private theorem reindex_pivot_quadratic_parity {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : Matrix κ κ (ZMod 4)) (B : Matrix ι κ (ZMod 4))
    [Invertible P] (e : Fin 2 ≃ κ)
    (hp : (P.submatrix e e).map parityHom = exchangeTwo) (i : ι) :
    parityHom ((B * ⅟P * B.transpose) i i) = 0 := by
  letI : Invertible (P.submatrix e e) := Matrix.submatrixEquivInvertible P e e
  let B' : Matrix ι (Fin 2) (ZMod 4) := B.submatrix (Equiv.refl ι) e
  have hb : B * ⅟P * B.transpose =
      B' * ⅟(P.submatrix e e) * B'.transpose := by
    rw [Matrix.invOf_submatrix_equiv_eq]
    simp only [B', Matrix.transpose_submatrix]
    simp only [Matrix.submatrix_mul_equiv]
    ext r c
    rfl
  rw [hb]
  exact pivot_schur_diagonal_parity (P.submatrix e e) B' hp i

private theorem reindex_schur_conditions {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : Matrix κ κ (ZMod 4)) (B : Matrix ι κ (ZMod 4))
    (D : Matrix ι ι (ZMod 4)) [Invertible P] (e : Fin 2 ≃ κ)
    (hP : P.transpose = P)
    (hp : (P.submatrix e e).map parityHom = exchangeTwo)
    (hD : D.transpose = D) (hD2 : ∀ i, parityHom (D i i) = 0) :
    (D - B * ⅟P * B.transpose).transpose = D - B * ⅟P * B.transpose ∧
      ∀ i, parityHom ((D - B * ⅟P * B.transpose) i i) = 0 := by
  constructor
  · exact pivot_schur_symmetric P B D hP hD
  · intro i
    simp only [Matrix.sub_apply, map_sub, hD2 i,
      reindex_pivot_quadratic_parity P B e hp i, sub_self]

private theorem two_point_pivot_det {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : Matrix κ κ (ZMod 4)) (e : Fin 2 ≃ κ)
    (hs : P.transpose = P)
    (hp : (P.submatrix e e).map parityHom = exchangeTwo) :
    P.det = 3 := by
  have hs' : (P.submatrix e e).transpose = P.submatrix e e := by
    rw [Matrix.transpose_submatrix, hs]
  calc
    P.det = (P.submatrix e e).det := (Matrix.det_submatrix_equiv_self e P).symm
    _ = 3 := finite_pivot_det (P.submatrix e e) hs' hp

private theorem two_point_pivot_isUnit {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : Matrix κ κ (ZMod 4)) (e : Fin 2 ≃ κ)
    (hs : P.transpose = P)
    (hp : (P.submatrix e e).map parityHom = exchangeTwo) :
    IsUnit P.det := by
  rw [two_point_pivot_det P e hs hp]
  decide

private theorem two_point_schur_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (ZMod 4)) (hM : M.transpose = M)
    (hdiag : ∀ i, parityHom (M i i) = 0)
    (a b : ι) (hab : a ≠ b) (ho : parityHom (M a b) = 1) :
    ∃ E : Matrix {x : ι // ¬(x = a ∨ x = b)}
        {x : ι // ¬(x = a ∨ x = b)} (ZMod 4),
      M.det = 3 * E.det ∧ E.transpose = E ∧
        ∀ i, parityHom (E i i) = 0 := by
  classical
  let p : ι → Prop := fun x => x = a ∨ x = b
  let P := Matrix.toBlock M p p
  let B := Matrix.toBlock M (fun x => ¬p x) p
  let D := Matrix.toBlock M (fun x => ¬p x) (fun x => ¬p x)
  have hP : P.transpose = P := by
    ext i j
    have h := congrArg (fun N : Matrix ι ι (ZMod 4) => N i.1 j.1) hM
    simpa [P, Matrix.toBlock, Matrix.transpose_apply] using h
  have hD : D.transpose = D := by
    ext i j
    have h := congrArg (fun N : Matrix ι ι (ZMod 4) => N i.1 j.1) hM
    simpa [D, Matrix.toBlock, Matrix.transpose_apply] using h
  have hp : (P.submatrix (twoPointEquiv hab) (twoPointEquiv hab)).map parityHom =
      exchangeTwo := by
    apply parity_two_point_reindex P (twoPointEquiv hab)
    · intro i; exact hdiag i.1
    · intro i j hij
      rcases i.2 with hi | hi <;> rcases j.2 with hj | hj
      · exact (hij (Subtype.ext (hi.trans hj.symm))).elim
      · simpa [P, Matrix.toBlock, hi, hj] using ho
      · have hba : M b a = M a b := by
          have h := congrArg (fun N : Matrix ι ι (ZMod 4) => N a b) hM
          simpa using h
        simpa [P, Matrix.toBlock, hi, hj, hba] using ho
      · exact (hij (Subtype.ext (hi.trans hj.symm))).elim
  letI : Invertible P := Matrix.invertibleOfIsUnitDet P
    (two_point_pivot_isUnit P (twoPointEquiv hab) hP hp)
  let E := D - B * ⅟P * B.transpose
  refine ⟨E, ?_, ?_⟩
  · have hC : Matrix.toBlock M p (fun x => ¬p x) = B.transpose := by
      ext i j
      have h := congrArg (fun N : Matrix ι ι (ZMod 4) => N j.1 i.1) hM
      simpa [B, Matrix.toBlock, Matrix.transpose_apply] using h
    rw [Matrix.det_toBlock M p]
    change (Matrix.fromBlocks P (Matrix.toBlock M p (fun x => ¬p x)) B D).det =
      3 * E.det
    rw [hC, Matrix.det_fromBlocks₁₁, two_point_pivot_det P (twoPointEquiv hab) hP hp]
  · exact reindex_schur_conditions P B D (twoPointEquiv hab) hP hp hD
      (fun i => hdiag i.1)

private theorem card_two_point_complement {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) (hab : a ≠ b) :
    Fintype.card {x : ι // ¬(x = a ∨ x = b)} + 2 = Fintype.card ι := by
  classical
  have hle : 2 ≤ Fintype.card ι := by
    calc
      2 = Fintype.card {x : ι // x = a ∨ x = b} :=
        (Fintype.card_subtype_eq_or_eq_of_ne hab).symm
      _ ≤ Fintype.card ι := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  rw [Fintype.card_subtype_compl,
    Fintype.card_subtype_eq_or_eq_of_ne hab]
  omega

private theorem zmod_two_eq_one_of_ne_zero (z : ZMod 2) (h : z ≠ 0) : z = 1 := by
  fin_cases z
  · exact (h rfl).elim
  · rfl

private theorem even_symmetric_det_mod_four_aux :
    ∀ n : ℕ, ∀ (ι : Type u) [Fintype ι] [DecidableEq ι],
      ∀ M : Matrix ι ι (ZMod 4),
        Fintype.card ι = n → n % 4 = 0 →
        M.transpose = M → (∀ i, parityHom (M i i) = 0) →
        M.det = 0 ∨ M.det = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ι _ _ M hn hfour hs hd
    by_cases hzero : n = 0
    · right
      exact Matrix.det_eq_one_of_card_eq_zero (hn.trans hzero)
    have hcard4 : 4 ≤ n := by omega
    by_cases heven : ∀ i j, parityHom (M i j) = 0
    · left
      exact even_matrix_det_zero M heven (by omega)
    push Not at heven
    obtain ⟨a, b, habodd⟩ := heven
    have hab : a ≠ b := by
      intro heq
      subst b
      exact habodd (hd a)
    have ho : parityHom (M a b) = 1 := zmod_two_eq_one_of_ne_zero _ habodd
    obtain ⟨E, hdetE, hsE, hdE⟩ := two_point_schur_step M hs hd a b hab ho
    have hcardE : Fintype.card {x : ι // ¬(x = a ∨ x = b)} + 2 = n := by
      rw [card_two_point_complement a b hab, hn]
    by_cases hevenE : ∀ i j, parityHom (E i j) = 0
    · left
      rw [hdetE, even_matrix_det_zero E hevenE (by omega), mul_zero]
    push Not at hevenE
    obtain ⟨c, d, hcdodd⟩ := hevenE
    have hcd : c ≠ d := by
      intro heq
      subst d
      exact hcdodd (hdE c)
    have hco : parityHom (E c d) = 1 := zmod_two_eq_one_of_ne_zero _ hcdodd
    obtain ⟨F, hdetF, hsF, hdF⟩ := two_point_schur_step E hsE hdE c d hcd hco
    have hcardF : Fintype.card {x : {x : ι // ¬(x = a ∨ x = b)} //
        ¬(x = c ∨ x = d)} + 4 = n := by
      have h := card_two_point_complement c d hcd
      omega
    have hlt : Fintype.card {x : {x : ι // ¬(x = a ∨ x = b)} //
        ¬(x = c ∨ x = d)} < n := by omega
    have hfou : Fintype.card {x : {x : ι // ¬(x = a ∨ x = b)} //
        ¬(x = c ∨ x = d)} % 4 = 0 := by omega
    rcases ih _ hlt _ F rfl hfou hsF hdF with hF | hF
    · left
      rw [hdetE, hdetF, hF, mul_zero, mul_zero]
    · right
      rw [hdetE, hdetF, hF]
      decide

private theorem even_symmetric_det_mod_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (ZMod 4)) (hs : M.transpose = M)
    (hd : ∀ i, parityHom (M i i) = 0)
    (hcard : Fintype.card ι % 4 = 0) : M.det = 0 ∨ M.det = 1 :=
  even_symmetric_det_mod_four_aux (Fintype.card ι) ι M rfl hcard hs hd

private theorem det_sub_rank_one_of_zero_quadratic {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (ZMod 4)) (W : Matrix ι (Fin 1) (ZMod 4))
    (hs : M.transpose = M) (hq : W.transpose * M * W = 0) :
    (M - (M * W) * (M * W).transpose).det = M.det := by
  have ht : (M * W).transpose = W.transpose * M := by
    rw [Matrix.transpose_mul, hs]
  rw [ht]
  have hfact : M - (M * W) * (W.transpose * M) =
      M * (1 - W * (W.transpose * M)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  rw [hfact, Matrix.det_mul, Matrix.det_one_sub_mul_comm]
  have hzero : (W.transpose * M) * W = 0 := by
    simpa only [Matrix.mul_assoc] using hq
  rw [hzero, sub_zero, Matrix.det_one, mul_one]

private theorem rank_one_even_diagonal {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (ZMod 4)) (W : Matrix ι (Fin 1) (ZMod 4))
    (hchar : ∀ i, parityHom (M i i) = parityHom ((M * W) i 0)) :
    ∀ i, parityHom ((M - (M * W) * (M * W).transpose) i i) = 0 := by
  intro i
  have houter : ((M * W) * (M * W).transpose) i i = ((M * W) i 0) ^ 2 := by
    simp [Matrix.mul_apply, Matrix.transpose_apply, pow_two, mul_comm]
  rw [Matrix.sub_apply, houter, map_sub, map_pow, ZMod.pow_card, ← hchar i, sub_self]

private theorem rank_one_symmetric {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (ZMod 4)) (W : Matrix ι (Fin 1) (ZMod 4))
    (hs : M.transpose = M) :
    (M - (M * W) * (M * W).transpose).transpose =
      M - (M * W) * (M * W).transpose := by
  rw [Matrix.transpose_sub, hs, Matrix.transpose_mul, Matrix.transpose_transpose]

private theorem characteristic_matrix_det_mod_four {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (ZMod 4)) (W : Matrix ι (Fin 1) (ZMod 4))
    (hs : M.transpose = M) (hq : W.transpose * M * W = 0)
    (hchar : ∀ i, parityHom (M i i) = parityHom ((M * W) i 0))
    (hcard : Fintype.card ι % 4 = 0) : M.det = 0 ∨ M.det = 1 := by
  let C := M - (M * W) * (M * W).transpose
  have hd := rank_one_even_diagonal M W hchar
  have hc := even_symmetric_det_mod_four C (rank_one_symmetric M W hs) hd hcard
  rw [det_sub_rank_one_of_zero_quadratic M W hs hq] at hc
  exact hc

private theorem stabilized_characteristic_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℕ) (M : Matrix ι ι (ZMod 4)) (W : Matrix ι (Fin 1) (ZMod 4))
    (hs : M.transpose = M)
    (hq : (W.transpose * M * W) 0 0 = (Fintype.card ι : ZMod 4))
    (hchar : ∀ i, parityHom (M i i) = parityHom ((M * W) i 0))
    (hcard : (r + Fintype.card ι) % 4 = 0) : M.det = 0 ∨ M.det = 1 := by
  let G : Matrix (Fin r ⊕ ι) (Fin r ⊕ ι) (ZMod 4) :=
    Matrix.fromBlocks 1 0 0 M
  let V : Matrix (Fin r ⊕ ι) (Fin 1) (ZMod 4) :=
    fun i _ => Sum.elim (fun _ : Fin r => 1) (fun j => W j 0) i
  have hG : G.transpose = G := by
    simp [G, Matrix.fromBlocks_transpose, hs]
  have hmulL (i : Fin r) : (G * V) (Sum.inl i) 0 = 1 := by
    simp [G, V, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hmulR (i : ι) : (G * V) (Sum.inr i) 0 = (M * W) i 0 := by
    simp [G, V, Matrix.mul_apply, Fintype.sum_sum_type]
  have hcharG : ∀ i, parityHom (G i i) = parityHom ((G * V) i 0) := by
    intro i
    cases i with
    | inl j => simp [G, hmulL j]
    | inr j => simpa [G, hmulR j] using hchar j
  have hquadratic : V.transpose * G * V = 0 := by
    have hsum : (∑ i : ι, W i 0 * (M * W) i 0) = (Fintype.card ι : ZMod 4) := by
      calc
        _ = (W.transpose * (M * W)) 0 0 := by
          simp [Matrix.mul_apply, Matrix.transpose_apply]
        _ = (W.transpose * M * W) 0 0 := by rw [Matrix.mul_assoc]
        _ = _ := hq
    have hmod : (r : ZMod 4) + (Fintype.card ι : ZMod 4) = 0 := by
      rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero hcard
    ext i j
    fin_cases i
    fin_cases j
    calc
      (V.transpose * G * V) 0 0 = ∑ x, V x 0 * (G * V) x 0 := by
        rw [Matrix.mul_assoc]
        simp [Matrix.mul_apply, Matrix.transpose_apply]
      _ = (r : ZMod 4) + ∑ x : ι, W x 0 * (M * W) x 0 := by
        rw [Fintype.sum_sum_type]
        simp [V, hmulL, hmulR]
      _ = 0 := by rw [hsum]; exact hmod
  have hc : Fintype.card (Fin r ⊕ ι) % 4 = 0 := by
    simpa using hcard
  have hdet := characteristic_matrix_det_mod_four G V hG hquadratic hcharG hc
  simpa [G, Matrix.det_fromBlocks_zero₂₁] using hdet

private local instance algebraIntModule (A : Type*) [CommRing A] [Algebra ℤ A] :
    Module ℤ A := Algebra.toModule

private theorem basis_trace_quadratic {A ι : Type*} [CommRing A] [Algebra ℤ A]
    [Fintype ι] [DecidableEq ι]
    (b : @Basis ι ℤ A _ _ (Algebra.toModule)) :
    ∑ i, b.repr 1 i * Algebra.trace ℤ A (b i) = (Fintype.card ι : ℤ) := by
  calc
    _ = Algebra.trace ℤ A (∑ i, b.repr 1 i • b i) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_zsmul, smul_eq_mul]
    _ = Algebra.trace ℤ A 1 := by
      have h := b.sum_repr 1
      simpa [Algebra.smul_def, zsmul_eq_mul, algebraMap_int_eq] using
        congrArg (Algebra.trace ℤ A) h
    _ = _ := by simpa using Algebra.trace_algebraMap_of_basis b (1 : ℤ)

theorem algNTex_4_5_2 (K : Type*) [Field K] [NumberField K] :
    NumberField.discr K ≡ 0 [ZMOD 4] ∨ NumberField.discr K ≡ 1 [ZMOD 4] := by
  classical
  let b := RingOfIntegers.basis K
  let T : Matrix (Module.Free.ChooseBasisIndex ℤ (𝓞 K))
      (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) ℤ := Algebra.traceMatrix ℤ b
  let M := T.map (Int.castRingHom (ZMod 4))
  let W : Matrix (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) (Fin 1) (ZMod 4) :=
    fun i _ => (b.repr 1 i : ZMod 4)
  have hs : M.transpose = M := by
    ext i j
    simp [M, T, Algebra.traceMatrix_apply, Algebra.traceForm_apply, mul_comm]
  have hvec (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) :
      (M * W) i 0 = (Algebra.trace ℤ (𝓞 K) (b i) : ZMod 4) := by
    have h := congrFun (Algebra.traceMatrix_of_basis_mulVec b 1) i
    simp only [one_mul] at h
    simpa [M, W, T, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Matrix.map_apply] using congrArg (fun z : ℤ => (z : ZMod 4)) h
  have hq : (W.transpose * M * W) 0 0 =
      (Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) : ZMod 4) := by
    have hsum : (∑ i, W i 0 * (M * W) i 0) =
        (Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) : ZMod 4) := by
      calc
        _ = ∑ i, ((b.repr 1 i * Algebra.trace ℤ (𝓞 K) (b i) : ℤ) : ZMod 4) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hvec]
          simp [W]
        _ = ((∑ i, b.repr 1 i * Algebra.trace ℤ (𝓞 K) (b i) : ℤ) : ZMod 4) := by
          simp
        _ = _ := by rw [basis_trace_quadratic b]; norm_cast
    calc
      _ = (W.transpose * (M * W)) 0 0 := by rw [Matrix.mul_assoc]
      _ = ∑ i, W i 0 * (M * W) i 0 := by
        simp [Matrix.mul_apply, Matrix.transpose_apply]
      _ = _ := hsum
  have hchar (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) :
      parityHom (M i i) = parityHom ((M * W) i 0) := by
    rw [hvec]
    have hi := number_field_trace_matrix_diag_mod_two K i
    simpa [M, T, b, parityHom, ZMod.pow_card] using hi
  let r := (4 - Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) % 4) % 4
  have hcard : (r + Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K))) % 4 = 0 := by
    dsimp [r]
    omega
  have hdet := stabilized_characteristic_det r M W hs hq hchar hcard
  rcases hdet with hdet | hdet
  · left
    apply (ZMod.intCast_eq_intCast_iff (NumberField.discr K) 0 4).mp
    have hcast := (Int.castRingHom (ZMod 4)).map_det T
    have hzero : ((T.det : ℤ) : ZMod 4) = 0 := hcast.trans (by simpa [M] using hdet)
    simpa [T, b, Algebra.discr_def] using hzero
  · right
    apply (ZMod.intCast_eq_intCast_iff (NumberField.discr K) 1 4).mp
    have hcast := (Int.castRingHom (ZMod 4)).map_det T
    have hone : ((T.det : ℤ) : ZMod 4) = 1 := hcast.trans (by simpa [M] using hdet)
    simpa [T, b, Algebra.discr_def] using hone

end AlgNTex_4_5_2
