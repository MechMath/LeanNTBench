import Mathlib
import Mathlib.RingTheory.Polynomial.Wronskian

namespace NT0424Auxiliary

private lemma clear_vector_denominators {ι : Type*} [Fintype ι] (v : ι → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ w : ι → ℤ,
      ∀ i, (w i : ℚ) = (D : ℚ) * v i := by
  classical
  let D : ℕ := ∏ i : ι, (v i).den
  have hD : 0 < D := Finset.prod_pos fun i _ => (v i).pos
  refine ⟨D, hD, fun i => (v i).num * ((D / (v i).den : ℕ) : ℤ), ?_⟩
  intro i
  have hdiv : (v i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hden : (v i).den * (D / (v i).den) = D := Nat.mul_div_cancel' hdiv
  change (((v i).num * ((D / (v i).den : ℕ) : ℤ) : ℤ) : ℚ) = (D : ℚ) * v i
  have hden0 : ((v i).den : ℚ) ≠ 0 := by positivity
  have hcast : ((D / (v i).den : ℕ) : ℚ) = (D : ℚ) / ((v i).den : ℚ) := by
    apply (eq_div_iff hden0).2
    exact_mod_cast ((mul_comm (D / (v i).den) (v i).den).trans hden)
  calc
    (((v i).num * ((D / (v i).den : ℕ) : ℤ) : ℤ) : ℚ) =
        ((v i).num : ℚ) * ((D / (v i).den : ℕ) : ℚ) := by
          simp only [Int.cast_mul, Int.cast_natCast]
    _ = ((v i).num : ℚ) * ((D : ℚ) / ((v i).den : ℚ)) := by rw [hcast]
    _ = (D : ℚ) * (((v i).num : ℚ) / ((v i).den : ℚ)) := by ring
    _ = (D : ℚ) * v i := by rw [Rat.num_div_den]

private lemma integer_kernel_of_more_columns {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hcard : Fintype.card κ < Fintype.card ι)
    (A : Matrix κ ι ℤ) :
    ∃ w : ι → ℤ, w ≠ 0 ∧ A.mulVec w = 0 := by
  classical
  let B : Matrix κ ι ℚ := A.map (Int.castRingHom ℚ)
  have hdim : Module.finrank ℚ (κ → ℚ) < Module.finrank ℚ (ι → ℚ) := by
    simpa using hcard
  obtain ⟨v, hv, hv0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := B.mulVecLin) hdim)
  obtain ⟨D, hD, w, hw⟩ := clear_vector_denominators v
  refine ⟨w, ?_, ?_⟩
  · intro hw0
    apply hv0
    funext i
    have hwi := hw i
    simp [hw0] at hwi
    rcases hwi with h | h
    · exact False.elim (hD.ne' (by exact_mod_cast h))
    · exact h
  · funext i
    have hker : B.mulVec v = 0 := by simpa using hv
    have hi : (B.mulVec v) i = 0 := congrFun hker i
    have hiw : ((A.mulVec w i : ℤ) : ℚ) = (D : ℚ) * (B.mulVec v i) := by
      calc
        ((A.mulVec w i : ℤ) : ℚ) =
            ∑ j : ι, (A i j : ℚ) * (w j : ℚ) := by
              simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
        _ = ∑ j : ι, (A i j : ℚ) * ((D : ℚ) * v j) := by
              congr 1; ext j; rw [hw]
        _ = (D : ℚ) * (B.mulVec v i) := by
              simp only [B, Matrix.mulVec, dotProduct, Matrix.map_apply]
              rw [Finset.mul_sum]
              congr 1; ext j
              change (A i j : ℚ) * ((D : ℚ) * v j) =
                (D : ℚ) * ((A i j : ℚ) * v j)
              ring
    apply Int.cast_injective (α := ℚ)
    simpa only [hi, mul_zero, Int.cast_zero] using hiw

private def constraintMatrix (b : ℤ) (n m : ℕ) :
    Matrix (Fin n × Fin 3) (Fin (m + n + 1) ⊕ Fin (m + n + 1)) ℤ :=
  fun row col =>
    let t := row.1.val
    let l := row.2.val
    match col with
    | Sum.inl i =>
      if t ≤ i.val ∧ (i.val - t) % 3 = l then
        (Nat.choose i.val t : ℤ) * b ^ ((i.val - t) / 3)
      else 0
    | Sum.inr i =>
      if t ≤ i.val ∧ (i.val - t + 1) % 3 = l then
        (Nat.choose i.val t : ℤ) * b ^ ((i.val - t + 1) / 3)
      else 0

private lemma auxiliary_coefficient_kernel (b : ℤ) (n : ℕ) (hn : 3 ≤ n) :
    let m := 2 * n / 3
    ∃ w : Fin (m + n + 1) ⊕ Fin (m + n + 1) → ℤ,
      w ≠ 0 ∧ (constraintMatrix b n m).mulVec w = 0 := by
  dsimp
  apply integer_kernel_of_more_columns
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum]
  omega

private lemma pow_mod_three (b : ℤ) (β : ℝ) (hβ : β ^ 3 = (b : ℝ)) (j : ℕ) :
    β ^ j = (b : ℝ) ^ (j / 3) * β ^ (j % 3) := by
  have hj : j = 3 * (j / 3) + j % 3 := by omega
  conv_lhs => rw [hj, pow_add, pow_mul, hβ]

private lemma bounded_integer_kernel {ι κ : Type*} [Fintype ι] [Fintype κ] (H K : ℕ)
    (A : Matrix κ ι ℤ)
    (himage : ∀ t : ι → Fin (2 * H + 1),
      ∀ i : κ, |A.mulVec (fun j => (t j : ℤ) - (H : ℤ)) i| ≤ (K : ℤ))
    (hcard : (2 * K + 1) ^ Fintype.card κ < (2 * H + 1) ^ Fintype.card ι) :
    ∃ w : ι → ℤ, w ≠ 0 ∧ A.mulVec w = 0 ∧
      ∀ j, |w j| ≤ (2 * H : ℕ) := by
  classical
  let x (t : ι → Fin (2 * H + 1)) : ι → ℤ :=
    fun j => (t j : ℤ) - (H : ℤ)
  let f (t : ι → Fin (2 * H + 1)) : κ → Fin (2 * K + 1) :=
    fun i => ⟨(A.mulVec (x t) i + (K : ℤ)).toNat, by
      have h := himage t i
      have hlo : -(K : ℤ) ≤ A.mulVec (x t) i := (abs_le.mp h).1
      have hhi : A.mulVec (x t) i ≤ (K : ℤ) := (abs_le.mp h).2
      have hKcast : ((2 * K + 1 : ℕ) : ℤ) = 2 * (K : ℤ) + 1 := by push_cast; ring
      have hnonneg : 0 ≤ A.mulVec (x t) i + (K : ℤ) := by linarith
      rw [Int.toNat_lt]
      · rw [hKcast]
        linarith
      · exact hnonneg⟩
  have hcard' : Fintype.card (κ → Fin (2 * K + 1)) <
      Fintype.card (ι → Fin (2 * H + 1)) := by simpa using hcard
  obtain ⟨t, s, hts, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard'
  let w : ι → ℤ := x t - x s
  refine ⟨w, ?_, ?_, ?_⟩
  · intro hw0
    apply hts
    funext j
    have hj := congrFun hw0 j
    dsimp [w, x] at hj
    apply Fin.ext
    dsimp
    omega
  · have hAx : A.mulVec (x t) = A.mulVec (x s) := by
      funext i
      have hi := congrFun heq i
      have hit := himage t i
      have his := himage s i
      have hit0 : 0 ≤ A.mulVec (x t) i + (K : ℤ) := by
        have := (abs_le.mp hit).1
        linarith
      have his0 : 0 ≤ A.mulVec (x s) i + (K : ℤ) := by
        have := (abs_le.mp his).1
        linarith
      dsimp [f] at hi
      have hi' := congrArg Fin.val hi
      dsimp at hi'
      have hi'' := congrArg (fun z : ℕ => (z : ℤ)) hi'
      dsimp at hi''
      rw [Int.toNat_of_nonneg hit0, Int.toNat_of_nonneg his0] at hi''
      omega
    change A.mulVec (x t - x s) = 0
    rw [Matrix.mulVec_sub, sub_eq_zero]
    exact hAx
  · intro j
    dsimp [w, x]
    have ht := (t j).isLt
    have hs := (s j).isLt
    have ht' : (t j : ℤ) ≤ (2 * H : ℕ) := by exact_mod_cast (Nat.le_of_lt_succ ht)
    have hs' : (s j : ℤ) ≤ (2 * H : ℕ) := by exact_mod_cast (Nat.le_of_lt_succ hs)
    have ht0 : 0 ≤ (t j : ℤ) := by positivity
    have hs0 : 0 ≤ (s j : ℤ) := by positivity
    dsimp [x] at *
    rw [abs_le]
    constructor <;> omega

private lemma mulVec_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (H L : ℕ) (A : Matrix κ ι ℤ)
    (hA : ∀ i j, |A i j| ≤ (L : ℤ))
    (t : ι → Fin (2 * H + 1)) (i : κ) :
    |A.mulVec (fun j => (t j : ℤ) - (H : ℤ)) i| ≤
      (Fintype.card ι * L * H : ℕ) := by
  rw [Matrix.mulVec, dotProduct]
  calc
    |∑ j : ι, A i j * ((t j : ℤ) - (H : ℤ))| ≤
        ∑ j : ι, |A i j * ((t j : ℤ) - (H : ℤ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : ι, ((L * H : ℕ) : ℤ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      have ht := (t j).isLt
      have ht' : (t j : ℤ) ≤ (2 * H : ℕ) := by exact_mod_cast (Nat.le_of_lt_succ ht)
      have ht0 : 0 ≤ (t j : ℤ) := by positivity
      have hx : |(t j : ℤ) - (H : ℤ)| ≤ (H : ℤ) := by
        rw [abs_le]
        constructor <;> omega
      have hL : 0 ≤ (L : ℤ) := by positivity
      exact mul_le_mul (hA i j) hx (abs_nonneg _) hL
    _ = (Fintype.card ι * L * H : ℕ) := by simp; ring

private lemma bounded_integer_kernel_of_entries {ι κ : Type*} [Fintype ι] [Fintype κ]
    (H L : ℕ) (A : Matrix κ ι ℤ)
    (hA : ∀ i j, |A i j| ≤ (L : ℤ))
    (hcard : (2 * (Fintype.card ι * L * H) + 1) ^ Fintype.card κ <
      (2 * H + 1) ^ Fintype.card ι) :
    ∃ w : ι → ℤ, w ≠ 0 ∧ A.mulVec w = 0 ∧
      ∀ j, |w j| ≤ (2 * H : ℕ) :=
  bounded_integer_kernel H (Fintype.card ι * L * H) A (mulVec_bound H L A hA) hcard

private lemma pigeonhole_card_bound (M N L E : ℕ) (hMN : M < N) (hL : 0 < L)
    (hE : M ≤ E * (N - M)) :
    let H := (4 * N * L) ^ E
    (2 * (N * L * H) + 1) ^ M < (2 * H + 1) ^ N := by
  dsimp
  let T := N * L
  let H := (4 * T) ^ E
  have hT : 0 < T := mul_pos (by omega) hL
  have hH : 0 < H := pow_pos (by dsimp [T]; positivity) _
  have hbase : 2 * T * H + 1 ≤ 3 * T * H := by
    have : 1 ≤ T * H := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hT.ne' hH.ne')
    calc
      2 * T * H + 1 ≤ 2 * T * H + T * H := Nat.add_le_add_left this _
      _ = 3 * T * H := by ring
  have hpow : (3 * T) ^ M ≤ H ^ (N - M) := by
    calc
      (3 * T) ^ M ≤ (4 * T) ^ M := Nat.pow_le_pow_left (by omega) _
      _ ≤ (4 * T) ^ (E * (N - M)) := Nat.pow_le_pow_right (by positivity) hE
      _ = H ^ (N - M) := by rw [← pow_mul]
  have hstrict : (3 * T) ^ M * H ^ M < (2 * H) ^ N := by
    calc
      (3 * T) ^ M * H ^ M ≤ H ^ (N - M) * H ^ M := Nat.mul_le_mul_right _ hpow
      _ = H ^ ((N - M) + M) := by rw [← pow_add]
      _ = H ^ N := by congr; omega
      _ < (2 * H) ^ N := Nat.pow_lt_pow_left (by omega) (by omega)
  have hmain : (2 * (N * L * H) + 1) ^ M < (2 * H + 1) ^ N := calc
    (2 * (N * L * H) + 1) ^ M = (2 * T * H + 1) ^ M := by simp [T]; ring
    _ ≤ (3 * T * H) ^ M := Nat.pow_le_pow_left hbase _
    _ = (3 * T) ^ M * H ^ M := by rw [mul_pow]
    _ < (2 * H) ^ N := hstrict
    _ ≤ (2 * H + 1) ^ N := Nat.pow_le_pow_left (by omega) _
  simpa [H, T, mul_assoc] using hmain

private lemma choose_power_bound (b D i t : ℕ) (hb : 0 < b) (hi : i ≤ D)
    (e : ℕ) (he : e ≤ D + 1) :
    i.choose t * b ^ e ≤ (2 * b) ^ (D + 1) := by
  have hc : i.choose t ≤ 2 ^ (D + 1) :=
    (Nat.choose_le_two_pow i t).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hp : b ^ e ≤ b ^ (D + 1) := Nat.pow_le_pow_right hb he
  calc
    i.choose t * b ^ e ≤ 2 ^ (D + 1) * b ^ (D + 1) := Nat.mul_le_mul hc hp
    _ = (2 * b) ^ (D + 1) := by rw [mul_pow]

private lemma constraintMatrix_entry_bound (b : ℤ) (hb : 0 < b) (n m : ℕ)
    (r : Fin n × Fin 3) (c : Fin (m + n + 1) ⊕ Fin (m + n + 1)) :
    |constraintMatrix b n m r c| ≤ (2 * b.toNat) ^ (m + n + 1) := by
  let D := m + n
  have hbn : 0 < b.toNat := by omega
  have hbabs : |b| = b := abs_of_pos hb
  cases c with
  | inl i =>
      dsimp [constraintMatrix]
      split_ifs with h
      · have he : (i.val - r.1.val) / 3 ≤ D + 1 := by omega
        have hnat := choose_power_bound b.toNat D i.val r.1.val hbn (by omega)
          ((i.val - r.1.val) / 3) he
        rw [abs_mul, abs_pow, hbabs]
        have hbcast : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb.le
        rw [← hbcast]
        exact_mod_cast hnat
      · simp
  | inr i =>
      dsimp [constraintMatrix]
      split_ifs with h
      · have he : (i.val - r.1.val + 1) / 3 ≤ D + 1 := by omega
        have hnat := choose_power_bound b.toNat D i.val r.1.val hbn (by omega)
          ((i.val - r.1.val + 1) / 3) he
        rw [abs_mul, abs_pow, hbabs]
        have hbcast : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb.le
        rw [← hbcast]
        exact_mod_cast hnat
      · simp

private lemma bounded_auxiliary_coefficient_kernel (b : ℤ) (hb : 0 < b)
    (n : ℕ) (hn : 3 ≤ n) :
    let m := 2 * n / 3
    let L := (2 * b.toNat) ^ (m + n + 1)
    let N := 2 * (m + n + 1)
    let H := (4 * N * L) ^ 9
    ∃ w : Fin (m + n + 1) ⊕ Fin (m + n + 1) → ℤ,
      w ≠ 0 ∧ (constraintMatrix b n m).mulVec w = 0 ∧
        ∀ j, |w j| ≤ (2 * H : ℕ) := by
  dsimp
  let m := 2 * n / 3
  let L := (2 * b.toNat) ^ (m + n + 1)
  let N := 2 * (m + n + 1)
  let H := (4 * N * L) ^ 9
  have hcard : Fintype.card (Fin n × Fin 3) <
      Fintype.card (Fin (m + n + 1) ⊕ Fin (m + n + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum]
    dsimp [m]
    omega
  have hbn : 0 < b.toNat := by omega
  have hL : 0 < L := by dsimp [L]; positivity
  have hp := pigeonhole_card_bound (Fintype.card (Fin n × Fin 3))
    (Fintype.card (Fin (m + n + 1) ⊕ Fin (m + n + 1))) L 9 hcard hL (by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum]
      dsimp [m]
      omega)
  have hH : H = (4 * Fintype.card (Fin (m + n + 1) ⊕ Fin (m + n + 1)) * L) ^ 9 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum]
    dsimp [H, N]
    congr 1 <;> ring
  apply bounded_integer_kernel_of_entries H L (constraintMatrix b n m)
  · exact constraintMatrix_entry_bound b hb n m
  · rw [hH]
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum] using hp

private lemma power_residue_sum (b : ℤ) (β : ℝ) (hβ : β ^ 3 = (b : ℝ))
    (D t s : ℕ) (u : Fin (D + 1) → ℤ) :
    (∑ i : Fin (D + 1), if t ≤ i.val then
      (Nat.choose i.val t : ℝ) * (u i : ℝ) * β ^ (i.val - t + s) else 0) =
    ∑ l : Fin 3,
      ((∑ i : Fin (D + 1), if t ≤ i.val ∧ (i.val - t + s) % 3 = l.val then
        (Nat.choose i.val t : ℤ) * b ^ ((i.val - t + s) / 3) * u i else 0 : ℤ) : ℝ) *
        β ^ l.val := by
  classical
  calc
    _ = ∑ i : Fin (D + 1), ∑ l : Fin 3,
        if t ≤ i.val ∧ (i.val - t + s) % 3 = l.val then
          (Nat.choose i.val t : ℝ) * (b : ℝ) ^ ((i.val - t + s) / 3) *
            (u i : ℝ) * β ^ l.val else 0 := by
            congr 1
            ext i
            by_cases hi : t ≤ i.val
            · simp only [if_pos hi]
              rw [pow_mod_three b β hβ]
              simp only [hi, true_and]
              let l₀ : Fin 3 := ⟨(i.val - t + s) % 3, Nat.mod_lt _ (by decide)⟩
              have hcond (l : Fin 3) : (i.val - t + s) % 3 = l.val ↔ l = l₀ := by
                simp only [Fin.ext_iff, l₀]
                exact eq_comm
              simp_rw [hcond]
              rw [Finset.sum_ite_eq']
              simp only [Finset.mem_univ, if_true]
              ring
            · simp [hi]
    _ = ∑ l : Fin 3, ∑ i : Fin (D + 1),
        if t ≤ i.val ∧ (i.val - t + s) % 3 = l.val then
          (Nat.choose i.val t : ℝ) * (b : ℝ) ^ ((i.val - t + s) / 3) *
            (u i : ℝ) * β ^ l.val else 0 := Finset.sum_comm
    _ = _ := by
      congr 1
      ext l
      calc
        _ = (∑ i : Fin (D + 1),
            if t ≤ i.val ∧ (i.val - t + s) % 3 = l.val then
              (Nat.choose i.val t : ℝ) * (b : ℝ) ^ ((i.val - t + s) / 3) *
                (u i : ℝ) else 0) * β ^ l.val := by
                  rw [Finset.sum_mul]
                  congr 1; ext i; split_ifs <;> ring
        _ = _ := by
          congr 1
          rw [Int.cast_sum]
          congr 1; ext i; split_ifs <;> push_cast <;> ring

private lemma constraint_row_eq (b : ℤ) (n m : ℕ)
    (w : Fin (m + n + 1) ⊕ Fin (m + n + 1) → ℤ)
    (t : Fin n) (l : Fin 3) :
    (constraintMatrix b n m).mulVec w (t, l) =
      (∑ i : Fin (m + n + 1),
        if t.val ≤ i.val ∧ (i.val - t.val) % 3 = l.val then
          (Nat.choose i.val t.val : ℤ) * b ^ ((i.val - t.val) / 3) * w (Sum.inl i)
        else 0) +
      (∑ i : Fin (m + n + 1),
        if t.val ≤ i.val ∧ (i.val - t.val + 1) % 3 = l.val then
          (Nat.choose i.val t.val : ℤ) * b ^ ((i.val - t.val + 1) / 3) * w (Sum.inr i)
        else 0) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    simp [constraintMatrix, mul_assoc]

private lemma auxiliary_jet_vanish (b : ℤ) (n m : ℕ)
    (w : Fin (m + n + 1) ⊕ Fin (m + n + 1) → ℤ)
    (hw : (constraintMatrix b n m).mulVec w = 0)
    (β : ℝ) (hβ : β ^ 3 = (b : ℝ)) (t : Fin n) :
    (∑ i : Fin (m + n + 1), if t.val ≤ i.val then
      (Nat.choose i.val t.val : ℝ) * (w (Sum.inl i) : ℝ) * β ^ (i.val - t.val)
      else 0) +
    (∑ i : Fin (m + n + 1), if t.val ≤ i.val then
      (Nat.choose i.val t.val : ℝ) * (w (Sum.inr i) : ℝ) * β ^ (i.val - t.val + 1)
      else 0) = 0 := by
  have hU := power_residue_sum b β hβ (m + n) t.val 0 (fun i => w (Sum.inl i))
  simp only [Nat.add_zero] at hU
  have hV := power_residue_sum b β hβ (m + n) t.val 1 (fun i => w (Sum.inr i))
  rw [hU, hV]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro l _
  rw [← add_mul]
  have hrow := congrFun hw (t, l)
  rw [constraint_row_eq] at hrow
  have hrowR := congrArg (fun z : ℤ => (z : ℝ)) hrow
  simpa only [Int.cast_add, Pi.zero_apply, Int.cast_zero, zero_mul] using
    congrArg (fun z : ℝ => z * β ^ l.val) hrowR

private noncomputable def auxiliaryPoly (D : ℕ) (u : Fin (D + 1) → ℤ) : Polynomial ℝ :=
  ∑ i : Fin (D + 1), Polynomial.monomial i.val (u i : ℝ)

private lemma eval_hasseDeriv_auxiliaryPoly (D t : ℕ)
    (u : Fin (D + 1) → ℤ) (β : ℝ) :
    (Polynomial.hasseDeriv t (auxiliaryPoly D u)).eval β =
      ∑ i : Fin (D + 1), if t ≤ i.val then
        (Nat.choose i.val t : ℝ) * (u i : ℝ) * β ^ (i.val - t) else 0 := by
  classical
  simp only [auxiliaryPoly, map_sum, Polynomial.eval_finset_sum,
    Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : t ≤ i.val
  · simp only [if_pos hi]
  · have hc : i.val.choose t = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hi, hc]

private lemma auxiliaryPoly_coeff (D : ℕ) (u : Fin (D + 1) → ℤ)
    (i : Fin (D + 1)) :
    (auxiliaryPoly D u).coeff i.val = (u i : ℝ) := by
  classical
  simp only [auxiliaryPoly, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
  simp_rw [Fin.val_inj]
  rw [Finset.sum_ite_eq']
  simp

private lemma auxiliaryPoly_natDegree_le (D : ℕ) (u : Fin (D + 1) → ℤ) :
    (auxiliaryPoly D u).natDegree ≤ D := by
  classical
  unfold auxiliaryPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_monomial_le (u i : ℝ)).trans (by omega)

private lemma auxiliaryPoly_pair_ne_zero {D : ℕ}
    (w : Fin (D + 1) ⊕ Fin (D + 1) → ℤ) (hw : w ≠ 0) :
    auxiliaryPoly D (fun i => w (Sum.inl i)) ≠ 0 ∨
      auxiliaryPoly D (fun i => w (Sum.inr i)) ≠ 0 := by
  by_contra h
  push Not at h
  apply hw
  funext j
  cases j with
  | inl i =>
      have hc := auxiliaryPoly_coeff D (fun i => w (Sum.inl i)) i
      rw [h.1, Polynomial.coeff_zero] at hc
      exact_mod_cast hc.symm
  | inr i =>
      have hc := auxiliaryPoly_coeff D (fun i => w (Sum.inr i)) i
      rw [h.2, Polynomial.coeff_zero] at hc
      exact_mod_cast hc.symm

private lemma auxiliary_polynomial_vanish (b : ℤ) (n m : ℕ)
    (w : Fin (m + n + 1) ⊕ Fin (m + n + 1) → ℤ)
    (hw : (constraintMatrix b n m).mulVec w = 0)
    (β : ℝ) (hβ : β ^ 3 = (b : ℝ)) (t : Fin n) :
    (Polynomial.hasseDeriv t.val
      (auxiliaryPoly (m + n) (fun i => w (Sum.inl i)) +
        β • auxiliaryPoly (m + n) (fun i => w (Sum.inr i)))).eval β = 0 := by
  rw [map_add, map_smul, Polynomial.eval_add, Polynomial.eval_smul,
    smul_eq_mul, eval_hasseDeriv_auxiliaryPoly,
    eval_hasseDeriv_auxiliaryPoly]
  have hjet := auxiliary_jet_vanish b n m w hw β hβ t
  rw [Finset.mul_sum]
  convert hjet using 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : t.val ≤ i.val
  · simp only [if_pos hi]
    rw [pow_succ]
    ring
  · simp [hi]

private lemma exists_bounded_auxiliary_polynomials (b : ℤ) (hb : 0 < b)
    (β : ℝ) (hβ : β ^ 3 = (b : ℝ)) (n : ℕ) (hn : 3 ≤ n) :
    let m := 2 * n / 3
    let D := m + n
    let L := (2 * b.toNat) ^ (D + 1)
    let N := 2 * (D + 1)
    let H := (4 * N * L) ^ 9
    ∃ w : Fin (D + 1) ⊕ Fin (D + 1) → ℤ,
      (∀ j, |w j| ≤ (2 * H : ℕ)) ∧
      (auxiliaryPoly D (fun i => w (Sum.inl i)) ≠ 0 ∨
        auxiliaryPoly D (fun i => w (Sum.inr i)) ≠ 0) ∧
      (auxiliaryPoly D (fun i => w (Sum.inl i))).natDegree ≤ D ∧
      (auxiliaryPoly D (fun i => w (Sum.inr i))).natDegree ≤ D ∧
      ∀ t : Fin n,
        (Polynomial.hasseDeriv t.val
          (auxiliaryPoly D (fun i => w (Sum.inl i)) +
            β • auxiliaryPoly D (fun i => w (Sum.inr i)))).eval β = 0 := by
  dsimp
  obtain ⟨w, hw0, hwker, hwb⟩ := bounded_auxiliary_coefficient_kernel b hb n hn
  refine ⟨w, hwb, auxiliaryPoly_pair_ne_zero w hw0,
    auxiliaryPoly_natDegree_le _ _, auxiliaryPoly_natDegree_le _ _, ?_⟩
  intro t
  exact auxiliary_polynomial_vanish b n (2 * n / 3) w hwker β hβ t

private lemma taylor_dvd_of_auxiliary_vanish (b : ℤ) (n m : ℕ)
    (w : Fin (m + n + 1) ⊕ Fin (m + n + 1) → ℤ)
    (hw : (constraintMatrix b n m).mulVec w = 0)
    (β : ℝ) (hβ : β ^ 3 = (b : ℝ)) :
    Polynomial.X ^ n ∣ Polynomial.taylor β
      (auxiliaryPoly (m + n) (fun i => w (Sum.inl i)) +
        β • auxiliaryPoly (m + n) (fun i => w (Sum.inr i))) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.taylor_coeff]
  exact auxiliary_polynomial_vanish b n m w hw β hβ ⟨d, hd⟩

private lemma taylor_divisibility_factor (f : Polynomial ℝ) (β : ℝ) (n : ℕ)
    (hdiv : Polynomial.X ^ n ∣ Polynomial.taylor β f) :
    ∃ g : Polynomial ℝ, ∀ x : ℝ, f.eval x = (x - β) ^ n * g.eval (x - β) := by
  obtain ⟨g, hg⟩ := hdiv
  refine ⟨g, ?_⟩
  intro x
  have htaylor : (Polynomial.taylor β f).eval (x - β) = f.eval x := by
    simp [Polynomial.taylor_apply, Polynomial.eval_comp]
  rw [hg] at htaylor
  simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] using htaylor.symm

private lemma auxiliary_combination_ne_zero {D : ℕ}
    (w : Fin (D + 1) ⊕ Fin (D + 1) → ℤ) (hw : w ≠ 0)
    (β : ℝ) (hβ : Irrational β) :
    auxiliaryPoly D (fun i => w (Sum.inl i)) +
      β • auxiliaryPoly D (fun i => w (Sum.inr i)) ≠ 0 := by
  intro hzero
  apply hw
  funext j
  cases j with
  | inl i =>
      have hi := congrArg (fun p : Polynomial ℝ => p.coeff i.val) hzero
      dsimp only at hi
      rw [Polynomial.coeff_add, Polynomial.coeff_smul,
        auxiliaryPoly_coeff, auxiliaryPoly_coeff,
        Polynomial.coeff_zero] at hi
      by_cases hv : w (Sum.inr i) = 0
      · simp [hv] at hi
        exact_mod_cast hi
      · have hvR : (w (Sum.inr i) : ℝ) ≠ 0 := by exact_mod_cast hv
        have heq : β = (((-w (Sum.inl i) : ℤ) / w (Sum.inr i) : ℚ) : ℝ) := by
          have hden : ((w (Sum.inr i) : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hv
          push_cast
          apply (eq_div_iff hvR).2
          simpa only [smul_eq_mul] using eq_neg_of_add_eq_zero_right hi
        exact False.elim (hβ ⟨_, heq.symm⟩)
  | inr i =>
      have hi := congrArg (fun p : Polynomial ℝ => p.coeff i.val) hzero
      dsimp only at hi
      rw [Polynomial.coeff_add, Polynomial.coeff_smul,
        auxiliaryPoly_coeff, auxiliaryPoly_coeff,
        Polynomial.coeff_zero] at hi
      by_cases hv : w (Sum.inr i) = 0
      · exact hv
      · have hvR : (w (Sum.inr i) : ℝ) ≠ 0 := by exact_mod_cast hv
        have heq : β = (((-w (Sum.inl i) : ℤ) / w (Sum.inr i) : ℚ) : ℝ) := by
          push_cast
          apply (eq_div_iff hvR).2
          simpa only [smul_eq_mul] using eq_neg_of_add_eq_zero_right hi
        exact False.elim (hβ ⟨_, heq.symm⟩)

private lemma abs_eval_auxiliaryPoly_le (D B : ℕ) (u : Fin (D + 1) → ℤ)
    (hu : ∀ i, |u i| ≤ (B : ℤ)) (x : ℝ) :
    |(auxiliaryPoly D u).eval x| ≤
      (D + 1) * B * max 1 |x| ^ D := by
  classical
  simp only [auxiliaryPoly, Polynomial.eval_finset_sum, Polynomial.eval_monomial]
  calc
    |∑ i : Fin (D + 1), (u i : ℝ) * x ^ i.val| ≤
        ∑ i : Fin (D + 1), |(u i : ℝ) * x ^ i.val| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (D + 1), (B : ℝ) * max 1 |x| ^ D := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_pow]
      have hucast : |(u i : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hu i
      have hxone : 1 ≤ max 1 |x| := le_max_left _ _
      have hpow : |x| ^ i.val ≤ max 1 |x| ^ D := by
        calc
          |x| ^ i.val ≤ max 1 |x| ^ i.val :=
            pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
          _ ≤ max 1 |x| ^ D := pow_le_pow_right₀ hxone (by omega)
      exact mul_le_mul hucast hpow (by positivity) (by positivity)
    _ = (D + 1) * B * max 1 |x| ^ D := by
      simp
      ring

private lemma abs_eval_hasseDeriv_auxiliaryPoly_le (D B t : ℕ)
    (u : Fin (D + 1) → ℤ) (hu : ∀ i, |u i| ≤ (B : ℤ)) (x : ℝ) :
    |(Polynomial.hasseDeriv t (auxiliaryPoly D u)).eval x| ≤
      (D + 1) * (2 ^ D * B) * max 1 |x| ^ D := by
  rw [eval_hasseDeriv_auxiliaryPoly]
  calc
    |∑ i : Fin (D + 1), if t ≤ i.val then
        (Nat.choose i.val t : ℝ) * (u i : ℝ) * x ^ (i.val - t) else 0| ≤
      ∑ i : Fin (D + 1), |if t ≤ i.val then
        (Nat.choose i.val t : ℝ) * (u i : ℝ) * x ^ (i.val - t) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (D + 1), ((2 ^ D * B : ℕ) : ℝ) * max 1 |x| ^ D := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with hi
      · rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity :
          0 ≤ (i.val.choose t : ℝ))]
        have hc : i.val.choose t ≤ 2 ^ D :=
          (Nat.choose_le_two_pow i.val t).trans
            (Nat.pow_le_pow_right (by decide) (by omega))
        have hucast : |(u i : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hu i
        have hxone : 1 ≤ max 1 |x| := le_max_left _ _
        have hpow : |x| ^ (i.val - t) ≤ max 1 |x| ^ D := by
          calc
            |x| ^ (i.val - t) ≤ max 1 |x| ^ (i.val - t) :=
              pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
            _ ≤ max 1 |x| ^ D := pow_le_pow_right₀ hxone (by omega)
        have hcR : (i.val.choose t : ℝ) ≤ (2 : ℝ) ^ D := by exact_mod_cast hc
        have hm : (i.val.choose t : ℝ) * |(u i : ℝ)| ≤ ((2 ^ D * B : ℕ) : ℝ) := by
          push_cast
          exact mul_le_mul hcR hucast (abs_nonneg _) (by positivity)
        exact mul_le_mul hm hpow (by positivity) (by positivity)
      · simp
    _ = (D + 1) * (2 ^ D * B) * max 1 |x| ^ D := by simp; ring

private lemma abs_eval_le_of_coeff_bound (p : Polynomial ℝ) (D : ℕ) (B : ℝ)
    (hD : p.natDegree ≤ D) (hB : ∀ k ≤ D, |p.coeff k| ≤ B)
    (x : ℝ) (hx : |x| ≤ 1) :
    |p.eval x| ≤ (D + 1) * B := by
  classical
  have hp := p.as_sum_range' (D + 1) (by omega)
  rw [hp]
  simp only [Polynomial.eval_finset_sum, Polynomial.eval_monomial]
  calc
    |∑ k ∈ Finset.range (D + 1), p.coeff k * x ^ k| ≤
        ∑ k ∈ Finset.range (D + 1), |p.coeff k * x ^ k| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (D + 1), B := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul, abs_pow]
      have hkD : k ≤ D := by
        have : k < D + 1 := Finset.mem_range.mp hk
        omega
      have hpow : |x| ^ k ≤ 1 := by
        calc
          |x| ^ k ≤ (1 : ℝ) ^ k := pow_le_pow_left₀ (abs_nonneg _) hx _
          _ = 1 := one_pow _
      have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB k hkD)
      exact (mul_le_mul (hB k hkD) hpow (by positivity) hB0).trans (by simp)
    _ = (D + 1) * B := by simp

private lemma taylor_quotient_coeff (f g : Polynomial ℝ) (β : ℝ) (n k : ℕ)
    (hg : Polynomial.taylor β f = Polynomial.X ^ n * g) :
    g.coeff k = (Polynomial.hasseDeriv (k + n) f).eval β := by
  rw [← Polynomial.taylor_coeff]
  rw [hg, Polynomial.coeff_X_pow_mul]

private lemma taylor_quotient_natDegree_le (f g : Polynomial ℝ) (β : ℝ) (n D : ℕ)
    (hf : f ≠ 0) (hfD : f.natDegree ≤ D)
    (hg : Polynomial.taylor β f = Polynomial.X ^ n * g) :
    g.natDegree ≤ D := by
  have ht : Polynomial.taylor β f ≠ 0 := by simpa using hf
  rw [hg] at ht
  have hg0 : g ≠ 0 := (mul_ne_zero_iff.mp ht).2
  have hdeg := Polynomial.natDegree_le_of_dvd
    (show g ∣ Polynomial.taylor β f by exact ⟨Polynomial.X ^ n, by rw [hg, mul_comm]⟩)
    (by simpa using hf)
  have htD : (Polynomial.taylor β f).natDegree ≤ D := by
    simpa only [Polynomial.natDegree_taylor] using hfD
  exact hdeg.trans htD

private lemma auxiliary_hasse_bound (D B t : ℕ)
    (u v : Fin (D + 1) → ℤ)
    (hu : ∀ i, |u i| ≤ (B : ℤ)) (hv : ∀ i, |v i| ≤ (B : ℤ))
    (β : ℝ) :
    |(Polynomial.hasseDeriv t
        (auxiliaryPoly D u + β • auxiliaryPoly D v)).eval β| ≤
      ((D + 1) * (2 ^ D * B) * max 1 |β| ^ D) * (1 + |β|) := by
  rw [map_add, map_smul, Polynomial.eval_add, Polynomial.eval_smul, smul_eq_mul]
  let A : ℝ := (D + 1) * (2 ^ D * B) * max 1 |β| ^ D
  have hP : |(Polynomial.hasseDeriv t (auxiliaryPoly D u)).eval β| ≤ A :=
    abs_eval_hasseDeriv_auxiliaryPoly_le D B t u hu β
  have hQ : |(Polynomial.hasseDeriv t (auxiliaryPoly D v)).eval β| ≤ A :=
    abs_eval_hasseDeriv_auxiliaryPoly_le D B t v hv β
  calc
    |(Polynomial.hasseDeriv t (auxiliaryPoly D u)).eval β +
        β * (Polynomial.hasseDeriv t (auxiliaryPoly D v)).eval β| ≤
      |(Polynomial.hasseDeriv t (auxiliaryPoly D u)).eval β| +
        |β * (Polynomial.hasseDeriv t (auxiliaryPoly D v)).eval β| := abs_add_le _ _
    _ ≤ A + |β| * A := by
      rw [abs_mul]
      exact add_le_add hP (mul_le_mul_of_nonneg_left hQ (abs_nonneg _))
    _ = A * (1 + |β|) := by ring

private lemma auxiliary_smallness (b : ℤ) (n m B : ℕ)
    (w : Fin (m + n + 1) ⊕ Fin (m + n + 1) → ℤ)
    (hw0 : w ≠ 0) (hw : (constraintMatrix b n m).mulVec w = 0)
    (hwb : ∀ j, |w j| ≤ (B : ℤ))
    (β : ℝ) (hβcube : β ^ 3 = (b : ℝ)) (hβirr : Irrational β)
    (x y : ℝ) (hx : |x - β| ≤ 1) :
    let D := m + n
    let A : ℝ := (D + 1) * (2 ^ D * B) * max 1 |β| ^ D
    |(auxiliaryPoly D (fun i => w (Sum.inl i))).eval x +
      y * (auxiliaryPoly D (fun i => w (Sum.inr i))).eval x| ≤
      |x - β| ^ n * ((D + 1) * A * (1 + |β|)) +
        |y - β| * ((D + 1) * B * max 1 |x| ^ D) := by
  dsimp
  let P := auxiliaryPoly (m + n) (fun i => w (Sum.inl i))
  let Q := auxiliaryPoly (m + n) (fun i => w (Sum.inr i))
  let f := P + β • Q
  have hf0 : f ≠ 0 := auxiliary_combination_ne_zero w hw0 β hβirr
  have hdiv := taylor_dvd_of_auxiliary_vanish b n m w hw β hβcube
  obtain ⟨g, hg⟩ := hdiv
  have hdegf : f.natDegree ≤ m + n := by
    dsimp [f, P, Q]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (auxiliaryPoly_natDegree_le _ _)
        ((Polynomial.natDegree_smul_le _ _).trans (auxiliaryPoly_natDegree_le _ _)))
  have hdegg : g.natDegree ≤ m + n :=
    taylor_quotient_natDegree_le f g β n (m + n) hf0 hdegf hg
  let A : ℝ := (m + n + 1) * (2 ^ (m + n) * B) * max 1 |β| ^ (m + n)
  have hcoeff : ∀ k ≤ m + n, |g.coeff k| ≤ A * (1 + |β|) := by
    intro k hk
    rw [taylor_quotient_coeff f g β n k hg]
    dsimp [f, P, Q, A]
    convert auxiliary_hasse_bound (m + n) B (k + n) _ _
      (fun i => hwb (Sum.inl i)) (fun i => hwb (Sum.inr i)) β using 1 <;> norm_num
  have hgeval0 := abs_eval_le_of_coeff_bound g (m + n) (A * (1 + |β|)) hdegg hcoeff
    (x - β) hx
  have hgeval : |g.eval (x - β)| ≤ (m + n + 1) * (A * (1 + |β|)) := by
    convert hgeval0 using 1 <;> norm_num
  have hfeval : f.eval x = (x - β) ^ n * g.eval (x - β) := by
    have htaylor : (Polynomial.taylor β f).eval (x - β) = f.eval x := by
      simp [Polynomial.taylor_apply, Polynomial.eval_comp]
    rw [hg] at htaylor
    simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] using htaylor.symm
  have hQeval := abs_eval_auxiliaryPoly_le (m + n) B (fun i => w (Sum.inr i))
    (fun i => hwb (Sum.inr i)) x
  have hQeval' : |Q.eval x| ≤ (m + n + 1) * B * max 1 |x| ^ (m + n) := by
    dsimp [Q]
    convert hQeval using 1 <;> norm_num
  have hrewrite : P.eval x + y * Q.eval x = f.eval x + (y - β) * Q.eval x := by
    dsimp [f]
    simp only [Polynomial.eval_add, Polynomial.eval_smul, smul_eq_mul]
    ring
  rw [hrewrite, hfeval]
  calc
    |(x - β) ^ n * g.eval (x - β) + (y - β) * Q.eval x| ≤
        |(x - β) ^ n * g.eval (x - β)| + |(y - β) * Q.eval x| := abs_add_le _ _
    _ = |x - β| ^ n * |g.eval (x - β)| + |y - β| * |Q.eval x| := by
      rw [abs_mul, abs_mul, abs_pow]
    _ ≤ |x - β| ^ n * ((m + n + 1) * (A * (1 + |β|))) +
        |y - β| * ((m + n + 1) * B * max 1 |x| ^ (m + n)) :=
      add_le_add (mul_le_mul_of_nonneg_left hgeval (by positivity))
        (mul_le_mul_of_nonneg_left hQeval' (abs_nonneg _))
    _ = _ := by
      dsimp [A]
      have hmn : ((m + n : ℕ) : ℝ) = (m : ℝ) + (n : ℝ) := by push_cast; ring
      simp only [Nat.cast_add]
      ring

private lemma pureCubic_irreducible (b : ℤ)
    (hcube : ¬∃ a : ℤ, a ^ 3 = b) :
    Irreducible (Polynomial.X ^ 3 - Polynomial.C (b : ℚ)) := by
  let f : Polynomial ℚ := Polynomial.X ^ 3 - Polynomial.C (b : ℚ)
  have hdeg : f.natDegree = 3 := Polynomial.natDegree_X_pow_sub_C
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (p := f) (by simp [hdeg])
  intro q hq
  have hq3 : q ^ 3 = (b : ℚ) := by
    have hz : q ^ 3 - (b : ℚ) = 0 := by
      simpa [f, Polynomial.IsRoot, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] using hq
    exact sub_eq_zero.mp hz
  have hpow : IsIntegral ℤ (q : ℚ) := by
    apply IsIntegral.of_pow (n := 3) (by norm_num)
    rw [hq3]
    exact isIntegral_algebraMap
  obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hpow
  apply hcube
  refine ⟨a, ?_⟩
  rw [← ha] at hq3
  have hq3' : (a : ℚ) ^ 3 = (b : ℚ) := by simpa using hq3
  exact_mod_cast hq3'

private noncomputable def auxiliaryPolyQ (D : ℕ) (u : Fin (D + 1) → ℤ) : Polynomial ℚ :=
  ∑ i : Fin (D + 1), Polynomial.monomial i.val (u i : ℚ)

private lemma auxiliaryPolyQ_map (D : ℕ) (u : Fin (D + 1) → ℤ) :
    (auxiliaryPolyQ D u).map (Rat.castHom ℝ) = auxiliaryPoly D u := by
  classical
  simp [auxiliaryPolyQ, auxiliaryPoly, Polynomial.map_sum, Polynomial.map_monomial]

private lemma minpoly_cube_root (b : ℤ) (hb : 0 < b)
    (hcube : ¬∃ a : ℤ, a ^ 3 = b) :
    minpoly ℚ ((b : ℝ) ^ ((1 : ℝ) / 3)) =
      Polynomial.X ^ 3 - Polynomial.C (b : ℚ) := by
  let β : ℝ := (b : ℝ) ^ ((1 : ℝ) / 3)
  have hβ : β ^ 3 = (b : ℝ) := by
    dsimp [β]
    convert Real.rpow_inv_natCast_pow (show 0 ≤ (b : ℝ) by exact_mod_cast hb.le)
      (show (3 : ℕ) ≠ 0 by decide) using 1 <;> norm_num
  symm
  apply minpoly.eq_of_irreducible_of_monic (pureCubic_irreducible b hcube)
  · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change β ^ 3 - (b : ℝ) = 0
    rw [hβ, sub_self]
  · exact Polynomial.monic_X_pow_sub_C _ (by decide)

private lemma root_pow_dvd_of_jets_zero {K : Type*} [Field K]
    (β : K) (n : ℕ) (f : Polynomial K)
    (hjets : ∀ t < n, (Polynomial.hasseDeriv t f).eval β = 0) :
    (Polynomial.X - Polynomial.C β) ^ n ∣ f := by
  have ht : Polynomial.X ^ n ∣ Polynomial.taylor β f := by
    rw [Polynomial.X_pow_dvd_iff]
    intro t ht
    rw [Polynomial.taylor_coeff]
    exact hjets t ht
  obtain ⟨g, hg⟩ := ht
  refine ⟨Polynomial.taylor (-β) g, ?_⟩
  have hback : Polynomial.taylor (-β) (Polynomial.taylor β f) = f := by
    simp [Polynomial.taylor_apply, Polynomial.comp_assoc]
  rw [hg] at hback
  simp only [Polynomial.taylor_apply, Polynomial.mul_comp] at hback
  rw [← hback]
  congr 1
  simp [Polynomial.taylor_apply, sub_eq_add_neg]

private lemma exists_hasseDeriv_eval_ne_zero_le_natDegree (f : Polynomial ℝ)
    (hf : f ≠ 0) (x : ℝ) :
    ∃ t ≤ f.natDegree, (Polynomial.hasseDeriv t f).eval x ≠ 0 := by
  by_contra h
  push Not at h
  apply hf
  apply Polynomial.eq_zero_of_hasseDeriv_eq_zero f x
  intro t
  by_cases ht : t ≤ f.natDegree
  · exact h t ht
  · rw [Polynomial.hasseDeriv_eq_zero_of_lt_natDegree f t (by omega)]
    simp

private lemma quotient_jets_of_product (M g : Polynomial ℝ) (β : ℝ) (n : ℕ)
    (hM0 : M.eval β = 0)
    (hM1 : (Polynomial.hasseDeriv 1 M).eval β ≠ 0)
    (hjets : ∀ t < n + 1, (Polynomial.hasseDeriv t (M * g)).eval β = 0) :
    ∀ t < n, (Polynomial.hasseDeriv t g).eval β = 0 := by
  intro t ht
  induction t using Nat.strong_induction_on with
  | h t ih =>
      have hv := hjets (t + 1) (by omega)
      rw [Polynomial.hasseDeriv_mul] at hv
      rw [Polynomial.eval_finset_sum] at hv
      simp only [Polynomial.eval_mul] at hv
      have hsum :
          (∑ ij ∈ Finset.antidiagonal (t + 1),
              (Polynomial.hasseDeriv ij.1 M).eval β *
                (Polynomial.hasseDeriv ij.2 g).eval β) =
            (Polynomial.hasseDeriv 1 M).eval β *
              (Polynomial.hasseDeriv t g).eval β := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        apply Finset.sum_eq_single 1
        · intro i hi hne
          simp only [Finset.mem_range] at hi
          by_cases hi0 : i = 0
          · subst i
            simp [hM0]
          have hjt : t + 1 - i < t := by omega
          rw [ih _ hjt (by omega), mul_zero]
        · simp
      rw [hsum] at hv
      exact (mul_eq_zero.mp hv).resolve_left hM1

private lemma minpoly_pow_dvd_of_jets_zero (β : ℝ) (n : ℕ) (f : Polynomial ℚ)
    (hM1 :
      (Polynomial.hasseDeriv 1 ((minpoly ℚ β).map (algebraMap ℚ ℝ))).eval β ≠ 0)
    (hjets : ∀ t < n,
      (Polynomial.hasseDeriv t (f.map (algebraMap ℚ ℝ))).eval β = 0) :
    minpoly ℚ β ^ n ∣ f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
      have hroot : Polynomial.aeval β f = 0 := by
        simpa [Polynomial.aeval_def] using hjets 0 (Nat.zero_lt_succ n)
      obtain ⟨g, hg⟩ := minpoly.dvd ℚ β hroot
      have hmap :
          f.map (algebraMap ℚ ℝ) =
            (minpoly ℚ β).map (algebraMap ℚ ℝ) * g.map (algebraMap ℚ ℝ) := by
        rw [hg, Polynomial.map_mul]
      have hM0 : ((minpoly ℚ β).map (algebraMap ℚ ℝ)).eval β = 0 := by
        simpa [Polynomial.aeval_def] using minpoly.aeval ℚ β
      have hgjets : ∀ t < n,
          (Polynomial.hasseDeriv t (g.map (algebraMap ℚ ℝ))).eval β = 0 := by
        apply quotient_jets_of_product _ _ β n hM0 hM1
        intro t ht
        rw [← hmap]
        exact hjets t (by omega)
      obtain ⟨k, hk⟩ := ih g hgjets
      refine ⟨k, ?_⟩
      rw [pow_succ, hg, hk]
      ac_rfl

private lemma auxiliaryPolyQ_ne_zero_of_degree_lt_three_mul (b : ℤ) (hb : 0 < b)
    (hcube : ¬∃ a : ℤ, a ^ 3 = b) (n D : ℕ) (u : Fin (D + 1) → ℤ)
    (hD : D < 3 * n)
    (hjets : ∀ t < n,
      (Polynomial.hasseDeriv t (auxiliaryPoly D u)).eval
        ((b : ℝ) ^ ((1 : ℝ) / 3)) = 0) :
    auxiliaryPolyQ D u = 0 := by
  let β : ℝ := (b : ℝ) ^ ((1 : ℝ) / 3)
  have hmin : minpoly ℚ β = Polynomial.X ^ 3 - Polynomial.C (b : ℚ) :=
    minpoly_cube_root b hb hcube
  have hM1 :
      (Polynomial.hasseDeriv 1 ((minpoly ℚ β).map (algebraMap ℚ ℝ))).eval β ≠ 0 := by
    rw [hmin]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.hasseDeriv_one]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_X,
      Polynomial.derivative_C, mul_one, sub_zero, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hβpos : 0 < β := by
      dsimp [β]
      positivity
    positivity
  have hjetsQ : ∀ t < n,
      (Polynomial.hasseDeriv t
        ((auxiliaryPolyQ D u).map (algebraMap ℚ ℝ))).eval β = 0 := by
    intro t ht
    change (Polynomial.hasseDeriv t
      ((auxiliaryPolyQ D u).map (Rat.castHom ℝ))).eval β = 0
    rw [auxiliaryPolyQ_map]
    exact hjets t ht
  have hdvd : minpoly ℚ β ^ n ∣ auxiliaryPolyQ D u :=
    minpoly_pow_dvd_of_jets_zero β n _ hM1 hjetsQ
  by_contra hf
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd hf
  rw [hmin, Polynomial.natDegree_pow] at hdeg
  have hminDeg :
      (Polynomial.X ^ 3 - Polynomial.C (b : ℚ)).natDegree = 3 := by
    exact Polynomial.natDegree_X_pow_sub_C
  rw [hminDeg] at hdeg
  have hfdeg : (auxiliaryPolyQ D u).natDegree ≤ D := by
    classical
    unfold auxiliaryPolyQ
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    exact (Polynomial.natDegree_monomial_le (u i : ℚ)).trans (by omega)
  omega

private lemma eq_smul_of_wronskian_eq_zero (P Q : Polynomial ℚ) (hQ : Q ≠ 0)
    (hW : P.wronskian Q = 0) : ∃ c : ℚ, P = c • Q := by
  let d := gcd P Q
  let p := P / d
  let q := Q / d
  have hd0 : d ≠ 0 := gcd_ne_zero_of_right hQ
  have hPfac : d * p = P := EuclideanDomain.mul_div_cancel' hd0 (gcd_dvd_left P Q)
  have hQfac : d * q = Q := EuclideanDomain.mul_div_cancel' hd0 (gcd_dvd_right P Q)
  have hc : IsCoprime p q := isCoprime_div_gcd_div_gcd hQ
  have hfactor : P.wronskian Q = d ^ 2 * p.wronskian q := by
    rw [← hPfac, ← hQfac]
    simp [Polynomial.wronskian, Polynomial.derivative_mul]
    ring
  have hpqW : p.wronskian q = 0 := by
    rw [hfactor, mul_eq_zero] at hW
    exact hW.resolve_left (pow_ne_zero _ hd0)
  obtain ⟨hp, hq⟩ := hc.wronskian_eq_zero_iff.mp hpqW
  have hpeq := Polynomial.eq_C_of_derivative_eq_zero hp
  have hqeq := Polynomial.eq_C_of_derivative_eq_zero hq
  have hqc : q.coeff 0 ≠ 0 := by
    intro h
    apply hQ
    rw [← hQfac, hqeq, h, Polynomial.C_0, mul_zero]
  refine ⟨p.coeff 0 / q.coeff 0, ?_⟩
  rw [← hPfac, ← hQfac]
  rw [hpeq, hqeq]
  simp only [Polynomial.smul_eq_C_mul]
  simp only [Polynomial.coeff_C_zero]
  calc
    d * Polynomial.C (p.coeff 0) =
        Polynomial.C (p.coeff 0 / q.coeff 0) * Polynomial.C (q.coeff 0) * d := by
          rw [mul_comm d, ← Polynomial.C_mul]
          congr 1
          field_simp
    _ = Polynomial.C (p.coeff 0 / q.coeff 0) *
        (d * Polynomial.C (q.coeff 0)) := by ring

private lemma auxiliary_wronskian_ne_zero (b : ℤ) (hb : 0 < b)
    (hcube : ¬∃ a : ℤ, a ^ 3 = b) (n D : ℕ)
    (u v : Fin (D + 1) → ℤ) (hD : D < 3 * n)
    (hpair : auxiliaryPoly D u ≠ 0 ∨ auxiliaryPoly D v ≠ 0)
    (hjets : ∀ t < n,
      (Polynomial.hasseDeriv t
        (auxiliaryPoly D u +
          ((b : ℝ) ^ ((1 : ℝ) / 3)) • auxiliaryPoly D v)).eval
        ((b : ℝ) ^ ((1 : ℝ) / 3)) = 0) :
    (auxiliaryPolyQ D u).wronskian (auxiliaryPolyQ D v) ≠ 0 := by
  let β : ℝ := (b : ℝ) ^ ((1 : ℝ) / 3)
  let P := auxiliaryPolyQ D u
  let Q := auxiliaryPolyQ D v
  have hPmap : P.map (Rat.castHom ℝ) = auxiliaryPoly D u := auxiliaryPolyQ_map D u
  have hQmap : Q.map (Rat.castHom ℝ) = auxiliaryPoly D v := auxiliaryPolyQ_map D v
  intro hW
  by_cases hQ : Q = 0
  · have hQreal : auxiliaryPoly D v = 0 := by
      rw [← hQmap, hQ, Polynomial.map_zero]
    have hPjets : ∀ t < n,
        (Polynomial.hasseDeriv t (auxiliaryPoly D u)).eval β = 0 := by
      intro t ht
      have h := hjets t ht
      rw [hQreal, smul_zero, add_zero] at h
      exact h
    have hP : P = 0 := by
      dsimp [P]
      exact auxiliaryPolyQ_ne_zero_of_degree_lt_three_mul b hb hcube n D u hD hPjets
    have hPreal : auxiliaryPoly D u = 0 := by
      rw [← hPmap, hP, Polynomial.map_zero]
    exact hpair.elim (fun h => h hPreal) (fun h => h hQreal)
  · obtain ⟨c, hc⟩ := eq_smul_of_wronskian_eq_zero P Q hQ hW
    have hcmap : auxiliaryPoly D u = (c : ℝ) • auxiliaryPoly D v := by
      rw [← hPmap, ← hQmap, hc, Polynomial.map_smul]
      rfl
    have hcβ : (c : ℝ) + β ≠ 0 := by
      intro h
      have hrat : β = ((-c : ℚ) : ℝ) := by
        push_cast
        linarith
      have hβcube : β ^ 3 = (b : ℝ) := by
        dsimp [β]
        convert Real.rpow_inv_natCast_pow (show 0 ≤ (b : ℝ) by exact_mod_cast hb.le)
          (show (3 : ℕ) ≠ 0 by decide) using 1 <;> norm_num
      have hratcube : (-c) ^ 3 = (b : ℚ) := by
        exact_mod_cast (show (((-c : ℚ) : ℝ)) ^ 3 = (b : ℝ) by simpa [← hrat] using hβcube)
      have hpow : IsIntegral ℤ (-c : ℚ) := by
        apply IsIntegral.of_pow (n := 3) (by norm_num)
        rw [hratcube]
        exact isIntegral_algebraMap
      obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hpow
      apply hcube
      refine ⟨a, ?_⟩
      rw [← ha] at hratcube
      have : (a : ℚ) ^ 3 = (b : ℚ) := by simpa using hratcube
      exact_mod_cast this
    have hQjets : ∀ t < n,
        (Polynomial.hasseDeriv t (auxiliaryPoly D v)).eval β = 0 := by
      intro t ht
      have h := hjets t ht
      rw [hcmap, map_add, map_smul, Polynomial.eval_add, Polynomial.eval_smul] at h
      simp only [smul_eq_mul] at h
      rw [map_smul, Polynomial.eval_smul, smul_eq_mul] at h
      rw [← add_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hcβ
    have hQzero : Q = 0 := by
      dsimp [Q]
      exact auxiliaryPolyQ_ne_zero_of_degree_lt_three_mul b hb hcube n D v hD hQjets
    exact hQ hQzero

private lemma wronskian_pow_dvd_of_jets_zero (P Q : Polynomial ℚ)
    (x y : ℚ) (T : ℕ)
    (hjets : ∀ t < T + 1,
      (Polynomial.hasseDeriv t (P + y • Q)).eval x = 0) :
    (Polynomial.X - Polynomial.C x) ^ T ∣ P.wronskian Q := by
  let R := P + y • Q
  have hroot : (Polynomial.X - Polynomial.C x) ^ (T + 1) ∣ R := by
    apply root_pow_dvd_of_jets_zero x (T + 1) R
    simpa [R] using hjets
  obtain ⟨g, hg⟩ := hroot
  have hwr : R.wronskian Q = P.wronskian Q := by
    dsimp [R]
    rw [Polynomial.wronskian_add_left]
    have hscalar : (y • Q).wronskian Q = 0 := by
      simp [Polynomial.wronskian]
      ring_nf
    rw [hscalar, add_zero]
  rw [← hwr, hg]
  refine ⟨(Polynomial.X - Polynomial.C x) * g * Polynomial.derivative Q -
      ((T + 1 : ℚ) • g +
        (Polynomial.X - Polynomial.C x) * Polynomial.derivative g) * Q, ?_⟩
  simp only [Polynomial.wronskian, Polynomial.derivative_mul,
    Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, mul_one]
  push_cast
  simp only [Polynomial.smul_eq_C_mul]
  ring

end NT0424Auxiliary

namespace NT0424Growth

open Polynomial

private lemma root_pow_dvd_of_jets_zero (x : ℚ) (n : ℕ) (R : ℚ[X])
    (hjets : ∀ t < n, (hasseDeriv t R).eval x = 0) :
    (X - C x) ^ n ∣ R := by
  have ht : X ^ n ∣ taylor x R := by
    rw [X_pow_dvd_iff]
    intro t ht
    rw [taylor_coeff]
    exact hjets t ht
  obtain ⟨g, hg⟩ := ht
  refine ⟨taylor (-x) g, ?_⟩
  have hback : taylor (-x) (taylor x R) = R := by
    simp [taylor_apply, comp_assoc]
  rw [hg] at hback
  simp only [taylor_apply, mul_comp] at hback
  rw [← hback]
  congr 1
  simp [sub_eq_add_neg]

private lemma wronskian_pow_dvd_of_jets_zero (P Q : ℚ[X])
    (x y : ℚ) (T : ℕ)
    (hjets : ∀ t < T + 1, (hasseDeriv t (P + y • Q)).eval x = 0) :
    (X - C x) ^ T ∣ P.wronskian Q := by
  let R := P + y • Q
  have hroot : (X - C x) ^ (T + 1) ∣ R := by
    apply root_pow_dvd_of_jets_zero x (T + 1) R
    simpa [R] using hjets
  obtain ⟨g, hg⟩ := hroot
  have hwr : R.wronskian Q = P.wronskian Q := by
    dsimp [R]
    rw [wronskian_add_left]
    have hscalar : (y • Q).wronskian Q = 0 := by
      simp [wronskian]
      ring_nf
    rw [hscalar, add_zero]
  rw [← hwr, hg]
  refine ⟨(X - C x) * g * derivative Q -
      ((T + 1 : ℚ) • g + (X - C x) * derivative g) * Q, ?_⟩
  simp only [wronskian, derivative_mul, derivative_pow, derivative_sub,
    derivative_X, derivative_C, sub_zero, mul_one]
  push_cast
  simp only [smul_eq_C_mul]
  ring

private lemma wronskian_order_le (P Q : ℚ[X]) (x y : ℚ) (T : ℕ)
    (hW : P.wronskian Q ≠ 0)
    (hjets : ∀ t < T + 1, (hasseDeriv t (P + y • Q)).eval x = 0) :
    T ≤ (P.wronskian Q).natDegree := by
  have hdvd := wronskian_pow_dvd_of_jets_zero P Q x y T hjets
  have hdegree := natDegree_le_of_dvd hdvd hW
  simpa [natDegree_pow] using hdegree

private lemma exists_nonzero_jet_with_order_bound (P Q : ℚ[X]) (x y : ℚ)
    (hW : P.wronskian Q ≠ 0) :
    ∃ T ≤ (P.wronskian Q).natDegree + 1,
      (hasseDeriv T (P + y • Q)).eval x ≠ 0 ∧
      ∀ t < T, (hasseDeriv t (P + y • Q)).eval x = 0 := by
  let d := (P.wronskian Q).natDegree
  have hex : ∃ T ≤ d + 1, (hasseDeriv T (P + y • Q)).eval x ≠ 0 := by
    by_contra h
    push Not at h
    have hjets : ∀ t < d + 1 + 1,
        (hasseDeriv t (P + y • Q)).eval x = 0 := by
      intro t ht
      exact h t (by omega)
    have hbound := wronskian_order_le P Q x y (d + 1) hW hjets
    dsimp [d] at hbound
    omega
  let T := Nat.find hex
  have hT := Nat.find_spec hex
  refine ⟨T, hT.1, hT.2, ?_⟩
  intro t ht
  by_contra hzero
  exact (not_le_of_gt ht) (Nat.find_min' hex ⟨by omega, hzero⟩)

/-- The final power comparison in the two-approximant proof of Thue's theorem.
The lower estimate gives the first inequality, while smallness gives the second. -/
private lemma incompatible_growth (q z : ℝ) (n : ℕ)
    (hq : 1 < q) (hz : 0 ≤ z) (hn : 70 < n)
    (hlower : 1 ≤ q ^ (46 * n + 16) * z ^ 18)
    (hupper : q ^ (47 * n - 54) * z ^ 18 ≤ 1) : False := by
  have hzpos : 0 < z := by
    by_contra h
    have hz0 : z = 0 := le_antisymm (le_of_not_gt h) hz
    norm_num [hz0] at hlower
  have hexp : 46 * n + 16 < 47 * n - 54 := by omega
  have hpow : q ^ (46 * n + 16) < q ^ (47 * n - 54) :=
    pow_lt_pow_right₀ hq hexp
  have hmul := mul_lt_mul_of_pos_right hpow (pow_pos hzpos 18)
  exact (not_lt_of_ge hlower) (lt_of_lt_of_le hmul hupper)

private lemma order_bound_from_coefficient_growth (q K n T : ℕ)
    (hK : 1 < K) (hq : K ^ 9 < q) (hT : 0 < T)
    (hsize : q ^ T ≤ K ^ n) : 9 * T < n := by
  have hpow : (K ^ 9) ^ T < q ^ T :=
    Nat.pow_lt_pow_left hq hT.ne'
  have hKn : K ^ (9 * T) < K ^ n := by
    rw [pow_mul]
    exact hpow.trans_le hsize
  exact (Nat.pow_lt_pow_iff_right hK).mp hKn

private lemma rational_abs_lower_of_den_dvd (z : ℚ) (N : ℕ)
    (hz : z ≠ 0) (hN : 0 < N) (hden : z.den ∣ N) :
    (1 : ℝ) / N ≤ |(z : ℝ)| := by
  have hnum : (1 : ℝ) ≤ |(z.num : ℝ)| := by
    have hn : z.num ≠ 0 := Rat.num_ne_zero.mpr hz
    have hnabs : 1 ≤ z.num.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
    have hh : ((z.num.natAbs : ℕ) : ℝ) = |(z.num : ℝ)| := by
      have hInt : ((z.num.natAbs : ℕ) : ℤ) = |z.num| := Int.natCast_natAbs z.num
      have hReal := congrArg (fun v : ℤ => (v : ℝ)) hInt
      simpa only [Int.cast_natCast, Int.cast_abs] using hReal
    rw [← hh]
    exact_mod_cast hnabs
  have hdenpos : (0 : ℝ) < z.den := by exact_mod_cast z.pos
  have hdenle : (z.den : ℝ) ≤ N := by
    exact_mod_cast Nat.le_of_dvd hN hden
  rw [Rat.cast_def, abs_div, abs_of_pos hdenpos]
  exact (div_le_div_of_nonneg_left (by positivity) hdenpos hdenle).trans
    (div_le_div_of_nonneg_right hnum hdenpos.le)

private lemma rat_den_sum_dvd {ι : Type*} (s : Finset ι) (f : ι → ℚ) (N : ℕ)
    (h : ∀ i ∈ s, (f i).den ∣ N) : (∑ i ∈ s, f i).den ∣ N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
      rw [Finset.sum_insert his]
      exact (Rat.add_den_dvd_lcm _ _).trans
        (Nat.lcm_dvd (h i (Finset.mem_insert_self _ _))
          (ih (by intro j hj; exact h j (Finset.mem_insert_of_mem hj))))

private lemma rat_den_eval_int_poly_dvd (P : ℤ[X]) (x : ℚ) (D : ℕ)
    (hD : P.natDegree ≤ D) :
    ((P.map (Int.castRingHom ℚ)).eval x).den ∣ x.den ^ D := by
  have heval : (P.map (Int.castRingHom ℚ)).eval x =
      ∑ i ∈ Finset.range (D + 1), (P.coeff i : ℚ) * x ^ i := by
    rw [eval_map,
      eval₂_eq_sum_range' (Int.castRingHom ℚ) (p := P) (n := D + 1) (by omega) x]
    simp
  rw [heval]
  apply rat_den_sum_dvd
  intro i hi
  have hiD : i ≤ D := by have := Finset.mem_range.mp hi; omega
  have hterm : (((P.coeff i : ℚ) * x ^ i)).den ∣ x.den ^ i := by
    simpa using Rat.mul_den_dvd (P.coeff i : ℚ) (x ^ i)
  exact hterm.trans (pow_dvd_pow _ hiD)

private lemma rat_den_linear_combination_dvd (P Q : ℤ[X]) (x y : ℚ) (D : ℕ)
    (hPD : P.natDegree ≤ D) (hQD : Q.natDegree ≤ D) :
    (((P.map (Int.castRingHom ℚ)).eval x) +
      y * ((Q.map (Int.castRingHom ℚ)).eval x)).den ∣ x.den ^ D * y.den := by
  let a := (P.map (Int.castRingHom ℚ)).eval x
  let b := (Q.map (Int.castRingHom ℚ)).eval x
  have ha : a.den ∣ x.den ^ D := rat_den_eval_int_poly_dvd P x D hPD
  have hb : b.den ∣ x.den ^ D := rat_den_eval_int_poly_dvd Q x D hQD
  change (a + y * b).den ∣ x.den ^ D * y.den
  have hyb : (y * b).den ∣ x.den ^ D * y.den := by
    have hmul := Rat.mul_den_dvd y b
    apply hmul.trans
    have hdiv := Nat.mul_dvd_mul_left y.den hb
    simpa only [mul_comm] using hdiv
  exact (Rat.add_den_dvd_lcm a (y * b)).trans
    (Nat.lcm_dvd (ha.trans (dvd_mul_right _ _)) hyb)

private lemma rational_linear_combination_abs_lower (P Q : ℤ[X]) (x y : ℚ)
    (D : ℕ) (hPD : P.natDegree ≤ D) (hQD : Q.natDegree ≤ D)
    (hzero : (P.map (Int.castRingHom ℚ)).eval x +
      y * (Q.map (Int.castRingHom ℚ)).eval x ≠ 0) :
    (1 : ℝ) / (x.den ^ D * y.den) ≤
      |(((P.map (Int.castRingHom ℚ)).eval x +
        y * (Q.map (Int.castRingHom ℚ)).eval x : ℚ) : ℝ)| := by
  simpa only [Nat.cast_mul, Nat.cast_pow] using
    (rational_abs_lower_of_den_dvd _ _ hzero (by positivity)
      (rat_den_linear_combination_dvd P Q x y D hPD hQD))

private lemma hasseDeriv_int_map (P : ℤ[X]) (t : ℕ) :
    (hasseDeriv t P).map (Int.castRingHom ℚ) =
      hasseDeriv t (P.map (Int.castRingHom ℚ)) := by
  apply Polynomial.ext
  intro i
  simp only [coeff_map, hasseDeriv_coeff]
  simp

private lemma hasseDeriv_linear_combination_abs_lower
    (P Q : ℤ[X]) (x y : ℚ) (D t : ℕ)
    (hPD : P.natDegree ≤ D) (hQD : Q.natDegree ≤ D)
    (hzero : (hasseDeriv t (P.map (Int.castRingHom ℚ) +
      y • Q.map (Int.castRingHom ℚ))).eval x ≠ 0) :
    (1 : ℝ) / (x.den ^ D * y.den) ≤
      |(((hasseDeriv t (P.map (Int.castRingHom ℚ) +
        y • Q.map (Int.castRingHom ℚ))).eval x : ℚ) : ℝ)| := by
  have hdegreeP : (hasseDeriv t P).natDegree ≤ D :=
    (natDegree_hasseDeriv_le P t).trans ((Nat.sub_le _ _).trans hPD)
  have hdegreeQ : (hasseDeriv t Q).natDegree ≤ D :=
    (natDegree_hasseDeriv_le Q t).trans ((Nat.sub_le _ _).trans hQD)
  have hrewrite :
      (hasseDeriv t (P.map (Int.castRingHom ℚ) +
        y • Q.map (Int.castRingHom ℚ))).eval x =
      ((hasseDeriv t P).map (Int.castRingHom ℚ)).eval x +
        y * ((hasseDeriv t Q).map (Int.castRingHom ℚ)).eval x := by
    rw [map_add, map_smul, Polynomial.eval_add, Polynomial.eval_smul,
      ← hasseDeriv_int_map, ← hasseDeriv_int_map]
    simp [smul_eq_mul]
  rw [hrewrite] at hzero ⊢
  exact rational_linear_combination_abs_lower _ _ x y D hdegreeP hdegreeQ hzero

private lemma taylor_smallness_of_vanishing_jets
    (f : ℝ[X]) (β x A : ℝ) (D r : ℕ)
    (hD : f.natDegree ≤ D) (hA : 0 ≤ A)
    (hjets : ∀ k < r, (hasseDeriv k f).eval β = 0)
    (hcoeff : ∀ k ≤ D, |(hasseDeriv k f).eval β| ≤ A)
    (hnear : |x - β| ≤ 1) :
    |f.eval x| ≤ (D + 1) * A * |x - β| ^ r := by
  have heval : f.eval x =
      ∑ k ∈ Finset.range (D + 1),
        (hasseDeriv k f).eval β * (x - β) ^ k := by
    have ht : (taylor β f).eval (x - β) = f.eval x := by
      simp [taylor_apply, eval_comp]
    rw [eval_eq_sum_range' (p := taylor β f) (n := D + 1) (by
      rw [natDegree_taylor]
      omega) (x - β)] at ht
    simp only [taylor_coeff] at ht
    exact ht.symm
  rw [heval]
  calc
    |∑ k ∈ Finset.range (D + 1),
        (hasseDeriv k f).eval β * (x - β) ^ k| ≤
        ∑ k ∈ Finset.range (D + 1),
          |(hasseDeriv k f).eval β * (x - β) ^ k| :=
            Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (D + 1), A * |x - β| ^ r := by
      apply Finset.sum_le_sum
      intro k hk
      by_cases hkr : k < r
      · simp [hjets k hkr]
        positivity
      · rw [abs_mul, abs_pow]
        have hkD : k ≤ D := by have := Finset.mem_range.mp hk; omega
        have hpow : |x - β| ^ k ≤ |x - β| ^ r :=
          pow_le_pow_of_le_one (abs_nonneg _) hnear (by omega)
        exact mul_le_mul (hcoeff k hkD) hpow (by positivity) hA
    _ = (D + 1) * A * |x - β| ^ r := by simp; ring

private lemma hasse_linear_combination_smallness
    (P Q : ℝ[X]) (β x y A E : ℝ) (D t r : ℕ)
    (hD : (hasseDeriv t (P + β • Q)).natDegree ≤ D)
    (hA : 0 ≤ A)
    (hjets : ∀ k < r,
      (hasseDeriv k (hasseDeriv t (P + β • Q))).eval β = 0)
    (hcoeff : ∀ k ≤ D,
      |(hasseDeriv k (hasseDeriv t (P + β • Q))).eval β| ≤ A)
    (hQ : |(hasseDeriv t Q).eval x| ≤ E)
    (hnear : |x - β| ≤ 1) :
    |(hasseDeriv t (P + y • Q)).eval x| ≤
      (D + 1) * A * |x - β| ^ r + |y - β| * E := by
  have hfirst := taylor_smallness_of_vanishing_jets
    (hasseDeriv t (P + β • Q)) β x A D r hD hA hjets hcoeff hnear
  have hrew : (hasseDeriv t (P + y • Q)).eval x =
      (hasseDeriv t (P + β • Q)).eval x +
        (y - β) * (hasseDeriv t Q).eval x := by
    simp only [map_add, map_smul, eval_add, eval_smul, smul_eq_mul]
    ring
  rw [hrew]
  calc
    |(hasseDeriv t (P + β • Q)).eval x +
        (y - β) * (hasseDeriv t Q).eval x| ≤
        |(hasseDeriv t (P + β • Q)).eval x| +
          |(y - β) * (hasseDeriv t Q).eval x| := abs_add_le _ _
    _ ≤ (D + 1) * A * |x - β| ^ r + |y - β| * E := by
      rw [abs_mul]
      exact add_le_add hfirst (mul_le_mul_of_nonneg_left hQ (abs_nonneg _))

private lemma shifted_hasse_jets_vanish (f : ℝ[X]) (β : ℝ) (n t : ℕ)
    (ht : t ≤ n) (hjets : ∀ k < n, (hasseDeriv k f).eval β = 0) :
    ∀ k < n - t, (hasseDeriv k (hasseDeriv t f)).eval β = 0 := by
  intro k hk
  have hkt : k + t < n := by omega
  have hcomp := congrArg
    (fun L : ℝ[X] →ₗ[ℝ] ℝ[X] => (L f).eval β) (hasseDeriv_comp k t)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply,
    Polynomial.eval_smul, hjets (k + t) hkt, smul_zero] at hcomp
  exact hcomp

private lemma hasse_eval_bound_of_coeff_bound (f : ℝ[X]) (β B : ℝ) (D k : ℕ)
    (hD : f.natDegree ≤ D) (hB : 0 ≤ B)
    (hcoeff : ∀ i, |f.coeff i| ≤ B) :
    |(hasseDeriv k f).eval β| ≤
      (D + 1) * ((2 : ℝ) ^ D * B) * max 1 |β| ^ D := by
  let M : ℝ := (2 : ℝ) ^ D * B * max 1 |β| ^ D
  have heval : (hasseDeriv k f).eval β =
      ∑ j ∈ Finset.range (D + 1),
        ((j + k).choose k : ℝ) * f.coeff (j + k) * β ^ j := by
    rw [eval_eq_sum_range' (p := hasseDeriv k f) (n := D + 1) (by
      have h := natDegree_hasseDeriv_le f k
      omega) β]
    simp only [hasseDeriv_coeff]
  rw [heval]
  calc
    |∑ j ∈ Finset.range (D + 1),
        ((j + k).choose k : ℝ) * f.coeff (j + k) * β ^ j| ≤
        ∑ j ∈ Finset.range (D + 1),
          |((j + k).choose k : ℝ) * f.coeff (j + k) * β ^ j| :=
            Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range (D + 1), M := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hzero : f.coeff (j + k) = 0
      · simp [hzero, M]
        positivity
      · have hindex : j + k ≤ D :=
          (le_natDegree_of_ne_zero hzero).trans hD
        have hchoose : (j + k).choose k ≤ 2 ^ D :=
          (Nat.choose_le_two_pow (j + k) k).trans
            (Nat.pow_le_pow_right (by decide) hindex)
        have hchooseR : ((j + k).choose k : ℝ) ≤ (2 : ℝ) ^ D := by
          exact_mod_cast hchoose
        have hpow : |β| ^ j ≤ max 1 |β| ^ D := by
          calc
            |β| ^ j ≤ max 1 |β| ^ j :=
              pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
            _ ≤ max 1 |β| ^ D :=
              pow_le_pow_right₀ (le_max_left _ _) (by omega)
        rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity :
          0 ≤ ((j + k).choose k : ℝ))]
        dsimp [M]
        have hmul : ((j + k).choose k : ℝ) * |f.coeff (j + k)| ≤
            (2 : ℝ) ^ D * B :=
          mul_le_mul hchooseR (hcoeff _) (abs_nonneg _) (by positivity)
        exact mul_le_mul hmul hpow (by positivity) (by positivity)
    _ = (D + 1) * ((2 : ℝ) ^ D * B) * max 1 |β| ^ D := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp [M]
      push_cast
      ring

private lemma eval_bound_of_coeff_bound (f : ℝ[X]) (x B : ℝ) (D : ℕ)
    (hD : f.natDegree ≤ D) (hB : 0 ≤ B)
    (hcoeff : ∀ i, |f.coeff i| ≤ B) :
    |f.eval x| ≤ (D + 1) * B * max 1 |x| ^ D := by
  have heval : f.eval x = ∑ i ∈ Finset.range (D + 1), f.coeff i * x ^ i := by
    rw [eval_eq_sum_range' (p := f) (n := D + 1) (by omega) x]
  rw [heval]
  calc
    |∑ i ∈ Finset.range (D + 1), f.coeff i * x ^ i| ≤
      ∑ i ∈ Finset.range (D + 1), |f.coeff i * x ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (D + 1), B * max 1 |x| ^ D := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_pow]
      have hiD : i ≤ D := by have := Finset.mem_range.mp hi; omega
      have hpow : |x| ^ i ≤ max 1 |x| ^ D := by
        calc
          |x| ^ i ≤ max 1 |x| ^ i :=
            pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
          _ ≤ max 1 |x| ^ D :=
            pow_le_pow_right₀ (le_max_left _ _) hiD
      exact mul_le_mul (hcoeff i) hpow (by positivity) hB
    _ = (D + 1) * B * max 1 |x| ^ D := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring

private lemma hasse_coeff_bound_of_coeff_bound (f : ℝ[X]) (B : ℝ) (D t : ℕ)
    (hD : f.natDegree ≤ D) (hB : 0 ≤ B)
    (hcoeff : ∀ i, |f.coeff i| ≤ B) :
    ∀ i, |(hasseDeriv t f).coeff i| ≤ (2 : ℝ) ^ D * B := by
  intro i
  rw [hasseDeriv_coeff, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ((i + t).choose t : ℝ))]
  by_cases hzero : f.coeff (i + t) = 0
  · simp [hzero]
    positivity
  · have hindex : i + t ≤ D := (le_natDegree_of_ne_zero hzero).trans hD
    have hchoose : (i + t).choose t ≤ 2 ^ D :=
      (Nat.choose_le_two_pow (i + t) t).trans
        (Nat.pow_le_pow_right (by decide) hindex)
    have hchooseR : ((i + t).choose t : ℝ) ≤ (2 : ℝ) ^ D := by
      exact_mod_cast hchoose
    exact mul_le_mul hchooseR (hcoeff _) (abs_nonneg _) (by positivity)

private lemma auxiliary_hasse_smallness
    (P Q : ℝ[X]) (β x y B : ℝ) (D n t : ℕ)
    (hD₁ : P.natDegree ≤ D) (hD₂ : Q.natDegree ≤ D) (hB : 0 ≤ B)
    (hP : ∀ i, |P.coeff i| ≤ B) (hQ : ∀ i, |Q.coeff i| ≤ B)
    (ht : t ≤ n)
    (hjets : ∀ k < n,
      (hasseDeriv k (P + β • Q)).eval β = 0)
    (hnear : |x - β| ≤ 1) :
    let A := (D + 1) * ((2 : ℝ) ^ D * ((2 : ℝ) ^ D *
      (B * (1 + |β|)))) * max 1 |β| ^ D
    let E := (D + 1) * ((2 : ℝ) ^ D * B) * max 1 |x| ^ D
    |(hasseDeriv t (P + y • Q)).eval x| ≤
      (D + 1) * A * |x - β| ^ (n - t) + |y - β| * E := by
  dsimp
  let f := P + β • Q
  let C := B * (1 + |β|)
  let A := (D + 1) * ((2 : ℝ) ^ D * ((2 : ℝ) ^ D * C)) * max 1 |β| ^ D
  let E := (D + 1) * ((2 : ℝ) ^ D * B) * max 1 |x| ^ D
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hfD : f.natDegree ≤ D := by
    dsimp [f]
    exact (natDegree_add_le _ _).trans
      (max_le hD₁ ((natDegree_smul_le _ _).trans hD₂))
  have hfcoeff : ∀ i, |f.coeff i| ≤ C := by
    intro i
    dsimp [f, C]
    rw [coeff_add, coeff_smul, smul_eq_mul]
    calc
      |P.coeff i + β * Q.coeff i| ≤ |P.coeff i| + |β * Q.coeff i| :=
        abs_add_le _ _
      _ ≤ B + |β| * B := by
        rw [abs_mul]
        exact add_le_add (hP i) (mul_le_mul_of_nonneg_left (hQ i) (abs_nonneg _))
      _ = B * (1 + |β|) := by ring
  have hftD : (hasseDeriv t f).natDegree ≤ D :=
    (natDegree_hasseDeriv_le f t).trans ((Nat.sub_le _ _).trans hfD)
  have hftcoeff := hasse_coeff_bound_of_coeff_bound f C D t hfD hC hfcoeff
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAcoeff : ∀ k ≤ D,
      |(hasseDeriv k (hasseDeriv t f)).eval β| ≤ A := by
    intro k _
    exact hasse_eval_bound_of_coeff_bound (hasseDeriv t f) β
      ((2 : ℝ) ^ D * C) D k hftD (by positivity) hftcoeff
  have hQderivD : (hasseDeriv t Q).natDegree ≤ D :=
    (natDegree_hasseDeriv_le Q t).trans ((Nat.sub_le _ _).trans hD₂)
  have hQderivcoeff := hasse_coeff_bound_of_coeff_bound Q B D t hD₂ hB hQ
  have hQeval : |(hasseDeriv t Q).eval x| ≤ E :=
    eval_bound_of_coeff_bound (hasseDeriv t Q) x ((2 : ℝ) ^ D * B) D
      hQderivD (by positivity) hQderivcoeff
  have hvanish := shifted_hasse_jets_vanish f β n t ht hjets
  exact hasse_linear_combination_smallness P Q β x y A E D t (n - t)
    hftD hA hvanish hAcoeff hQeval hnear

private lemma choose_auxiliary_order (q₁ q₂ : ℕ)
    (hq₁ : 1 < q₁) (hq₂ : 0 < q₂) :
    ∃ n : ℕ, q₁ ^ (8 * n) ≤ q₂ ^ 9 ∧
      q₂ ^ 9 < q₁ ^ (8 * (n + 1)) := by
  let n := Nat.log (q₁ ^ 8) (q₂ ^ 9)
  refine ⟨n, ?_, ?_⟩
  · have h := Nat.pow_log_le_self (q₁ ^ 8) (show q₂ ^ 9 ≠ 0 by positivity)
    simpa only [← pow_mul, mul_comm] using h
  · have hbase : 1 < q₁ ^ 8 := by
      simpa using Nat.one_lt_pow (by decide : 8 ≠ 0) hq₁
    have h := Nat.lt_pow_succ_log_self hbase (q₂ ^ 9)
    simpa only [← pow_mul, Nat.succ_eq_add_one, mul_comm] using h

private lemma auxiliary_order_large (q₁ q₂ n : ℕ)
    (hq₁ : 1 < q₁) (hq₂ : q₁ ^ 65 < q₂)
    (hupper : q₂ ^ 9 < q₁ ^ (8 * (n + 1))) :
    72 < n := by
  have hlarge : q₁ ^ (65 * 9) < q₂ ^ 9 := by
    simpa only [pow_mul] using
      (Nat.pow_lt_pow_left hq₂ (by decide : 9 ≠ 0))
  have hcomp : 65 * 9 < 8 * (n + 1) := by
    apply (Nat.pow_lt_pow_iff_right hq₁).mp
    exact hlarge.trans hupper
  omega

private lemma self_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        n + 1 ≤ 2 ^ n + 1 := Nat.add_le_add_right ih 1
        _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add_left
          (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))) _
        _ = 2 ^ (n + 1) := by ring

private lemma auxiliary_coefficient_exponential_bound (b n : ℕ)
    (hb : 0 < b) (hn : 3 ≤ n) :
    let m := 2 * n / 3
    let D := m + n
    let L := (2 * b) ^ (D + 1)
    let N := 2 * (D + 1)
    let H := (4 * N * L) ^ 9
    2 * H ≤ (2 * (32 * (2 * b) ^ 2) ^ 9) ^ n := by
  dsimp
  let D := 2 * n / 3 + n
  let a := 2 * b
  let L := a ^ (D + 1)
  let N := 2 * (D + 1)
  let A := 32 * a ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hD : D + 1 ≤ 2 * n := by dsimp [D]; omega
  have hN : N ≤ 4 * n := by dsimp [N]; omega
  have hL : L ≤ a ^ (2 * n) := Nat.pow_le_pow_right ha hD
  have h16 : 16 * n ≤ 32 ^ n := by
    calc
      16 * n ≤ 16 * 2 ^ n := Nat.mul_le_mul_left _ (self_le_two_pow n)
      _ ≤ 16 ^ n * 2 ^ n := Nat.mul_le_mul_right _
        (by exact Nat.le_self_pow (by omega : n ≠ 0) 16)
      _ = 32 ^ n := by rw [← mul_pow]; norm_num
  have hbase : 4 * N * L ≤ A ^ n := by
    calc
      4 * N * L ≤ (16 * n) * a ^ (2 * n) := by
        calc
          4 * N * L ≤ (4 * (4 * n)) * a ^ (2 * n) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hN) hL
          _ = (16 * n) * a ^ (2 * n) := by ring
      _ ≤ 32 ^ n * a ^ (2 * n) := Nat.mul_le_mul_right _ h16
      _ = A ^ n := by rw [show a ^ (2 * n) = (a ^ 2) ^ n by rw [← pow_mul]]; simp [A, mul_pow]
  have hH : (4 * N * L) ^ 9 ≤ (A ^ 9) ^ n := by
    calc
      (4 * N * L) ^ 9 ≤ (A ^ n) ^ 9 := Nat.pow_le_pow_left hbase _
      _ = (A ^ 9) ^ n := by rw [← pow_mul, ← pow_mul]; ring
  calc
    2 * (4 * N * L) ^ 9 ≤ 2 ^ n * (A ^ 9) ^ n := by
      apply Nat.mul_le_mul
      · exact Nat.le_self_pow (by omega : n ≠ 0) 2
      · exact hH
    _ = (2 * A ^ 9) ^ n := (mul_pow 2 (A ^ 9) n).symm

private lemma wronskian_size_exponential_bound (n D B A : ℕ)
    (hn : 1 ≤ n) (hD : D ≤ 2 * n) (hB : B ≤ A ^ n) :
    2 * (2 * D + 1) * D * B ^ 2 ≤ (128 * A ^ 2) ^ n := by
  have hpoly : 2 * (2 * D + 1) * D ≤ 20 * n ^ 2 := by
    nlinarith
  have hn2 : n ^ 2 ≤ 4 ^ n := by
    have h := Nat.pow_le_pow_left (self_le_two_pow n) 2
    calc
      n ^ 2 ≤ (2 ^ n) ^ 2 := h
      _ = 4 ^ n := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
  have h20 : 20 ≤ 32 ^ n :=
    (by decide : 20 ≤ 32).trans (Nat.le_self_pow (by omega : n ≠ 0) 32)
  have hcoeff : B ^ 2 ≤ (A ^ 2) ^ n := by
    calc
      B ^ 2 ≤ (A ^ n) ^ 2 := Nat.pow_le_pow_left hB _
      _ = (A ^ 2) ^ n := by rw [← pow_mul, ← pow_mul]; ring
  calc
    2 * (2 * D + 1) * D * B ^ 2 ≤ (20 * n ^ 2) * B ^ 2 :=
      Nat.mul_le_mul_right _ hpoly
    _ ≤ (20 * 4 ^ n) * (A ^ 2) ^ n :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hn2) hcoeff
    _ ≤ (32 ^ n * 4 ^ n) * (A ^ 2) ^ n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h20)
    _ = (128 * A ^ 2) ^ n := by
      rw [mul_pow]
      congr 1
      rw [← mul_pow]
      norm_num

private lemma auxiliary_jet_order_bound (b q n D B T : ℕ)
    (hb : 0 < b) (hn : 3 ≤ n) (hD : D ≤ 2 * n)
    (hB : B ≤ (2 * (32 * (2 * b) ^ 2) ^ 9) ^ n)
    (hq : (128 * (2 * (32 * (2 * b) ^ 2) ^ 9) ^ 2) ^ 9 < q)
    (hsize : q ^ T ≤ 2 * (2 * D + 1) * D * B ^ 2) :
    9 * T < n := by
  by_cases hT : T = 0
  · simp [hT]
    omega
  have hTpos : 0 < T := by omega
  let A := 2 * (32 * (2 * b) ^ 2) ^ 9
  let K := 128 * A ^ 2
  have hK : 1 < K := by
    have hA : 0 < A := by dsimp [A]; positivity
    have hs : 0 < A ^ 2 := pow_pos hA _
    dsimp [K]
    omega
  have hwr : 2 * (2 * D + 1) * D * B ^ 2 ≤ K ^ n :=
    wronskian_size_exponential_bound n D B A (by omega) hD hB
  exact order_bound_from_coefficient_growth q K n T hK hq hTpos
    (hsize.trans hwr)

private lemma auxiliary_jet_order_bound_strong (b q n D B T : ℕ)
    (hb : 0 < b) (hn : 3 ≤ n) (hD : D ≤ 2 * n)
    (hB : B ≤ (2 * (32 * (2 * b) ^ 2) ^ 9) ^ n)
    (hq : (128 * (2 * (32 * (2 * b) ^ 2) ^ 9) ^ 2) ^ 100 < q)
    (hsize : q ^ T ≤ 2 * (2 * D + 1) * D * B ^ 2) :
    100 * T < n := by
  by_cases hT : T = 0
  · simp [hT]
    omega
  let A := 2 * (32 * (2 * b) ^ 2) ^ 9
  let K := 128 * A ^ 2
  have hK : 1 < K := by
    have hA : 0 < A := by dsimp [A]; positivity
    have hs : 0 < A ^ 2 := pow_pos hA _
    dsimp [K]
    omega
  have hwr : 2 * (2 * D + 1) * D * B ^ 2 ≤ K ^ n :=
    wronskian_size_exponential_bound n D B A (by omega) hD hB
  have hpow : K ^ (100 * T) < K ^ n := by
    calc
      K ^ (100 * T) = (K ^ 100) ^ T := by rw [pow_mul]
      _ < q ^ T := Nat.pow_lt_pow_left hq (by omega : T ≠ 0)
      _ ≤ K ^ n := (hsize.trans hwr)
  exact (Nat.pow_lt_pow_iff_right hK).mp hpow

end NT0424Growth

open Polynomial

private lemma linear_primitive (p q : ℤ) (hcop : IsCoprime p q) :
    (C q * X - C p : ℤ[X]).IsPrimitive := by
  intro d hd
  have hc := (C_dvd_iff_dvd_coeff d (C q * X - C p)).mp hd
  have hq : d ∣ q := by
    simp only [coeff_sub, coeff_C_mul_X, coeff_C, coeff_X, if_pos, if_false, sub_zero] at hc
    convert hc 1 using 1 <;> norm_num
  have hp : d ∣ p := by
    have h := hc 0
    simp only [coeff_sub, coeff_C_mul_X, coeff_C_zero, sub_eq_neg_self] at h
    exact dvd_neg.mp (by simpa using h)
  exact hcop.isUnit_of_dvd' hp hq


private lemma primitive_pow (L : ℤ[X]) (hL : L.IsPrimitive) (T : ℕ) :
    (L ^ T).IsPrimitive := by
  induction T with
  | zero => simpa using (Polynomial.isPrimitive_one : (1 : ℤ[X]).IsPrimitive)
  | succ T ih => rw [pow_succ]; exact ih.mul hL

private lemma linear_pow_dvd_of_rational_root_pow_dvd
    (W : ℤ[X]) (p q : ℤ) (T : ℕ) (hq : q ≠ 0) (hcop : IsCoprime p q)
    (hdiv : (X - C ((p : ℚ) / q)) ^ T ∣ W.map (Int.castRingHom ℚ)) :
    (C q * X - C p : ℤ[X]) ^ T ∣ W := by
  let L : ℤ[X] := C q * X - C p
  have hprim : L.IsPrimitive := by
    apply linear_primitive
    exact hcop
  obtain ⟨g, hg⟩ := hdiv
  have hLmap : L.map (Int.castRingHom ℚ) = C (q : ℚ) * (X - C ((p : ℚ) / q)) := by
    dsimp [L]
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_C]
    simp only [map_intCast, mul_sub]
    change C (q : ℚ) * X - C (p : ℚ) = C (q : ℚ) * X - C (q : ℚ) * C ((p : ℚ) / q)
    congr 1
    rw [← C_mul]
    congr 1
    field_simp
  let u : ℚ[X] := C ((q : ℚ)⁻¹ ^ T)
  have hfactor : W.map (Int.castRingHom ℚ) = L.map (Int.castRingHom ℚ) ^ T * (u * g) := by
    rw [hg, hLmap, mul_pow]
    dsimp [u]
    simp only [← C_pow]
    calc
      (X - C ((p : ℚ) / q)) ^ T * g =
          (C ((q : ℚ) ^ T) * C (((q : ℚ) ^ T)⁻¹)) *
            ((X - C ((p : ℚ) / q)) ^ T * g) := by
              rw [← C_mul, mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast hq))]
              simp
      _ = C ((q : ℚ) ^ T) * (X - C ((p : ℚ) / q)) ^ T *
            (C ((q : ℚ)⁻¹ ^ T) * g) := by rw [inv_pow]; ring
  have hprimpow := primitive_pow L hprim T
  have hlift : u * g ∈ Polynomial.lifts (Int.castRingHom ℚ) := by
    apply hprimpow.map_mul_mem_lifts_iff.mp
    rw [Polynomial.map_pow]
    change L.map (Int.castRingHom ℚ) ^ T * (u * g) ∈
      Polynomial.lifts (Int.castRingHom ℚ)
    rw [← hfactor]
    exact ⟨W, rfl⟩
  rw [Polynomial.mem_lifts] at hlift
  obtain ⟨V, hV⟩ := hlift
  refine ⟨V, ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) (by exact_mod_cast Int.cast_injective)
  rw [Polynomial.map_mul, Polynomial.map_pow, hV, ← hfactor]

private lemma denominator_pow_dvd_leadingCoeff
    (W : ℤ[X]) (p q : ℤ) (T : ℕ) (hq : q ≠ 0) (hcop : IsCoprime p q)
    (hdiv : (X - C ((p : ℚ) / q)) ^ T ∣ W.map (Int.castRingHom ℚ)) :
    q ^ T ∣ W.leadingCoeff := by
  obtain ⟨V, hV⟩ := linear_pow_dvd_of_rational_root_pow_dvd W p q T hq hcop hdiv
  have hlead : W.leadingCoeff = q ^ T * V.leadingCoeff := by
    rw [hV, leadingCoeff_mul, leadingCoeff_pow]
    have hL : (C q * X - C p : ℤ[X]).leadingCoeff = q := by
      rw [leadingCoeff_sub_of_degree_lt]
      · exact leadingCoeff_C_mul_X q
      · exact degree_C_lt_degree_C_mul_X hq
    rw [hL]
  exact ⟨V.leadingCoeff, hlead⟩

private lemma natAbs_pow_le_natAbs_of_dvd
    (q a : ℤ) (T : ℕ) (hq : 0 < q) (ha : a ≠ 0) (hdiv : q ^ T ∣ a) :
    q.toNat ^ T ≤ a.natAbs := by
  have hqabs : q.natAbs = q.toNat := by omega
  rw [← hqabs, ← Int.natAbs_pow]
  exact Int.natAbs_le_of_dvd_ne_zero hdiv ha

/-- Quantitative form of the Wronskian denominator argument: if a denominator power divides a
nonzero leading coefficient of bounded size, the denominator power is bounded. -/
private lemma denominator_index_bound
    (q a : ℤ) (T A : ℕ) (hq : 0 < q) (ha : a ≠ 0)
    (hdiv : q ^ T ∣ a) (hA : |a| ≤ (A : ℤ)) :
    q.toNat ^ T ≤ A := by
  have hnat := natAbs_pow_le_natAbs_of_dvd q a T hq ha hdiv
  have habs : a.natAbs ≤ A := by
    have heq : (a.natAbs : ℤ) = |a| := Int.natCast_natAbs a
    rw [← heq] at hA
    exact_mod_cast hA
  exact hnat.trans habs

/-- A version ready for a reduced positive rational denominator. -/
private lemma rational_denominator_index_bound
    (q : ℚ) (a : ℤ) (T A : ℕ) (ha : a ≠ 0)
    (hdiv : (q.den : ℤ) ^ T ∣ a) (hA : |a| ≤ (A : ℤ)) :
    q.den ^ T ≤ A := by
  simpa using denominator_index_bound (q.den : ℤ) a T A (by positivity) ha hdiv hA
set_option maxHeartbeats 1000000
open Polynomial

lemma wronskian_leadingCoeff_bound
    (P Q : ℤ[X]) (D B : ℕ)
    (hPD : P.natDegree ≤ D) (hQD : Q.natDegree ≤ D)
    (hPB : ∀ i, |P.coeff i| ≤ (B : ℤ))
    (hQB : ∀ i, |Q.coeff i| ≤ (B : ℤ)) :
    |(P.wronskian Q).leadingCoeff| ≤ (2 * (2 * D + 1) * D * B ^ 2 : ℕ) := by
  let s := (P.wronskian Q).natDegree
  rw [leadingCoeff, Polynomial.wronskian, coeff_sub]
  calc
    |(P * derivative Q).coeff s - (derivative P * Q).coeff s| ≤
        |(P * derivative Q).coeff s| + |(derivative P * Q).coeff s| := abs_sub _ _
    _ ≤ ((2 * D + 1) * D * B ^ 2 : ℕ) + ((2 * D + 1) * D * B ^ 2 : ℕ) := by
      apply add_le_add
      · rw [coeff_mul]
        calc
          |∑ p ∈ Finset.antidiagonal s, P.coeff p.1 * (derivative Q).coeff p.2| ≤
              ∑ p ∈ Finset.antidiagonal s, |P.coeff p.1 * (derivative Q).coeff p.2| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p ∈ Finset.antidiagonal s, ((D * B ^ 2 : ℕ) : ℤ) := by
            apply Finset.sum_le_sum
            intro p hp
            rw [abs_mul, coeff_derivative, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ p.2 + 1)]
            have hpB := hPB p.1
            have hqB := hQB (p.2 + 1)
            have hp0 : 0 ≤ |P.coeff p.1| := abs_nonneg _
            have hq0 : 0 ≤ |Q.coeff (p.2 + 1)| := abs_nonneg _
            by_cases hq : Q.coeff (p.2 + 1) = 0
            · simp [hq]; positivity
            · have hdeg : p.2 + 1 ≤ Q.natDegree := le_natDegree_of_ne_zero hq
              have hp2D : p.2 + 1 ≤ D := hdeg.trans hQD
              have hcast : ((p.2 + 1 : ℕ) : ℤ) ≤ (D : ℤ) := by exact_mod_cast hp2D
              calc
                |P.coeff p.1| * (|Q.coeff (p.2 + 1)| * (((p.2 + 1 : ℕ) : ℤ)) ) ≤
                    (B : ℤ) * ((B : ℤ) * (D : ℤ)) := by gcongr
                _ = ((D * B ^ 2 : ℕ) : ℤ) := by push_cast; ring
          _ ≤ ((2 * D + 1) * D * B ^ 2 : ℕ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hc : (Finset.antidiagonal s).card = s + 1 := by simp
            rw [hc]
            have hs : s + 1 ≤ 2 * D + 1 := by
              dsimp [s]
              by_cases hw : P.wronskian Q = 0
              · simp [hw]
              · have hdeg := Polynomial.natDegree_wronskian_lt_add (R := ℤ) (a := P) (b := Q) hw
                omega
            exact_mod_cast (show (s + 1) * (D * B ^ 2) ≤ (2 * D + 1) * D * B ^ 2 by nlinarith [Nat.zero_le (D * B ^ 2)])
      · rw [coeff_mul]
        calc
          |∑ p ∈ Finset.antidiagonal s, (derivative P).coeff p.1 * Q.coeff p.2| ≤
              ∑ p ∈ Finset.antidiagonal s, |(derivative P).coeff p.1 * Q.coeff p.2| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p ∈ Finset.antidiagonal s, ((D * B ^ 2 : ℕ) : ℤ) := by
            apply Finset.sum_le_sum
            intro p hp
            rw [abs_mul, coeff_derivative, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ p.1 + 1)]
            have hpB := hPB (p.1 + 1)
            have hqB := hQB p.2
            have hp0 : 0 ≤ |P.coeff (p.1 + 1)| := abs_nonneg _
            have hq0 : 0 ≤ |Q.coeff p.2| := abs_nonneg _
            by_cases hp' : P.coeff (p.1 + 1) = 0
            · simp [hp']; positivity
            · have hdeg : p.1 + 1 ≤ P.natDegree := le_natDegree_of_ne_zero hp'
              have hp1D : p.1 + 1 ≤ D := hdeg.trans hPD
              have hcast : ((p.1 + 1 : ℕ) : ℤ) ≤ (D : ℤ) := by exact_mod_cast hp1D
              calc
                (|P.coeff (p.1 + 1)| * (((p.1 + 1 : ℕ) : ℤ))) * |Q.coeff p.2| ≤
                    ((B : ℤ) * (D : ℤ)) * (B : ℤ) := by gcongr
                _ = ((D * B ^ 2 : ℕ) : ℤ) := by push_cast; ring
          _ ≤ ((2 * D + 1) * D * B ^ 2 : ℕ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hc : (Finset.antidiagonal s).card = s + 1 := by simp
            rw [hc]
            have hs : s + 1 ≤ 2 * D + 1 := by
              dsimp [s]
              by_cases hw : P.wronskian Q = 0
              · simp [hw]
              · have hdeg := Polynomial.natDegree_wronskian_lt_add (R := ℤ) (a := P) (b := Q) hw
                omega
            exact_mod_cast (show (s + 1) * (D * B ^ 2) ≤ (2 * D + 1) * D * B ^ 2 by nlinarith [Nat.zero_le (D * B ^ 2)])
    _ = (2 * (2 * D + 1) * D * B ^ 2 : ℕ) := by push_cast; ring

private lemma reduced_pair (p q : ℤ) (hq : 0 < q) :
    let r : ℚ := p / q
    0 < r.den ∧ IsCoprime r.num (r.den : ℤ) ∧
      (r.num : ℝ) / (r.den : ℝ) = (p : ℝ) / (q : ℝ) ∧
      r.den ≤ q.toNat := by
  let r : ℚ := p / q
  have hden : 0 < r.den := r.pos
  have hcop : IsCoprime r.num (r.den : ℤ) := Rat.isCoprime_num_den r
  have heqQ : (r.num : ℚ) / (r.den : ℚ) = (p : ℚ) / (q : ℚ) := by
    rw [Rat.num_div_den]
  have heqR : (r.num : ℝ) / (r.den : ℝ) = (p : ℝ) / (q : ℝ) := by exact_mod_cast heqQ
  have hdiv : r.den ∣ q.natAbs := by
    rw [← Int.natCast_dvd_natCast]
    apply Int.dvd_natAbs.mpr
    dsimp [r]
    simpa only [Rat.divInt_eq_div] using Rat.den_dvd p q
  have hle : r.den ≤ q.toNat := by
    have hqabs : q.natAbs = q.toNat := by omega
    rw [← hqabs]
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hq.ne') hdiv
  exact ⟨hden, hcop, heqR, hle⟩

namespace NT0424Selection

private lemma finite_rat_with_bounded_num_den (M N : ℕ) :
    {r : ℚ | r.num.natAbs ≤ M ∧ r.den ≤ N}.Finite := by
  let f : ℤ × ℕ → ℚ := fun pq => (pq.1 : ℚ) / pq.2
  have hbox : (Set.Icc (-(M : ℤ)) M ×ˢ Set.Icc (1 : ℕ) N).Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  apply (hbox.image f).subset
  intro r hr
  refine ⟨(r.num, r.den), ?_, ?_⟩
  · have hnum : |r.num| ≤ (M : ℤ) := by
      simpa only [← Int.natCast_natAbs] using (show ((r.num.natAbs : ℕ) : ℤ) ≤ M by exact_mod_cast hr.1)
    exact ⟨abs_le.mp hnum, ⟨r.pos, hr.2⟩⟩
  · simpa only [f] using Rat.num_div_den r

private lemma finite_rat_approximants_bounded_den (β C : ℝ) (hC : 0 ≤ C) (N : ℕ) :
    {r : ℚ | r.den ≤ N ∧ |(r : ℝ) - β| ≤ C / (r.den : ℝ) ^ 3}.Finite := by
  obtain ⟨M, hM⟩ := exists_nat_gt ((N : ℝ) * (|β| + C))
  apply (finite_rat_with_bounded_num_den M N).subset
  intro r hr
  refine ⟨?_, hr.1⟩
  have hdenpos : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hdenone : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hdenle : (r.den : ℝ) ≤ N := by exact_mod_cast hr.1
  have hden3 : 1 ≤ (r.den : ℝ) ^ 3 := one_le_pow₀ hdenone
  have herr : |(r : ℝ) - β| ≤ C := by
    calc
      |(r : ℝ) - β| ≤ C / (r.den : ℝ) ^ 3 := hr.2
      _ ≤ C := (div_le_iff₀ (pow_pos hdenpos _)).2 (by nlinarith)
  have hrabs : |(r : ℝ)| ≤ |β| + C := by
    calc
      |(r : ℝ)| = |((r : ℝ) - β) + β| := by congr 1; ring
      _ ≤ |(r : ℝ) - β| + |β| := abs_add_le _ _
      _ ≤ |β| + C := by linarith
  have hnumR : |(r.num : ℝ)| ≤ (N : ℝ) * (|β| + C) := by
    have heq : (r.num : ℝ) = (r : ℝ) * (r.den : ℝ) := by
      have hrat : (r.num : ℚ) = r * (r.den : ℚ) := by
        have h := Rat.num_div_den r
        apply (div_eq_iff (by positivity : (r.den : ℚ) ≠ 0)).mp at h
        simpa [mul_comm] using h.symm
      exact_mod_cast hrat
    rw [heq, abs_mul, abs_of_pos hdenpos]
    calc
      |(r : ℝ)| * (r.den : ℝ) ≤ (|β| + C) * (r.den : ℝ) :=
        mul_le_mul_of_nonneg_right hrabs hdenpos.le
      _ ≤ (|β| + C) * N := mul_le_mul_of_nonneg_left hdenle (by positivity)
      _ = (N : ℝ) * (|β| + C) := mul_comm _ _
  have hnumInt : |r.num| ≤ (M : ℤ) := by
    have hreal : |(r.num : ℝ)| ≤ (M : ℝ) := le_of_lt (hnumR.trans_lt hM)
    exact_mod_cast hreal
  have hnat : r.num.natAbs ≤ M := by
    have h := hnumInt
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  exact hnat

private lemma exists_approximant_large_den (β C : ℝ) (hC : 0 ≤ C)
    (S : Set ℚ) (hS : S.Infinite)
    (happrox : ∀ r ∈ S, |(r : ℝ) - β| ≤ C / (r.den : ℝ) ^ 3)
    (N : ℕ) : ∃ r ∈ S, N < r.den := by
  by_contra h
  push Not at h
  have hsub : S ⊆ {r : ℚ | r.den ≤ N ∧
      |(r : ℝ) - β| ≤ C / (r.den : ℝ) ^ 3} := by
    intro r hr
    exact ⟨h r hr, happrox r hr⟩
  exact hS ((finite_rat_approximants_bounded_den β C hC N).subset hsub)

end NT0424Selection

namespace NT0424Numeric

private lemma exponent_margins (n D T : ℕ) (hn : 72 < n)
    (hD : 3 * D ≤ 5 * n) (hT : 100 * T < n + 100) :
    n ≤ 100 * (n / 25) ∧
      9 * (n / 25) + 9 * D + 8 * (n + 1) + 9 < 27 * (n - T) ∧
      9 * (n / 25) + 9 * D + 9 < 16 * n := by
  omega

private lemma exponential_absorption (K q : ℝ) (n : ℕ)
    (hK : 1 ≤ K) (hq : K ^ 100 < q) (hn : 72 < n) :
    K ^ n ≤ q ^ (n / 25) := by
  have hexp : n ≤ 100 * (n / 25) := (exponent_margins n 0 0 hn (by omega) (by omega)).1
  calc
    K ^ n ≤ K ^ (100 * (n / 25)) := pow_le_pow_right₀ hK hexp
    _ = (K ^ 100) ^ (n / 25) := by rw [pow_mul]
    _ ≤ q ^ (n / 25) := by gcongr

private lemma shifted_order_bound (T n : ℕ)
    (h : 100 * (T - 1) < n) : 100 * T < n + 100 := by
  by_cases hT : T = 0
  · simp [hT]
  omega

private lemma degree_factor_bound (D n : ℕ) (hn : 2 ≤ n) (hD : D ≤ 2 * n) :
    D + 1 ≤ 4 ^ n := by
  have hself : ∀ m : ℕ, m ≤ 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ n ih =>
        calc
          n + 1 ≤ 2 ^ n + 1 := Nat.add_le_add_right ih 1
          _ ≤ 2 ^ n + 2 ^ n := by
            have : 1 ≤ 2 ^ n := one_le_pow₀ (by decide : (1 : ℕ) ≤ 2)
            omega
          _ = 2 ^ (n + 1) := by ring
  have h3 : 3 ≤ 2 ^ n := by
    calc
      3 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  calc
    D + 1 ≤ 3 * n := by omega
    _ ≤ 3 * 2 ^ n := Nat.mul_le_mul_left _ (hself n)
    _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ h3
    _ = 4 ^ n := by rw [← mul_pow]; norm_num

private lemma coefficient_prefactors_absorbed
    (A₀ B R C β x : ℝ) (n D T : ℕ)
    (hn : 2 ≤ n) (hD : D ≤ 2 * n) (hT : T ≤ n)
    (hA₀ : 0 ≤ A₀) (hB : 0 ≤ B) (hR : 1 ≤ R) (hC : 0 ≤ C)
    (hBbound : B ≤ A₀ ^ n)
    (hβ : 1 + |β| ≤ R) (hβmax : max 1 |β| ≤ R)
    (hxmax : max 1 |x| ≤ R) (hCbound : C ≤ R) :
    let K := 256 * A₀ * R ^ 4
    ((D + 1 : ℕ) : ℝ) ^ 2 * 4 ^ D * B * (1 + |β|) *
        (max 1 |β|) ^ D * C ^ (n - T) ≤ K ^ n ∧
      ((D + 1 : ℕ) : ℝ) * 2 ^ D * B *
        (max 1 |x|) ^ D * C ≤ K ^ n := by
  dsimp
  have hfactor : ((D + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast degree_factor_bound D n hn hD
  have h4 : (4 : ℝ) ^ D ≤ (16 : ℝ) ^ n := by
    calc
      (4 : ℝ) ^ D ≤ (4 : ℝ) ^ (2 * n) := pow_le_pow_right₀ (by norm_num) hD
      _ = (16 : ℝ) ^ n := by rw [show (4 : ℝ) ^ (2 * n) = (4 ^ 2 : ℝ) ^ n by rw [pow_mul]]; norm_num
  have h2 : (2 : ℝ) ^ D ≤ (4 : ℝ) ^ n := by
    calc
      (2 : ℝ) ^ D ≤ (2 : ℝ) ^ (2 * n) := pow_le_pow_right₀ (by norm_num) hD
      _ = (4 : ℝ) ^ n := by rw [show (2 : ℝ) ^ (2 * n) = (2 ^ 2 : ℝ) ^ n by rw [pow_mul]]; norm_num
  have hRexp : R ^ (D + 1 + (n - T)) ≤ R ^ (4 * n) :=
    pow_le_pow_right₀ hR (by omega)
  have hRexp' : R ^ (D + 1) ≤ R ^ (4 * n) :=
    pow_le_pow_right₀ hR (by omega)
  constructor
  · calc
      ((D + 1 : ℕ) : ℝ) ^ 2 * 4 ^ D * B * (1 + |β|) *
          (max 1 |β|) ^ D * C ^ (n - T) ≤
          ((4 : ℝ) ^ n) ^ 2 * 16 ^ n * A₀ ^ n * R * R ^ D * R ^ (n - T) := by
            gcongr
      _ ≤ (256 * A₀ * R ^ 4) ^ n := by
        have hprod : R * R ^ D * R ^ (n - T) = R ^ (D + 1 + (n - T)) := by
          rw [pow_add, pow_add, pow_one]
          ring
        calc
          ((4 : ℝ) ^ n) ^ 2 * 16 ^ n * A₀ ^ n * R * R ^ D * R ^ (n - T) =
              ((4 : ℝ) ^ n) ^ 2 * 16 ^ n * A₀ ^ n * R ^ (D + 1 + (n - T)) := by
                rw [← hprod]
                ring
          _ ≤ (256 * A₀ * R ^ 4) ^ n := by
            calc
              ((4 : ℝ) ^ n) ^ 2 * 16 ^ n * A₀ ^ n * R ^ (D + 1 + (n - T)) ≤
                  ((4 : ℝ) ^ n) ^ 2 * 16 ^ n * A₀ ^ n * R ^ (4 * n) := by gcongr
              _ = (256 * A₀ * R ^ 4) ^ n := by
                rw [pow_mul]
                calc
                  ((4 : ℝ) ^ n) ^ 2 * 16 ^ n * A₀ ^ n * (R ^ 4) ^ n =
                      (16 : ℝ) ^ n * 16 ^ n * A₀ ^ n * (R ^ 4) ^ n := by
                        rw [← pow_mul, show n * 2 = 2 * n by omega, pow_mul]
                        norm_num
                  _ = (256 * A₀ * R ^ 4) ^ n := by rw [mul_pow, mul_pow, ← mul_pow]; norm_num
  · calc
      ((D + 1 : ℕ) : ℝ) * 2 ^ D * B * (max 1 |x|) ^ D * C ≤
          (4 : ℝ) ^ n * 4 ^ n * A₀ ^ n * R ^ D * R := by
            gcongr
      _ ≤ (4 : ℝ) ^ n * 4 ^ n * A₀ ^ n * R ^ (4 * n) := by
        have hprod : R ^ D * R = R ^ (D + 1) := by rw [pow_add, pow_one]
        calc
          (4 : ℝ) ^ n * 4 ^ n * A₀ ^ n * R ^ D * R =
              (4 : ℝ) ^ n * 4 ^ n * A₀ ^ n * R ^ (D + 1) := by rw [← hprod]; ring
          _ ≤ (4 : ℝ) ^ n * 4 ^ n * A₀ ^ n * R ^ (4 * n) := by gcongr
      _ ≤ (256 * A₀ * R ^ 4) ^ n := by
        have h16 : (4 : ℝ) ^ n * 4 ^ n ≤ 256 ^ n := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
        rw [mul_pow, mul_pow, pow_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h16 (pow_nonneg hA₀ n))
          (pow_nonneg (by positivity : 0 ≤ R ^ 4) n)

private lemma normalized_error_contradiction (q s z : ℝ) (n D T : ℕ)
    (hq : 2 < q) (hs : 0 < s) (hz : 0 ≤ z)
    (hn : 72 < n) (hD : 3 * D ≤ 5 * n) (hT : 100 * T < n + 100)
    (hzbound : z ≤ q ^ (n / 25))
    (hslo : q ^ (8 * n) ≤ s ^ 9)
    (hshi : s ^ 9 < q ^ (8 * (n + 1)))
    (hlower : 1 ≤ z * q ^ D * s / q ^ (3 * (n - T)) +
      z * q ^ D / s ^ 2) : False := by
  obtain ⟨_, hmargin₁, hmargin₂⟩ := exponent_margins n D T hn hD hT
  have hqpos : 0 < q := by linarith
  have hqone : 1 < q := by linarith
  have hq9 : 0 < q ^ 9 := pow_pos hqpos _
  have hs2 : 0 < s ^ 2 := pow_pos hs _
  have hden : 0 < q ^ (3 * (n - T)) := pow_pos hqpos _
  have ha : 0 ≤ z * q ^ D * s / q ^ (3 * (n - T)) := by positivity
  have hb : 0 ≤ z * q ^ D / s ^ 2 := by positivity
  have hnum₁ : (z * q ^ D * s) ^ 9 * q ^ 9 <
      (q ^ (3 * (n - T))) ^ 9 := by
    calc
      (z * q ^ D * s) ^ 9 * q ^ 9 = z ^ 9 * q ^ (D * 9) * s ^ 9 * q ^ 9 := by
        rw [mul_pow, mul_pow, ← pow_mul]
      _ ≤ (q ^ (n / 25)) ^ 9 * q ^ (D * 9) * q ^ (8 * (n + 1)) * q ^ 9 := by
        gcongr
      _ = q ^ (9 * (n / 25) + 9 * D + 8 * (n + 1) + 9) := by
        rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
        congr 1
        omega
      _ < q ^ (27 * (n - T)) := pow_lt_pow_right₀ hqone hmargin₁
      _ = (q ^ (3 * (n - T))) ^ 9 := by rw [← pow_mul]; congr 1; omega
  have hnum₂ : (z * q ^ D) ^ 9 * q ^ 9 < (s ^ 2) ^ 9 := by
    calc
      (z * q ^ D) ^ 9 * q ^ 9 ≤ q ^ (9 * (n / 25) + 9 * D + 9) := by
        calc
          (z * q ^ D) ^ 9 * q ^ 9 ≤ (q ^ (n / 25) * q ^ D) ^ 9 * q ^ 9 := by
            gcongr
          _ = q ^ (9 * (n / 25) + 9 * D + 9) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
            congr 1
            omega
      _ < q ^ (16 * n) := pow_lt_pow_right₀ hqone hmargin₂
      _ ≤ (s ^ 9) ^ 2 := by
        rw [show 16 * n = (8 * n) * 2 by omega, pow_mul]
        exact pow_le_pow_left₀ (by positivity) hslo 2
      _ = (s ^ 2) ^ 9 := by rw [← pow_mul, ← pow_mul]
  have ha9 : (z * q ^ D * s / q ^ (3 * (n - T))) ^ 9 < (1 / q) ^ 9 := by
    rw [div_pow, one_div_pow]
    apply (div_lt_div_iff₀ (pow_pos hden _) hq9).2
    simpa only [one_mul] using hnum₁
  have hb9 : (z * q ^ D / s ^ 2) ^ 9 < (1 / q) ^ 9 := by
    rw [div_pow, one_div_pow]
    apply (div_lt_div_iff₀ (pow_pos hs2 _) hq9).2
    simpa only [one_mul] using hnum₂
  have h1q : 0 ≤ 1 / q := by positivity
  have ha' : z * q ^ D * s / q ^ (3 * (n - T)) < 1 / q :=
    (pow_lt_pow_iff_left₀ ha h1q (by decide : 9 ≠ 0)).mp ha9
  have hb' : z * q ^ D / s ^ 2 < 1 / q :=
    (pow_lt_pow_iff_left₀ hb h1q (by decide : 9 ≠ 0)).mp hb9
  have hsum : z * q ^ D * s / q ^ (3 * (n - T)) +
      z * q ^ D / s ^ 2 < 2 / q := by
    convert add_lt_add ha' hb' using 1 <;> ring
  have htwo : 2 / q < 1 := (div_lt_iff₀ hqpos).2 (by linarith)
  linarith

private lemma lower_upper_to_normalized (q s z C A E v : ℝ) (n D T : ℕ)
    (hq : 0 < q) (hs : 0 < s) (hC : 0 ≤ C) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hT : T ≤ n)
    (hsmall : v ≤ A * (C / q ^ 3) ^ (n - T) + E * (C / s ^ 3))
    (hlarge : 1 / (q ^ D * s) ≤ v)
    (hAz : A * C ^ (n - T) ≤ z) (hEz : E * C ≤ z) :
    1 ≤ z * q ^ D * s / q ^ (3 * (n - T)) + z * q ^ D / s ^ 2 := by
  have hqD : 0 < q ^ D := pow_pos hq _
  have hqpow : 0 < q ^ (3 * (n - T)) := pow_pos hq _
  have hs3 : 0 < s ^ 3 := pow_pos hs _
  have hpos : 0 < q ^ D * s := mul_pos hqD hs
  have hbound : v ≤ z / q ^ (3 * (n - T)) + z / s ^ 3 := by
    calc
      v ≤ A * (C / q ^ 3) ^ (n - T) + E * (C / s ^ 3) := hsmall
      _ = (A * C ^ (n - T)) / q ^ (3 * (n - T)) + (E * C) / s ^ 3 := by
        rw [div_pow, ← pow_mul]
        ring
      _ ≤ z / q ^ (3 * (n - T)) + z / s ^ 3 :=
        add_le_add (div_le_div_of_nonneg_right hAz hqpow.le)
          (div_le_div_of_nonneg_right hEz hs3.le)
  have hunit : 1 ≤ v * (q ^ D * s) :=
    (div_le_iff₀ hpos).mp hlarge
  have hmult : v * (q ^ D * s) ≤
      (z / q ^ (3 * (n - T)) + z / s ^ 3) * (q ^ D * s) :=
    mul_le_mul_of_nonneg_right hbound hpos.le
  calc
    1 ≤ (z / q ^ (3 * (n - T)) + z / s ^ 3) * (q ^ D * s) := hunit.trans hmult
    _ = z * q ^ D * s / q ^ (3 * (n - T)) + z * q ^ D / s ^ 2 := by
      field_simp

private lemma two_approximant_contradiction
    (q s z C A E v x y β : ℝ) (n D T : ℕ)
    (hq : 2 < q) (hs : 0 < s) (hz : 0 ≤ z) (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hn : 72 < n) (hD : 3 * D ≤ 5 * n) (hT : 100 * T < n + 100)
    (hzbound : z ≤ q ^ (n / 25))
    (hslo : q ^ (8 * n) ≤ s ^ 9)
    (hshi : s ^ 9 < q ^ (8 * (n + 1)))
    (happrox₁ : |x - β| ≤ C / q ^ 3)
    (happrox₂ : |y - β| ≤ C / s ^ 3)
    (hsmall : v ≤ A * |x - β| ^ (n - T) + E * |y - β|)
    (hlarge : 1 / (q ^ D * s) ≤ v)
    (hAz : A * C ^ (n - T) ≤ z) (hEz : E * C ≤ z) : False := by
  have hsmall' : v ≤ A * (C / q ^ 3) ^ (n - T) + E * (C / s ^ 3) := by
    apply hsmall.trans
    gcongr
  have hnorm := lower_upper_to_normalized q s z C A E v n D T
    (by linarith) hs hC hA hE (by omega) hsmall' hlarge hAz hEz
  exact normalized_error_contradiction q s z n D T hq hs hz hn hD hT
    hzbound hslo hshi hnorm

end NT0424Numeric

private lemma reduced_pair_rat (p q : ℤ) (hq : 0 < q) :
    ∃ r : ℚ, r = (p : ℚ) / (q : ℚ) ∧
      ∃ d : ℤ, 0 < d ∧ p = r.num * d ∧ q = (r.den : ℤ) * d := by
  let r : ℚ := Rat.normalize p q.natAbs (by omega)
  obtain ⟨d, hd0, hp, hq'⟩ := Rat.normalize_num_den' p q.natAbs (by omega)
  have hqabs : (q.natAbs : ℤ) = q := Int.natAbs_of_nonneg hq.le
  have hr : r = (p : ℚ) / (q : ℚ) := by
    have hpQ : (p : ℚ) = (r.num : ℚ) * d := by exact_mod_cast hp
    have hqInt : q = (r.den : ℤ) * d := by
      calc
        q = (q.natAbs : ℤ) := hqabs.symm
        _ = (r.den : ℤ) * d := by exact_mod_cast hq'
    have hqQ : (q : ℚ) = (r.den : ℚ) * d := by exact_mod_cast hqInt
    rw [hpQ, hqQ, mul_div_mul_right _ _ (by exact_mod_cast hd0)]
    exact Rat.num_div_den r |>.symm
  have hdpos : 0 < (d : ℤ) := by
    have hqn : 0 < q.natAbs := Int.natAbs_pos.mpr (ne_of_gt hq)
    have hrden : 0 < r.den := r.pos
    rw [hq'] at hqn
    omega
  refine ⟨r, hr, d, hdpos, hp, ?_⟩
  have hqabs : (q.natAbs : ℤ) = q := Int.natAbs_of_nonneg hq.le
  rw [← hqabs]
  exact_mod_cast hq'

private lemma finite_pair_fiber (α C : ℝ) (hα : Irrational α)
    (r : ℚ) :
    {pq : ℤ × ℤ | 0 < pq.2 ∧ (pq.1 : ℚ) / (pq.2 : ℚ) = r ∧
      |(pq.1 : ℝ) / (pq.2 : ℝ) - α| ≤ C / (pq.2 : ℝ) ^ 3}.Finite := by
  have herr : 0 < |(r : ℝ) - α| := abs_pos.mpr (by
    intro he
    apply hα
    exact ⟨r, sub_eq_zero.mp he⟩)
  obtain ⟨B, hB⟩ := exists_nat_gt (C / |(r : ℝ) - α|)
  obtain ⟨P, hP⟩ := exists_nat_gt ((B : ℝ) * |(r : ℝ)|)
  have hbox : {pq : ℤ × ℤ | 0 < pq.2 ∧ (pq.1 : ℚ) / (pq.2 : ℚ) = r ∧
      |(pq.1 : ℝ) / (pq.2 : ℝ) - α| ≤ C / (pq.2 : ℝ) ^ 3} ⊆
      Set.Icc (-(P : ℤ)) P ×ˢ Set.Icc (1 : ℤ) B := by
    intro pq hpq
    rcases hpq with ⟨hq, hr, hbound⟩
    have hqpos : (0 : ℝ) < pq.2 := by exact_mod_cast hq
    have hrR : (pq.1 : ℝ) / (pq.2 : ℝ) = r := by exact_mod_cast hr
    have hcube : ((pq.2 : ℝ) ^ 3) * |(r : ℝ) - α| ≤ C := by
      rw [hrR] at hbound
      have hh := (le_div_iff₀ (pow_pos hqpos _)).mp hbound
      simpa only [abs_sub_comm, mul_comm] using hh
    have hqB : pq.2 ≤ (B : ℤ) := by
      have hcube' : (pq.2 : ℝ) ^ 3 ≤ C / |(r : ℝ) - α| :=
        (le_div_iff₀ herr).mpr (by nlinarith [hcube])
      have hqone : (1 : ℝ) ≤ pq.2 := by exact_mod_cast hq
      have hqle : (pq.2 : ℝ) ≤ (pq.2 : ℝ) ^ 3 := by nlinarith [sq_nonneg ((pq.2 : ℝ) - 1)]
      exact_mod_cast (lt_of_le_of_lt (hqle.trans hcube') hB).le
    have hpB : |pq.1| ≤ (P : ℤ) := by
      have hpR : (pq.1 : ℝ) = (r : ℝ) * (pq.2 : ℝ) := by
        apply (div_eq_iff (ne_of_gt hqpos)).mp at hrR
        linarith
      have hqBR : (pq.2 : ℝ) ≤ B := by exact_mod_cast hqB
      have hpabs : |(pq.1 : ℝ)| ≤ (B : ℝ) * |(r : ℝ)| := by
        rw [hpR, abs_mul, abs_of_pos hqpos]
        nlinarith [abs_nonneg (r : ℝ)]
      exact_mod_cast (lt_of_le_of_lt hpabs hP).le
    exact ⟨(abs_le.mp hpB), ⟨by omega, hqB⟩⟩
  exact ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset hbox

private lemma finite_pairs_of_finite_reduced (α C : ℝ) (hα : Irrational α)
    (hC : 0 < C)
    (hrat : {r : ℚ | |(r : ℝ) - α| ≤ C / (r.den : ℝ) ^ 3}.Finite) :
    {pq : ℤ × ℤ | 0 < pq.2 ∧
      |(pq.1 : ℝ) / (pq.2 : ℝ) - α| ≤ C / (pq.2 : ℝ) ^ 3}.Finite := by
  let S : Set (ℤ × ℤ) := {pq | 0 < pq.2 ∧
    |(pq.1 : ℝ) / (pq.2 : ℝ) - α| ≤ C / (pq.2 : ℝ) ^ 3}
  let f : ℤ × ℤ → ℚ := fun pq => (pq.1 : ℚ) / pq.2
  have hsub : f '' S ⊆ {r : ℚ | |(r : ℝ) - α| ≤ C / (r.den : ℝ) ^ 3} := by
    intro r hr
    obtain ⟨pq, hpq, hpr⟩ := hr
    change 0 < pq.2 ∧ _ at hpq
    obtain ⟨r', hr', d, hd, hp, hq⟩ := reduced_pair_rat pq.1 pq.2 hpq.1
    have heq : r = r' := by simpa [f, hr'] using hpr.symm
    subst r
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hqR : (pq.2 : ℝ) = (r'.den : ℝ) * (d : ℝ) := by exact_mod_cast hq
    have hqpos : (0 : ℝ) < r'.den := by exact_mod_cast r'.pos
    have hqle : (r'.den : ℝ) ≤ pq.2 := by
      rw [hqR]
      nlinarith
    have hcast : ((pq.1 : ℚ) / (pq.2 : ℚ) : ℝ) =
        (pq.1 : ℝ) / (pq.2 : ℝ) := by push_cast; rfl
    have hdenpow : (r'.den : ℝ) ^ 3 ≤ (pq.2 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hqpos.le hqle 3
    have hCdiv := div_le_div_of_nonneg_left hC.le (pow_pos hqpos 3) hdenpow
    have hcast' : (f pq : ℝ) = (pq.1 : ℝ) / (pq.2 : ℝ) := by
      simp only [f]
      push_cast
      rfl
    change |(f pq : ℝ) - α| ≤ C / ((f pq).den : ℝ) ^ 3
    rw [hcast']
    simpa only [f, hr'.symm] using hpq.2.trans hCdiv
  have himage : (f '' S).Finite := hrat.subset hsub
  have hfinite : S.Finite := by
    have hU : (⋃ r ∈ f '' S,
        {pq : ℤ × ℤ | 0 < pq.2 ∧ f pq = r ∧
          |(pq.1 : ℝ) / (pq.2 : ℝ) - α| ≤ C / (pq.2 : ℝ) ^ 3}).Finite :=
      himage.biUnion (fun r _ => finite_pair_fiber α C hα r)
    apply hU.subset
    intro pq hpq
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    exact ⟨f pq, ⟨pq, hpq, rfl⟩, hpq.1, rfl, hpq.2⟩
  exact hfinite

namespace NT0424Integration

open Polynomial

private noncomputable def auxiliaryPolyZ (D : ℕ) (u : Fin (D + 1) → ℤ) : ℤ[X] :=
  ∑ i : Fin (D + 1), monomial i.val (u i)

private lemma auxiliaryPolyZ_map (D : ℕ) (u : Fin (D + 1) → ℤ) :
    (auxiliaryPolyZ D u).map (Int.castRingHom ℚ) =
      NT0424Auxiliary.auxiliaryPolyQ D u := by
  classical
  simp [auxiliaryPolyZ, NT0424Auxiliary.auxiliaryPolyQ,
    Polynomial.map_sum, Polynomial.map_monomial]

private lemma auxiliaryPolyZ_map_real (D : ℕ) (u : Fin (D + 1) → ℤ) :
    (auxiliaryPolyZ D u).map (Int.castRingHom ℝ) =
      NT0424Auxiliary.auxiliaryPoly D u := by
  classical
  simp [auxiliaryPolyZ, NT0424Auxiliary.auxiliaryPoly,
    Polynomial.map_sum, Polynomial.map_monomial]

private lemma auxiliaryPolyZ_coeff (D : ℕ) (u : Fin (D + 1) → ℤ)
    (i : Fin (D + 1)) : (auxiliaryPolyZ D u).coeff i.val = u i := by
  classical
  simp only [auxiliaryPolyZ, finset_sum_coeff, coeff_monomial]
  simp_rw [Fin.val_inj]
  rw [Finset.sum_ite_eq']
  simp

private lemma auxiliaryPolyZ_natDegree_le (D : ℕ) (u : Fin (D + 1) → ℤ) :
    (auxiliaryPolyZ D u).natDegree ≤ D := by
  classical
  unfold auxiliaryPolyZ
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le (u i)).trans (by omega)

private lemma auxiliaryPolyZ_coeff_bound (D B : ℕ) (u : Fin (D + 1) → ℤ)
    (hu : ∀ i, |u i| ≤ (B : ℤ)) :
    ∀ i, |(auxiliaryPolyZ D u).coeff i| ≤ (B : ℤ) := by
  intro i
  by_cases hi : i < D + 1
  · simpa only [auxiliaryPolyZ_coeff D u ⟨i, hi⟩] using hu ⟨i, hi⟩
  · have hzero : (auxiliaryPolyZ D u).coeff i = 0 :=
      coeff_eq_zero_of_natDegree_lt (by
        have := auxiliaryPolyZ_natDegree_le D u
        omega)
    simp [hzero]

private lemma auxiliaryPoly_real_coeff_bound (D B : ℕ) (u : Fin (D + 1) → ℤ)
    (hu : ∀ i, |u i| ≤ (B : ℤ)) :
    ∀ i, |(NT0424Auxiliary.auxiliaryPoly D u).coeff i| ≤ (B : ℝ) := by
  intro i
  have hZ := auxiliaryPolyZ_coeff_bound D B u hu i
  rw [← auxiliaryPolyZ_map_real, coeff_map]
  simpa only [Int.cast_abs, Int.cast_natCast] using
    (show ((|(auxiliaryPolyZ D u).coeff i| : ℤ) : ℝ) ≤ B by exact_mod_cast hZ)

private lemma wronskian_map_int (P Q : ℤ[X]) :
    (P.wronskian Q).map (Int.castRingHom ℚ) =
      (P.map (Int.castRingHom ℚ)).wronskian
        (Q.map (Int.castRingHom ℚ)) := by
  simp [wronskian, Polynomial.map_sub, Polynomial.map_mul, Polynomial.derivative_map]

private lemma auxiliary_wronskian_order_bound
    (P Q : ℤ[X]) (r y : ℚ) (D B T : ℕ)
    (hPD : P.natDegree ≤ D) (hQD : Q.natDegree ≤ D)
    (hPB : ∀ i, |P.coeff i| ≤ (B : ℤ))
    (hQB : ∀ i, |Q.coeff i| ≤ (B : ℤ))
    (hW : (P.map (Int.castRingHom ℚ)).wronskian
      (Q.map (Int.castRingHom ℚ)) ≠ 0)
    (hjets : ∀ t < T, (hasseDeriv t
      (P.map (Int.castRingHom ℚ) + y • Q.map (Int.castRingHom ℚ))).eval r = 0) :
    r.den ^ (T - 1) ≤ 2 * (2 * D + 1) * D * B ^ 2 := by
  let W : ℤ[X] := P.wronskian Q
  have hmap : W.map (Int.castRingHom ℚ) =
      (P.map (Int.castRingHom ℚ)).wronskian
        (Q.map (Int.castRingHom ℚ)) := wronskian_map_int P Q
  have hWZ : W ≠ 0 := by
    intro h
    apply hW
    have h0 := hmap
    rw [h, Polynomial.map_zero] at h0
    exact h0.symm
  have hlead : W.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hWZ
  have hdiv : (X - C r) ^ (T - 1) ∣ W.map (Int.castRingHom ℚ) := by
    by_cases hT : T = 0
    · simp [hT]
    · rw [hmap]
      apply NT0424Growth.wronskian_pow_dvd_of_jets_zero
      intro t ht
      exact hjets t (by omega)
  have hrep : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
  rw [← hrep] at hdiv
  have hqdiv : (r.den : ℤ) ^ (T - 1) ∣ W.leadingCoeff :=
    denominator_pow_dvd_leadingCoeff W r.num (r.den : ℤ) (T - 1)
      (by positivity) (Rat.isCoprime_num_den r) hdiv
  have hbound : |W.leadingCoeff| ≤
      (2 * (2 * D + 1) * D * B ^ 2 : ℕ) :=
    wronskian_leadingCoeff_bound P Q D B hPD hQD hPB hQB
  exact rational_denominator_index_bound r W.leadingCoeff (T - 1)
    (2 * (2 * D + 1) * D * B ^ 2) hlead hqdiv hbound

private lemma hasseDeriv_rat_map (P : ℚ[X]) (t : ℕ) :
    (hasseDeriv t P).map (Rat.castHom ℝ) =
      hasseDeriv t (P.map (Rat.castHom ℝ)) := by
  apply Polynomial.ext
  intro i
  simp only [coeff_map, hasseDeriv_coeff]
  simp

private lemma cast_hasse_combination (P Q : ℚ[X]) (x y : ℚ) (t : ℕ) :
    (((hasseDeriv t (P + y • Q)).eval x : ℚ) : ℝ) =
      (hasseDeriv t (P.map (Rat.castHom ℝ) +
        (y : ℝ) • Q.map (Rat.castHom ℝ))).eval (x : ℝ) := by
  have hmap : (P + y • Q).map (Rat.castHom ℝ) =
      P.map (Rat.castHom ℝ) + (y : ℝ) • Q.map (Rat.castHom ℝ) := by
    simp
  rw [← hmap, ← hasseDeriv_rat_map]
  exact (eval_map_apply (p := hasseDeriv t (P + y • Q))
    (f := Rat.castHom ℝ) x).symm

private lemma exists_jet_and_bounds
    (P Q : ℤ[X]) (r y : ℚ) (D B : ℕ)
    (hPD : P.natDegree ≤ D) (hQD : Q.natDegree ≤ D)
    (hPB : ∀ i, |P.coeff i| ≤ (B : ℤ))
    (hQB : ∀ i, |Q.coeff i| ≤ (B : ℤ))
    (hW : (P.map (Int.castRingHom ℚ)).wronskian
      (Q.map (Int.castRingHom ℚ)) ≠ 0) :
    ∃ T ≤ 2 * D + 1,
      (hasseDeriv T (P.map (Int.castRingHom ℚ) +
        y • Q.map (Int.castRingHom ℚ))).eval r ≠ 0 ∧
      (∀ t < T, (hasseDeriv t (P.map (Int.castRingHom ℚ) +
        y • Q.map (Int.castRingHom ℚ))).eval r = 0) ∧
      r.den ^ (T - 1) ≤ 2 * (2 * D + 1) * D * B ^ 2 := by
  obtain ⟨T, hTW, hnonzero, hjets⟩ :=
    NT0424Growth.exists_nonzero_jet_with_order_bound
      (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ)) r y hW
  have hWdeg : ((P.map (Int.castRingHom ℚ)).wronskian
      (Q.map (Int.castRingHom ℚ))).natDegree <
      (P.map (Int.castRingHom ℚ)).natDegree +
        (Q.map (Int.castRingHom ℚ)).natDegree :=
    natDegree_wronskian_lt_add hW
  have hPmap : (P.map (Int.castRingHom ℚ)).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (by exact_mod_cast Int.cast_injective) P
  have hQmap : (Q.map (Int.castRingHom ℚ)).natDegree = Q.natDegree :=
    natDegree_map_eq_of_injective (by exact_mod_cast Int.cast_injective) Q
  have hTD : T ≤ 2 * D + 1 := by rw [hPmap, hQmap] at hWdeg; omega
  refine ⟨T, hTD, hnonzero, hjets, ?_⟩
  exact auxiliary_wronskian_order_bound P Q r y D B T hPD hQD hPB hQB hW hjets

private lemma cube_root_cube_int (b : ℤ) (hb : 0 < b) :
    ((b : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (b : ℝ) := by
  convert Real.rpow_inv_natCast_pow (show 0 ≤ (b : ℝ) by exact_mod_cast hb.le)
    (show (3 : ℕ) ≠ 0 by decide) using 1 <;> norm_num

private lemma approximation_is_near (x β C q : ℝ)
    (hq : 1 ≤ q) (hCq : C ≤ q)
    (h : |x - β| ≤ C / q ^ 3) : |x - β| ≤ 1 := by
  have hq3 : 0 < q ^ 3 := pow_pos (by linarith) _
  apply h.trans
  apply (div_le_iff₀ hq3).2
  nlinarith only [hq, hCq, sq_nonneg q]

private lemma absorption_hypotheses
    (K B C β x : ℝ) (n D T : ℕ)
    (h :
      ((D + 1 : ℕ) : ℝ) ^ 2 * 4 ^ D * B * (1 + |β|) *
        (max 1 |β|) ^ D * C ^ (n - T) ≤ K ^ n ∧
      ((D + 1 : ℕ) : ℝ) * 2 ^ D * B *
        (max 1 |x|) ^ D * C ≤ K ^ n) :
    let AA := (D + 1) * ((2 : ℝ) ^ D * ((2 : ℝ) ^ D *
      (B * (1 + |β|)))) * max 1 |β| ^ D
    let EE := (D + 1) * ((2 : ℝ) ^ D * B) * max 1 |x| ^ D
    (D + 1) * AA * C ^ (n - T) ≤ K ^ n ∧ EE * C ≤ K ^ n := by
  dsimp
  constructor
  · rw [show (4 : ℝ) ^ D = 2 ^ D * 2 ^ D by rw [← mul_pow]; norm_num] at h
    convert h.1 using 1 <;> push_cast <;> ring
  · convert h.2 using 1 <;> push_cast <;> ring

private lemma approximant_abs_bound (x β C q : ℝ)
    (hq : 1 ≤ q) (hC : 0 ≤ C)
    (h : |x - β| ≤ C / q ^ 3) : |x| ≤ |β| + C := by
  have hq3 : 0 < q ^ 3 := pow_pos (by linarith) _
  have herr : |x - β| ≤ C := h.trans ((div_le_iff₀ hq3).2 (by
    have hq3one : 1 ≤ q ^ 3 := one_le_pow₀ hq
    exact le_mul_of_one_le_right hC hq3one))
  calc
    |x| = |(x - β) + β| := by congr 1; ring
    _ ≤ |x - β| + |β| := abs_add_le _ _
    _ ≤ |β| + C := by linarith

private lemma concrete_prefactor_bounds
    (A₀ B R C β x K : ℝ) (n D T : ℕ)
    (hK : K = 256 * A₀ * R ^ 4)
    (hn : 2 ≤ n) (hD : D ≤ 2 * n) (hT : T ≤ n)
    (hA₀ : 0 ≤ A₀) (hB : 0 ≤ B) (hR : 1 ≤ R) (hC : 0 ≤ C)
    (hBbound : B ≤ A₀ ^ n)
    (hβ : 1 + |β| ≤ R) (hβmax : max 1 |β| ≤ R)
    (hxmax : max 1 |x| ≤ R) (hCbound : C ≤ R) :
    let AA := (D + 1) * ((2 : ℝ) ^ D * ((2 : ℝ) ^ D *
      (B * (1 + |β|)))) * max 1 |β| ^ D
    let EE := (D + 1) * ((2 : ℝ) ^ D * B) * max 1 |x| ^ D
    (D + 1) * AA * C ^ (n - T) ≤ K ^ n ∧ EE * C ≤ K ^ n := by
  subst K
  exact absorption_hypotheses _ _ _ _ _ _ _ _
    (NT0424Numeric.coefficient_prefactors_absorbed A₀ B R C β x n D T
      hn hD hT hA₀ hB hR hC hBbound hβ hβmax hxmax hCbound)

private lemma max_abs_approximant_le_R (x β C q R : ℝ)
    (hR : R = 2 + |β| + C) (hq : 1 ≤ q) (hC : 0 ≤ C)
    (h : |x - β| ≤ C / q ^ 3) : max 1 |x| ≤ R := by
  subst R
  apply max_le
  · linarith [abs_nonneg β]
  · have := approximant_abs_bound x β C q hq hC h
    linarith

private lemma R_elementary_bounds (β C R : ℝ) (hR : R = 2 + |β| + C)
    (hC : 0 < C) :
    1 ≤ R ∧ 1 + |β| ≤ R ∧ max 1 |β| ≤ R ∧ C ≤ R := by
  subst R
  have habs := abs_nonneg β
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · exact max_le (by linarith) (by linarith)
  · linarith

private lemma finite_reduced_cubic_approximants
    (b : ℤ) (hb : 0 < b) (hcube : ¬∃ a : ℤ, a ^ 3 = b)
    (C : ℝ) (hC : 0 < C) :
    {r : ℚ | |(r : ℝ) - (b : ℝ) ^ ((1 : ℝ) / 3)| ≤
      C / (r.den : ℝ) ^ 3}.Finite := by
  let β : ℝ := (b : ℝ) ^ ((1 : ℝ) / 3)
  let A₀ : ℕ := 2 * (32 * (2 * b.toNat) ^ 2) ^ 9
  let K₀ : ℕ := 128 * A₀ ^ 2
  let R : ℝ := 2 + |β| + C
  let K : ℝ := 256 * A₀ * R ^ 4
  let S : Set ℚ := {r | |(r : ℝ) - β| ≤ C / (r.den : ℝ) ^ 3}
  change S.Finite
  by_contra hfin
  have hS : S.Infinite := hfin
  have happrox : ∀ r ∈ S, |(r : ℝ) - β| ≤ C / (r.den : ℝ) ^ 3 := by
    intro r hr
    exact hr
  obtain ⟨NK, hNK⟩ := exists_nat_gt (max (max (K ^ 100) (K₀ ^ 100 : ℝ)) C)
  obtain ⟨r, hrS, hrlarge⟩ :=
    NT0424Selection.exists_approximant_large_den β C hC.le S hS happrox (max NK 3)
  obtain ⟨s, hsS, hslarge⟩ :=
    NT0424Selection.exists_approximant_large_den β C hC.le S hS happrox (r.den ^ 65)
  have hr3 : 3 < r.den := lt_of_le_of_lt (le_max_right _ _) hrlarge
  have hrK : K ^ 100 < (r.den : ℝ) := by
    calc K ^ 100 ≤ max (max (K ^ 100) (K₀ ^ 100 : ℝ)) C :=
        (le_max_left _ _).trans (le_max_left _ _)
      _ < NK := hNK
      _ ≤ r.den := by exact_mod_cast (le_trans (le_max_left _ _) hrlarge.le)
  have hrK₀ : K₀ ^ 100 < r.den := by
    exact_mod_cast (show (K₀ ^ 100 : ℝ) < (r.den : ℝ) by
      calc (K₀ ^ 100 : ℝ) ≤ max (max (K ^ 100) (K₀ ^ 100 : ℝ)) C :=
          (le_max_right _ _).trans (le_max_left _ _)
        _ < NK := hNK
        _ ≤ r.den := by exact_mod_cast (le_trans (le_max_left _ _) hrlarge.le))
  have hrC : C < (r.den : ℝ) := by
    calc C ≤ max (max (K ^ 100) (K₀ ^ 100 : ℝ)) C := le_max_right _ _
      _ < NK := hNK
      _ ≤ r.den := by exact_mod_cast (le_trans (le_max_left _ _) hrlarge.le)
  have hrs : r.den ^ 65 < s.den := hslarge
  obtain ⟨n, hnlo, hnhi⟩ := NT0424Growth.choose_auxiliary_order r.den s.den (by omega) (by positivity)
  have hn : 72 < n := NT0424Growth.auxiliary_order_large r.den s.den n (by omega) hrs hnhi
  let m := 2 * n / 3
  let D := m + n
  let L := (2 * b.toNat) ^ (D + 1)
  let N := 2 * (D + 1)
  let H := (4 * N * L) ^ 9
  let B := 2 * H
  have hβcube : β ^ 3 = (b : ℝ) := cube_root_cube_int b hb
  obtain ⟨w, hwB, hpair, hPD, hQD, hjets⟩ :=
    NT0424Auxiliary.exists_bounded_auxiliary_polynomials b hb β hβcube n (by omega)
  let u : Fin (D + 1) → ℤ := fun i => w (Sum.inl i)
  let v : Fin (D + 1) → ℤ := fun i => w (Sum.inr i)
  let Pz := auxiliaryPolyZ D u
  let Qz := auxiliaryPolyZ D v
  let Pq := NT0424Auxiliary.auxiliaryPolyQ D u
  let Qq := NT0424Auxiliary.auxiliaryPolyQ D v
  let Pr := NT0424Auxiliary.auxiliaryPoly D u
  let Qr := NT0424Auxiliary.auxiliaryPoly D v
  have hDB : D ≤ 2 * n := by dsimp [D, m]; omega
  have hD5 : 3 * D ≤ 5 * n := by dsimp [D, m]; omega
  have hBexp : B ≤ A₀ ^ n := by
    dsimp [B, H, N, L, D, m, A₀]
    exact NT0424Growth.auxiliary_coefficient_exponential_bound b.toNat n (by omega) (by omega)
  have huB : ∀ i, |u i| ≤ (B : ℤ) := by
    intro i
    exact hwB (Sum.inl i)
  have hvB : ∀ i, |v i| ≤ (B : ℤ) := by
    intro i
    exact hwB (Sum.inr i)
  have hPzD : Pz.natDegree ≤ D := auxiliaryPolyZ_natDegree_le D u
  have hQzD : Qz.natDegree ≤ D := auxiliaryPolyZ_natDegree_le D v
  have hPzB := auxiliaryPolyZ_coeff_bound D B u huB
  have hQzB := auxiliaryPolyZ_coeff_bound D B v hvB
  have hjetall : ∀ t < n, (hasseDeriv t (Pr + β • Qr)).eval β = 0 := by
    intro t ht
    exact hjets ⟨t, ht⟩
  have hWq : Pq.wronskian Qq ≠ 0 := by
    apply NT0424Auxiliary.auxiliary_wronskian_ne_zero b hb hcube n D u v
    · dsimp [D, m]; omega
    · exact hpair
    · simpa [β, Pr, Qr] using hjetall
  have hPzq : Pz.map (Int.castRingHom ℚ) = Pq := auxiliaryPolyZ_map D u
  have hQzq : Qz.map (Int.castRingHom ℚ) = Qq := auxiliaryPolyZ_map D v
  obtain ⟨T, hTD, hjet0, hjetprev, horder⟩ :=
    exists_jet_and_bounds Pz Qz r s D B hPzD hQzD hPzB hQzB (by simpa [hPzq, hQzq])
  have hTstrong : 100 * (T - 1) < n :=
    NT0424Growth.auxiliary_jet_order_bound_strong b.toNat r.den n D B (T - 1)
      (by omega) (by omega) hDB hBexp (by simpa [K₀, A₀] using hrK₀) horder
  have hTshift : 100 * T < n + 100 := NT0424Numeric.shifted_order_bound T n hTstrong
  have hTn : T ≤ n := by omega
  let AA : ℝ := (D + 1) * ((2 : ℝ) ^ D * ((2 : ℝ) ^ D *
      ((B : ℝ) * (1 + |β|)))) * max 1 |β| ^ D
  let AA' : ℝ := (D + 1) * AA
  let EE : ℝ := (D + 1) * ((2 : ℝ) ^ D * (B : ℝ)) * max 1 |(r : ℝ)| ^ D
  let z : ℝ := K ^ n
  let jetQ : ℚ := (hasseDeriv T (Pq + s • Qq)).eval r
  let jetR : ℝ := |(jetQ : ℝ)|
  have hnear : |(r : ℝ) - β| ≤ 1 := by
    apply approximation_is_near r β C r.den
    · exact_mod_cast r.pos
    · exact hrC.le
    · exact happrox r hrS
  have hsmall0 := NT0424Growth.auxiliary_hasse_smallness Pr Qr β r s (B : ℝ)
    D n T hPD hQD (by positivity)
    (auxiliaryPoly_real_coeff_bound D B u huB)
    (auxiliaryPoly_real_coeff_bound D B v hvB) hTn hjetall hnear
  have hsmall : jetR ≤ AA' * |(r : ℝ) - β| ^ (n - T) + EE * |(s : ℝ) - β| := by
    dsimp [jetR, jetQ, AA', AA, EE]
    rw [cast_hasse_combination Pq Qq r s T, NT0424Auxiliary.auxiliaryPolyQ_map,
      NT0424Auxiliary.auxiliaryPolyQ_map]
    convert hsmall0 using 1 <;> simp [Pr, Qr] <;> ring
  have hlower : 1 / ((r.den : ℝ) ^ D * s.den) ≤ jetR := by
    dsimp [jetR, jetQ]
    convert NT0424Growth.hasseDeriv_linear_combination_abs_lower Pz Qz r s D T
      hPzD hQzD (by simpa [hPzq, hQzq] using hjet0) using 1 <;>
      rw [hPzq, hQzq]
  obtain ⟨hRone, hRβ, hRβm, hCR⟩ := R_elementary_bounds β C R rfl hC
  have hRx : max 1 |(r : ℝ)| ≤ R :=
    max_abs_approximant_le_R r β C r.den R rfl (by exact_mod_cast r.pos) hC.le
      (happrox r hrS)
  obtain ⟨hAA', hEE'⟩ := concrete_prefactor_bounds (A₀ : ℝ) (B : ℝ)
    R C β r K n D T rfl (by omega) hDB hTn (by positivity) (by positivity)
    hRone hC.le (by exact_mod_cast hBexp) hRβ hRβm hRx hCR
  have hzbound : z ≤ (r.den : ℝ) ^ (n / 25) := by
    have hKle : (1 : ℝ) ≤ K := by
      have h256 : (1 : ℝ) ≤ 256 := by norm_num
      have hA : (1 : ℝ) ≤ A₀ := by
        have hb : 0 < b.toNat := by omega
        have hAnat : 1 ≤ A₀ := by
          dsimp [A₀]
          have hpos : 0 < (32 * (2 * b.toNat) ^ 2) ^ 9 := by positivity
          omega
        exact_mod_cast hAnat
      have hR4 : (1 : ℝ) ≤ R ^ 4 := one_le_pow₀ hRone
      calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
        _ ≤ 256 * A₀ * R ^ 4 := mul_le_mul (mul_le_mul h256 hA (by norm_num) (by norm_num)) hR4 (by norm_num) (by positivity)
        _ = K := by rfl
    exact NT0424Numeric.exponential_absorption K r.den n hKle hrK hn
  change AA' * C ^ (n - T) ≤ z at hAA'
  change EE * C ≤ z at hEE'
  exact NT0424Numeric.two_approximant_contradiction r.den s.den z C
    AA' EE jetR r s β n D T
    (by exact_mod_cast (show 2 < r.den by omega)) (by positivity)
    (by dsimp [z]; positivity) hC.le
    (by dsimp [AA']; positivity) (by dsimp [EE]; positivity) hn hD5 hTshift
    hzbound (by exact_mod_cast hnlo) (by exact_mod_cast hnhi)
    (happrox r hrS) (happrox s hsS) hsmall hlower hAA' hEE'

end NT0424Integration

namespace SilvermanTate_P197_thm_5_12.P197_thm_5_12

private lemma cube_root_irrational (b : ℤ) (hb : 0 < b)
    (hcube : ¬∃ a : ℤ, a ^ 3 = b) :
    Irrational ((b : ℝ) ^ ((1 : ℝ) / 3)) := by
  rintro ⟨q, hq⟩
  have hr : (q : ℝ) ^ 3 = (b : ℝ) := by
    rw [hq, NT0424Integration.cube_root_cube_int b hb]
  have hqr : q ^ 3 = (b : ℚ) := by exact_mod_cast hr
  have hpow : IsIntegral ℤ (q : ℚ) := by
    apply IsIntegral.of_pow (n := 3) (by norm_num)
    rw [hqr]
    exact isIntegral_algebraMap
  obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hpow
  apply hcube
  refine ⟨a, ?_⟩
  rw [← ha] at hqr
  have hqr' : (a : ℚ) ^ 3 = (b : ℚ) := by simpa using hqr
  exact_mod_cast hqr'

/- ═══════════════ P197, Theorem 5.12 (Thue) — only finitely many p/q with |p/q − ∛b| ≤ C/q³ ═══════════════ -/

/-- **Silverman–Tate, Theorem 5.12 (Diophantine Approximation Theorem, Thue).** Let `b` be a
positive integer that is not a perfect cube, and let `β = ∛b`. Let `C` be a fixed positive
constant. Then there are only finitely many pairs of integers `(p, q)` with `q > 0` that satisfy
the inequality `|p/q − β| ≤ C/q³`.

FIDELITY: the real cube root `∛b` is encoded as `(b : ℝ) ^ ((1 : ℝ)/3)` (`Real.rpow`), which is
the genuine positive cube root since `b > 0`. -/
theorem statement (b : ℤ) (hb : 0 < b) (hcube : ¬∃ a : ℤ, a ^ 3 = b) (C : ℝ) (hC : 0 < C) :
    {pq : ℤ × ℤ | 0 < pq.2 ∧
      |(pq.1 : ℝ) / (pq.2 : ℝ) - (b : ℝ) ^ ((1 : ℝ) / 3)| ≤ C / (pq.2 : ℝ) ^ 3}.Finite := by
  apply finite_pairs_of_finite_reduced
    ((b : ℝ) ^ ((1 : ℝ) / 3)) C (cube_root_irrational b hb hcube) hC
  exact NT0424Integration.finite_reduced_cubic_approximants b hb hcube C hC

end SilvermanTate_P197_thm_5_12.P197_thm_5_12
