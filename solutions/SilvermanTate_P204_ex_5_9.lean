/- @problem
id:          NT-0426
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, P204.ex.5.9
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/SilvermanTate_P204_ex_5_9.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/426
upstream:
reviewed_by:
defects:
-/
import Mathlib

/- The polynomial jet and Wronskian estimates below adapt the independently verified
   cubic Thue proof in `solutions/SilvermanTate_P197_thm_5_12.lean` to general degree. -/

namespace NT0426GeneralAux

open Filter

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

private def constraintMatrix (b : ℤ) (d n D : ℕ) :
    Matrix (Fin n × Fin d) (Fin (D + 1) ⊕ Fin (D + 1)) ℤ :=
  fun row col =>
    let t := row.1.val
    let l := row.2.val
    match col with
    | Sum.inl i =>
      if t ≤ i.val ∧ (i.val - t) % d = l then
        (Nat.choose i.val t : ℤ) * b ^ ((i.val - t) / d)
      else 0
    | Sum.inr i =>
      if t ≤ i.val ∧ (i.val - t + 1) % d = l then
        (Nat.choose i.val t : ℤ) * b ^ ((i.val - t + 1) / d)
      else 0

private lemma constraintMatrix_entry_bound (b : ℤ) (d n D : ℕ)
    (r : Fin n × Fin d) (c : Fin (D + 1) ⊕ Fin (D + 1)) :
    |constraintMatrix b d n D r c| ≤
      (2 * max 1 b.natAbs) ^ (D + 1) := by
  let B := max 1 b.natAbs
  have hB : 0 < B := by dsimp [B]; omega
  have hbB : b.natAbs ≤ B := le_max_right _ _
  cases c with
  | inl i =>
      dsimp [constraintMatrix]
      split_ifs with h
      · have he : (i.val - r.1.val) / d ≤ D + 1 := by
          exact (Nat.div_le_self _ _).trans (by omega)
        have hnat := choose_power_bound B D i.val r.1.val hB (by omega)
          ((i.val - r.1.val) / d) he
        rw [abs_mul, abs_pow, Int.abs_eq_natAbs]
        have hpow : b.natAbs ^ ((i.val - r.1.val) / d) ≤
            B ^ ((i.val - r.1.val) / d) := Nat.pow_le_pow_left hbB _
        have hbound := (Nat.mul_le_mul_left (i.val.choose r.1.val) hpow).trans hnat
        simpa only [Int.natCast_natAbs, abs_of_nonneg (Int.natCast_nonneg _), Nat.cast_mul,
          Nat.cast_pow, Nat.cast_ofNat, B] using (by exact_mod_cast hbound :
          (i.val.choose r.1.val : ℤ) * (b.natAbs : ℤ) ^ ((i.val - r.1.val) / d) ≤
            ((2 * B) ^ (D + 1) : ℕ))
      · simp
  | inr i =>
      dsimp [constraintMatrix]
      split_ifs with h
      · have he : (i.val - r.1.val + 1) / d ≤ D + 1 := by
          exact (Nat.div_le_self _ _).trans (by omega)
        have hnat := choose_power_bound B D i.val r.1.val hB (by omega)
          ((i.val - r.1.val + 1) / d) he
        rw [abs_mul, abs_pow, Int.abs_eq_natAbs]
        have hpow : b.natAbs ^ ((i.val - r.1.val + 1) / d) ≤
            B ^ ((i.val - r.1.val + 1) / d) := Nat.pow_le_pow_left hbB _
        have hbound := (Nat.mul_le_mul_left (i.val.choose r.1.val) hpow).trans hnat
        simpa only [Int.natCast_natAbs, abs_of_nonneg (Int.natCast_nonneg _), Nat.cast_mul,
          Nat.cast_pow, Nat.cast_ofNat, B] using (by exact_mod_cast hbound :
          (i.val.choose r.1.val : ℤ) * (b.natAbs : ℤ) ^ ((i.val - r.1.val + 1) / d) ≤
            ((2 * B) ^ (D + 1) : ℕ))
      · simp

private lemma columns_exceed_rows (d n : ℕ) (hn : 0 < n) :
    d * n < 2 * (((2 * d + 1) * n / 4) + 1) := by
  have hdiv := Nat.mod_add_div ((2 * d + 1) * n) 4
  have hmod := Nat.mod_lt ((2 * d + 1) * n) (by omega : 0 < 4)
  have hprod : (2 * d + 1) * n = 2 * (d * n) + n := by ring
  omega

private lemma spare_columns_at_least_quarter_n (d n : ℕ) :
    n ≤ 4 * (2 * (((2 * d + 1) * n / 4) + 1) - d * n) := by
  have hdiv := Nat.mod_add_div ((2 * d + 1) * n) 4
  have hmod := Nat.mod_lt ((2 * d + 1) * n) (by omega : 0 < 4)
  have hprod : (2 * d + 1) * n = 2 * (d * n) + n := by ring
  omega

private lemma auxiliary_degree_lt_minpoly_power (d n m : ℕ) (hn : 0 < n)
    (hm : d + 1 < 2 * m) :
    (2 * d + 1) * n / 4 < m * n := by
  have hfloor : 4 * ((2 * d + 1) * n / 4) ≤ (2 * d + 1) * n := by
    exact Nat.mul_div_le _ _
  have hgap : 2 * d + 1 < 4 * m := by omega
  nlinarith

private lemma minpoly_simple_root (β : ℝ) (hβ : IsAlgebraic ℚ β) :
    (Polynomial.hasseDeriv 1 ((minpoly ℚ β).map (algebraMap ℚ ℝ))).eval β ≠ 0 := by
  have hsep : (minpoly ℚ β).Separable :=
    (minpoly.irreducible hβ.isIntegral).separable
  have hroot : Polynomial.aeval β (minpoly ℚ β) = 0 := minpoly.aeval ℚ β
  have hder := hsep.aeval_derivative_ne_zero hroot
  simpa [Polynomial.hasseDeriv_one, Polynomial.aeval_def] using hder

private lemma algebraic_of_power_int (d : ℕ) (hd : 0 < d) (b : ℤ) (β : ℝ)
    (hβ : β ^ d = (b : ℝ)) : IsAlgebraic ℚ β := by
  have hroot : Polynomial.aeval β
      (Polynomial.X ^ d - Polynomial.C (b : ℚ)) = 0 := by
    simp [hβ]
  have hpoly : (Polynomial.X ^ d - Polynomial.C (b : ℚ)) ≠ 0 := by
    exact Polynomial.X_pow_sub_C_ne_zero hd (b : ℚ)
  exact ⟨_, hpoly, hroot⟩

private lemma minpoly_degree_le_power_degree (d : ℕ) (hd : 0 < d)
    (b : ℤ) (β : ℝ) (hβ : β ^ d = (b : ℝ)) :
    (minpoly ℚ β).natDegree ≤ d := by
  let f : Polynomial ℚ := Polynomial.X ^ d - Polynomial.C (b : ℚ)
  have hroot : Polynomial.aeval β f = 0 := by simp [f, hβ]
  have hdiv : minpoly ℚ β ∣ f := minpoly.dvd ℚ β hroot
  have hf : f ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hd (b : ℚ)
  have hdeg := Polynomial.natDegree_le_of_dvd hdiv hf
  have hfdeg : f.natDegree = d := Polynomial.natDegree_X_pow_sub_C
  rw [hfdeg] at hdeg
  exact hdeg

private lemma minpoly_degree_dichotomy (d : ℕ) (hd : 0 < d)
    (b : ℤ) (β : ℝ) (hβ : β ^ d = (b : ℝ)) :
    (2 * (minpoly ℚ β).natDegree ≤ d + 1) ∨
      (d + 1 < 2 * (minpoly ℚ β).natDegree ∧ (minpoly ℚ β).natDegree ≤ d) := by
  have hm := minpoly_degree_le_power_degree d hd b β hβ
  omega

private lemma irrational_of_not_int_power (d : ℕ) (hd : 0 < d)
    (b : ℤ) (hb : ¬∃ a : ℤ, a ^ d = b) (β : ℝ)
    (hβ : β ^ d = (b : ℝ)) : Irrational β := by
  rintro ⟨q, hq⟩
  have hqr : q ^ d = (b : ℚ) := by
    exact_mod_cast (show (q : ℝ) ^ d = (b : ℝ) by simpa [hq] using hβ)
  have hpow : IsIntegral ℤ (q : ℚ) := by
    apply IsIntegral.of_pow hd
    rw [hqr]
    exact isIntegral_algebraMap
  obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hpow
  apply hb
  refine ⟨a, ?_⟩
  rw [← ha] at hqr
  have ha' : (a : ℚ) ^ d = (b : ℚ) := by simpa using hqr
  exact_mod_cast ha'

private lemma finite_rat_with_bounded_num_den (M N : ℕ) :
    {r : ℚ | r.num.natAbs ≤ M ∧ r.den ≤ N}.Finite := by
  let f : ℤ × ℕ → ℚ := fun pq => (pq.1 : ℚ) / pq.2
  have hbox : (Set.Icc (-(M : ℤ)) M ×ˢ Set.Icc (1 : ℕ) N).Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  apply (hbox.image f).subset
  intro r hr
  refine ⟨(r.num, r.den), ?_, ?_⟩
  · have hnum : |r.num| ≤ (M : ℤ) := by
      simpa only [← Int.natCast_natAbs] using
        (show ((r.num.natAbs : ℕ) : ℤ) ≤ M by exact_mod_cast hr.1)
    exact ⟨abs_le.mp hnum, ⟨r.pos, hr.2⟩⟩
  · simpa only [f] using Rat.num_div_den r

private lemma finite_rat_approximants_bounded_den (β C E : ℝ)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (N : ℕ) :
    {r : ℚ | r.den ≤ N ∧ |(r : ℝ) - β| ≤ C / (r.den : ℝ) ^ E}.Finite := by
  obtain ⟨M, hM⟩ := exists_nat_gt ((N : ℝ) * (|β| + C))
  apply (finite_rat_with_bounded_num_den M N).subset
  intro r hr
  refine ⟨?_, hr.1⟩
  have hdenpos : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hdenone : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hdenle : (r.den : ℝ) ≤ N := by exact_mod_cast hr.1
  have hdenE : 1 ≤ (r.den : ℝ) ^ E := Real.one_le_rpow hdenone hE
  have herr : |(r : ℝ) - β| ≤ C := by
    calc
      |(r : ℝ) - β| ≤ C / (r.den : ℝ) ^ E := hr.2
      _ ≤ C := (div_le_iff₀ (Real.rpow_pos_of_pos hdenpos _)).2 (by nlinarith)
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

private lemma eventually_rpow_exceeds (E m T : ℝ) (hEm : m < E) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q → T < (q : ℝ) ^ (E - m) := by
  have ht : Tendsto (fun q : ℕ => (q : ℝ) ^ (E - m)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hEm)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually (eventually_gt_atTop T))
  exact ⟨N, hN⟩

private lemma finite_approximants_above_polynomial_degree (β C E : ℝ)
    (hβ : Irrational β) (hC : 0 ≤ C) (f : Polynomial ℤ)
    (hf : f ≠ 0) (hfβ : Polynomial.eval β (f.map (algebraMap ℤ ℝ)) = 0)
    (hE : (f.natDegree : ℝ) < E) :
    {r : ℚ | |(r : ℝ) - β| ≤ C / (r.den : ℝ) ^ E}.Finite := by
  obtain ⟨A, hA, hlow⟩ := Liouville.exists_pos_real_of_irrational_root hβ hf hfβ
  obtain ⟨N, hN⟩ := eventually_rpow_exceeds E f.natDegree (A * C) hE
  have hE0 : 0 ≤ E := le_trans (by positivity : (0 : ℝ) ≤ f.natDegree) hE.le
  apply (finite_rat_approximants_bounded_den β C E hC hE0 N).subset
  intro r hr
  refine ⟨?_, hr⟩
  by_contra hq
  have hqN : N ≤ r.den := by omega
  have hqpos : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hqδ : (0 : ℝ) < (r.den : ℝ) ^ (E - f.natDegree) :=
    Real.rpow_pos_of_pos hqpos _
  have hqE : (0 : ℝ) < (r.den : ℝ) ^ E := Real.rpow_pos_of_pos hqpos _
  have hlow' : (1 : ℝ) ≤
      (r.den : ℝ) ^ f.natDegree * (|β - (r : ℝ)| * A) := by
    have h := hlow r.num (r.den - 1)
    have hden : r.den - 1 + 1 = r.den := Nat.sub_add_cancel r.pos
    have hrat : (r : ℝ) = (r.num : ℝ) / r.den := by
      exact_mod_cast (Rat.num_div_den r).symm
    have hdenR : (↑(r.den - 1) : ℝ) + 1 = (r.den : ℝ) := by
      exact_mod_cast hden
    rw [hdenR] at h
    simpa [hrat] using h
  have hupper : (1 : ℝ) ≤ A * C / (r.den : ℝ) ^ (E - f.natDegree) := by
    calc
      (1 : ℝ) ≤ (r.den : ℝ) ^ f.natDegree * (|β - (r : ℝ)| * A) := hlow'
      _ ≤ (r.den : ℝ) ^ f.natDegree * ((C / (r.den : ℝ) ^ E) * A) := by
        gcongr
        simpa [abs_sub_comm] using hr
      _ = A * C / (r.den : ℝ) ^ (E - f.natDegree) := by
        rw [Real.rpow_sub hqpos, Real.rpow_natCast]
        field_simp
  have hcontra : (r.den : ℝ) ^ (E - f.natDegree) ≤ A * C :=
    by
      have := (le_div_iff₀ hqδ).mp hupper
      simpa using this
  exact (not_lt_of_ge hcontra) (hN r.den hqN)

private lemma integral_of_power_int (d : ℕ) (hd : 0 < d) (b : ℤ) (β : ℝ)
    (hβ : β ^ d = (b : ℝ)) : IsIntegral ℤ β := by
  apply IsIntegral.of_pow hd
  rw [hβ]
  exact isIntegral_algebraMap

private lemma integer_minpoly_data (d : ℕ) (hd : 0 < d) (b : ℤ) (β : ℝ)
    (hβ : β ^ d = (b : ℝ)) :
    ∃ f : Polynomial ℤ, f ≠ 0 ∧ Polynomial.eval β (f.map (algebraMap ℤ ℝ)) = 0 ∧
      f.natDegree = (minpoly ℚ β).natDegree := by
  let f := minpoly ℤ β
  have hint := integral_of_power_int d hd b β hβ
  have hf0 : f ≠ 0 := minpoly.ne_zero hint
  have hroot : Polynomial.eval β (f.map (algebraMap ℤ ℝ)) = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using minpoly.aeval ℤ β
  have hmap : minpoly ℚ β = f.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have hdeg : f.natDegree = (minpoly ℚ β).natDegree := by
    rw [hmap, (minpoly.monic hint).natDegree_map]
  exact ⟨f, hf0, hroot, hdeg⟩

private lemma finite_approximants_low_degree (d : ℕ) (hd : 0 < d)
    (b : ℤ) (hb : ¬∃ a : ℤ, a ^ d = b)
    (β : ℝ) (hβ : β ^ d = (b : ℝ)) (C : ℝ)
    (hm : 2 * (minpoly ℚ β).natDegree ≤ d + 1) :
    {r : ℚ | |(r : ℝ) - β| ≤ C / (r.den : ℝ) ^ (((d : ℝ) + 3) / 2)}.Finite := by
  have hirr := irrational_of_not_int_power d hd b hb β hβ
  by_cases hC : 0 ≤ C
  · obtain ⟨f, hf, hfβ, hdeg⟩ := integer_minpoly_data d hd b β hβ
    apply finite_approximants_above_polynomial_degree β C (((d : ℝ) + 3) / 2)
      hirr hC f hf hfβ
    rw [hdeg]
    have hm' : (2 * (minpoly ℚ β).natDegree : ℝ) < (d + 3 : ℕ) := by
      exact_mod_cast (show 2 * (minpoly ℚ β).natDegree < d + 3 by omega)
    push_cast at hm'
    linarith
  · have hempty :
        {r : ℚ | |(r : ℝ) - β| ≤ C / (r.den : ℝ) ^ (((d : ℝ) + 3) / 2)} = ∅ := by
      ext r
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      have hden : 0 < (r.den : ℝ) ^ (((d : ℝ) + 3) / 2) :=
        Real.rpow_pos_of_pos (by exact_mod_cast r.pos) _
      have hneg : C / (r.den : ℝ) ^ (((d : ℝ) + 3) / 2) < 0 :=
        div_neg_of_neg_of_pos (lt_of_not_ge hC) hden
      linarith [abs_nonneg ((r : ℝ) - β)]
    rw [hempty]
    exact Set.finite_empty

private lemma bounded_auxiliary_coefficient_kernel (b : ℤ) (d n : ℕ)
    (hn : 0 < n) :
    let D := (2 * d + 1) * n / 4
    let L := (2 * max 1 b.natAbs) ^ (D + 1)
    let N := 2 * (D + 1)
    let E := 4 * d
    let H := (4 * N * L) ^ E
    ∃ w : Fin (D + 1) ⊕ Fin (D + 1) → ℤ,
      w ≠ 0 ∧ (constraintMatrix b d n D).mulVec w = 0 ∧
        ∀ j, |w j| ≤ (2 * H : ℕ) := by
  dsimp
  let D := (2 * d + 1) * n / 4
  let L := (2 * max 1 b.natAbs) ^ (D + 1)
  let N := 2 * (D + 1)
  let E := 4 * d
  let H := (4 * N * L) ^ E
  have hcard : Fintype.card (Fin n × Fin d) <
      Fintype.card (Fin (D + 1) ⊕ Fin (D + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum]
    dsimp [D]
    simpa [Nat.mul_comm, two_mul] using columns_exceed_rows d n hn
  have hL : 0 < L := by dsimp [L]; positivity
  have hp := pigeonhole_card_bound (Fintype.card (Fin n × Fin d))
    (Fintype.card (Fin (D + 1) ⊕ Fin (D + 1))) L E hcard hL (by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum]
      dsimp [D, E]
      have hgap := spare_columns_at_least_quarter_n d n
      simpa [Nat.mul_comm, Nat.mul_assoc, two_mul] using Nat.mul_le_mul_left d hgap)
  have hH : H =
      (4 * Fintype.card (Fin (D + 1) ⊕ Fin (D + 1)) * L) ^ E := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    dsimp [H, N]
    congr 1 <;> ring
  apply bounded_integer_kernel_of_entries H L (constraintMatrix b d n D)
  · exact constraintMatrix_entry_bound b d n D
  · rw [hH]
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum] using hp

private lemma nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      cases n with
      | zero => norm_num
      | succ n =>
          rw [pow_succ]
          have h := Nat.mul_le_mul_left 2 ih
          omega

private lemma choose_general_auxiliary_order (q₁ q₂ : ℕ)
    (hq₁ : 1 < q₁) (hq₂ : 0 < q₂) :
    ∃ n : ℕ, q₁ ^ (9 * n) ≤ q₂ ^ 8 ∧
      q₂ ^ 8 < q₁ ^ (9 * (n + 1)) := by
  let n := Nat.log (q₁ ^ 9) (q₂ ^ 8)
  refine ⟨n, ?_, ?_⟩
  · have h := Nat.pow_log_le_self (q₁ ^ 9) (show q₂ ^ 8 ≠ 0 by positivity)
    simpa only [← pow_mul, mul_comm] using h
  · have hbase : 1 < q₁ ^ 9 := by
      simpa using Nat.one_lt_pow (by decide : 9 ≠ 0) hq₁
    have h := Nat.lt_pow_succ_log_self hbase (q₂ ^ 8)
    simpa only [← pow_mul, Nat.succ_eq_add_one, mul_comm] using h

private lemma general_auxiliary_order_large (d q₁ q₂ n : ℕ)
    (hq₁ : 1 < q₁) (hq₂ : q₁ ^ (113 * (d + 3)) < q₂)
    (hupper : q₂ ^ 8 < q₁ ^ (9 * (n + 1))) :
    100 * (d + 3) < n := by
  have hlarge : q₁ ^ ((113 * (d + 3)) * 8) < q₂ ^ 8 := by
    simpa only [pow_mul] using
      (Nat.pow_lt_pow_left hq₂ (by decide : 8 ≠ 0))
  have hcomp : (113 * (d + 3)) * 8 < 9 * (n + 1) := by
    apply (Nat.pow_lt_pow_iff_right hq₁).mp
    exact hlarge.trans hupper
  have harith : 9 * (100 * (d + 3) + 1) ≤ (113 * (d + 3)) * 8 := by
    nlinarith
  nlinarith

private lemma auxiliary_coefficient_exponential_bound (b d n : ℕ) (hn : 0 < n) :
    let D := (2 * d + 1) * n / 4
    let M := 2 * max 1 b
    let L := M ^ (D + 1)
    let N := 2 * (D + 1)
    let H := (4 * N * L) ^ (4 * d)
    let A := 2 * ((16 * (d + 2) * M ^ (d + 2)) ^ (4 * d))
    2 * H ≤ A ^ n := by
  dsimp
  let D := (2 * d + 1) * n / 4
  let M := 2 * max 1 b
  let L := M ^ (D + 1)
  let N := 2 * (D + 1)
  let K := 16 * (d + 2) * M ^ (d + 2)
  let H := (4 * N * L) ^ (4 * d)
  let A := 2 * K ^ (4 * d)
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hD : D + 1 ≤ (d + 2) * n := by
    dsimp [D]
    have hq := Nat.div_le_self ((2 * d + 1) * n) 4
    have hcoef : 2 * d + 1 ≤ 4 * (d + 1) := by omega
    have hcoefn : (2 * d + 1) * n ≤ 4 * (d + 1) * n :=
      Nat.mul_le_mul_right n hcoef
    have hraw : (2 * d + 1) * n / 4 ≤ (d + 1) * n := by
      apply Nat.div_le_of_le_mul
      simpa [mul_assoc, mul_left_comm, mul_comm] using hcoefn
    calc
      D + 1 ≤ (d + 1) * n + 1 := Nat.add_le_add_right hraw 1
      _ ≤ (d + 2) * n := by
        rw [show d + 2 = d + 1 + 1 by omega]
        simp only [Nat.add_mul, one_mul]
        exact Nat.add_le_add_left hn (d * n + n)
  have hNL : 4 * N ≤ (16 * (d + 2)) ^ n := by
    have hn2 := nat_le_two_pow n
    have hKpos : 1 ≤ 8 * (d + 2) := by omega
    have hKpow : 8 * (d + 2) ≤ (8 * (d + 2)) ^ n := by
      simpa using Nat.pow_le_pow_right hKpos hn
    have hfirst : 4 * N ≤ (8 * (d + 2)) * n := by
      dsimp [N]
      nlinarith [hD]
    calc
      4 * N ≤ (8 * (d + 2)) * n := hfirst
      _ ≤ (8 * (d + 2)) * 2 ^ n := Nat.mul_le_mul_left _ hn2
      _ ≤ (8 * (d + 2)) ^ n * 2 ^ n := Nat.mul_le_mul_right _ hKpow
      _ = (16 * (d + 2)) ^ n := by rw [← mul_pow]; congr 1; ring
  have hL : L ≤ (M ^ (d + 2)) ^ n := by
    dsimp [L]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hM hD
  have hbase : 4 * N * L ≤ K ^ n := by
    calc
      4 * N * L ≤ (16 * (d + 2)) ^ n * (M ^ (d + 2)) ^ n :=
        Nat.mul_le_mul hNL hL
      _ = K ^ n := by rw [← mul_pow]
  have hH : H ≤ (K ^ (4 * d)) ^ n := by
    dsimp [H]
    calc
      (4 * N * L) ^ (4 * d) ≤ (K ^ n) ^ (4 * d) := Nat.pow_le_pow_left hbase _
      _ = (K ^ (4 * d)) ^ n := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  have htwo : 2 ≤ 2 ^ n := by
    have hbase : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    simpa using hbase
  calc
    2 * H ≤ 2 ^ n * (K ^ (4 * d)) ^ n := Nat.mul_le_mul htwo hH
    _ = A ^ n := by rw [← mul_pow]

private lemma wronskian_size_exponential_bound (d n D B A : ℕ)
    (hn : 0 < n) (hD : D ≤ (d + 2) * n) (hB : B ≤ A ^ n) :
    2 * (2 * D + 1) * D * B ^ 2 ≤
      (32 * (d + 2) ^ 2 * A ^ 2) ^ n := by
  let U := d + 2
  have hU : 0 < U := by dsimp [U]; omega
  have hUn : 1 ≤ U * n := by exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hU.ne' hn.ne')
  have hDU : D ≤ U * n := by simpa [U] using hD
  have htwoD : 2 * D + 1 ≤ 3 * (U * n) := by omega
  have hpoly : 2 * (2 * D + 1) * D ≤ 8 * U ^ 2 * n ^ 2 := by
    calc
      2 * (2 * D + 1) * D ≤ 2 * (3 * (U * n)) * (U * n) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ htwoD) hDU
      _ ≤ 8 * U ^ 2 * n ^ 2 := by nlinarith
  have hn2 : n ^ 2 ≤ 4 ^ n := by
    have h := Nat.pow_le_pow_left (nat_le_two_pow n) 2
    calc
      n ^ 2 ≤ (2 ^ n) ^ 2 := h
      _ = 4 ^ n := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
  have hK : 8 * U ^ 2 ≤ (8 * U ^ 2) ^ n := by
    have hbase : 1 ≤ 8 * U ^ 2 := by
      have hU2 : 1 ≤ U ^ 2 := one_le_pow₀ (by omega)
      nlinarith
    have hpow := Nat.pow_le_pow_right hbase hn
    simpa using hpow
  have hcoeff : B ^ 2 ≤ (A ^ 2) ^ n := by
    calc
      B ^ 2 ≤ (A ^ n) ^ 2 := Nat.pow_le_pow_left hB _
      _ = (A ^ 2) ^ n := by rw [← pow_mul, ← pow_mul]; ring
  calc
    2 * (2 * D + 1) * D * B ^ 2 ≤ (8 * U ^ 2 * n ^ 2) * B ^ 2 :=
      Nat.mul_le_mul_right _ hpoly
    _ ≤ ((8 * U ^ 2) ^ n * 4 ^ n) * (A ^ 2) ^ n := by
      apply Nat.mul_le_mul
      · exact Nat.mul_le_mul hK hn2
      · exact hcoeff
    _ = (32 * U ^ 2 * A ^ 2) ^ n := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      ring

private lemma generalized_jet_order_bound (d q n D B A T : ℕ)
    (hn : 0 < n) (hD : D ≤ (d + 2) * n) (hB : B ≤ A ^ n)
    (hT : 0 < T)
    (hq : (32 * (d + 2) ^ 2 * A ^ 2) ^ (100 * (d + 3)) < q)
    (hsize : q ^ T ≤ 2 * (2 * D + 1) * D * B ^ 2) :
    (100 * (d + 3)) * T < n := by
  let K := 32 * (d + 2) ^ 2 * A ^ 2
  have hK : 1 < K := by
    have hA : 0 < A := by
      by_contra h
      have hA0 : A = 0 := by omega
      have hB0 : B = 0 := by
        have : A ^ n = 0 := by simp [hA0, hn.ne']
        omega
      have hq0 : q = 0 := by
        have := hsize
        simp [hB0, hT.ne'] at this
        exact this
      have hqpos : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
      omega
    have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ (by omega)
    dsimp [K]
    have hd2 : 1 ≤ (d + 2) ^ 2 := one_le_pow₀ (by omega)
    nlinarith
  have hwr : 2 * (2 * D + 1) * D * B ^ 2 ≤ K ^ n :=
    wronskian_size_exponential_bound d n D B A hn hD hB
  have hpow : K ^ ((100 * (d + 3)) * T) < K ^ n := by
    calc
      K ^ ((100 * (d + 3)) * T) = (K ^ (100 * (d + 3))) ^ T := by rw [pow_mul]
      _ < q ^ T := Nat.pow_lt_pow_left hq hT.ne'
      _ ≤ K ^ n := hsize.trans hwr
  exact (Nat.pow_lt_pow_iff_right hK).mp hpow

private lemma generalized_exponent_margin (d n D T : ℕ)
    (hD : D = (2 * d + 1) * n / 4)
    (hT : 100 * (d + 3) * T < n) :
    2 * D + (d + 3) * T + n ≤ (d + 3) * n := by
  have hdiv := Nat.mul_div_le ((2 * d + 1) * n) 4
  have hD2 : 4 * D ≤ (2 * d + 1) * n := by simpa [hD] using hdiv
  have hT' : 100 * ((d + 3) * T) < n := by simpa [mul_assoc] using hT
  have hTn : (d + 3) * T ≤ n := by omega
  have hDcoarse : 2 * D ≤ (d + 1) * n := by nlinarith
  have heq : (d + 3) * n = (d + 1) * n + 2 * n := by ring
  omega

private lemma generalized_two_approximant_margins (d n D T : ℕ)
    (hd : 3 ≤ d) (hn : 100 * (d + 3) < n)
    (hD : 4 * D ≤ (2 * d + 1) * n)
    (hT : 100 * (d + 3) * (T - 1) < n) :
    16 * (n / 25) + 16 * D + 18 * (n + 1) + 16 <
      8 * (d + 3) * (n - T) ∧
    16 * (n / 25) + 16 * D + 16 < 9 * (d + 1) * n := by
  have hTfactor : 1 ≤ 100 * (d + 3) := by omega
  have hTpred : T - 1 ≤ 100 * (d + 3) * (T - 1) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (T - 1) hTfactor
  have hTle : T ≤ n := by omega
  have hTmargin : 8 * (d + 3) * T ≤ n / 10 + 8 * (d + 3) := by
    by_cases hTzero : T = 0
    · simp [hTzero]
    · have hTpred : T - 1 + 1 = T := Nat.sub_add_cancel (by omega)
      have hscaled : 8 * (d + 3) * (T - 1) ≤ n / 10 := by
        apply Nat.le_div_iff_mul_le (by omega : 0 < 10) |>.2
        nlinarith [hT]
      calc
        8 * (d + 3) * T = 8 * (d + 3) * (T - 1) + 8 * (d + 3) := by
          conv_lhs => rw [← hTpred]
          ring
        _ ≤ n / 10 + 8 * (d + 3) := Nat.add_le_add_right hscaled _
  have hD16 : 16 * D ≤ (8 * d + 4) * n := by nlinarith [hD]
  have hsmall : 16 * (n / 25) ≤ n := by omega
  have hlarge : 80 * (d + 3) < n := by nlinarith [hn]
  have hn600 : 100 < n := by nlinarith [hd, hn]
  constructor
  · have hmul : 8 * (d + 3) * (n - T) + 8 * (d + 3) * T =
        8 * (d + 3) * n := by
      rw [← mul_add, Nat.sub_add_cancel hTle]
    nlinarith [Nat.mul_div_le n 25, Nat.mul_div_le n 10]
  · nlinarith

private lemma generalized_degree_factor_bound (d n D : ℕ)
    (hn : 0 < n) (hD : D ≤ (d + 2) * n) :
    D + 1 ≤ (2 * (d + 3)) ^ n := by
  have hfirst : D + 1 ≤ (d + 3) * n := by
    have : 1 ≤ n := hn
    nlinarith [hD]
  have hn2 : n ≤ 2 ^ n := nat_le_two_pow n
  have hdpos : 1 ≤ d + 3 := by omega
  have hdpow : d + 3 ≤ (d + 3) ^ n := by
    simpa using Nat.pow_le_pow_right hdpos hn
  calc
    D + 1 ≤ (d + 3) * n := hfirst
    _ ≤ (d + 3) ^ n * 2 ^ n := Nat.mul_le_mul hdpow hn2
    _ = (2 * (d + 3)) ^ n := by rw [← mul_pow]; congr 1; ring

private lemma generalized_absorption_hypotheses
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

private lemma generalized_prefactors_absorbed
    (d n D T : ℕ) (A₀ B R C β x : ℝ)
    (hn : 0 < n) (hD : D ≤ (d + 2) * n) (hT : T ≤ n)
    (hA₀ : 0 ≤ A₀) (hB : 0 ≤ B) (hR : 1 ≤ R) (hC : 0 ≤ C)
    (hBbound : B ≤ A₀ ^ n)
    (hβ : 1 + |β| ≤ R) (hβmax : max 1 |β| ≤ R)
    (hxmax : max 1 |x| ≤ R) (hCbound : C ≤ R) :
    let K := (2 * (d + 3) : ℝ) ^ 2 * 4 ^ (d + 2) * A₀ * R ^ (d + 4)
    ((D + 1 : ℕ) : ℝ) ^ 2 * 4 ^ D * B * (1 + |β|) *
        (max 1 |β|) ^ D * C ^ (n - T) ≤ K ^ n ∧
      ((D + 1 : ℕ) : ℝ) * 2 ^ D * B *
        (max 1 |x|) ^ D * C ≤ K ^ n := by
  dsimp
  let F : ℝ := (2 * (d + 3) : ℝ) ^ n
  let G : ℝ := (4 ^ (d + 2) : ℝ) ^ n
  let J : ℝ := A₀ ^ n
  have hfactor : ((D + 1 : ℕ) : ℝ) ≤ F := by
    dsimp [F]
    exact_mod_cast generalized_degree_factor_bound d n D hn hD
  have h4 : (4 : ℝ) ^ D ≤ G := by
    dsimp [G]
    calc
      (4 : ℝ) ^ D ≤ 4 ^ ((d + 2) * n) := pow_le_pow_right₀ (by norm_num) hD
      _ = (4 ^ (d + 2)) ^ n := by rw [pow_mul]
  have h2 : (2 : ℝ) ^ D ≤ G := by
    dsimp [G]
    calc
      (2 : ℝ) ^ D ≤ 2 ^ ((d + 2) * n) := pow_le_pow_right₀ (by norm_num) hD
      _ = (2 ^ (d + 2)) ^ n := by rw [pow_mul]
      _ ≤ (4 ^ (d + 2)) ^ n := by
        apply pow_le_pow_left₀
        · exact pow_nonneg (by norm_num) _
        · exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hRexp : R ^ (D + 1 + (n - T)) ≤ R ^ ((d + 4) * n) := by
    apply pow_le_pow_right₀ hR
    have hbase : D + 1 ≤ (d + 3) * n := by nlinarith [hD, hn]
    have hsub := Nat.sub_le n T
    rw [show d + 4 = (d + 3) + 1 by omega, Nat.add_mul]
    omega
  have hRexp' : R ^ (D + 1) ≤ R ^ ((d + 4) * n) := by
    apply pow_le_pow_right₀ hR
    have hbase : D + 1 ≤ (d + 3) * n := by nlinarith [hD, hn]
    rw [show d + 4 = (d + 3) + 1 by omega, Nat.add_mul]
    omega
  have hF : 1 ≤ F := by
    dsimp [F]
    apply one_le_pow₀
    have : (1 : ℝ) ≤ 2 * (d + 3) := by
      exact_mod_cast (show 1 ≤ 2 * (d + 3) by omega)
    exact this
  have hF2 : F ≤ F ^ 2 := by nlinarith
  have hK :
      ((2 * (d + 3) : ℝ) ^ 2 * 4 ^ (d + 2) * A₀ * R ^ (d + 4)) ^ n =
        F ^ 2 * G * J * R ^ ((d + 4) * n) := by
    dsimp [F, G, J]
    rw [mul_pow, mul_pow, mul_pow]
    rw [show ((2 * (d + 3) : ℝ) ^ 2) ^ n = ((2 * (d + 3) : ℝ) ^ n) ^ 2 by
      rw [← pow_mul, ← pow_mul]; ring]
    rw [pow_mul]
  constructor
  · calc
      ((D + 1 : ℕ) : ℝ) ^ 2 * 4 ^ D * B * (1 + |β|) *
          (max 1 |β|) ^ D * C ^ (n - T) ≤
          F ^ 2 * G * J * R * R ^ D * R ^ (n - T) := by gcongr
      _ = F ^ 2 * G * J * R ^ (D + 1 + (n - T)) := by
        rw [pow_add, pow_add, pow_one]
        ring
      _ ≤ F ^ 2 * G * J * R ^ ((d + 4) * n) := by gcongr
      _ = _ := hK.symm
  · calc
      ((D + 1 : ℕ) : ℝ) * 2 ^ D * B * (max 1 |x|) ^ D * C ≤
          F * G * J * R ^ D * R := by gcongr
      _ = F * G * J * R ^ (D + 1) := by rw [pow_add, pow_one]; ring
      _ ≤ F ^ 2 * G * J * R ^ ((d + 4) * n) := by gcongr
      _ = _ := hK.symm

private lemma generalized_exponential_absorption (K q : ℝ) (n : ℕ)
    (hK : 1 ≤ K) (hq : K ^ 100 < q) (hn : 100 < n) :
    K ^ n ≤ q ^ (n / 25) := by
  have hexp : n ≤ 100 * (n / 25) := by omega
  calc
    K ^ n ≤ K ^ (100 * (n / 25)) := pow_le_pow_right₀ hK hexp
    _ = (K ^ 100) ^ (n / 25) := by rw [pow_mul]
    _ ≤ q ^ (n / 25) := by gcongr

private lemma generalized_power_term_bounds (d n D T : ℕ) (q s z : ℝ)
    (hd : 3 ≤ d) (hn : 100 * (d + 3) < n)
    (hD : 4 * D ≤ (2 * d + 1) * n)
    (hT : 100 * (d + 3) * (T - 1) < n)
    (hq : 1 < q) (hs : 0 < s) (hz : 0 ≤ z)
    (hzbound : z ≤ q ^ (n / 25))
    (hslo : q ^ (9 * n) ≤ s ^ 8)
    (hshi : s ^ 8 < q ^ (9 * (n + 1))) :
    (z * q ^ D * s) ^ 16 * q ^ 16 < q ^ (8 * (d + 3) * (n - T)) ∧
      (z * q ^ D) ^ 16 * q ^ 16 < s ^ (8 * (d + 1)) := by
  obtain ⟨hmargina, hmarginb⟩ :=
    generalized_two_approximant_margins d n D T hd hn hD hT
  have hq0 : 0 ≤ q := by linarith
  have hs16 : s ^ 16 < q ^ (18 * (n + 1)) := by
    calc
      s ^ 16 = (s ^ 8) ^ 2 := by rw [← pow_mul]
      _ < (q ^ (9 * (n + 1))) ^ 2 :=
        pow_lt_pow_left₀ hshi (pow_nonneg hs.le 8) (by norm_num)
      _ = q ^ (18 * (n + 1)) := by rw [← pow_mul]; congr 1; ring
  have hsB : q ^ (9 * (d + 1) * n) ≤ s ^ (8 * (d + 1)) := by
    calc
      q ^ (9 * (d + 1) * n) = (q ^ (9 * n)) ^ (d + 1) := by
        rw [← pow_mul]; congr 1; ring
      _ ≤ (s ^ 8) ^ (d + 1) := pow_le_pow_left₀ (pow_nonneg hq0 _) hslo _
      _ = s ^ (8 * (d + 1)) := by rw [← pow_mul]
  have hz16 : z ^ 16 ≤ q ^ (16 * (n / 25)) := by
    calc
      z ^ 16 ≤ (q ^ (n / 25)) ^ 16 := pow_le_pow_left₀ hz hzbound _
      _ = q ^ (16 * (n / 25)) := by rw [← pow_mul]; congr 1; ring
  constructor
  · calc
      (z * q ^ D * s) ^ 16 * q ^ 16 =
          z ^ 16 * q ^ (16 * D) * s ^ 16 * q ^ 16 := by
            rw [mul_pow, mul_pow, ← pow_mul]
            simp only [mul_comm D 16]
      _ ≤ q ^ (16 * (n / 25)) * q ^ (16 * D) * s ^ 16 * q ^ 16 := by gcongr
      _ < q ^ (16 * (n / 25)) * q ^ (16 * D) * q ^ (18 * (n + 1)) * q ^ 16 := by
        gcongr
      _ = q ^ (16 * (n / 25) + 16 * D + 18 * (n + 1) + 16) := by
        rw [← pow_add, ← pow_add, ← pow_add]
      _ < q ^ (8 * (d + 3) * (n - T)) := pow_lt_pow_right₀ hq hmargina
  · calc
      (z * q ^ D) ^ 16 * q ^ 16 ≤
          q ^ (16 * (n / 25) + 16 * D + 16) := by
            calc
              (z * q ^ D) ^ 16 * q ^ 16 ≤
                  (q ^ (n / 25) * q ^ D) ^ 16 * q ^ 16 := by gcongr
              _ = q ^ (16 * (n / 25) + 16 * D + 16) := by
                rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
                congr 1
                omega
      _ < q ^ (9 * (d + 1) * n) := pow_lt_pow_right₀ hq hmarginb
      _ ≤ s ^ (8 * (d + 1)) := hsB

private lemma generalized_normalized_error_contradiction
    (d n D T : ℕ) (q s z u v : ℝ)
    (hd : 3 ≤ d) (hn : 100 * (d + 3) < n)
    (hD : 4 * D ≤ (2 * d + 1) * n)
    (hT : 100 * (d + 3) * (T - 1) < n)
    (hq : 2 < q) (hs : 0 < s) (hz : 0 ≤ z)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hzbound : z ≤ q ^ (n / 25))
    (hslo : q ^ (9 * n) ≤ s ^ 8)
    (hshi : s ^ 8 < q ^ (9 * (n + 1)))
    (hu_bound : u ^ 16 * q ^ (8 * (d + 3) * (n - T)) ≤
      (z * q ^ D * s) ^ 16)
    (hv_bound : v ^ 16 * s ^ (8 * (d + 1)) ≤ (z * q ^ D) ^ 16)
    (hsum : 1 ≤ u + v) : False := by
  obtain ⟨hnumA, hnumB⟩ := generalized_power_term_bounds d n D T q s z hd hn hD hT
    (by linarith) hs hz hzbound hslo hshi
  have hqpos : 0 < q := by linarith
  have hq16 : 0 ≤ q ^ 16 := pow_nonneg hqpos.le _
  have hqA : 0 < q ^ (8 * (d + 3) * (n - T)) := pow_pos hqpos _
  have hsB : 0 < s ^ (8 * (d + 1)) := pow_pos hs _
  have hu16 : (u * q) ^ 16 * q ^ (8 * (d + 3) * (n - T)) <
      q ^ (8 * (d + 3) * (n - T)) := by
    calc
      (u * q) ^ 16 * q ^ (8 * (d + 3) * (n - T)) =
          (u ^ 16 * q ^ (8 * (d + 3) * (n - T))) * q ^ 16 := by
            rw [mul_pow]
            ring
      _ ≤ (z * q ^ D * s) ^ 16 * q ^ 16 :=
        mul_le_mul_of_nonneg_right hu_bound hq16
      _ < q ^ (8 * (d + 3) * (n - T)) := hnumA
  have hv16 : (v * q) ^ 16 * s ^ (8 * (d + 1)) <
      s ^ (8 * (d + 1)) := by
    calc
      (v * q) ^ 16 * s ^ (8 * (d + 1)) =
          (v ^ 16 * s ^ (8 * (d + 1))) * q ^ 16 := by
            rw [mul_pow]
            ring
      _ ≤ (z * q ^ D) ^ 16 * q ^ 16 :=
        mul_le_mul_of_nonneg_right hv_bound hq16
      _ < s ^ (8 * (d + 1)) := hnumB
  have huq16 : (u * q) ^ 16 < 1 := by
    have hu16' : (u * q) ^ 16 * q ^ (8 * (d + 3) * (n - T)) <
        1 * q ^ (8 * (d + 3) * (n - T)) := by simpa using hu16
    have := (mul_lt_mul_iff_of_pos_right hqA).mp hu16'
    simpa using this
  have hvq16 : (v * q) ^ 16 < 1 := by
    have hv16' : (v * q) ^ 16 * s ^ (8 * (d + 1)) <
        1 * s ^ (8 * (d + 1)) := by simpa using hv16
    have := (mul_lt_mul_iff_of_pos_right hsB).mp hv16'
    simpa using this
  have huq : u * q < 1 :=
    (pow_lt_pow_iff_left₀ (mul_nonneg hu hqpos.le) (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (16 : ℕ) ≠ 0)).mp (by simpa using huq16)
  have hvq : v * q < 1 :=
    (pow_lt_pow_iff_left₀ (mul_nonneg hv hqpos.le) (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (16 : ℕ) ≠ 0)).mp (by simpa using hvq16)
  have htwo : (u + v) * q < 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hsum hqpos.le]

private lemma half_exponent_pow_sixteen (q : ℝ) (hq : 0 ≤ q) (k m : ℕ) :
    (q ^ ((((k : ℝ) + 1) / 2) * m)) ^ 16 = q ^ (8 * (k + 1) * m) := by
  rw [← Real.rpow_mul_natCast hq, ← Real.rpow_natCast]
  congr 1
  push_cast
  ring

private lemma normalized_half_exponent_pow_sixteen (x q : ℝ) (hq : 0 < q)
    (k m : ℕ) :
    (x / q ^ ((((k : ℝ) + 1) / 2) * m)) ^ 16 *
      q ^ (8 * (k + 1) * m) = x ^ 16 := by
  rw [div_pow, half_exponent_pow_sixteen q hq.le k m]
  have hden : q ^ (8 * (k + 1) * m) ≠ 0 := pow_ne_zero _ hq.ne'
  field_simp

private lemma auxiliary_coefficient_kernel (b : ℤ) (d n : ℕ) (hn : 0 < n) :
    let D := (2 * d + 1) * n / 4
    ∃ w : Fin (D + 1) ⊕ Fin (D + 1) → ℤ,
      w ≠ 0 ∧ (constraintMatrix b d n D).mulVec w = 0 := by
  dsimp
  apply integer_kernel_of_more_columns
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum]
  simpa [two_mul, Nat.mul_comm] using columns_exceed_rows d n hn

private lemma pow_mod_degree (b : ℤ) (β : ℝ) (d j : ℕ)
    (hβ : β ^ d = (b : ℝ)) :
    β ^ j = (b : ℝ) ^ (j / d) * β ^ (j % d) := by
  have hj : j = d * (j / d) + j % d := by
    simpa [Nat.add_comm] using (Nat.mod_add_div j d).symm
  conv_lhs => rw [hj, pow_add, pow_mul, hβ]

private lemma power_residue_sum (b : ℤ) (β : ℝ) (d : ℕ) (hd : 0 < d)
    (hβ : β ^ d = (b : ℝ)) (D t s : ℕ) (u : Fin (D + 1) → ℤ) :
    (∑ i : Fin (D + 1), if t ≤ i.val then
      (Nat.choose i.val t : ℝ) * (u i : ℝ) * β ^ (i.val - t + s) else 0) =
    ∑ l : Fin d,
      ((∑ i : Fin (D + 1), if t ≤ i.val ∧ (i.val - t + s) % d = l.val then
        (Nat.choose i.val t : ℤ) * b ^ ((i.val - t + s) / d) * u i else 0 : ℤ) : ℝ) *
        β ^ l.val := by
  classical
  calc
    _ = ∑ i : Fin (D + 1), ∑ l : Fin d,
        if t ≤ i.val ∧ (i.val - t + s) % d = l.val then
          (Nat.choose i.val t : ℝ) * (b : ℝ) ^ ((i.val - t + s) / d) *
            (u i : ℝ) * β ^ l.val else 0 := by
            congr 1
            ext i
            by_cases hi : t ≤ i.val
            · simp only [if_pos hi]
              rw [pow_mod_degree b β d _ hβ]
              simp only [hi, true_and]
              let l₀ : Fin d := ⟨(i.val - t + s) % d, Nat.mod_lt _ hd⟩
              have hcond (l : Fin d) : (i.val - t + s) % d = l.val ↔ l = l₀ := by
                simp only [Fin.ext_iff, l₀]
                exact eq_comm
              simp_rw [hcond]
              rw [Finset.sum_ite_eq']
              simp only [Finset.mem_univ, if_true]
              ring
            · simp [hi]
    _ = ∑ l : Fin d, ∑ i : Fin (D + 1),
        if t ≤ i.val ∧ (i.val - t + s) % d = l.val then
          (Nat.choose i.val t : ℝ) * (b : ℝ) ^ ((i.val - t + s) / d) *
            (u i : ℝ) * β ^ l.val else 0 := Finset.sum_comm
    _ = _ := by
      congr 1
      ext l
      calc
        _ = (∑ i : Fin (D + 1),
            if t ≤ i.val ∧ (i.val - t + s) % d = l.val then
              (Nat.choose i.val t : ℝ) * (b : ℝ) ^ ((i.val - t + s) / d) *
                (u i : ℝ) else 0) * β ^ l.val := by
                  rw [Finset.sum_mul]
                  congr 1; ext i; split_ifs <;> ring
        _ = _ := by
          congr 1
          rw [Int.cast_sum]
          congr 1; ext i; split_ifs <;> push_cast <;> ring

private lemma constraint_row_eq (b : ℤ) (d n D : ℕ)
    (w : Fin (D + 1) ⊕ Fin (D + 1) → ℤ)
    (t : Fin n) (l : Fin d) :
    (constraintMatrix b d n D).mulVec w (t, l) =
      (∑ i : Fin (D + 1),
        if t.val ≤ i.val ∧ (i.val - t.val) % d = l.val then
          (Nat.choose i.val t.val : ℤ) * b ^ ((i.val - t.val) / d) * w (Sum.inl i)
        else 0) +
      (∑ i : Fin (D + 1),
        if t.val ≤ i.val ∧ (i.val - t.val + 1) % d = l.val then
          (Nat.choose i.val t.val : ℤ) * b ^ ((i.val - t.val + 1) / d) * w (Sum.inr i)
        else 0) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    simp [constraintMatrix, mul_assoc]

private lemma auxiliary_jet_vanish (b : ℤ) (d n D : ℕ) (hd : 0 < d)
    (w : Fin (D + 1) ⊕ Fin (D + 1) → ℤ)
    (hw : (constraintMatrix b d n D).mulVec w = 0)
    (β : ℝ) (hβ : β ^ d = (b : ℝ)) (t : Fin n) :
    (∑ i : Fin (D + 1), if t.val ≤ i.val then
      (Nat.choose i.val t.val : ℝ) * (w (Sum.inl i) : ℝ) * β ^ (i.val - t.val)
      else 0) +
    (∑ i : Fin (D + 1), if t.val ≤ i.val then
      (Nat.choose i.val t.val : ℝ) * (w (Sum.inr i) : ℝ) * β ^ (i.val - t.val + 1)
      else 0) = 0 := by
  have hU := power_residue_sum b β d hd hβ D t.val 0 (fun i => w (Sum.inl i))
  simp only [Nat.add_zero] at hU
  have hV := power_residue_sum b β d hd hβ D t.val 1 (fun i => w (Sum.inr i))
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

private noncomputable def auxiliaryPolyQ (D : ℕ) (u : Fin (D + 1) → ℤ) : Polynomial ℚ :=
  ∑ i : Fin (D + 1), Polynomial.monomial i.val (u i : ℚ)

private noncomputable def auxiliaryPolyZ (D : ℕ) (u : Fin (D + 1) → ℤ) : Polynomial ℤ :=
  ∑ i : Fin (D + 1), Polynomial.monomial i.val (u i)

private lemma auxiliaryPolyZ_map_rat (D : ℕ) (u : Fin (D + 1) → ℤ) :
    (auxiliaryPolyZ D u).map (Int.castRingHom ℚ) = auxiliaryPolyQ D u := by
  classical
  simp [auxiliaryPolyZ, auxiliaryPolyQ, Polynomial.map_sum, Polynomial.map_monomial]

private lemma auxiliaryPolyZ_map_real (D : ℕ) (u : Fin (D + 1) → ℤ) :
    (auxiliaryPolyZ D u).map (Int.castRingHom ℝ) = auxiliaryPoly D u := by
  classical
  simp [auxiliaryPolyZ, auxiliaryPoly, Polynomial.map_sum, Polynomial.map_monomial]

private lemma auxiliaryPolyZ_coeff (D : ℕ) (u : Fin (D + 1) → ℤ)
    (i : Fin (D + 1)) : (auxiliaryPolyZ D u).coeff i.val = u i := by
  classical
  simp only [auxiliaryPolyZ, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
  simp_rw [Fin.val_inj]
  rw [Finset.sum_ite_eq']
  simp

private lemma auxiliaryPolyZ_natDegree_le (D : ℕ) (u : Fin (D + 1) → ℤ) :
    (auxiliaryPolyZ D u).natDegree ≤ D := by
  classical
  unfold auxiliaryPolyZ
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_monomial_le (u i)).trans (by omega)

private lemma auxiliaryPolyZ_coeff_bound (D B : ℕ) (u : Fin (D + 1) → ℤ)
    (hu : ∀ i, |u i| ≤ (B : ℤ)) :
    ∀ i, |(auxiliaryPolyZ D u).coeff i| ≤ (B : ℤ) := by
  intro i
  by_cases hi : i < D + 1
  · simpa only [auxiliaryPolyZ_coeff D u ⟨i, hi⟩] using hu ⟨i, hi⟩
  · have hzero : (auxiliaryPolyZ D u).coeff i = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by
        have := auxiliaryPolyZ_natDegree_le D u
        omega)
    simp [hzero]

private lemma auxiliaryPoly_real_coeff_bound (D B : ℕ) (u : Fin (D + 1) → ℤ)
    (hu : ∀ i, |u i| ≤ (B : ℤ)) :
    ∀ i, |(auxiliaryPoly D u).coeff i| ≤ (B : ℝ) := by
  intro i
  have hZ := auxiliaryPolyZ_coeff_bound D B u hu i
  rw [← auxiliaryPolyZ_map_real, Polynomial.coeff_map]
  simpa only [Int.cast_abs, Int.cast_natCast] using
    (show ((|(auxiliaryPolyZ D u).coeff i| : ℤ) : ℝ) ≤ B by exact_mod_cast hZ)

private lemma auxiliaryPolyQ_map (D : ℕ) (u : Fin (D + 1) → ℤ) :
    (auxiliaryPolyQ D u).map (Rat.castHom ℝ) = auxiliaryPoly D u := by
  classical
  simp [auxiliaryPolyQ, auxiliaryPoly, Polynomial.map_sum, Polynomial.map_monomial]

private lemma auxiliaryPolyQ_natDegree_le (D : ℕ) (u : Fin (D + 1) → ℤ) :
    (auxiliaryPolyQ D u).natDegree ≤ D := by
  classical
  unfold auxiliaryPolyQ
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_monomial_le (u i : ℚ)).trans (by omega)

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
    (hβ : IsAlgebraic ℚ β)
    (hjets : ∀ t < n,
      (Polynomial.hasseDeriv t (f.map (algebraMap ℚ ℝ))).eval β = 0) :
    minpoly ℚ β ^ n ∣ f := by
  have hM1 := minpoly_simple_root β hβ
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

private lemma auxiliaryPolyQ_zero_of_many_jets (β : ℝ) (hβ : IsAlgebraic ℚ β)
    (n D : ℕ) (u : Fin (D + 1) → ℤ)
    (hD : D < (minpoly ℚ β).natDegree * n)
    (hjets : ∀ t < n,
      (Polynomial.hasseDeriv t (auxiliaryPoly D u)).eval β = 0) :
    auxiliaryPolyQ D u = 0 := by
  have hjetsQ : ∀ t < n,
      (Polynomial.hasseDeriv t
        ((auxiliaryPolyQ D u).map (algebraMap ℚ ℝ))).eval β = 0 := by
    intro t ht
    change (Polynomial.hasseDeriv t
      ((auxiliaryPolyQ D u).map (Rat.castHom ℝ))).eval β = 0
    rw [auxiliaryPolyQ_map]
    exact hjets t ht
  have hdvd : minpoly ℚ β ^ n ∣ auxiliaryPolyQ D u :=
    minpoly_pow_dvd_of_jets_zero β n _ hβ hjetsQ
  by_contra hf
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd hf
  rw [Polynomial.natDegree_pow] at hdeg
  have hfdeg := auxiliaryPolyQ_natDegree_le D u
  have hmul : n * (minpoly ℚ β).natDegree = (minpoly ℚ β).natDegree * n := by ring
  omega

private lemma eq_smul_of_wronskian_eq_zero (P Q : Polynomial ℚ) (hQ : Q ≠ 0)
    (hW : P.wronskian Q = 0) : ∃ c : ℚ, P = c • Q := by
  open Polynomial in
  let g := gcd P Q
  let p := P / g
  let q := Q / g
  have hg0 : g ≠ 0 := gcd_ne_zero_of_right hQ
  have hPfac : g * p = P := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_left P Q)
  have hQfac : g * q = Q := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_right P Q)
  have hc : IsCoprime p q := isCoprime_div_gcd_div_gcd hQ
  have hfactor : P.wronskian Q = g ^ 2 * p.wronskian q := by
    rw [← hPfac, ← hQfac]
    simp [Polynomial.wronskian, Polynomial.derivative_mul]
    ring
  have hpqW : p.wronskian q = 0 := by
    rw [hfactor, mul_eq_zero] at hW
    exact hW.resolve_left (pow_ne_zero _ hg0)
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
    g * Polynomial.C (p.coeff 0) =
        Polynomial.C (p.coeff 0 / q.coeff 0) * Polynomial.C (q.coeff 0) * g := by
          rw [mul_comm g, ← Polynomial.C_mul]
          congr 1
          field_simp
    _ = Polynomial.C (p.coeff 0 / q.coeff 0) *
        (g * Polynomial.C (q.coeff 0)) := by ring

private lemma auxiliary_wronskian_ne_zero (β : ℝ) (hβalg : IsAlgebraic ℚ β)
    (hβirr : Irrational β) (n D : ℕ)
    (u v : Fin (D + 1) → ℤ)
    (hD : D < (minpoly ℚ β).natDegree * n)
    (hpair : auxiliaryPoly D u ≠ 0 ∨ auxiliaryPoly D v ≠ 0)
    (hjets : ∀ t < n,
      (Polynomial.hasseDeriv t
        (auxiliaryPoly D u + β • auxiliaryPoly D v)).eval β = 0) :
    (auxiliaryPolyQ D u).wronskian (auxiliaryPolyQ D v) ≠ 0 := by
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
      exact auxiliaryPolyQ_zero_of_many_jets β hβalg n D u hD hPjets
    have hPreal : auxiliaryPoly D u = 0 := by
      rw [← hPmap, hP, Polynomial.map_zero]
    exact hpair.elim (fun h => h hPreal) (fun h => h hQreal)
  · obtain ⟨c, hc⟩ := eq_smul_of_wronskian_eq_zero P Q hQ hW
    have hcmap : auxiliaryPoly D u = (c : ℝ) • auxiliaryPoly D v := by
      rw [← hPmap, ← hQmap, hc, Polynomial.map_smul]
      rfl
    have hcβ : (c : ℝ) + β ≠ 0 := by
      intro h
      apply hβirr
      refine ⟨-c, ?_⟩
      push_cast
      linarith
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
      exact auxiliaryPolyQ_zero_of_many_jets β hβalg n D v hD hQjets
    exact hQ hQzero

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

private lemma auxiliary_polynomial_vanish (b : ℤ) (d n D : ℕ) (hd : 0 < d)
    (w : Fin (D + 1) ⊕ Fin (D + 1) → ℤ)
    (hw : (constraintMatrix b d n D).mulVec w = 0)
    (β : ℝ) (hβ : β ^ d = (b : ℝ)) (t : Fin n) :
    (Polynomial.hasseDeriv t.val
      (auxiliaryPoly D (fun i => w (Sum.inl i)) +
        β • auxiliaryPoly D (fun i => w (Sum.inr i)))).eval β = 0 := by
  rw [map_add, map_smul, Polynomial.eval_add, Polynomial.eval_smul,
    smul_eq_mul, eval_hasseDeriv_auxiliaryPoly,
    eval_hasseDeriv_auxiliaryPoly]
  have hjet := auxiliary_jet_vanish b d n D hd w hw β hβ t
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

private lemma exists_bounded_auxiliary_polynomial (b : ℤ) (d n : ℕ)
    (hd : 0 < d) (hn : 0 < n) (β : ℝ) (hβ : β ^ d = (b : ℝ)) :
    let D := (2 * d + 1) * n / 4
    let L := (2 * max 1 b.natAbs) ^ (D + 1)
    let N := 2 * (D + 1)
    let E := 4 * d
    let H := (4 * N * L) ^ E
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
  obtain ⟨w, hw0, hwker, hbound⟩ := bounded_auxiliary_coefficient_kernel b d n hn
  refine ⟨w, hbound, auxiliaryPoly_pair_ne_zero w hw0,
    auxiliaryPoly_natDegree_le _ _, auxiliaryPoly_natDegree_le _ _, ?_⟩
  intro t
  exact auxiliary_polynomial_vanish b d n ((2 * d + 1) * n / 4) hd w hwker β hβ t

private lemma exists_bounded_auxiliary_with_wronskian (d n : ℕ)
    (hd : 0 < d) (hn : 0 < n) (b : ℤ)
    (hb : ¬∃ a : ℤ, a ^ d = b)
    (β : ℝ) (hβ : β ^ d = (b : ℝ))
    (hm : d + 1 < 2 * (minpoly ℚ β).natDegree) :
    let D := (2 * d + 1) * n / 4
    let L := (2 * max 1 b.natAbs) ^ (D + 1)
    let N := 2 * (D + 1)
    let H := (4 * N * L) ^ (4 * d)
    ∃ w : Fin (D + 1) ⊕ Fin (D + 1) → ℤ,
      (∀ j, |w j| ≤ (2 * H : ℕ)) ∧
      (auxiliaryPolyQ D (fun i => w (Sum.inl i))).wronskian
        (auxiliaryPolyQ D (fun i => w (Sum.inr i))) ≠ 0 ∧
      (auxiliaryPoly D (fun i => w (Sum.inl i))).natDegree ≤ D ∧
      (auxiliaryPoly D (fun i => w (Sum.inr i))).natDegree ≤ D ∧
      ∀ t < n,
        (Polynomial.hasseDeriv t
          (auxiliaryPoly D (fun i => w (Sum.inl i)) +
            β • auxiliaryPoly D (fun i => w (Sum.inr i)))).eval β = 0 := by
  dsimp
  obtain ⟨w, hbound, hpair, hPdeg, hQdeg, hjets⟩ :=
    exists_bounded_auxiliary_polynomial b d n hd hn β hβ
  have hD := auxiliary_degree_lt_minpoly_power d n (minpoly ℚ β).natDegree hn hm
  have halg := algebraic_of_power_int d hd b β hβ
  have hirr := irrational_of_not_int_power d hd b hb β hβ
  have hW := auxiliary_wronskian_ne_zero β halg hirr n ((2 * d + 1) * n / 4)
    (fun i => w (Sum.inl i)) (fun i => w (Sum.inr i)) hD hpair (by
      intro t ht
      exact hjets ⟨t, ht⟩)
  exact ⟨w, hbound, hW, hPdeg, hQdeg, fun t ht => hjets ⟨t, ht⟩⟩


end NT0426GeneralAux



namespace NT0426Main

open Polynomial NT0426GeneralAux

private lemma approximation_is_near (x β C q E : ℝ)
    (hq : 1 ≤ q) (hE : 1 ≤ E) (hCq : C ≤ q)
    (h : |x - β| ≤ C / q ^ E) : |x - β| ≤ 1 := by
  have hqE : q ≤ q ^ E := by
    calc q = q ^ (1 : ℝ) := by simp
      _ ≤ q ^ E := Real.rpow_le_rpow_of_exponent_le hq hE
  have hqEpos : 0 < q ^ E := Real.rpow_pos_of_pos (by linarith) _
  apply h.trans
  apply (div_le_iff₀ hqEpos).2
  linarith

private lemma approximant_abs_bound (x β C q E : ℝ)
    (hq : 1 ≤ q) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (h : |x - β| ≤ C / q ^ E) : |x| ≤ |β| + C := by
  have hqE : 1 ≤ q ^ E := Real.one_le_rpow hq hE
  have hqEpos : 0 < q ^ E := Real.rpow_pos_of_pos (by linarith) _
  have herr : |x - β| ≤ C := h.trans ((div_le_iff₀ hqEpos).2 (by nlinarith))
  calc
    |x| = |(x - β) + β| := by congr 1; ring
    _ ≤ |x - β| + |β| := abs_add_le _ _
    _ ≤ |β| + C := by linarith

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

private lemma lower_upper_to_general_normalized
    (q s z C A F value E : ℝ) (n D T : ℕ)
    (hq : 0 < q) (hs : 0 < s)
    (hsmall : value ≤ A * (C / q ^ E) ^ (n - T) + F * (C / s ^ E))
    (hlarge : 1 / (q ^ D * s) ≤ value)
    (hAz : A * C ^ (n - T) ≤ z) (hFz : F * C ≤ z) :
    1 ≤ z * q ^ D * s / q ^ (E * ((n - T : ℕ) : ℝ)) + z * q ^ D * s / s ^ E := by
  have hqEm : 0 < q ^ (E * ((n - T : ℕ) : ℝ)) := Real.rpow_pos_of_pos hq _
  have hsE : 0 < s ^ E := Real.rpow_pos_of_pos hs _
  have hpos : 0 < q ^ D * s := mul_pos (pow_pos hq _) hs
  have hbound : value ≤ z / q ^ (E * ((n - T : ℕ) : ℝ)) + z / s ^ E := by
    calc
      value ≤ A * (C / q ^ E) ^ (n - T) + F * (C / s ^ E) := hsmall
      _ = (A * C ^ (n - T)) / q ^ (E * ((n - T : ℕ) : ℝ)) + (F * C) / s ^ E := by
        rw [div_pow, ← Real.rpow_mul_natCast hq.le]
        push_cast
        ring
      _ ≤ z / q ^ (E * ((n - T : ℕ) : ℝ)) + z / s ^ E :=
        add_le_add (div_le_div_of_nonneg_right hAz hqEm.le)
          (div_le_div_of_nonneg_right hFz hsE.le)
  have hunit : 1 ≤ value * (q ^ D * s) := (div_le_iff₀ hpos).mp hlarge
  have hmult := mul_le_mul_of_nonneg_right hbound hpos.le
  calc
    1 ≤ (z / q ^ (E * ((n - T : ℕ) : ℝ)) + z / s ^ E) * (q ^ D * s) := hunit.trans hmult
    _ = z * q ^ D * s / q ^ (E * ((n - T : ℕ) : ℝ)) + z * q ^ D * s / s ^ E := by ring

private lemma normalized_second_term (s z : ℝ) (hs : 0 < s) (d : ℕ) :
    z * s / s ^ (((d : ℝ) + 3) / 2) =
      z / s ^ (((d : ℝ) + 1) / 2) := by
  have hexp : (((d : ℝ) + 3) / 2) = 1 + (((d : ℝ) + 1) / 2) := by ring
  rw [hexp, Real.rpow_add hs, Real.rpow_one]
  field_simp

end NT0426Main



namespace NT0426Selection

private lemma exists_approximant_large_den (β C E : ℝ) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (S : Set ℚ) (hS : S.Infinite)
    (happrox : ∀ r ∈ S, |(r : ℝ) - β| ≤ C / (r.den : ℝ) ^ E)
    (N : ℕ) : ∃ r ∈ S, N < r.den := by
  by_contra h
  push Not at h
  have hsub : S ⊆ {r : ℚ | r.den ≤ N ∧
      |(r : ℝ) - β| ≤ C / (r.den : ℝ) ^ E} := by
    intro r hr
    exact ⟨h r hr, happrox r hr⟩
  exact hS ((NT0426GeneralAux.finite_rat_approximants_bounded_den β C E hC hE N).subset hsub)

end NT0426Selection

/- Adapted from the Wronskian denominator argument in
   `solutions/SilvermanTate_P197_thm_5_12.lean`. -/
namespace NT0426GeneralAux
open Polynomial
set_option maxHeartbeats 1000000

theorem root_pow_dvd_of_jets_zero (x : ℚ) (n : ℕ) (R : ℚ[X])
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

theorem wronskian_pow_dvd_of_jets_zero (P Q : ℚ[X])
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

theorem wronskian_order_le (P Q : ℚ[X]) (x y : ℚ) (T : ℕ)
    (hW : P.wronskian Q ≠ 0)
    (hjets : ∀ t < T + 1, (hasseDeriv t (P + y • Q)).eval x = 0) :
    T ≤ (P.wronskian Q).natDegree := by
  have hdvd := wronskian_pow_dvd_of_jets_zero P Q x y T hjets
  have hdegree := natDegree_le_of_dvd hdvd hW
  simpa [natDegree_pow] using hdegree


theorem linear_primitive (p q : ℤ) (hcop : IsCoprime p q) :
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


theorem primitive_pow (L : ℤ[X]) (hL : L.IsPrimitive) (T : ℕ) :
    (L ^ T).IsPrimitive := by
  induction T with
  | zero => simpa using (Polynomial.isPrimitive_one : (1 : ℤ[X]).IsPrimitive)
  | succ T ih => rw [pow_succ]; exact ih.mul hL

theorem linear_pow_dvd_of_rational_root_pow_dvd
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

theorem denominator_pow_dvd_leadingCoeff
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

theorem natAbs_pow_le_natAbs_of_dvd
    (q a : ℤ) (T : ℕ) (hq : 0 < q) (ha : a ≠ 0) (hdiv : q ^ T ∣ a) :
    q.toNat ^ T ≤ a.natAbs := by
  have hqabs : q.natAbs = q.toNat := by omega
  rw [← hqabs, ← Int.natAbs_pow]
  exact Int.natAbs_le_of_dvd_ne_zero hdiv ha

/-- Quantitative form of the Wronskian denominator argument: if a denominator power divides a
nonzero leading coefficient of bounded size, the denominator power is bounded. -/
theorem denominator_index_bound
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
theorem rational_denominator_index_bound
    (q : ℚ) (a : ℤ) (T A : ℕ) (ha : a ≠ 0)
    (hdiv : (q.den : ℤ) ^ T ∣ a) (hA : |a| ≤ (A : ℤ)) :
    q.den ^ T ≤ A := by
  simpa using denominator_index_bound (q.den : ℤ) a T A (by positivity) ha hdiv hA
set_option maxHeartbeats 1000000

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


theorem wronskian_map_int (P Q : ℤ[X]) :
    (P.wronskian Q).map (Int.castRingHom ℚ) =
      (P.map (Int.castRingHom ℚ)).wronskian
        (Q.map (Int.castRingHom ℚ)) := by
  simp [wronskian, Polynomial.map_sub, Polynomial.map_mul, Polynomial.derivative_map]

theorem auxiliary_wronskian_order_bound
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
      apply wronskian_pow_dvd_of_jets_zero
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


theorem exists_nonzero_jet_with_order_bound (P Q : ℚ[X]) (x y : ℚ)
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

theorem exists_jet_and_bounds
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
    exists_nonzero_jet_with_order_bound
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
  exact auxiliary_wronskian_order_bound P Q r y D B T
    hPD hQD hPB hQB hW hjets

theorem hasseDeriv_rat_map (P : ℚ[X]) (t : ℕ) :
    (hasseDeriv t P).map (Rat.castHom ℝ) =
      hasseDeriv t (P.map (Rat.castHom ℝ)) := by
  apply Polynomial.ext
  intro i
  simp only [coeff_map, hasseDeriv_coeff]
  simp

theorem cast_hasse_combination (P Q : ℚ[X]) (x y : ℚ) (t : ℕ) :
    (((hasseDeriv t (P + y • Q)).eval x : ℚ) : ℝ) =
      (hasseDeriv t (P.map (Rat.castHom ℝ) +
        (y : ℝ) • Q.map (Rat.castHom ℝ))).eval (x : ℝ) := by
  have hmap : (P + y • Q).map (Rat.castHom ℝ) =
      P.map (Rat.castHom ℝ) + (y : ℝ) • Q.map (Rat.castHom ℝ) := by
    simp
  rw [← hmap, ← hasseDeriv_rat_map]
  exact (eval_map_apply (p := hasseDeriv t (P + y • Q))
    (f := Rat.castHom ℝ) x).symm


/- Adapted from the generic polynomial estimates in
   `solutions/SilvermanTate_P197_thm_5_12.lean`. -/

open Polynomial
set_option maxHeartbeats 1000000

theorem rational_abs_lower_of_den_dvd (z : ℚ) (N : ℕ)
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

theorem rat_den_sum_dvd {ι : Type*} (s : Finset ι) (f : ι → ℚ) (N : ℕ)
    (h : ∀ i ∈ s, (f i).den ∣ N) : (∑ i ∈ s, f i).den ∣ N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
      rw [Finset.sum_insert his]
      exact (Rat.add_den_dvd_lcm _ _).trans
        (Nat.lcm_dvd (h i (Finset.mem_insert_self _ _))
          (ih (by intro j hj; exact h j (Finset.mem_insert_of_mem hj))))

theorem rat_den_eval_int_poly_dvd (P : ℤ[X]) (x : ℚ) (D : ℕ)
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

theorem rat_den_linear_combination_dvd (P Q : ℤ[X]) (x y : ℚ) (D : ℕ)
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

theorem rational_linear_combination_abs_lower (P Q : ℤ[X]) (x y : ℚ)
    (D : ℕ) (hPD : P.natDegree ≤ D) (hQD : Q.natDegree ≤ D)
    (hzero : (P.map (Int.castRingHom ℚ)).eval x +
      y * (Q.map (Int.castRingHom ℚ)).eval x ≠ 0) :
    (1 : ℝ) / (x.den ^ D * y.den) ≤
      |(((P.map (Int.castRingHom ℚ)).eval x +
        y * (Q.map (Int.castRingHom ℚ)).eval x : ℚ) : ℝ)| := by
  simpa only [Nat.cast_mul, Nat.cast_pow] using
    (rational_abs_lower_of_den_dvd _ _ hzero (by positivity)
      (rat_den_linear_combination_dvd P Q x y D hPD hQD))

theorem hasseDeriv_int_map (P : ℤ[X]) (t : ℕ) :
    (hasseDeriv t P).map (Int.castRingHom ℚ) =
      hasseDeriv t (P.map (Int.castRingHom ℚ)) := by
  apply Polynomial.ext
  intro i
  simp only [coeff_map, hasseDeriv_coeff]
  simp

theorem hasseDeriv_linear_combination_abs_lower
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

theorem taylor_smallness_of_vanishing_jets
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

theorem hasse_linear_combination_smallness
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

theorem shifted_hasse_jets_vanish (f : ℝ[X]) (β : ℝ) (n t : ℕ)
    (ht : t ≤ n) (hjets : ∀ k < n, (hasseDeriv k f).eval β = 0) :
    ∀ k < n - t, (hasseDeriv k (hasseDeriv t f)).eval β = 0 := by
  intro k hk
  have hkt : k + t < n := by omega
  have hcomp := congrArg
    (fun L : ℝ[X] →ₗ[ℝ] ℝ[X] => (L f).eval β) (hasseDeriv_comp k t)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply,
    Polynomial.eval_smul, hjets (k + t) hkt, smul_zero] at hcomp
  exact hcomp

theorem hasse_eval_bound_of_coeff_bound (f : ℝ[X]) (β B : ℝ) (D k : ℕ)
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

theorem eval_bound_of_coeff_bound (f : ℝ[X]) (x B : ℝ) (D : ℕ)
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

theorem hasse_coeff_bound_of_coeff_bound (f : ℝ[X]) (B : ℝ) (D t : ℕ)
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

theorem auxiliary_hasse_smallness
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


end NT0426GeneralAux


namespace NT0426Main

open Polynomial NT0426GeneralAux

private lemma finite_approximants_high_degree (d : ℕ) (hd : 3 ≤ d)
    (b : ℤ) (hb : ¬∃ a : ℤ, a ^ d = b)
    (β : ℝ) (hβ : β ^ d = (b : ℝ)) (C : ℝ) (hC : 0 < C)
    (hm : d + 1 < 2 * (minpoly ℚ β).natDegree) :
    {r : ℚ | |(r : ℝ) - β| ≤ C / (r.den : ℝ) ^ (((d : ℝ) + 3) / 2)}.Finite := by
  let A₀ : ℕ := 2 * ((16 * (d + 2) * (2 * max 1 b.natAbs) ^ (d + 2)) ^ (4 * d))
  let K₀ : ℕ := 32 * (d + 2) ^ 2 * A₀ ^ 2
  let R : ℝ := 2 + |β| + C
  let K : ℝ := (2 * (d + 3) : ℝ) ^ 2 * 4 ^ (d + 2) * A₀ * R ^ (d + 4)
  let E : ℝ := ((d : ℝ) + 3) / 2
  let S : Set ℚ := {r | |(r : ℝ) - β| ≤ C / (r.den : ℝ) ^ E}
  change S.Finite
  by_contra hfin
  have hS : S.Infinite := hfin
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hEone : 1 ≤ E := by
    dsimp [E]
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have happrox : ∀ r ∈ S, |(r : ℝ) - β| ≤ C / (r.den : ℝ) ^ E := by
    intro r hr; exact hr
  obtain ⟨NK, hNK⟩ := exists_nat_gt (max (max (K ^ 100) (K₀ ^ (100 * (d + 3)) : ℝ)) C)
  obtain ⟨r, hrS, hrlarge⟩ :=
    NT0426Selection.exists_approximant_large_den β C E hC.le hE S hS happrox (max NK 3)
  obtain ⟨s, hsS, hslarge⟩ :=
    NT0426Selection.exists_approximant_large_den β C E hC.le hE S hS happrox
      (r.den ^ (113 * (d + 3)))
  have hr3 : 3 < r.den := lt_of_le_of_lt (le_max_right _ _) hrlarge
  have hrK : K ^ 100 < (r.den : ℝ) := by
    calc
      K ^ 100 ≤ max (max (K ^ 100) (K₀ ^ (100 * (d + 3)) : ℝ)) C :=
        (le_max_left _ _).trans (le_max_left _ _)
      _ < NK := hNK
      _ ≤ r.den := by exact_mod_cast (le_trans (le_max_left _ _) hrlarge.le)
  have hrK₀ : K₀ ^ (100 * (d + 3)) < r.den := by
    exact_mod_cast (show (K₀ ^ (100 * (d + 3)) : ℝ) < (r.den : ℝ) by
      calc
        (K₀ ^ (100 * (d + 3)) : ℝ) ≤
            max (max (K ^ 100) (K₀ ^ (100 * (d + 3)) : ℝ)) C :=
          (le_max_right _ _).trans (le_max_left _ _)
        _ < NK := hNK
        _ ≤ r.den := by exact_mod_cast (le_trans (le_max_left _ _) hrlarge.le))
  have hrC : C < (r.den : ℝ) := by
    calc
      C ≤ max (max (K ^ 100) (K₀ ^ (100 * (d + 3)) : ℝ)) C := le_max_right _ _
      _ < NK := hNK
      _ ≤ r.den := by exact_mod_cast (le_trans (le_max_left _ _) hrlarge.le)
  obtain ⟨n, hnlo, hnhi⟩ :=
    choose_general_auxiliary_order r.den s.den (by omega) (by positivity)
  have hnlarge : 100 * (d + 3) < n :=
    general_auxiliary_order_large d r.den s.den n (by omega) hslarge hnhi
  have hn : 0 < n := by omega
  let D := (2 * d + 1) * n / 4
  let L := (2 * max 1 b.natAbs) ^ (D + 1)
  let N := 2 * (D + 1)
  let H := (4 * N * L) ^ (4 * d)
  let B := 2 * H
  obtain ⟨w, hwB, hW, hPD, hQD, hjets⟩ :=
    exists_bounded_auxiliary_with_wronskian d n (by omega) hn b hb β hβ hm
  let u : Fin (D + 1) → ℤ := fun i => w (Sum.inl i)
  let v : Fin (D + 1) → ℤ := fun i => w (Sum.inr i)
  let Pz := auxiliaryPolyZ D u
  let Qz := auxiliaryPolyZ D v
  let Pq := auxiliaryPolyQ D u
  let Qq := auxiliaryPolyQ D v
  let Pr := auxiliaryPoly D u
  let Qr := auxiliaryPoly D v
  have hDB : D ≤ (d + 2) * n := by
    dsimp [D]
    nlinarith [Nat.mul_div_le ((2 * d + 1) * n) 4]
  have hD4 : 4 * D ≤ (2 * d + 1) * n := by
    dsimp [D]
    exact Nat.mul_div_le _ _
  have hBexp : B ≤ A₀ ^ n := by
    dsimp [B, H, N, L, D, A₀]
    exact auxiliary_coefficient_exponential_bound b.natAbs d n hn
  have huB : ∀ i, |u i| ≤ (B : ℤ) := fun i => hwB (Sum.inl i)
  have hvB : ∀ i, |v i| ≤ (B : ℤ) := fun i => hwB (Sum.inr i)
  have hPzD : Pz.natDegree ≤ D := auxiliaryPolyZ_natDegree_le D u
  have hQzD : Qz.natDegree ≤ D := auxiliaryPolyZ_natDegree_le D v
  have hPzB := auxiliaryPolyZ_coeff_bound D B u huB
  have hQzB := auxiliaryPolyZ_coeff_bound D B v hvB
  have hPzq : Pz.map (Int.castRingHom ℚ) = Pq := auxiliaryPolyZ_map_rat D u
  have hQzq : Qz.map (Int.castRingHom ℚ) = Qq := auxiliaryPolyZ_map_rat D v
  obtain ⟨T, hTD, hjet0, hjetprev, horder⟩ :=
    exists_jet_and_bounds Pz Qz r s D B hPzD hQzD hPzB hQzB (by simpa [hPzq, hQzq] using hW)
  have hTstrong : 100 * (d + 3) * (T - 1) < n := by
    by_cases hTzero : T - 1 = 0
    · simp [hTzero, hn]
    · exact generalized_jet_order_bound d r.den n D B A₀ (T - 1) hn hDB hBexp
        (by omega) (by simpa [K₀, A₀] using hrK₀) horder
  have hTn : T ≤ n := by
    have hfac : 1 ≤ 100 * (d + 3) := by omega
    have hpred : T - 1 ≤ 100 * (d + 3) * (T - 1) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (T - 1) hfac
    omega
  let AA : ℝ := (D + 1) * ((2 : ℝ) ^ D * ((2 : ℝ) ^ D *
      ((B : ℝ) * (1 + |β|)))) * max 1 |β| ^ D
  let AA' : ℝ := (D + 1) * AA
  let FF : ℝ := (D + 1) * ((2 : ℝ) ^ D * (B : ℝ)) * max 1 |(r : ℝ)| ^ D
  let z : ℝ := K ^ n
  let jetQ : ℚ := (hasseDeriv T (Pq + s • Qq)).eval r
  let jetR : ℝ := |(jetQ : ℝ)|
  have hnear : |(r : ℝ) - β| ≤ 1 :=
    approximation_is_near r β C r.den E (by exact_mod_cast r.pos) hEone hrC.le (happrox r hrS)
  have hsmall0 := auxiliary_hasse_smallness Pr Qr β r s (B : ℝ) D n T hPD hQD
    (by positivity) (auxiliaryPoly_real_coeff_bound D B u huB)
    (auxiliaryPoly_real_coeff_bound D B v hvB) hTn hjets hnear
  have hsmall : jetR ≤ AA' * |(r : ℝ) - β| ^ (n - T) + FF * |(s : ℝ) - β| := by
    dsimp [jetR, jetQ, AA', AA, FF]
    rw [cast_hasse_combination Pq Qq r s T, auxiliaryPolyQ_map, auxiliaryPolyQ_map]
    convert hsmall0 using 1 <;> simp [Pr, Qr] <;> ring
  have hlower : 1 / ((r.den : ℝ) ^ D * s.den) ≤ jetR := by
    dsimp [jetR, jetQ]
    convert hasseDeriv_linear_combination_abs_lower Pz Qz r s D T
      hPzD hQzD (by simpa [hPzq, hQzq] using hjet0) using 1 <;>
      rw [hPzq, hQzq]
  obtain ⟨hRone, hRβ, hRβm, hCR⟩ := R_elementary_bounds β C R rfl hC
  have hRx : max 1 |(r : ℝ)| ≤ R := by
    apply max_le
    · dsimp [R]; linarith [abs_nonneg β]
    · have := approximant_abs_bound r β C r.den E (by exact_mod_cast r.pos)
        hE hC.le (happrox r hrS)
      dsimp [R]; linarith
  obtain ⟨hAA', hFF'⟩ := generalized_prefactors_absorbed d n D T (A₀ : ℝ)
    (B : ℝ) R C β r hn hDB hTn (by positivity) (by positivity) hRone hC.le
    (by exact_mod_cast hBexp) hRβ hRβm hRx hCR
  have hKone : 1 ≤ K := by
    dsimp [K]
    have hA : 1 ≤ A₀ := by
      dsimp [A₀]
      have : 0 < (16 * (d + 2) * (2 * max 1 b.natAbs) ^ (d + 2)) ^ (4 * d) := by positivity
      omega
    have hbase : (1 : ℝ) ≤ 2 * (d + 3) := by
      exact_mod_cast (show 1 ≤ 2 * (d + 3) by omega)
    have hAreal : (1 : ℝ) ≤ A₀ := by exact_mod_cast hA
    calc
      (1 : ℝ) = 1 ^ 2 * 1 ^ (d + 2) * 1 * 1 ^ (d + 4) := by simp
      _ ≤ (2 * (d + 3) : ℝ) ^ 2 * 4 ^ (d + 2) * A₀ * R ^ (d + 4) := by
        gcongr
        norm_num
  have hzbound : z ≤ (r.den : ℝ) ^ (n / 25) := by
    exact generalized_exponential_absorption K r.den n hKone hrK (by omega)
  have hAA'' : AA' * C ^ (n - T) ≤ z := by
    convert hAA' using 1 <;> dsimp [AA', AA, z, K] <;>
      rw [show (4 : ℝ) ^ D = 2 ^ D * 2 ^ D by rw [← mul_pow]; norm_num] <;>
      push_cast <;> ring
  have hFF'' : FF * C ≤ z := by
    convert hFF' using 1 <;> dsimp [FF, z, K] <;> push_cast <;> ring
  have hsmall' : jetR ≤ AA' * (C / (r.den : ℝ) ^ E) ^ (n - T) +
      FF * (C / (s.den : ℝ) ^ E) := by
    apply hsmall.trans
    gcongr
    · exact happrox r hrS
    · exact happrox s hsS
  have hnorm := lower_upper_to_general_normalized (r.den : ℝ) (s.den : ℝ)
    z C AA' FF jetR E n D T (by exact_mod_cast r.pos) (by exact_mod_cast s.pos)
    hsmall' hlower hAA'' hFF''
  let U : ℝ := z * (r.den : ℝ) ^ D * s.den /
    (r.den : ℝ) ^ (E * ((n - T : ℕ) : ℝ))
  let V : ℝ := z * (r.den : ℝ) ^ D /
    (s.den : ℝ) ^ (((d : ℝ) + 1) / 2)
  have hsum : 1 ≤ U + V := by
    have hnorm' := hnorm
    rw [normalized_second_term (s.den : ℝ) (z * (r.den : ℝ) ^ D)
      (by exact_mod_cast s.pos) d] at hnorm'
    simpa [U, V] using hnorm' 
  have hU : U ^ 16 * (r.den : ℝ) ^ (8 * (d + 3) * (n - T)) ≤
      (z * (r.den : ℝ) ^ D * s.den) ^ 16 := by
    dsimp [U, E]
    convert le_of_eq (normalized_half_exponent_pow_sixteen
      (z * (r.den : ℝ) ^ D * s.den) r.den (by exact_mod_cast r.pos) (d + 2) (n - T))
      using 1 <;> simp <;> ring
  have hV : V ^ 16 * (s.den : ℝ) ^ (8 * (d + 1)) ≤
      (z * (r.den : ℝ) ^ D) ^ 16 := by
    dsimp [V]
    convert le_of_eq (normalized_half_exponent_pow_sixteen
      (z * (r.den : ℝ) ^ D) s.den (by exact_mod_cast s.pos) d 1)
      using 1 <;> simp <;> ring
  exact generalized_normalized_error_contradiction d n D T r.den s.den z U V hd
    hnlarge hD4 hTstrong (by exact_mod_cast (show 2 < r.den by omega)) (by exact_mod_cast s.pos)
    (by dsimp [z]; positivity) (by dsimp [U]; positivity)
    (by dsimp [V]; positivity) hzbound (by exact_mod_cast hnlo)
    (by exact_mod_cast hnhi) hU hV hsum

end NT0426Main


namespace SilvermanTate_P204_ex_5_9.P204_ex_5_9

/-- **Silverman-Tate, Exercise 5.9(a).** If `b` is not an integral `d`-th power,
there are finitely many reduced rationals satisfying the stated approximation bound.
The real root is supplied as `β ^ d = b`, including the negative odd-degree case. -/
theorem statement_a (d : ℕ) (hd : 3 ≤ d) (b : ℤ) (hb : ¬∃ a : ℤ, a ^ d = b)
    (β : ℝ) (hβ : β ^ d = (b : ℝ)) (C : ℝ) :
    {r : ℚ | |(r : ℝ) - β| ≤ C / (r.den : ℝ) ^ (((d : ℝ) + 3) / 2)}.Finite := by
  rcases NT0426GeneralAux.minpoly_degree_dichotomy d (by omega) b β hβ with hlow | hhigh
  · exact NT0426GeneralAux.finite_approximants_low_degree d (by omega) b hb β hβ C hlow
  · by_cases hC : 0 < C
    · exact NT0426Main.finite_approximants_high_degree d hd b hb β hβ C hC hhigh.1
    · have hempty :
          {r : ℚ | |(r : ℝ) - β| ≤ C / (r.den : ℝ) ^ (((d : ℝ) + 3) / 2)} = ∅ := by
        ext r
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        have hden : (0 : ℝ) < (r.den : ℝ) ^ (((d : ℝ) + 3) / 2) :=
          Real.rpow_pos_of_pos (by exact_mod_cast r.pos) _
        have hnonpos : C / (r.den : ℝ) ^ (((d : ℝ) + 3) / 2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hC) hden.le
        have hirr := NT0426GeneralAux.irrational_of_not_int_power d (by omega) b hb β hβ
        have hne : (r : ℝ) ≠ β := by
          intro he
          exact hirr ⟨r, he⟩
        have habs : 0 < |(r : ℝ) - β| := abs_pos.mpr (sub_ne_zero.mpr hne)
        linarith
      rw [hempty]
      exact Set.finite_empty

end SilvermanTate_P204_ex_5_9.P204_ex_5_9

open Polynomial

private theorem finite_pow_diff_fiber (d : ℕ) (hd : 2 ≤ d) (c n : ℤ) (hn : n ≠ 0) :
    {x : ℤ | x ^ d - (x - n) ^ d = c}.Finite := by
  let p : ℤ[X] := X ^ d - (X - C n) ^ d - C c
  have hp : p ≠ 0 := by
    intro hp
    have hder : eval 0 (derivative p) = 0 := by simp [hp]
    have hd0 : d ≠ 0 := by omega
    have hd1 : d - 1 ≠ 0 := by omega
    have hne : (d : ℤ) * (-n) ^ (d - 1) ≠ 0 := mul_ne_zero (by exact_mod_cast hd0) (pow_ne_zero _ (neg_ne_zero.mpr hn))
    have hcalc : eval 0 (derivative p) = -((d : ℤ) * (-n) ^ (d - 1)) := by
      simp [p, derivative_sub, derivative_pow, hd1]
    exact hne (neg_eq_zero.mp (hcalc.symm.trans hder))
  have hfin := finite_setOf_isRoot hp
  exact hfin.subset (by
    intro x hx
    change x ^ d - (x - n) ^ d = c at hx
    change eval x p = 0
    simp [p, hx])

private theorem finite_pow_diff (d : ℕ) (hd : 2 ≤ d) (c : ℤ) (hc : c ≠ 0) :
    {z : ℤ × ℤ | z.1 ^ d - z.2 ^ d = c}.Finite := by
  let s : Set (ℤ × ℤ) := {z | z.1 ^ d - z.2 ^ d = c}
  have himage : ((fun z : ℤ × ℤ => z.1 - z.2) '' s).Finite := by
    apply (Set.finite_Icc (-(c.natAbs : ℤ)) (c.natAbs : ℤ)).subset
    rintro n ⟨z, hz, rfl⟩
    have hdiv : z.1 - z.2 ∣ c := by
      rw [← hz]
      exact sub_dvd_pow_sub_pow z.1 z.2 d
    have hbound := Int.natAbs_le_of_dvd_ne_zero hdiv hc
    have hbound' : |z.1 - z.2| ≤ |c| := by
      simpa only [Int.abs_eq_natAbs] using (by exact_mod_cast hbound :
        ((z.1 - z.2).natAbs : ℤ) ≤ (c.natAbs : ℤ))
    constructor
    · calc
        -(c.natAbs : ℤ) = -|c| := by rw [Int.natCast_natAbs]
        _ ≤ -|z.1 - z.2| := neg_le_neg hbound'
        _ ≤ z.1 - z.2 := neg_abs_le _
    · calc
        z.1 - z.2 ≤ |z.1 - z.2| := le_abs_self _
        _ ≤ |c| := hbound'
        _ = (c.natAbs : ℤ) := by rw [Int.natCast_natAbs]
  apply Set.Finite.of_finite_fibers (fun z : ℤ × ℤ => z.1 - z.2) himage
  intro n hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    obtain ⟨z, hz, hzn⟩ := hn
    have : z.1 = z.2 := sub_eq_zero.mp hzn
    simp [s, this] at hz
    exact hc hz.symm
  have hfin := finite_pow_diff_fiber d hd c n hn0
  have hinj : Set.InjOn (fun z : ℤ × ℤ => z.1) (s ∩ (fun z : ℤ × ℤ => z.1 - z.2) ⁻¹' {n}) := by
    intro z hz w hw h
    apply Prod.ext h
    have hz' : z.1 - z.2 = n := hz.2
    have hw' : w.1 - w.2 = n := hw.2
    calc
      z.2 = z.1 - n := by omega
      _ = w.1 - n := by simpa only using congrArg (· - n) h
      _ = w.2 := by omega
  have him : ((fun z : ℤ × ℤ => z.1) '' (s ∩ (fun z : ℤ × ℤ => z.1 - z.2) ⁻¹' {n})).Finite := by
    apply hfin.subset
    rintro x ⟨z, hz, rfl⟩
    have hz' : z.1 - z.2 = n := hz.2
    have heq : z.2 = z.1 - n := by omega
    simpa [s, heq] using hz.1
  exact (Set.finite_image_iff hinj).mp him

theorem finite_binomial_of_power (d : ℕ) (hd : 2 ≤ d)
    (a b c t : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (ht : t ^ d = -(a ^ (d - 1) * b)) :
    {z : ℤ × ℤ | a * z.1 ^ d + b * z.2 ^ d = c}.Finite := by
  let f : ℤ × ℤ → ℤ × ℤ := fun z => (a * z.1, t * z.2)
  have ht0 : t ≠ 0 := by
    intro h
    have hab : a ^ (d - 1) * b = 0 := by
      have hzero : -(a ^ (d - 1) * b) = 0 := by simpa [h, show d ≠ 0 by omega] using ht.symm
      exact neg_eq_zero.mp hzero
    have hpow : a ^ (d - 1) ≠ 0 := pow_ne_zero _ ha
    exact hb ((mul_eq_zero.mp hab).resolve_left hpow)
  have hC : a ^ (d - 1) * c ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) hc
  have hfd := finite_pow_diff d hd (a ^ (d - 1) * c) hC
  have himage : (f '' {z : ℤ × ℤ | a * z.1 ^ d + b * z.2 ^ d = c}).Finite := by
    apply hfd.subset
    rintro z ⟨w, hw, rfl⟩
    change (a * w.1) ^ d - (t * w.2) ^ d = a ^ (d - 1) * c
    have hpow : a ^ d = a ^ (d - 1) * a := by
      have hd1 : d - 1 + 1 = d := by omega
      conv_lhs => rw [← hd1]
      rw [pow_succ]
    calc
      (a * w.1) ^ d - (t * w.2) ^ d = a ^ d * w.1 ^ d - t ^ d * w.2 ^ d := by ring
      _ = a ^ (d - 1) * (a * w.1 ^ d + b * w.2 ^ d) := by rw [hpow, ht]; ring
      _ = a ^ (d - 1) * c := by rw [hw]
  have hinj : Set.InjOn f {z : ℤ × ℤ | a * z.1 ^ d + b * z.2 ^ d = c} := by
    intro z hz w hw h
    have h1 : z.1 = w.1 := mul_left_cancel₀ ha (congrArg Prod.fst h)
    have h2 : z.2 = w.2 := mul_left_cancel₀ ht0 (congrArg Prod.snd h)
    exact Prod.ext h1 h2
  exact (Set.finite_image_iff hinj).mp himage


open Polynomial

/-- For a fixed second coordinate, a nonconstant binomial equation has finitely many
first coordinates. -/
theorem finite_binomial_fiber (d : ℕ) (hd : 1 ≤ d) (a b c y : ℤ) (ha : a ≠ 0) :
    {x : ℤ | a * x ^ d + b * y ^ d = c}.Finite := by
  let p : ℤ[X] := C a * X ^ d + C (b * y ^ d - c)
  have hp : p ≠ 0 := by
    intro h
    have hc := congrArg (fun q : ℤ[X] => q.coeff d) h
    change (C a * X ^ d + C (b * y ^ d - c)).coeff d = (0 : ℤ[X]).coeff d at hc
    rw [coeff_add, coeff_C_mul_X_pow, if_pos rfl,
      coeff_C, if_neg (by omega : d ≠ 0), coeff_zero] at hc
    simp only [add_zero] at hc
    exact ha hc
  exact (finite_setOf_isRoot hp).subset (by
    intro x hx
    change eval x p = 0
    change a * x ^ d + b * y ^ d = c at hx
    simp only [p, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    omega)

/-- Solutions with bounded second coordinate are finite. -/
theorem finite_binomial_bounded_snd (d : ℕ) (hd : 1 ≤ d)
    (a b c : ℤ) (ha : a ≠ 0) (N : ℕ) :
    {z : ℤ × ℤ | a * z.1 ^ d + b * z.2 ^ d = c ∧ |z.2| ≤ (N : ℤ)}.Finite := by
  let s : Set (ℤ × ℤ) := {z | a * z.1 ^ d + b * z.2 ^ d = c ∧ |z.2| ≤ (N : ℤ)}
  apply Set.Finite.of_finite_fibers Prod.snd
  · apply (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset
    rintro y ⟨z, hz, rfl⟩
    exact abs_le.mp hz.2
  · intro y hy
    let f : ℤ × ℤ → ℤ := Prod.fst
    have him : (f '' (s ∩ Prod.snd ⁻¹' {y})).Finite := by
      apply (finite_binomial_fiber d hd a b c y ha).subset
      rintro x ⟨z, hz, rfl⟩
      have hy' : z.2 = y := hz.2
      simpa [s, f, hy'] using hz.1.1
    have hinj : Set.InjOn f (s ∩ Prod.snd ⁻¹' {y}) := by
      intro z hz w hw he
      exact Prod.ext he (hz.2.trans hw.2.symm)
    exact (Set.finite_image_iff hinj).mp him

/-- Rationalization of the transformed equation. -/
theorem transformed_ratio_pow (d : ℕ) (hd : 1 ≤ d) (a b c x y : ℤ) (hy : y ≠ 0)
    (h : a * x ^ d + b * y ^ d = c) :
    ((Rat.divInt (a * x) y : ℚ) : ℝ) ^ d - (-(a ^ (d - 1) * b) : ℝ) =
      (a ^ (d - 1) * c : ℝ) / (y : ℝ) ^ d := by
  have haform : a ^ d = a ^ (d - 1) * a := by
    conv_lhs => rw [show d = d - 1 + 1 by omega, pow_succ]
  have hyR : (y : ℝ) ≠ 0 := by exact_mod_cast hy
  rw [Rat.cast_divInt, div_pow]
  field_simp
  have hR : (a : ℝ) * (x : ℝ) ^ d + (b : ℝ) * (y : ℝ) ^ d = (c : ℝ) := by
    exact_mod_cast h
  push_cast at ⊢
  rw [mul_pow]
  have haformR : (a : ℝ) ^ d = (a : ℝ) ^ (d - 1) * (a : ℝ) := by exact_mod_cast haform
  calc
    _ = (a : ℝ) ^ (d - 1) * ((a : ℝ) * (x : ℝ) ^ d + (b : ℝ) * (y : ℝ) ^ d) := by
      rw [haformR]
      ring
    _ = _ := by rw [hR]

/-- A finite set of rational slopes supports only finitely many solutions of the
binomial equation whose second coordinate is nonzero. -/
theorem finite_binomial_of_finite_ratios (d : ℕ) (hd : 1 ≤ d)
    (a b c : ℤ) (ha : a ≠ 0) (hc : c ≠ 0) (R : Set ℚ) (hR : R.Finite) :
    {z : ℤ × ℤ | a * z.1 ^ d + b * z.2 ^ d = c ∧ z.2 ≠ 0 ∧
      Rat.divInt (a * z.1) z.2 ∈ R}.Finite := by
  let s : Set (ℤ × ℤ) := {z | a * z.1 ^ d + b * z.2 ^ d = c ∧ z.2 ≠ 0 ∧
      Rat.divInt (a * z.1) z.2 ∈ R}
  let f : ℤ × ℤ → ℚ := fun z => Rat.divInt (a * z.1) z.2
  apply Set.Finite.of_finite_fibers f
  · exact hR.subset (by rintro r ⟨z, hz, rfl⟩; exact hz.2.2)
  · intro r hr
    obtain ⟨w, hw, hwr⟩ := hr
    have hwEq : a * w.1 ^ d + b * w.2 ^ d = c := hw.1
    have hw0 : w.2 ≠ 0 := hw.2.1
    have hC0 : a ^ (d - 1) * c ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) hc
    have hyfin : {y : ℤ | y ^ d = w.2 ^ d}.Finite := by
      let p : ℤ[X] := X ^ d - C (w.2 ^ d)
      have hp : p ≠ 0 := by
        intro hp
        have he := congrArg (fun q : ℤ[X] => q.coeff d) hp
        change (X ^ d - C (w.2 ^ d)).coeff d = (0 : ℤ[X]).coeff d at he
        rw [coeff_sub, coeff_X_pow, if_pos rfl, coeff_C,
          if_neg (by omega : d ≠ 0), coeff_zero] at he
        norm_num at he
      exact (finite_setOf_isRoot hp).subset (by
        intro y hy
        change eval y p = 0
        change y ^ d = w.2 ^ d at hy
        simp [p, hy])
    let g : ℤ × ℤ → ℤ := Prod.snd
    have him : (g '' (s ∩ f ⁻¹' {r})).Finite := by
      apply hyfin.subset
      rintro y ⟨z, hz, rfl⟩
      have hzf : f z = r := hz.2
      have hzeq : a * z.1 ^ d + b * z.2 ^ d = c := hz.1.1
      have hz0 : z.2 ≠ 0 := hz.1.2.1
      have hzt := transformed_ratio_pow d hd a b c z.1 z.2 hz0 hzeq
      have hwt := transformed_ratio_pow d hd a b c w.1 w.2 hw0 hwEq
      have hratio : Rat.divInt (a * z.1) z.2 = Rat.divInt (a * w.1) w.2 := by
        change f z = f w
        rw [hzf, hwr]
      have hcast := congrArg (fun q : ℚ => (q : ℝ)) hratio
      change ((Rat.divInt (a * z.1) z.2 : ℚ) : ℝ) =
        ((Rat.divInt (a * w.1) w.2 : ℚ) : ℝ) at hcast
      rw [hcast] at hzt
      have hzR : (z.2 : ℝ) ^ d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hz0)
      have hwR : (w.2 : ℝ) ^ d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hw0)
      have hpowR : (z.2 : ℝ) ^ d = (w.2 : ℝ) ^ d := by
        have hdiv : (a ^ (d - 1) * c : ℝ) / (z.2 : ℝ) ^ d =
            (a ^ (d - 1) * c : ℝ) / (w.2 : ℝ) ^ d := hzt.symm.trans hwt
        have hmul := (div_eq_div_iff hzR hwR).mp hdiv
        have hC0R : (a ^ (d - 1) * c : ℝ) ≠ 0 := by exact_mod_cast hC0
        exact (mul_left_cancel₀ hC0R hmul).symm
      exact_mod_cast hpowR
    have hinj : Set.InjOn g (s ∩ f ⁻¹' {r}) := by
      intro z hz v hv hyv
      apply Prod.ext
      · have hrat : Rat.divInt (a * z.1) z.2 = Rat.divInt (a * v.1) v.2 := hz.2.trans hv.2.symm
        have hcast := congrArg (fun q : ℚ => (q : ℝ)) hrat
        change ((Rat.divInt (a * z.1) z.2 : ℚ) : ℝ) =
          ((Rat.divInt (a * v.1) v.2 : ℚ) : ℝ) at hcast
        rw [Rat.cast_divInt, Rat.cast_divInt] at hcast
        have hz0 : (z.2 : ℝ) ≠ 0 := by exact_mod_cast hz.1.2.1
        have hv0 : (v.2 : ℝ) ≠ 0 := by exact_mod_cast hv.1.2.1
        have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
        have hyvR : (z.2 : ℝ) = v.2 := by exact_mod_cast hyv
        rw [hyvR] at hcast
        field_simp [hv0] at hcast
        push_cast at hcast
        exact_mod_cast (mul_left_cancel₀ haR hcast)
      · exact hyv
    exact (Set.finite_image_iff hinj).mp him

private theorem pow_gap_of_le (d : ℕ) (hd : 1 ≤ d) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 1 ≤ y) (hxy : x ≤ y) :
    y - x ≤ y ^ d - x ^ d := by
  let S : ℝ := ∑ i ∈ Finset.range d, y ^ i * x ^ (d - 1 - i)
  have hsum : 1 ≤ S := by
    have ht : y ^ (d - 1) ≤ S := by
      have hh := Finset.single_le_sum (s := Finset.range d)
        (f := fun i => y ^ i * x ^ (d - 1 - i))
        (fun i hi => mul_nonneg (pow_nonneg (by linarith : 0 ≤ y) _)
          (pow_nonneg hx _))
        (Finset.mem_range.mpr (by omega : d - 1 < d))
      simpa [S] using hh
    exact (one_le_pow₀ hy).trans ht
  have hfact : (y - x) * S = y ^ d - x ^ d := by
    simpa [S] using (Commute.all y x).mul_geom_sum₂ d
  calc
    y - x = (y - x) * 1 := by ring
    _ ≤ (y - x) * S := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hxy)
    _ = y ^ d - x ^ d := hfact

private theorem abs_sub_le_abs_pow_sub_pow (d : ℕ) (hd : 1 ≤ d)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 1 ≤ v) :
    |u - v| ≤ |u ^ d - v ^ d| := by
  rcases le_total u v with huv | hvu
  · have hh := pow_gap_of_le d hd u v hu hv huv
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv),
      abs_sub_comm (u ^ d), abs_of_nonneg (sub_nonneg.mpr
        (pow_le_pow_left₀ hu huv _))]
    exact hh
  · have hh := pow_gap_of_le d hd v u (by linarith) (hv.trans hvu) hvu
    rw [abs_of_nonneg (sub_nonneg.mpr hvu),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith : 0 ≤ v) hvu _))]
    exact hh

private theorem ratio_den_le_abs (x y : ℤ) (hy : y ≠ 0) :
    ((Rat.divInt x y).den : ℝ) ≤ |(y : ℝ)| := by
  have hdvd : ((Rat.divInt x y).den : ℤ) ∣ y := Rat.den_dvd x y
  have hnat := Int.natAbs_le_of_dvd_ne_zero hdvd hy
  have hcast : (((Rat.divInt x y).den : ℤ).natAbs : ℝ) ≤ (y.natAbs : ℝ) := by
    exact_mod_cast hnat
  simpa only [Int.natAbs_natCast, Int.cast_natCast, Nat.cast_natAbs,
    Int.cast_abs] using hcast

private theorem ratio_pow_gap_abs (d : ℕ) (hd : 1 ≤ d)
    (a b c x y : ℤ) (hy : y ≠ 0)
    (h : a * x ^ d + b * y ^ d = c) :
    |(((Rat.divInt (a * x) y : ℚ) : ℝ) ^ d -
      (-(a ^ (d - 1) * b) : ℝ))| =
      |(a ^ (d - 1) * c : ℝ)| / |(y : ℝ)| ^ d := by
  rw [transformed_ratio_pow d hd a b c x y hy h, abs_div, abs_pow]

/-- The approximation consequence of a solution after taking absolute values.
The sign of the rational slope and the sign of the chosen root must agree. -/
theorem solution_ratio_approx (d : ℕ) (hd : 3 ≤ d)
    (a b c x y : ℤ) (hy : y ≠ 0)
    (h : a * x ^ d + b * y ^ d = c)
    (β : ℝ) (hβ : β ^ d = (-(a ^ (d - 1) * b) : ℝ))
    (hβ1 : 1 ≤ |β|)
    (hsign : 0 ≤ (((Rat.divInt (a * x) y : ℚ) : ℝ) * β) ) :
    |((Rat.divInt (a * x) y : ℚ) : ℝ) - β| ≤
      |(a ^ (d - 1) * c : ℝ)| /
        ((Rat.divInt (a * x) y).den : ℝ) ^ (((d : ℝ) + 3) / 2) := by
  let r : ℝ := ((Rat.divInt (a * x) y : ℚ) : ℝ)
  have habsPow : |β| ^ d = |(-(a ^ (d - 1) * b) : ℝ)| := by
    rw [← abs_pow, hβ]
  have hgap0 := abs_sub_le_abs_pow_sub_pow d (by omega) |r| |β| (abs_nonneg _) hβ1
  have hpowabs : |r| ^ d = |r ^ d| := (abs_pow r d).symm
  have hgap : |(|r| - |β|)| ≤ |r ^ d - β ^ d| := by
    rw [hpowabs, ← abs_pow] at hgap0
    exact hgap0.trans (abs_abs_sub_abs_le_abs_sub _ _)
  have hpabs : |r ^ d - β ^ d| = |(a ^ (d - 1) * c : ℝ)| / |(y : ℝ)| ^ d := by
    rw [hβ]
    exact ratio_pow_gap_abs d (by omega) a b c x y hy h
  have hsignabs : |r - β| = |(|r| - |β|)| := by
    rcases le_total 0 β with hβ0 | hβ0
    · have hr0 : 0 ≤ r := by
        by_contra hr
        have hβpos : 0 < β := by
          rw [abs_of_nonneg hβ0] at hβ1
          linarith
        have : r * β < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hr) hβpos
        linarith
      rw [abs_of_nonneg hr0, abs_of_nonneg hβ0]
    · have hβneg : β < 0 := by
        rw [abs_of_nonpos hβ0] at hβ1
        linarith
      have hr0 : r ≤ 0 := by
        by_contra hr
        have : r * β < 0 := mul_neg_of_pos_of_neg (lt_of_not_ge hr) hβneg
        linarith
      rw [abs_of_nonpos hr0, abs_of_nonpos hβ0]
      rw [abs_sub_comm]
      congr 1
      ring
  rw [hsignabs]
  calc
    _ ≤ |(a ^ (d - 1) * c : ℝ)| / |(y : ℝ)| ^ d := by rw [← hpabs]; exact hgap
    _ ≤ |(a ^ (d - 1) * c : ℝ)| /
        ((Rat.divInt (a * x) y).den : ℝ) ^ (((d : ℝ) + 3) / 2) := by
      have hden : ((Rat.divInt (a * x) y).den : ℝ) ≤ |(y : ℝ)| :=
        ratio_den_le_abs _ _ hy
      have hden1 : 1 ≤ ((Rat.divInt (a * x) y).den : ℝ) := by exact_mod_cast (Rat.divInt (a*x) y).pos
      have he : ((d : ℝ) + 3) / 2 ≤ d := by
        have hdc : (3 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      have hpow : ((Rat.divInt (a * x) y).den : ℝ) ^ (((d : ℝ) + 3) / 2) ≤
          |(y : ℝ)| ^ d := by
        calc
          _ ≤ ((Rat.divInt (a*x) y).den : ℝ) ^ (d : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hden1 he
          _ = ((Rat.divInt (a*x) y).den : ℝ) ^ d := Real.rpow_natCast _ _
          _ ≤ |(y : ℝ)| ^ d := pow_le_pow_left₀ (by positivity) hden _
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hpow

private theorem positive_root_exists (d : ℕ) (hd : 1 ≤ d) (B : ℤ) (hB : 0 < B) :
    ∃ β : ℝ, 1 ≤ β ∧ β ^ d = (B : ℝ) := by
  let β : ℝ := (B : ℝ) ^ ((d : ℝ)⁻¹)
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hβ : β ^ d = (B : ℝ) := Real.rpow_inv_natCast_pow (by positivity) (by omega)
  have hβ1 : 1 ≤ β := by
    dsimp [β]
    exact Real.one_le_rpow hB1 (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact ⟨β, hβ1, hβ⟩

private theorem negative_odd_root_exists (d : ℕ) (hd : 1 ≤ d) (B : ℤ)
    (hB : B < 0) (hodd : Odd d) :
    ∃ β : ℝ, β ≤ -1 ∧ β ^ d = (B : ℝ) := by
  obtain ⟨γ, hγ1, hγ⟩ := positive_root_exists d hd (-B) (by omega)
  refine ⟨-γ, by linarith, ?_⟩
  rw [hodd.neg_pow, hγ]
  push_cast
  ring

/-- If the transformed coefficient has no real `d`th root, every solution has
bounded second coordinate. -/
theorem even_negative_bounded_snd (d : ℕ) (hd : 3 ≤ d) (heven : Even d)
    (a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hB : -(a ^ (d - 1) * b) < 0) :
    {z : ℤ × ℤ | a * z.1 ^ d + b * z.2 ^ d = c}.Finite := by
  let C0 : ℕ := (a ^ (d - 1) * c).natAbs
  let s : Set (ℤ × ℤ) := {z | a * z.1 ^ d + b * z.2 ^ d = c}
  have hsub : s ⊆ {z : ℤ × ℤ | a * z.1 ^ d + b * z.2 ^ d = c ∧ |z.2| ≤ (C0 : ℤ)} := by
    intro z hz
    refine ⟨hz, ?_⟩
    by_contra hnot
    have hy : z.2 ≠ 0 := by
      intro hy0
      apply hnot
      simp [hy0]
    have ht := transformed_ratio_pow d (by omega) a b c z.1 z.2 hy hz
    have hrnonneg : 0 ≤ (((Rat.divInt (a*z.1) z.2 : ℚ) : ℝ) ^ d) := heven.pow_nonneg _
    have hBright : (-(a ^ (d - 1) * b) : ℝ) < 0 := by exact_mod_cast hB
    have hleft : 0 < (((Rat.divInt (a*z.1) z.2 : ℚ) : ℝ) ^ d -
        (-(a ^ (d - 1) * b) : ℝ)) := by linarith
    have hCabs : |(a ^ (d - 1) * c : ℝ)| = (C0 : ℝ) := by
      simp [C0, Nat.cast_natAbs]
    have hygt : (C0 : ℝ) < |(z.2 : ℝ)| := by
      have hgt : (C0 : ℤ) < |z.2| := lt_of_not_ge hnot
      exact_mod_cast hgt
    have hy1 : 1 ≤ |(z.2 : ℝ)| := by exact_mod_cast (Int.one_le_abs hy)
    have hdenpow : (C0 : ℝ) < |(z.2 : ℝ)| ^ d := by
      exact hygt.trans_le (le_self_pow₀ hy1 (by omega))
    have hratio : |(a ^ (d - 1) * c : ℝ)| / |(z.2 : ℝ)| ^ d < 1 := by
      rw [hCabs, div_lt_one (by positivity)]
      exact hdenpow
    have habs := congrArg abs ht
    rw [abs_div, abs_pow, abs_of_pos hleft] at habs
    have hlt : (((Rat.divInt (a*z.1) z.2 : ℚ) : ℝ) ^ d -
        (-(a ^ (d - 1) * b) : ℝ)) < 1 := habs.trans_lt hratio
    have hBint : 1 ≤ (a ^ (d - 1) * b) := by omega
    have hBreal : (1 : ℝ) ≤ a ^ (d - 1) * b := by exact_mod_cast hBint
    linarith
  exact (finite_binomial_bounded_snd d (by omega) a b c ha C0).subset hsub


theorem opposite_sign_bounded_snd (d : ℕ) (hd : 3 ≤ d) (hodd : Odd d)
    (a b c : ℤ) (ha : a ≠ 0) (β : ℝ)
    (hβ : β ^ d = (-(a ^ (d - 1) * b) : ℝ)) (hβ1 : 1 ≤ |β|) :
    {z : ℤ × ℤ | a * z.1 ^ d + b * z.2 ^ d = c ∧ z.2 ≠ 0 ∧
      (((Rat.divInt (a*z.1) z.2 : ℚ) : ℝ) * β) < 0}.Finite := by
  let C0 : ℕ := (a ^ (d - 1) * c).natAbs
  apply (finite_binomial_bounded_snd d (by omega) a b c ha C0).subset
  intro z hz
  refine ⟨hz.1, ?_⟩
  by_contra hnot
  have hygt : (C0 : ℝ) < |(z.2 : ℝ)| := by
    exact_mod_cast (lt_of_not_ge hnot : (C0 : ℤ) < |z.2|)
  have ht := transformed_ratio_pow d (by omega) a b c z.1 z.2 hz.2.1 hz.1
  let r : ℝ := ((Rat.divInt (a*z.1) z.2 : ℚ) : ℝ)
  have hrsign : r ^ d * β ^ d < 0 := by
    rw [← mul_pow]
    exact hodd.pow_neg hz.2.2
  have hopposite : |r ^ d - β ^ d| = |r ^ d| + |β ^ d| := by
    rcases (mul_neg_iff.mp hrsign) with h | h
    · rw [abs_of_pos (by linarith : 0 < r ^ d - β ^ d), abs_of_pos h.1, abs_of_neg h.2]
      ring
    · rw [abs_of_neg (by linarith : r ^ d - β ^ d < 0), abs_of_neg h.1, abs_of_pos h.2]
      ring
  have hleft : 1 ≤ |r ^ d - β ^ d| := by
    rw [hopposite]
    have hb : 1 ≤ |β ^ d| := by rw [abs_pow]; exact one_le_pow₀ hβ1
    exact hb.trans (le_add_of_nonneg_left (abs_nonneg _))
  have hright : |(a ^ (d - 1) * c : ℝ)| / |(z.2 : ℝ)| ^ d < 1 := by
    have h1 : 1 ≤ |(z.2 : ℝ)| := by exact_mod_cast Int.one_le_abs hz.2.1
    rw [div_lt_one (pow_pos (lt_of_lt_of_le zero_lt_one h1) _)]
    have hC : |(a ^ (d-1)*c : ℝ)| = (C0 : ℝ) := by simp [C0, Nat.cast_natAbs]
    rw [hC]
    exact hygt.trans_le (le_self_pow₀ h1 (by omega))
  have habs := congrArg abs ht
  have ht' : r ^ d - β ^ d = (a ^ (d-1)*c : ℝ) / (z.2:ℝ)^d := by
    dsimp [r]
    rw [hβ]
    exact ht
  have habs := congrArg abs ht'
  rw [abs_div, abs_pow] at habs
  exact (not_lt_of_ge hleft) (habs.trans_lt hright)

theorem finite_binomial_of_approx
    (happrox : ∀ (d : ℕ), 3 ≤ d → ∀ (b : ℤ), (¬∃ k : ℤ, k ^ d = b) →
      ∀ (β : ℝ), β ^ d = (b : ℝ) → ∀ C : ℝ,
        {r : ℚ | |(r : ℝ) - β| ≤ C /
          (r.den : ℝ) ^ (((d : ℝ) + 3) / 2)}.Finite)
    (d : ℕ) (hd : 3 ≤ d) (a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    {P : ℤ × ℤ | a * P.1 ^ d + b * P.2 ^ d = c}.Finite := by
  let B : ℤ := -(a ^ (d - 1) * b)
  by_cases hpower : ∃ t : ℤ, t ^ d = B
  · obtain ⟨t, ht⟩ := hpower
    exact finite_binomial_of_power d (by omega) a b c t ha hb hc ht
  · by_cases hBpos : 0 < B
    · obtain ⟨β, hβ1, hβ⟩ := positive_root_exists d (by omega) B hBpos
      have hβ' : β ^ d = (-(a ^ (d - 1) * b) : ℝ) := by simpa [B] using hβ
      let C : ℝ := |(a ^ (d - 1) * c : ℝ)|
      let Rpos : Set ℚ := {r | |(r : ℝ) - β| ≤ C /
        (r.den : ℝ) ^ (((d : ℝ) + 3) / 2)}
      have hRpos : Rpos.Finite := happrox d hd B hpower β hβ C
      have hpos : {z : ℤ × ℤ | a*z.1^d + b*z.2^d=c ∧ z.2≠0 ∧
          0 ≤ (((Rat.divInt (a*z.1) z.2 : ℚ) : ℝ)*β)}.Finite := by
        apply (finite_binomial_of_finite_ratios d (by omega) a b c ha hc Rpos hRpos).subset
        rintro z ⟨heq,hy,hs⟩
        exact ⟨heq,hy,solution_ratio_approx d hd a b c z.1 z.2 hy heq β hβ'
          (by simpa [abs_of_nonneg (by linarith : 0 ≤ β)] using hβ1) hs⟩
      rcases Nat.even_or_odd d with heven | hodd
      · have hβneg : (-β) ^ d = (B : ℝ) := by rw [heven.neg_pow, hβ]
        let Rneg : Set ℚ := {r | |(r : ℝ) - (-β)| ≤ C /
          (r.den : ℝ) ^ (((d : ℝ) + 3) / 2)}
        have hRneg : Rneg.Finite := happrox d hd B hpower (-β) hβneg C
        have hβneg' : (-β) ^ d = (-(a ^ (d - 1) * b) : ℝ) := by simpa [B] using hβneg
        have hneg : {z : ℤ × ℤ | a*z.1^d + b*z.2^d=c ∧ z.2≠0 ∧
            (((Rat.divInt (a*z.1) z.2 : ℚ) : ℝ)*β)<0}.Finite := by
          apply (finite_binomial_of_finite_ratios d (by omega) a b c ha hc Rneg hRneg).subset
          rintro z ⟨heq,hy,hs⟩
          have hs' : 0 ≤ (((Rat.divInt (a*z.1) z.2 : ℚ) : ℝ) * (-β)) := by linarith
          exact ⟨heq,hy,solution_ratio_approx d hd a b c z.1 z.2 hy heq (-β) hβneg'
            (by rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ β)]; exact hβ1) hs'⟩
        have hzero := finite_binomial_bounded_snd d (by omega) a b c ha 0
        apply (hpos.union (hneg.union hzero)).subset
        intro z hz
        by_cases hy : z.2=0
        · exact Or.inr (Or.inr ⟨hz, by simp [hy]⟩)
        · by_cases hs : 0 ≤ (((Rat.divInt (a*z.1) z.2 : ℚ) : ℝ)*β)
          · exact Or.inl ⟨hz,hy,hs⟩
          · exact Or.inr (Or.inl ⟨hz,hy,lt_of_not_ge hs⟩)
      · have hneg := opposite_sign_bounded_snd d hd hodd a b c ha β hβ'
          (by simpa [abs_of_nonneg (by linarith : 0 ≤ β)] using hβ1)
        have hzero := finite_binomial_bounded_snd d (by omega) a b c ha 0
        apply (hpos.union (hneg.union hzero)).subset
        intro z hz
        by_cases hy : z.2=0
        · exact Or.inr (Or.inr ⟨hz, by simp [hy]⟩)
        · by_cases hs : 0 ≤ (((Rat.divInt (a*z.1) z.2 : ℚ) : ℝ)*β)
          · exact Or.inl ⟨hz,hy,hs⟩
          · exact Or.inr (Or.inl ⟨hz,hy,lt_of_not_ge hs⟩)
    · have hBneg : B < 0 := lt_of_le_of_ne (le_of_not_gt hBpos)
          (by intro h; apply hb; dsimp [B] at h; simp only [neg_eq_zero] at h
              exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ha))
      rcases Nat.even_or_odd d with heven | hodd
      · exact even_negative_bounded_snd d hd heven a b c ha hb hc hBneg
      · obtain ⟨β, hβ1, hβ⟩ := negative_odd_root_exists d (by omega) B hBneg hodd
        have hβ' : β ^ d = (-(a ^ (d - 1) * b) : ℝ) := by simpa [B] using hβ
        let C : ℝ := |(a ^ (d - 1) * c : ℝ)|
        let R : Set ℚ := {r | |(r : ℝ) - β| ≤ C /
          (r.den : ℝ) ^ (((d : ℝ) + 3) / 2)}
        have hR : R.Finite := happrox d hd B hpower β hβ C
        have hsame : {z : ℤ × ℤ | a*z.1^d + b*z.2^d=c ∧ z.2≠0 ∧
            0 ≤ (((Rat.divInt (a*z.1) z.2 : ℚ) : ℝ)*β)}.Finite := by
          apply (finite_binomial_of_finite_ratios d (by omega) a b c ha hc R hR).subset
          rintro z ⟨heq,hy,hs⟩
          exact ⟨heq,hy,solution_ratio_approx d hd a b c z.1 z.2 hy heq β hβ'
            (by rw [abs_of_nonpos (by linarith)]; linarith) hs⟩
        have hopp := opposite_sign_bounded_snd d hd hodd a b c ha β hβ'
          (by rw [abs_of_nonpos (by linarith)]; linarith)
        have hzero := finite_binomial_bounded_snd d (by omega) a b c ha 0
        apply (hsame.union (hopp.union hzero)).subset
        intro z hz
        by_cases hy : z.2=0
        · exact Or.inr (Or.inr ⟨hz, by simp [hy]⟩)
        · by_cases hs : 0 ≤ (((Rat.divInt (a*z.1) z.2 : ℚ) : ℝ)*β)
          · exact Or.inl ⟨hz,hy,hs⟩
          · exact Or.inr (Or.inl ⟨hz,hy,lt_of_not_ge hs⟩)

namespace SilvermanTate_P204_ex_5_9.P204_ex_5_9

/-- **Silverman-Tate, Exercise 5.9(b).** The binomial Thue equation has finitely
many integral solutions for nonzero coefficients and constant. -/
theorem statement_b (d : ℕ) (hd : 3 ≤ d) (a b c : ℤ) (ha : a ≠ 0) (hb0 : b ≠ 0) (hc : c ≠ 0)
    (hb : ¬∃ k : ℤ, k ^ d = b) :
    {P : ℤ × ℤ | a * P.1 ^ d + b * P.2 ^ d = c}.Finite := by
  exact finite_binomial_of_approx
    (fun d hd B hB β hβ C => statement_a d hd B hB β hβ C)
    d hd a b c ha hb0 hc

end SilvermanTate_P204_ex_5_9.P204_ex_5_9

#print axioms SilvermanTate_P204_ex_5_9.P204_ex_5_9.statement_a
#print axioms SilvermanTate_P204_ex_5_9.P204_ex_5_9.statement_b
