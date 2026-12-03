/- @problem
id:          NT-0009
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex15
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch11_Ex15.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/18
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped LSeries.notation ArithmeticFunction
open Complex Filter Topology

/-! ### Exercise 11.15 -/
namespace Apostol_Ch11_Ex15

/-- Exercise 15. `∑_{(m,n)=1} 1/(m²n²) = ζ²(2)/ζ(4)`, where the doubly-indexed
sum is over coprime pairs `(m, n)` of positive integers.

NOTE: Apostol also states the general multiple sum
`∑_{(m₁,…,m_r)=1} m₁^{-s₁} ⋯ m_r^{-s_r}` (with each `Re(s_i) > 1`), but only asks
for the explicit value in the displayed `r = 2`, `s₁ = s₂ = 2` case, which we
state. Since `ζ(2)` and `ζ(4)` are real, we take real parts on the right.

In LaTeX:
`\sum_{\substack{m,n\ge 1\\(m,n)=1}}\dfrac{1}{m^{2}n^{2}}=\dfrac{\zeta(2)^{2}}{\zeta(4)}`.

(Apostol Ch.11, Ex. 15) -/
abbrev PosNat := {n : ℕ // 0 < n}
abbrev PosPair := {p : ℕ × ℕ // 0 < p.1 ∧ 0 < p.2}
abbrev CopPosPair := {p : ℕ × ℕ // 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2}

noncomputable def natPosEquiv : ℕ ≃ PosNat where
  toFun n := ⟨n + 1, by omega⟩
  invFun n := n.val - 1
  left_inv n := by simp
  right_inv n := by
    apply Subtype.ext
    exact Nat.sub_add_cancel n.property

noncomputable def pairPosEquiv : PosPair ≃ PosNat × PosNat where
  toFun x := ⟨⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩⟩
  invFun x := ⟨(x.1.val, x.2.val), x.1.property, x.2.property⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

noncomputable def gcdDecompEquiv : PosPair ≃ PosNat × CopPosPair where
  toFun x := by
    let d := x.val.1.gcd x.val.2
    have hd : 0 < d := Nat.gcd_pos_of_pos_left _ x.property.1
    exact ⟨⟨d, hd⟩,
      ⟨(x.val.1 / d, x.val.2 / d),
        Nat.div_pos (Nat.le_of_dvd x.property.1 (Nat.gcd_dvd_left _ _)) hd,
        Nat.div_pos (Nat.le_of_dvd x.property.2 (Nat.gcd_dvd_right _ _)) hd,
        Nat.coprime_div_gcd_div_gcd hd⟩⟩
  invFun x := ⟨(x.1.val * x.2.val.1, x.1.val * x.2.val.2),
    Nat.mul_pos x.1.property x.2.property.1,
    Nat.mul_pos x.1.property x.2.property.2.1⟩
  left_inv x := by
    apply Subtype.ext
    rcases x with ⟨⟨m, n⟩, hm, hn⟩
    change (m.gcd n * (m / m.gcd n), m.gcd n * (n / m.gcd n)) = (m, n)
    apply Prod.ext
    · calc
        m.gcd n * (m / m.gcd n) = (m / m.gcd n) * m.gcd n := Nat.mul_comm _ _
        _ = m := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    · calc
        m.gcd n * (n / m.gcd n) = (n / m.gcd n) * m.gcd n := Nat.mul_comm _ _
        _ = n := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  right_inv x := by
    rcases x with ⟨⟨d, hd⟩, ⟨⟨a, b⟩, ha, hb, hcop⟩⟩
    apply Prod.ext
    · apply Subtype.ext
      change (d * a).gcd (d * b) = d
      rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
    · apply Subtype.ext
      change ((d * a) / ((d * a).gcd (d * b)), (d * b) / ((d * a).gcd (d * b))) = (a, b)
      rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
      rw [Nat.mul_div_cancel_left a hd, Nat.mul_div_cancel_left b hd]

noncomputable def posTerm (n : PosNat) : ℝ := 1 / (n.val : ℝ) ^ 2
noncomputable def allPairTerm (p : PosPair) : ℝ :=
  posTerm ⟨p.val.1, p.property.1⟩ * posTerm ⟨p.val.2, p.property.2⟩
noncomputable def copPairTerm (p : CopPosPair) : ℝ :=
  posTerm ⟨p.val.1, p.property.1⟩ * posTerm ⟨p.val.2, p.property.2.1⟩
noncomputable def gcdTerm (p : PosNat × CopPosPair) : ℝ :=
  (1 / (p.1.val : ℝ) ^ 4) * copPairTerm p.2

lemma summablePosTerm : Summable posTerm := by
  have h : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hs := h.comp_injective Nat.succ_injective
  exact (natPosEquiv.summable_iff).mp hs

lemma normPosTerm (n : PosNat) : posTerm n = ‖posTerm n‖ := by
  have hn : 0 ≤ posTerm n := by dsimp [posTerm]; positivity
  calc
    posTerm n = |posTerm n| := (abs_of_nonneg hn).symm
    _ = ‖posTerm n‖ := (Real.norm_eq_abs _).symm

lemma posSumTwo : (∑' n : PosNat, posTerm n) = (riemannZeta (2 : ℂ)).re := by
  have hnat : (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2) = Real.pi ^ 2 / 6 := by
    have h := hasSum_zeta_two.tsum_eq
    rw [Summable.tsum_eq_zero_add hasSum_zeta_two.summable] at h
    simpa using h
  calc
    (∑' n : PosNat, posTerm n) = ∑' n : ℕ, posTerm (natPosEquiv n) :=
      (natPosEquiv.tsum_eq (fun n : PosNat => posTerm n)).symm
    _ = ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
      apply tsum_congr
      intro n
      simp [posTerm, natPosEquiv]
    _ = Real.pi ^ 2 / 6 := hnat
    _ = (riemannZeta (2 : ℂ)).re := by rw [riemannZeta_two]; norm_cast

lemma posSumFour : (∑' n : PosNat, (1 : ℝ) / (n.val : ℝ) ^ 4) =
    (riemannZeta (4 : ℂ)).re := by
  have hnat : (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 4) = Real.pi ^ 4 / 90 := by
    have h := hasSum_zeta_four.tsum_eq
    rw [Summable.tsum_eq_zero_add hasSum_zeta_four.summable] at h
    simpa using h
  calc
    (∑' n : PosNat, (1 : ℝ) / (n.val : ℝ) ^ 4) =
        ∑' n : ℕ, (1 : ℝ) / (natPosEquiv n).val ^ 4 :=
      (natPosEquiv.tsum_eq (fun n : PosNat => (1 : ℝ) / (n.val : ℝ) ^ 4)).symm
    _ = ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 4 := by
      apply tsum_congr
      intro n
      simp [natPosEquiv]
    _ = Real.pi ^ 4 / 90 := hnat
    _ = (riemannZeta (4 : ℂ)).re := by rw [riemannZeta_four]; norm_cast

lemma allPairSummable : Summable allPairTerm := by
  have hnorm : Summable (fun n : PosNat => ‖posTerm n‖) :=
    summablePosTerm.congr normPosTerm
  have hprod := summable_mul_of_summable_norm hnorm hnorm
  change Summable (fun p : PosPair => posTerm (pairPosEquiv p).1 * posTerm (pairPosEquiv p).2)
  exact (pairPosEquiv.summable_iff).mpr hprod

lemma allPairSum : (∑' p : PosPair, allPairTerm p) = (riemannZeta (2 : ℂ)).re ^ 2 := by
  have hf := summablePosTerm
  have hnorm : Summable (fun n : PosNat => ‖posTerm n‖) := hf.congr normPosTerm
  have hprod : Summable (fun p : PosNat × PosNat => posTerm p.1 * posTerm p.2) :=
    summable_mul_of_summable_norm hnorm hnorm
  calc
    (∑' p : PosPair, allPairTerm p) = ∑' p : PosNat × PosNat, posTerm p.1 * posTerm p.2 := by
      change (∑' p : PosPair, posTerm (pairPosEquiv p).1 * posTerm (pairPosEquiv p).2) = _
      exact pairPosEquiv.tsum_eq (fun p : PosNat × PosNat => posTerm p.1 * posTerm p.2)
    _ = ∑' a : PosNat, ∑' b : PosNat, posTerm a * posTerm b := hprod.tsum_prod
    _ = ∑' a : PosNat, posTerm a * (∑' b : PosNat, posTerm b) := by
      congr 1
      funext a
      rw [tsum_mul_left]
    _ = (∑' a : PosNat, posTerm a) * (∑' b : PosNat, posTerm b) := by
      rw [hf.tsum_mul_right]
    _ = (riemannZeta (2 : ℂ)).re ^ 2 := by rw [posSumTwo]; ring

lemma gcdFactorTerm (p : PosPair) : allPairTerm p = gcdTerm (gcdDecompEquiv p) := by
  rcases p with ⟨⟨m, n⟩, hm, hn⟩
  let d := m.gcd n
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hm
  have hdm : d ∣ m := by dsimp [d]; exact Nat.gcd_dvd_left m n
  have hdn : d ∣ n := by dsimp [d]; exact Nat.gcd_dvd_right m n
  have ha : m = d * (m / d) := by
    calc
      m = (m / d) * d := (Nat.div_mul_cancel (n := d) (m := m) hdm).symm
      _ = d * (m / d) := Nat.mul_comm _ _
  have hb : n = d * (n / d) := by
    calc
      n = (n / d) * d := (Nat.div_mul_cancel (n := d) (m := n) hdn).symm
      _ = d * (n / d) := Nat.mul_comm _ _
  change (1 / (m : ℝ) ^ 2) * (1 / (n : ℝ) ^ 2) =
    (1 / (d : ℝ) ^ 4) * ((1 / ((m / d : ℕ) : ℝ) ^ 2) * (1 / ((n / d : ℕ) : ℝ) ^ 2))
  have hma : (m : ℝ) = (d : ℝ) * (m / d : ℕ) := by exact_mod_cast ha
  have hna : (n : ℝ) = (d : ℝ) * (n / d : ℕ) := by exact_mod_cast hb
  rw [hma, hna]
  have hdc : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hac : ((m / d : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.div_pos (Nat.le_of_dvd hm hdm) hd).ne'
  have hbc : ((n / d : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.div_pos (Nat.le_of_dvd hn hdn) hd).ne'
  field_simp [hdc, hac, hbc]

lemma copPairSummable : Summable copPairTerm := by
  let S : Set PosPair := {p | Nat.Coprime p.val.1 p.val.2}
  have hsub : Summable (fun p : S => allPairTerm p.val) := allPairSummable.subtype S
  let e : CopPosPair ≃ S := {
    toFun := fun x => ⟨⟨x.val, x.property.1, x.property.2.1⟩, x.property.2.2⟩
    invFun := fun x => ⟨x.val.val, x.val.property.1, x.val.property.2, x.property⟩
    left_inv := by intro x; apply Subtype.ext; rfl
    right_inv := by intro x; apply Subtype.ext; rfl }
  have he : (fun x : CopPosPair => allPairTerm (e x).val) = copPairTerm := by
    funext x
    rfl
  rw [← he]
  have h := (e.summable_iff).mpr hsub
  simpa [he] using h

lemma summableGcdTerm : Summable gcdTerm := by
  apply (gcdDecompEquiv.summable_iff).mp
  exact allPairSummable.congr gcdFactorTerm

lemma sumFactor :
    (∑' p : PosPair, allPairTerm p) =
      (∑' d : PosNat, (1 : ℝ) / (d.val : ℝ) ^ 4) * (∑' p : CopPosPair, copPairTerm p) := by
  calc
    (∑' p : PosPair, allPairTerm p) = ∑' q : PosNat × CopPosPair, gcdTerm q := by
      calc
        _ = ∑' p : PosPair, gcdTerm (gcdDecompEquiv p) := tsum_congr gcdFactorTerm
        _ = _ := gcdDecompEquiv.tsum_eq gcdTerm
    _ = ∑' d : PosNat, ∑' p : CopPosPair,
          (1 / (d.val : ℝ) ^ 4) * copPairTerm p := summableGcdTerm.tsum_prod
    _ = ∑' d : PosNat, (1 / (d.val : ℝ) ^ 4) * (∑' p : CopPosPair, copPairTerm p) := by
      congr 1
      funext d
      rw [tsum_mul_left]
    _ = (∑' d : PosNat, (1 : ℝ) / (d.val : ℝ) ^ 4) *
          (∑' p : CopPosPair, copPairTerm p) := by
      have hd : Summable (fun d : PosNat => (1 : ℝ) / (d.val : ℝ) ^ 4) := by
        have h : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 4) :=
          Real.summable_one_div_nat_pow.mpr (by norm_num)
        exact (natPosEquiv.summable_iff).mp (h.comp_injective Nat.succ_injective)
      exact hd.tsum_mul_right _

lemma coprimePairSum :
    (∑' p : CopPosPair, copPairTerm p) =
      (riemannZeta (2 : ℂ)).re ^ 2 / (riemannZeta (4 : ℂ)).re := by
  have h := allPairSum
  rw [sumFactor, posSumFour] at h
  have hz : (riemannZeta (4 : ℂ)).re ≠ 0 :=
    (riemannZeta_re_pos_of_one_lt (by norm_num : (1 : ℝ) < 4)).ne'
  field_simp [hz] at h ⊢
  linarith

theorem statement :
    ∑' p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Nat.Coprime p.1 p.2},
        (1 : ℝ) / ((p : ℕ × ℕ).1 ^ 2 * (p : ℕ × ℕ).2 ^ 2)
      = (riemannZeta 2).re ^ 2 / (riemannZeta 4).re := by
  let T := {p : ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Nat.Coprime p.1 p.2}
  let e : T ≃ CopPosPair := {
    toFun := fun x => ⟨x.val, by omega, by omega, x.property.2.2⟩
    invFun := fun x => ⟨x.val, by omega, by omega, x.property.2.2⟩
    left_inv := by intro x; apply Subtype.ext; rfl
    right_inv := by intro x; apply Subtype.ext; rfl }
  calc
    (∑' p : T, (1 : ℝ) / (p.val.1 ^ 2 * p.val.2 ^ 2))
        = ∑' p : T, copPairTerm (e p) := by
            apply tsum_congr
            intro p
            change (1 : ℝ) / ((p.val.1 : ℝ) ^ 2 * (p.val.2 : ℝ) ^ 2) =
              (1 / (p.val.1 : ℝ) ^ 2) * (1 / (p.val.2 : ℝ) ^ 2)
            have hp : (p.val.1 : ℝ) ≠ 0 := by exact_mod_cast (show p.val.1 ≠ 0 by omega)
            have hq : (p.val.2 : ℝ) ≠ 0 := by exact_mod_cast (show p.val.2 ≠ 0 by omega)
            field_simp [hp, hq]
    _ = ∑' p : CopPosPair, copPairTerm p := e.tsum_eq copPairTerm
    _ = (riemannZeta 2).re ^ 2 / (riemannZeta 4).re := coprimePairSum

end Apostol_Ch11_Ex15
