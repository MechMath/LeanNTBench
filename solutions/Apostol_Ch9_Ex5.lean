/- @problem
id:          NT-0045
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex5
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch9_Ex5.lean
status:      staging
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/54
upstream:
reviewed_by:
defects:
-/
import Mathlib

open scoped BigOperators

namespace Apostol_Ch9_Ex5

/-- The sum of the quadratic character on a translated quadratic. -/
private theorem quadraticChar_sum_mul_add_one (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) :
    (∑ a : ZMod p, quadraticChar (ZMod p) a * quadraticChar (ZMod p) (a + 1)) = -1 := by
  classical
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp
  have hsum : ∑ a : ZMod p, quadraticChar (ZMod p) a = 0 := quadraticChar_sum_zero hchar
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast hz)
    have hp_le : p ≤ 2 := Nat.le_of_dvd (by omega) hd
    have hp' : p.Prime := Fact.out
    have hp_two : 2 ≤ p := hp'.two_le
    omega
  have hsumErase :
      ∑ a ∈ Finset.univ.erase (1 : ZMod p), quadraticChar (ZMod p) a = -1 := by
    have h := (Finset.add_sum_erase Finset.univ
      (fun a : ZMod p => quadraticChar (ZMod p) a) (Finset.mem_univ (1 : ZMod p))).trans hsum
    simp only [quadraticChar_apply, quadraticCharFun_one] at h
    change 1 + (∑ a ∈ Finset.univ.erase (1 : ZMod p), quadraticChar (ZMod p) a) = 0 at h
    linarith
  have hsumEraseNeg :
      ∑ a ∈ Finset.univ.erase (-1 : ZMod p),
        quadraticChar (ZMod p) a * quadraticChar (ZMod p) (a + 1) = -1 := by
    rw [← hsumErase]
    refine Finset.sum_bij' (s := Finset.univ.erase (-1 : ZMod p))
      (t := Finset.univ.erase (1 : ZMod p))
      (f := fun a : ZMod p => quadraticChar (ZMod p) a * quadraticChar (ZMod p) (a + 1))
      (g := fun b : ZMod p => quadraticChar (ZMod p) b)
      (fun a _ => a / (a + 1)) (fun b _ => b / (1 - b)) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_erase, Finset.mem_univ, true_and] at ha ⊢
      constructor
      · intro hh
        have hden : a + 1 ≠ 0 := by
          intro hd
          apply ha.1
          linear_combination hd
        have hh' : a = a + 1 := by
          field_simp [hden] at hh
          exact hh
        have hbad : (0 : ZMod p) = 1 := by linear_combination hh'
        exact one_ne_zero hbad.symm
      · trivial
    · intro b hb
      simp only [Finset.mem_erase, Finset.mem_univ, true_and] at hb ⊢
      constructor
      · intro hh
        have hden : 1 - b ≠ 0 := by
          intro hd
          exact hb.1 (sub_eq_zero.mp hd).symm
        have hh' : b = -(1 - b) := by
          field_simp [hden] at hh
          exact hh
        have hbad : (1 : ZMod p) = 0 := by linear_combination hh'
        have hbad₂ : (2 : ZMod p) = 0 := by
          rw [show (2 : ZMod p) = 1 + 1 by norm_num, hbad]
          simp
        exact htwo hbad₂
      · trivial
    · intro a ha
      simp only [Finset.mem_erase, Finset.mem_univ] at ha
      have hden : a + 1 ≠ 0 := by
        intro hd
        exact ha.1 (add_eq_zero_iff_eq_neg.mp hd)
      field_simp [hden]
      ring
    · intro b hb
      simp only [Finset.mem_erase, Finset.mem_univ] at hb
      have hden : 1 - b ≠ 0 := by
        intro hd
        exact hb.1 (sub_eq_zero.mp hd).symm
      field_simp [hden]
      ring
    · intro a ha
      simp only [Finset.mem_erase, Finset.mem_univ] at ha
      have hden : a + 1 ≠ 0 := by
        intro hd
        exact ha.1 (add_eq_zero_iff_eq_neg.mp hd)
      have hsq := quadraticChar_sq_one' (F := ZMod p) hden
      calc
        quadraticChar (ZMod p) a * quadraticChar (ZMod p) (a + 1) =
            quadraticChar (ZMod p) (a * (a + 1)) := by rw [map_mul]
        _ = quadraticChar (ZMod p) ((a / (a + 1)) * (a + 1) ^ 2) := by
          congr 1
          field_simp
        _ = quadraticChar (ZMod p) (a / (a + 1)) *
            quadraticChar (ZMod p) ((a + 1) ^ 2) := by rw [map_mul]
        _ = quadraticChar (ZMod p) (a / (a + 1)) := by rw [hsq, mul_one]
  rw [← Finset.add_sum_erase Finset.univ
    (fun a : ZMod p => quadraticChar (ZMod p) a * quadraticChar (ZMod p) (a + 1))
    (Finset.mem_univ (-1 : ZMod p)), hsumEraseNeg]
  simp

private theorem sum_Icc_cast_eq_univ (p : ℕ) [Fact p.Prime] (hp : 0 < p)
    (f : ZMod p → ℤ) :
    (∑ x ∈ Finset.Icc 0 (p - 1), f (x : ZMod p)) = ∑ z : ZMod p, f z := by
  classical
  refine Finset.sum_bij' (s := Finset.Icc 0 (p - 1)) (t := Finset.univ)
    (f := fun x : ℕ => f (x : ZMod p)) (g := f)
    (fun x _ => (x : ZMod p)) (fun z _ => z.val) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp
  · intro z hz
    simp only [Finset.mem_Icc]
    constructor
    · exact Nat.zero_le _
    · exact Nat.le_pred_of_lt z.val_lt
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    simpa using (Nat.mod_eq_of_lt (show x < p by omega))
  · intro z hz
    exact ZMod.natCast_zmod_val z
  · intro x hx
    rfl

private theorem sum_Icc_split (p : ℕ) (hp : 3 ≤ p) (f : ZMod p → ℤ) :
    (∑ x ∈ Finset.Icc 0 (p - 1), f (x : ZMod p)) =
      f 0 + (∑ x ∈ Finset.Icc 1 (p - 2), f (x : ZMod p)) + f ((p - 1 : ℕ) : ZMod p) := by
  classical
  have hs : Finset.Icc 0 (p - 1) =
      insert 0 (insert (p - 1) (Finset.Icc 1 (p - 2))) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hs]
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 (p - 2) := by simp
  have he : p - 1 ∉ Finset.Icc 1 (p - 2) := by
    simp only [Finset.mem_Icc]
    omega
  have h0' : (0 : ℕ) ∉ insert (p - 1) (Finset.Icc 1 (p - 2)) := by
    simp only [Finset.mem_insert, not_or]
    constructor
    · omega
    · exact h0
  rw [Finset.sum_insert h0', Finset.sum_insert he]
  ring_nf

/-- The counting function `N(α, β)`: the number of integers `x` among `1, 2, …, p-2`
such that `(x | p) = α` and `(x+1 | p) = β`. -/
def N (p : ℕ) [Fact p.Prime] (α β : ℤ) : ℕ :=
  ((Finset.Icc 1 (p - 2)).filter
    (fun x : ℕ => legendreSym p x = α ∧ legendreSym p (x + 1) = β)).card

/-- **Exercise 5(a)** (Apostol Ch.9, Ex. 5).
Let `α` and `β` be integers whose possible values are `±1`, and let `p` be an odd
prime.  Let `N(α, β)` denote the number of integers `x` among `1, 2, …, p-2` such
that `(x | p) = α` and `(x+1 | p) = β`.  Then
`4 N(α, β) = ∑_{x=1}^{p-2} {1 + α(x | p)} {1 + β(x+1 | p)}`. -/
theorem statement_a (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (α β : ℤ)
    (hα : α = 1 ∨ α = -1) (hβ : β = 1 ∨ β = -1) :
    4 * (N p α β : ℤ) =
      ∑ x ∈ Finset.Icc 1 (p - 2),
        (1 + α * legendreSym p x) * (1 + β * legendreSym p (x + 1)) := by
  classical
  let s := Finset.Icc 1 (p - 2)
  have hp' : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have h2 : 2 ≤ p := hp'.two_le
    omega
  have hterm (x : ℕ) (hx : x ∈ s) :
      (1 + α * legendreSym p x) * (1 + β * legendreSym p (x + 1)) =
        if legendreSym p x = α ∧ legendreSym p (x + 1) = β then 4 else 0 := by
    have hx' : x ∈ Finset.Icc 1 (p - 2) := hx
    simp only [Finset.mem_Icc] at hx'
    have hx0 : (x : ZMod p) ≠ 0 := by
      intro h
      have hd : p ∣ x := (ZMod.natCast_eq_zero_iff x p).mp h
      have hpx : p ≤ x := Nat.le_of_dvd (by omega) hd
      omega
    have hx1 : ((x + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h
      have hd : p ∣ x + 1 := (ZMod.natCast_eq_zero_iff (x + 1) p).mp h
      have hpx : p ≤ x + 1 := Nat.le_of_dvd (by omega) hd
      omega
    have hu := legendreSym.eq_one_or_neg_one p (a := (x : ℤ)) (by exact_mod_cast hx0)
    have hv := legendreSym.eq_one_or_neg_one p (a := ((x + 1 : ℕ) : ℤ)) (by exact_mod_cast hx1)
    have hv' : legendreSym p ((x : ℤ) + 1) = 1 ∨
        legendreSym p ((x : ℤ) + 1) = -1 := by
      simpa only [Nat.cast_add, Nat.cast_one] using hv
    change (1 + α * legendreSym p (x : ℤ)) *
      (1 + β * legendreSym p ((x + 1 : ℕ) : ℤ)) = _
    rcases hα with hα | hα <;> rw [hα]
    · rcases hβ with hβ | hβ <;> rw [hβ]
      · rcases hu with hu | hu <;> rcases hv' with hv | hv <;>
          simp [hu, hv]
      · rcases hu with hu | hu <;> rcases hv' with hv | hv <;>
          simp [hu, hv]
    · rcases hβ with hβ | hβ <;> rw [hβ]
      · rcases hu with hu | hu <;> rcases hv' with hv | hv <;>
          simp [hu, hv]
      · rcases hu with hu | hu <;> rcases hv' with hv | hv <;>
          simp [hu, hv]
  have hcount : (N p α β : ℤ) =
      ∑ x ∈ s, (if legendreSym p x = α ∧ legendreSym p (x + 1) = β then 1 else 0) := by
    change (((s.filter (fun x : ℕ => legendreSym p x = α ∧ legendreSym p (x + 1) = β)).card : ℕ) : ℤ) = _
    rw [Finset.card_filter]
    norm_cast
  calc
    4 * (N p α β : ℤ) =
        4 * ∑ x ∈ s,
          (if legendreSym p x = α ∧ legendreSym p (x + 1) = β then 1 else 0) := by rw [hcount]
    _ = ∑ x ∈ s,
          (1 + α * legendreSym p x) * (1 + β * legendreSym p (x + 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [hterm x hx]
      split_ifs <;> ring
    _ = ∑ x ∈ Finset.Icc 1 (p - 2),
          (1 + α * legendreSym p x) * (1 + β * legendreSym p (x + 1)) := by rfl

/-- **Exercise 5(b)** (Apostol Ch.9, Ex. 5).
Using Exercise 4, deduce the closed form
`4 N(α, β) = p - 2 - β - αβ - α(-1 | p)`. -/
theorem statement_b (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (α β : ℤ)
    (hα : α = 1 ∨ α = -1) (hβ : β = 1 ∨ β = -1) :
    4 * (N p α β : ℤ) =
      (p : ℤ) - 2 - β - α * β - α * legendreSym p (-1) := by
  classical
  have hp' : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hp'.two_le
    omega
  have hp0 : 0 < p := by omega
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp
  have hsumχ : ∑ z : ZMod p, quadraticChar (ZMod p) z = 0 :=
    quadraticChar_sum_zero hchar
  have hshiftχ :
      ∑ z : ZMod p, quadraticChar (ZMod p) (z + 1) = 0 := by
    have hbij :
        (∑ z : ZMod p, quadraticChar (ZMod p) (z + 1)) =
          ∑ z : ZMod p, quadraticChar (ZMod p) z := by
      refine Finset.sum_bij' (s := Finset.univ) (t := Finset.univ)
        (f := fun z : ZMod p => quadraticChar (ZMod p) (z + 1))
        (g := fun z : ZMod p => quadraticChar (ZMod p) z)
        (fun z _ => z + 1) (fun z _ => z - 1) ?_ ?_ ?_ ?_ ?_
      · intro z hz
        simp
      · intro z hz
        simp
      · intro z hz
        simp
      · intro z hz
        simp
      · intro z hz
        rfl
    rw [hbij, hsumχ]
  have hpcast : ((p - 1 : ℕ) : ZMod p) = -1 := by
    have h : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
      calc
        ((p - 1 : ℕ) : ZMod p) + 1 = (p : ZMod p) := by
          have hn : p - 1 + 1 = p := by omega
          have hc : ((p - 1 + 1 : ℕ) : ZMod p) = (p : ZMod p) :=
            congrArg (fun n : ℕ => (n : ZMod p)) hn
          simpa only [Nat.cast_add, Nat.cast_one] using hc
        _ = 0 := by simp
    linear_combination h
  have hbaseχ :
      (∑ x ∈ Finset.Icc 0 (p - 1),
        legendreSym p (x : ℕ)) = 0 := by
    calc
      _ = ∑ z : ZMod p, quadraticChar (ZMod p) z := by
        simpa [legendreSym] using
          (sum_Icc_cast_eq_univ p hp0 (fun z => quadraticChar (ZMod p) z))
      _ = 0 := hsumχ
  have hbaseShift :
      (∑ x ∈ Finset.Icc 0 (p - 1),
        legendreSym p (x + 1 : ℕ)) = 0 := by
    calc
      _ = ∑ z : ZMod p, quadraticChar (ZMod p) (z + 1) := by
        simpa [legendreSym] using
          (sum_Icc_cast_eq_univ p hp0 (fun z => quadraticChar (ZMod p) (z + 1)))
      _ = 0 := hshiftχ
  have hbaseProd :
      (∑ x ∈ Finset.Icc 0 (p - 1),
        legendreSym p (x : ℕ) * legendreSym p (x + 1 : ℕ)) = -1 := by
    calc
      _ = ∑ z : ZMod p,
          quadraticChar (ZMod p) z * quadraticChar (ZMod p) (z + 1) := by
        simpa [legendreSym] using
          (sum_Icc_cast_eq_univ p hp0 (fun z =>
            quadraticChar (ZMod p) z * quadraticChar (ZMod p) (z + 1)))
      _ = -1 := quadraticChar_sum_mul_add_one p hp
  have hsumX :
      (∑ x ∈ Finset.Icc 1 (p - 2), legendreSym p x) =
        -legendreSym p (-1) := by
    have hsplit := sum_Icc_split p hp3 (fun z => quadraticChar (ZMod p) z)
    have hmid :
        (∑ x ∈ Finset.Icc 1 (p - 2), quadraticChar (ZMod p) (x : ZMod p)) =
          ∑ x ∈ Finset.Icc 1 (p - 2), legendreSym p x := by
      simp [legendreSym]
    have hfull :
        (∑ x ∈ Finset.Icc 0 (p - 1), quadraticChar (ZMod p) (x : ZMod p)) =
          ∑ x ∈ Finset.Icc 0 (p - 1), legendreSym p x := by simp [legendreSym]
    rw [hfull, hbaseχ, hmid, hpcast] at hsplit
    simp only [quadraticChar_zero, zero_add] at hsplit
    rw [show quadraticChar (ZMod p) (-1) = legendreSym p (-1) by simp [legendreSym]] at hsplit
    linarith
  have hsumY :
      (∑ x ∈ Finset.Icc 1 (p - 2), legendreSym p (x + 1 : ℕ)) = -1 := by
    have hsplit := sum_Icc_split p hp3
      (fun z => quadraticChar (ZMod p) (z + 1))
    have hmid :
        (∑ x ∈ Finset.Icc 1 (p - 2),
          quadraticChar (ZMod p) ((x : ZMod p) + 1)) =
          ∑ x ∈ Finset.Icc 1 (p - 2), legendreSym p (x + 1 : ℕ) := by
      simp [legendreSym]
    have hfull :
        (∑ x ∈ Finset.Icc 0 (p - 1),
          quadraticChar (ZMod p) ((x : ZMod p) + 1)) =
          ∑ x ∈ Finset.Icc 0 (p - 1), legendreSym p (x + 1 : ℕ) := by
      simp [legendreSym]
    rw [hfull, hbaseShift, hmid, hpcast] at hsplit
    simp only [quadraticChar_apply, quadraticCharFun_one, quadraticCharFun_zero,
      neg_add_cancel, zero_add, add_zero] at hsplit
    linarith
  have hsumXY :
      (∑ x ∈ Finset.Icc 1 (p - 2),
        legendreSym p x * legendreSym p (x + 1 : ℕ)) = -1 := by
    have hsplit := sum_Icc_split p hp3 (fun z =>
      quadraticChar (ZMod p) z * quadraticChar (ZMod p) (z + 1))
    have hmid :
        (∑ x ∈ Finset.Icc 1 (p - 2),
          quadraticChar (ZMod p) (x : ZMod p) *
            quadraticChar (ZMod p) ((x : ZMod p) + 1)) =
          ∑ x ∈ Finset.Icc 1 (p - 2),
            legendreSym p x * legendreSym p (x + 1 : ℕ) := by
      simp [legendreSym]
    have hfull :
        (∑ x ∈ Finset.Icc 0 (p - 1),
          quadraticChar (ZMod p) (x : ZMod p) *
            quadraticChar (ZMod p) ((x : ZMod p) + 1)) =
          ∑ x ∈ Finset.Icc 0 (p - 1),
            legendreSym p x * legendreSym p (x + 1 : ℕ) := by
      simp [legendreSym]
    rw [hfull, hbaseProd, hmid, hpcast] at hsplit
    simp only [quadraticChar_apply, quadraticCharFun_one, quadraticCharFun_zero,
      neg_add_cancel, zero_mul, mul_zero, zero_add, add_zero] at hsplit
    exact hsplit.symm
  have hcard : (Finset.Icc 1 (p - 2)).card = p - 2 := by
    simp
  have hcardZ : ((Finset.Icc 1 (p - 2)).card : ℤ) = (p : ℤ) - 2 := by
    rw [hcard]
    rw [Nat.cast_sub (by omega)]
    simp
  have hexpand :
      (∑ x ∈ Finset.Icc 1 (p - 2),
        (1 + α * legendreSym p x) *
          (1 + β * legendreSym p (x + 1 : ℕ))) =
        (p : ℤ) - 2 + α *
          (∑ x ∈ Finset.Icc 1 (p - 2), legendreSym p x) +
          β * (∑ x ∈ Finset.Icc 1 (p - 2), legendreSym p (x + 1 : ℕ)) +
          (α * β) * (∑ x ∈ Finset.Icc 1 (p - 2),
            legendreSym p x * legendreSym p (x + 1 : ℕ)) := by
    calc
      _ = ∑ x ∈ Finset.Icc 1 (p - 2),
          (1 + α * legendreSym p x + β * legendreSym p (x + 1 : ℕ) +
            (α * β) * (legendreSym p x * legendreSym p (x + 1 : ℕ))) := by
        apply Finset.sum_congr rfl
        intro x hx
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
        simp [hcard]
        rw [Nat.cast_sub (by omega)]
        simp
  have hexpand' :
      (∑ x ∈ Finset.Icc 1 (p - 2),
        (1 + α * legendreSym p x) *
          (1 + β * legendreSym p (x + 1))) =
        (p : ℤ) - 2 + α *
          (∑ x ∈ Finset.Icc 1 (p - 2), legendreSym p x) +
          β * (∑ x ∈ Finset.Icc 1 (p - 2), legendreSym p (x + 1)) +
          (α * β) * (∑ x ∈ Finset.Icc 1 (p - 2),
            legendreSym p x * legendreSym p (x + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hexpand
  have hsumY' :
      (∑ x ∈ Finset.Icc 1 (p - 2), legendreSym p (x + 1)) = -1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using hsumY
  have hsumXY' :
      (∑ x ∈ Finset.Icc 1 (p - 2),
        legendreSym p x * legendreSym p (x + 1)) = -1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using hsumXY
  calc
    _ = ∑ x ∈ Finset.Icc 1 (p - 2),
        (1 + α * legendreSym p x) * (1 + β * legendreSym p (x + 1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (statement_a p (by omega) α β hα hβ)
    _ = (p : ℤ) - 2 - β - α * β - α * legendreSym p (-1) := by
      rw [hexpand', hsumX, hsumY', hsumXY']
      ring

end Apostol_Ch9_Ex5
