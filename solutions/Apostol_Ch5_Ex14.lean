import Mathlib

namespace Apostol_Ch5_Ex14

theorem statement (a b x₀ : ℕ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x₀)
    (x : ℕ → ℕ) (hx0 : x 0 = x₀)
    (hrec : ∀ n, 1 ≤ n → x n = a * x (n - 1) + b) :
    ∃ n, ¬ (x n).Prime := by
  by_contra h
  push_neg at h
  let p := x 1
  have hp : p.Prime := by simpa [p] using h 1
  letI : Fact p.Prime := ⟨hp⟩
  let A : ZMod p := a
  let B : ZMod p := b
  have hy1 : (x 1 : ZMod p) = 0 := by
    simp [p]
  have hrecZ (n : ℕ) (hn : 1 ≤ n) :
      (x n : ZMod p) = A * (x (n - 1) : ZMod p) + B := by
    rw [hrec n hn]
    simp [A, B]
  have hform : ∀ n : ℕ,
      (x n : ZMod p) = A ^ n * (x 0 : ZMod p) +
        B * ∑ i ∈ Finset.range n, A ^ i := by
    have hshift : ∀ n : ℕ,
        A * (∑ i ∈ Finset.range n, A ^ i) + 1 =
          ∑ i ∈ Finset.range (n + 1), A ^ i := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        simp only [Finset.sum_range_succ] at ih ⊢
        calc
          A * (∑ i ∈ Finset.range n, A ^ i + A ^ n) + 1 =
              (A * ∑ i ∈ Finset.range n, A ^ i + 1) + A ^ (n + 1) := by
                simp only [pow_succ]
                ring
          _ = (∑ i ∈ Finset.range n, A ^ i + A ^ n) + A ^ (n + 1) := by rw [ih]
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hr := hrecZ (n + 1) (by omega)
      rw [hr]
      simp only [Nat.add_sub_cancel, ih, pow_succ]
      calc
        A * (A ^ n * (x 0 : ZMod p) + B *
            ∑ i ∈ Finset.range n, A ^ i) + B =
            A ^ n * A * (x 0 : ZMod p) + B *
              (A * ∑ i ∈ Finset.range n, A ^ i + 1) := by ring
        _ = A ^ n * A * (x 0 : ZMod p) + B *
              ∑ i ∈ Finset.range (n + 1), A ^ i := by rw [hshift n]
  have hpos : ∀ n, 0 < x n := by
    intro n
    induction n with
    | zero => simpa [hx0] using hx
    | succ n ih =>
      rw [hrec (n + 1) (by omega)]
      positivity
  have hinc : ∀ n, 1 ≤ n → x n < x (n + 1) := by
    intro n hn
    rw [hrec (n + 1) (by omega)]
    have ha1 : 1 ≤ a := ha
    have hxpn : 0 < x n := hpos n
    have hmul : x n ≤ a * x n := by
      have := Nat.mul_le_mul_right (x n) ha1
      simpa using this
    have hsum : x n < a * x n + b := by omega
    exact hsum
  have hle : ∀ n, 1 ≤ n → x 1 ≤ x n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_of_eq rfl
    | succ n hn ih => exact le_of_lt (lt_of_le_of_lt ih (hinc n hn))
  have hgt (k : ℕ) (hk : 2 ≤ k) : x 1 < x k := by
    have hprev : 1 ≤ k - 1 := by omega
    have hle' := hle (k - 1) hprev
    have hstep := hinc (k - 1) hprev
    have : (k - 1) + 1 = k := by omega
    rw [this] at hstep
    exact lt_of_le_of_lt hle' hstep
  by_cases hA0 : A = 0
  · have hpge : 2 ≤ p := hp.two_le
    have hy1eq : A * (x 0 : ZMod p) + B = 0 := by
      have hr := hrecZ 1 (by omega)
      have heq : (x 1 : ZMod p) = A * (x 0 : ZMod p) + B := by simpa using hr
      rw [hy1] at heq
      exact heq.symm
    have hB0 : B = 0 := by simpa [hA0] using hy1eq
    have hxp : (x p : ZMod p) = 0 := by
      rw [hform p]
      simp [hA0, hB0, zero_geom_sum, hp.ne_zero]
    have hd : p ∣ x p := (ZMod.natCast_eq_zero_iff _ _).mp hxp
    have heq := (Nat.prime_dvd_prime_iff_eq hp (h p)).mp hd
    exact (ne_of_lt (hgt p hpge)) (by simpa [p] using heq)
  · by_cases hA1 : A = 1
    · have hk : 2 ≤ p + 1 := le_trans hp.two_le (Nat.le_succ p)
      have hy1eq : A * (x 0 : ZMod p) + B = 0 := by
        have hr := hrecZ 1 (by omega)
        have heq : (x 1 : ZMod p) = A * (x 0 : ZMod p) + B := by simpa using hr
        rw [hy1] at heq
        exact heq.symm
      have hxp : (x (p + 1) : ZMod p) = 0 := by
        rw [hform (p + 1), hA1]
        simp only [one_pow]
        have hsum : (∑ i ∈ Finset.range (p + 1), (1 : ZMod p)) =
            ((p + 1 : ℕ) : ZMod p) := by
          simpa using (one_geom_sum (p + 1) :
            (∑ i ∈ Finset.range (p + 1), (1 : ZMod p) ^ i) = (p + 1 : ZMod p))
        rw [hsum]
        have hpcast : ((p + 1 : ℕ) : ZMod p) = 1 := by
          simp
        rw [hpcast]
        simpa [hA1] using hy1eq
      have hd : p ∣ x (p + 1) := (ZMod.natCast_eq_zero_iff _ _).mp hxp
      have heq := (Nat.prime_dvd_prime_iff_eq hp (h (p + 1))).mp hd
      exact (ne_of_lt (hgt (p + 1) hk)) (by simpa [p] using heq)
    · have hpow : A ^ p = A := by exact ZMod.pow_card A
      have hsum : (∑ i ∈ Finset.range p, A ^ i) = 1 := by
        have hg := geom_sum_mul_add (A - 1) p
        have hg' : (∑ i ∈ Finset.range p, A ^ i) * (A - 1) + 1 = A ^ p := by
          simpa [sub_add_cancel] using hg
        rw [hpow] at hg'
        have hmul : (∑ i ∈ Finset.range p, A ^ i) * (A - 1) = 1 * (A - 1) := by
          linear_combination hg'
        have hne : A - 1 ≠ 0 := sub_ne_zero.mpr hA1
        exact mul_right_cancel₀ hne (by simpa using hmul)
      have hxp : (x p : ZMod p) = 0 := by
        rw [hform p, hpow, hsum]
        have hy1eq : A * (x 0 : ZMod p) + B = 0 := by
          have hr := hrecZ 1 (by omega)
          have heq : (x 1 : ZMod p) = A * (x 0 : ZMod p) + B := by simpa using hr
          rw [hy1] at heq
          exact heq.symm
        simpa using hy1eq
      have hd : p ∣ x p := (ZMod.natCast_eq_zero_iff _ _).mp hxp
      have heq := (Nat.prime_dvd_prime_iff_eq hp (h p)).mp hd
      exact (ne_of_lt (hgt p hp.two_le)) (by simpa [p] using heq)

end Apostol_Ch5_Ex14
