import Mathlib

namespace Apostol_Ch6_Ex17

private theorem period_of_steps (f : ℕ → ℂ) (p : ℕ)
    (hstep : ∀ n : ℕ, f (n + p) = f n) :
    ∀ m n : ℕ, m ≡ n [MOD p] → f m = f n := by
  intro m n hmn
  have reduce : ∀ x : ℕ, f x = f (x % p) := by
    intro x
    have hiter : ∀ q r : ℕ, f (r + p * q) = f r := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ih =>
          intro r
          have hs := hstep (r + p * q)
          have heq : r + p * (q + 1) = (r + p * q) + p := by ring
          rw [heq, hs, ih]
    calc
      f x = f (x % p + p * (x / p)) := by rw [Nat.mod_add_div]
      _ = f (x % p) := hiter (x / p) (x % p)
  rw [reduce m, reduce n, hmn]

private theorem step_of_period (f : ℕ → ℂ) (p : ℕ)
    (hper : ∀ m n : ℕ, m ≡ n [MOD p] → f m = f n) :
    ∀ n : ℕ, f (n + p) = f n := by
  intro n
  apply hper
  simp [Nat.ModEq]

/-- Exercise 6.17 (a). An arithmetical function `f` is periodic mod `k` if
`k > 0` and `f(m) = f(n)` whenever `m ≡ n (mod k)`; `k` is then a period of `f`.
If `f` is periodic mod `k`, then `f` has a smallest positive period `k₀`, and
`k₀ ∣ k'` for every period `k'`.

(Apostol Ch.6, Ex. 17a) -/
theorem statement_a (f : ℕ → ℂ) (k : ℕ) (hk : 0 < k)
    (hper : ∀ m n : ℕ, m ≡ n [MOD k] → f m = f n) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ (∀ m n : ℕ, m ≡ n [MOD k₀] → f m = f n) ∧
      (∀ k' : ℕ, 0 < k' → (∀ m n : ℕ, m ≡ n [MOD k'] → f m = f n) → k₀ ∣ k') := by
  classical
  let P : ℕ → Prop := fun d => 0 < d ∧ ∀ m n : ℕ, m ≡ n [MOD d] → f m = f n
  have hex : ∃ d, P d := ⟨k, hk, hper⟩
  let k₀ := Nat.find hex
  have hP : P k₀ := Nat.find_spec hex
  refine ⟨k₀, hP.1, hP.2, ?_⟩
  intro k' hk' hper'
  let r := k' % k₀
  have hrstep : ∀ n : ℕ, f (n + r) = f n := by
    intro n
    have hcong : n + r ≡ n + k' [MOD k₀] := by
      dsimp [r]
      simp [Nat.ModEq]
    calc
      f (n + r) = f (n + k') := hP.2 (n + r) (n + k') hcong
      _ = f n := hper' (n + k') n (by simp [Nat.ModEq])
  have hrper : ∀ m n : ℕ, m ≡ n [MOD r] → f m = f n :=
    period_of_steps f r hrstep
  have hrzero : r = 0 := by
    by_contra hr
    have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    have hmin : k₀ ≤ r := Nat.find_min' hex ⟨hrpos, hrper⟩
    have hlt : r < k₀ := Nat.mod_lt _ hP.1
    omega
  dsimp [r] at hrzero
  exact Nat.dvd_of_mod_eq_zero hrzero

/-- Exercise 6.17 (b). Let `f` be periodic and completely multiplicative, and
let `k` be the smallest positive period of `f`. Then `f(n) = 0` whenever
`(n,k) > 1`. (This shows that `f` is a Dirichlet character mod `k`.)

(Apostol Ch.6, Ex. 17b) -/
theorem statement_b (f : ℕ → ℂ) (k : ℕ) (hk : 0 < k)
    (hmul : ∀ m n : ℕ, f (m * n) = f m * f n)
    (hper : ∀ m n : ℕ, m ≡ n [MOD k] → f m = f n)
    (hmin : ∀ k' : ℕ, 0 < k' → (∀ m n : ℕ, m ≡ n [MOD k'] → f m = f n) → k ∣ k') :
    ∀ n : ℕ, 1 < Nat.gcd n k → f n = 0 := by
  intro n hgcd
  obtain ⟨p, hpprime, hpgcd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd n k ≠ 1)
  have hpn : p ∣ n := (Nat.dvd_gcd_iff.mp hpgcd).1
  have hpk : p ∣ k := (Nat.dvd_gcd_iff.mp hpgcd).2
  obtain ⟨m, rfl⟩ := hpn
  by_contra hfn
  have hfp : f p ≠ 0 := by
    intro hzero
    apply hfn
    rw [hmul p m, hzero]
    simp
  let q := k / p
  have hqpos : 0 < q := Nat.div_pos (Nat.le_of_dvd hk hpk) hpprime.pos
  have hpq : p * q = k := by
    dsimp [q]
    exact Nat.mul_div_cancel' hpk
  have hqper : ∀ x y : ℕ, x ≡ y [MOD q] → f x = f y := by
    intro x y hxy
    have hmulcong := hxy.mul_left' p
    have hcong : p * x ≡ p * y [MOD k] := by
      simpa only [hpq] using hmulcong
    apply mul_left_cancel₀ hfp
    calc
      f p * f x = f (p * x) := (hmul p x).symm
      _ = f (p * y) := hper (p * x) (p * y) hcong
      _ = f p * f y := hmul p y
  have hdiv : k ∣ q := hmin q hqpos hqper
  have hqle : k ≤ q := Nat.le_of_dvd hqpos hdiv
  have hq_lt : q < k := by
    dsimp [q]
    exact Nat.div_lt_self hk hpprime.one_lt
  omega

end Apostol_Ch6_Ex17
