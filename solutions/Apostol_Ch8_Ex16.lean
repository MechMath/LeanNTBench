/- @problem
id:          NT-0041
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex16
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch8_Ex16.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/50
upstream:
reviewed_by:
defects:
-/
import Mathlib
set_option autoImplicit false


open scoped Real
open Complex Finset
noncomputable section

namespace Apostol_Ch8_Ex16_Proof

def ee (t : ℝ) : ℂ := Complex.exp (2 * π * I * (t : ℂ))
def qsum (k : ℤ) (n : ℕ) [NeZero n] : ℂ :=
  ∑ x : ZMod n, ZMod.stdAddChar ((k : ZMod n) * x^2)

lemma ee_eq_std (n : ℕ) [NeZero n] (k r : ℤ) :
    ee (((k * r^2 : ℤ) : ℝ) / n) = ZMod.stdAddChar ((k : ZMod n) * (r : ZMod n)^2) := by
  unfold ee
  rw [show (k : ZMod n) * (r : ZMod n)^2 = ((k * r^2 : ℤ) : ZMod n) by norm_num,
    ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

lemma ee_int_add (x : ℝ) (z : ℤ) : ee (x + z) = ee x := by
  unfold ee
  rw [show (2 * π * I * ((x + z : ℝ) : ℂ)) =
      2 * π * I * (x : ℂ) + (z : ℂ) * (2 * π * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma quad_eq_qsum (k : ℤ) (n : ℕ) [NeZero n] :
    (∑ r ∈ Icc 1 n, ee (((k * (r : ℤ)^2 : ℤ) : ℝ) / n)) = qsum k n := by
  have hn : n ≠ 0 := NeZero.ne n
  unfold qsum
  rw [show (∑ x : ZMod n, ZMod.stdAddChar ((k : ZMod n) * x ^ 2)) =
      ∑ r ∈ range n, ZMod.stdAddChar ((k : ZMod n) * (r : ZMod n)^2) by
    rw [← Fin.sum_univ_eq_sum_range]
    let ev : ZMod n ≃ Fin n := Equiv.ofBijective
      (fun x : ZMod n => ⟨x.val, ZMod.val_lt x⟩)
      ⟨fun x y h => ZMod.val_injective n (congrArg Fin.val h), fun y => ⟨(y.val : ZMod n), by
        apply Fin.ext
        simpa using ZMod.val_cast_of_lt y.isLt⟩⟩
    rw [← ev.sum_comp (fun h : Fin n =>
      ZMod.stdAddChar ((k : ZMod n) * (h.val : ZMod n)^2))]
    apply univ.sum_congr rfl
    intro x hx
    congr 3
    rw [show (ev x).val = x.val by rfl, ZMod.natCast_zmod_val]]
  simp_rw [show ∀ r : ℕ, ZMod.stdAddChar ((k : ZMod n) * (r : ZMod n)^2) =
      ee (((k * (r : ℤ)^2 : ℤ) : ℝ) / n) by
    intro r
    convert (ee_eq_std n k (r : ℤ)).symm using 1
    norm_num]
  apply Finset.sum_bij (fun r hr => if r = n then 0 else r)
  · intro r hr
    simp only [mem_Icc] at hr
    simp only [mem_range]
    split_ifs <;> omega
  · intro a ha b hb hab
    simp only [mem_Icc] at ha hb
    split_ifs at hab with h1 h2
    · exact h1.trans h2.symm
    · subst a; omega
    · subst b; omega
    · exact hab
  · intro r hr
    simp only [mem_range] at hr
    refine ⟨if r = 0 then n else r, ?_, ?_⟩
    · simp only [mem_Icc]
      split_ifs <;> omega
    · dsimp
      by_cases h : r = 0
      · subst r
        simp
      · have hrn : r ≠ n := Nat.ne_of_lt hr
        simp [h, hrn]
  · intro r hr
    simp only [mem_Icc] at hr
    split_ifs with h
    · subst r
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      rw [show (((k * (n : ℤ)^2 : ℤ) : ℝ) / n) = (k*n : ℤ) by
        push_cast
        field_simp]
      norm_num
      simpa [add_comm] using ee_int_add 0 (k*n)
    · rfl


lemma crt_map_bij (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m*n)]
    (hcop : Nat.Coprime m n) :
    Function.Bijective (fun x : ZMod m × ZMod n =>
      ((n : ZMod (m*n)) * ((x.1.val : ℕ) : ZMod (m*n)) +
        (m : ZMod (m*n)) * ((x.2.val : ℕ) : ZMod (m*n)))) := by
  have hnm : IsUnit (n : ZMod m) :=
    (ZMod.isUnit_iff_coprime n m).mpr hcop.symm
  have hmn : IsUnit (m : ZMod n) :=
    (ZMod.isUnit_iff_coprime m n).mpr hcop
  let f : ZMod m × ZMod n → ZMod (m*n) := fun x =>
    ((n : ZMod (m*n)) * ((x.1.val : ℕ) : ZMod (m*n)) +
        (m : ZMod (m*n)) * ((x.2.val : ℕ) : ZMod (m*n)))
  have hf : ∀ x, ZMod.chineseRemainder hcop (f x) =
      ((n : ZMod m) * x.1, (m : ZMod n) * x.2) := by
    intro x
    change (ZMod.castHom (by simp : Nat.lcm m n ∣ m*n) (ZMod m × ZMod n)) (f x) = _
    apply Prod.ext
    · dsimp [f]
      simp [ZMod.cast_natCast]
      rw [← ZMod.natCast_val (R := ZMod (m*n)) x.1,
        ZMod.cast_natCast (by simp : m ∣ m*n), ZMod.natCast_zmod_val]
    · dsimp [f]
      simp [ZMod.cast_natCast]
      rw [← ZMod.natCast_val (R := ZMod (m*n)) x.2,
        ZMod.cast_natCast (by simp : n ∣ m*n), ZMod.natCast_zmod_val]
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y h
    have h' : ((n : ZMod m) * x.1, (m : ZMod n) * x.2) =
        ((n : ZMod m) * y.1, (m : ZMod n) * y.2) := by
      rw [← hf, ← hf]
      exact congrArg (ZMod.chineseRemainder hcop) h
    exact Prod.ext (hnm.mul_left_cancel (congrArg Prod.fst h'))
      (hmn.mul_left_cancel (congrArg Prod.snd h'))
  · simp [Fintype.card_prod, ZMod.card]

lemma stdAddChar_scale_left (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m*n)]
    (z : ℤ) :
    ZMod.stdAddChar (((n : ℤ) * z : ℤ) : ZMod (m*n)) =
      ZMod.stdAddChar (z : ZMod m) := by
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  field_simp [NeZero.ne m, NeZero.ne n]

lemma stdAddChar_scale_right (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m*n)]
    (z : ℤ) :
    ZMod.stdAddChar (((m : ℤ) * z : ℤ) : ZMod (m*n)) =
      ZMod.stdAddChar (z : ZMod n) := by
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  field_simp [NeZero.ne m, NeZero.ne n]

lemma crt_char_factor (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m*n)]
    (k a b : ℤ) :
    ZMod.stdAddChar ((k * ((n : ℤ)*a + (m : ℤ)*b)^2 : ℤ) : ZMod (m*n)) =
      ZMod.stdAddChar ((k*(n:ℤ)*a^2 : ℤ) : ZMod m) *
        ZMod.stdAddChar ((k*(m:ℤ)*b^2 : ℤ) : ZMod n) := by
  have hpoly : k * ((n : ℤ)*a + (m : ℤ)*b)^2 =
      (n : ℤ) * (k*(n:ℤ)*a^2) + (m : ℤ) * (k*(m:ℤ)*b^2) +
      ((m*n : ℕ) : ℤ) * (2*k*a*b) := by push_cast; ring
  rw [hpoly]
  have hcross : ((((m*n : ℕ) : ℤ) * (2*k*a*b) : ℤ) : ZMod (m*n)) = 0 := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  simp only [Int.cast_add, hcross, add_zero]
  rw [AddChar.map_add_eq_mul]
  rw [stdAddChar_scale_left, stdAddChar_scale_right]

lemma qsum_mul (k : ℤ) (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m*n)]
    (hcop : Nat.Coprime m n) :
    qsum k (m*n) = qsum (k*m) n * qsum (k*n) m := by
  let f : ZMod m × ZMod n → ZMod (m*n) := fun x =>
    ((n : ZMod (m*n)) * ((x.1.val : ℕ) : ZMod (m*n)) +
      (m : ZMod (m*n)) * ((x.2.val : ℕ) : ZMod (m*n)))
  have hf : Function.Bijective f := crt_map_bij m n hcop
  unfold qsum
  rw [show (∑ r : ZMod (m*n), ZMod.stdAddChar ((k : ZMod (m*n)) * r^2)) =
      ∑ x : ZMod m × ZMod n, ZMod.stdAddChar ((k : ZMod (m*n)) * (f x)^2) by
    exact (Fintype.sum_bijective f hf _ _ (fun x => rfl)).symm]
  rw [Fintype.sum_prod_type]
  simp_rw [show ∀ a : ZMod m, ∀ b : ZMod n,
      ZMod.stdAddChar ((k : ZMod (m*n)) * (f (a,b))^2) =
        ZMod.stdAddChar (((k*(n:ℤ)*(a.val:ℤ)^2 : ℤ)) : ZMod m) *
          ZMod.stdAddChar (((k*(m:ℤ)*(b.val:ℤ)^2 : ℤ)) : ZMod n) by
    intro a b
    change ZMod.stdAddChar ((k : ZMod (m*n)) *
      ((n : ZMod (m*n)) * (a.val : ZMod (m*n)) +
        (m : ZMod (m*n)) * (b.val : ZMod (m*n)))^2) = _
    convert crt_char_factor m n k a.val b.val using 1
    norm_num]
  rw [← Finset.sum_mul_sum]
  rw [mul_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro a ha
    rw [← ZMod.natCast_zmod_val a]
    congr 1
    norm_num
  · apply Finset.sum_congr rfl
    intro b hb
    rw [← ZMod.natCast_zmod_val b]
    congr 1
    norm_num

lemma sum_range_mul_eq {R : Type*} [AddCommMonoid R] (A B : ℕ) (f : ℕ → R) :
    ∑ r ∈ range (A*B), f r = ∑ a ∈ range A, ∑ b ∈ range B, f (a + A*b) := by
  rw [show (∑ a ∈ range A, ∑ b ∈ range B, f (a + A*b)) =
      ∑ q ∈ range A ×ˢ range B, f (q.1 + A*q.2) by rw [sum_product]]
  apply Finset.sum_bij (fun r hr => (r % A, r / A))
  · intro r hr
    simp only [mem_range] at hr
    simp only [mem_product, mem_range]
    constructor
    · by_cases hA : A = 0
      · subst A; simp at hr
      · exact Nat.mod_lt _ (Nat.pos_of_ne_zero hA)
    · by_cases hA : A = 0
      · subst A; simp at hr
      · exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hA)).mpr
          (by simpa [mul_comm] using hr)
  · intro x hx y hy h
    have hmod : x % A = y % A := congrArg Prod.fst h
    have hdiv : x / A = y / A := congrArg Prod.snd h
    calc
      x = x % A + A * (x / A) := (Nat.mod_add_div x A).symm
      _ = y % A + A * (y / A) := by rw [hmod, hdiv]
      _ = y := Nat.mod_add_div y A
  · intro q hq
    simp only [mem_product, mem_range] at hq
    refine ⟨q.1 + A*q.2, ?_, ?_⟩
    · simp only [mem_range]
      nlinarith
    · apply Prod.ext
      · dsimp
        simp [Nat.add_mod, Nat.mod_eq_of_lt hq.1]
      · rw [Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (by omega)),
          Nat.div_eq_of_lt hq.1]
        simp
  · intro r hr
    congr 1
    exact (Nat.mod_add_div r A).symm

lemma sum_range_filter_dvd {R : Type*} [AddCommMonoid R]
    (k d : ℕ) (hd : d ∣ k) (hd0 : d ≠ 0) (f : ℕ → R) :
    ∑ h ∈ (range k).filter (d ∣ ·), f h = ∑ j ∈ range (k / d), f (d * j) := by
  have hk : k = d * (k / d) := (Nat.mul_div_cancel' hd).symm
  apply Finset.sum_bij (fun h hh => h / d)
  · intro h hh
    simp only [mem_filter, mem_range] at hh
    rw [mem_range, Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hd0), mul_comm, ← hk]
    exact hh.1
  · intro a ha b hb hab
    simp only [mem_filter] at ha hb
    rw [← Nat.mul_div_cancel' ha.2, ← Nat.mul_div_cancel' hb.2, hab]
  · intro j hj
    simp only [mem_range] at hj
    refine ⟨d * j, ?_, ?_⟩
    · simp only [mem_filter, mem_range, dvd_mul_right, and_true]
      rw [hk, Nat.mul_lt_mul_left (Nat.pos_of_ne_zero hd0)]
      exact hj
    · exact Nat.mul_div_cancel_left j (Nat.pos_of_ne_zero hd0)
  · intro h hh
    simp only [mem_filter] at hh
    rw [Nat.mul_div_cancel' hh.2]

lemma gauss_inner_sum (p : ℕ) [hp : Fact p.Prime] (ho : Odd p) (k : ℤ)
    (hpk : ¬(p:ℤ) ∣ k) (a : ℕ) :
    (∑ b ∈ range p, ZMod.stdAddChar ((2*k*a : ℤ) * (b : ℤ) : ZMod p)) =
      if p ∣ a then (p : ℂ) else 0 := by
  have hkz : (k : ZMod p) ≠ 0 := by simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hpk
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Int.cast_mul, Int.cast_natCast]
  change (∑ b : Fin p, ZMod.stdAddChar
      (((2 : ℤ) : ZMod p) * (k : ZMod p) * (a : ZMod p) * ((b.val : ℕ) : ZMod p))) = _
  simp_rw [show ∀ b : Fin p,
      (((2 : ℤ) : ZMod p) * (k : ZMod p) * (a : ZMod p) * (b.val : ZMod p)) =
        (((2*k*a : ℤ) : ZMod p) * (b.val : ZMod p)) by
    intro b
    norm_num]
  rw [show (∑ b : Fin p, ZMod.stdAddChar (((2*k*a : ℤ) : ZMod p) * (b.val : ZMod p))) =
      ∑ b : ZMod p, ZMod.stdAddChar (((2*k*a : ℤ) : ZMod p) * b) by
    let ev : ZMod p ≃ Fin p := Equiv.ofBijective
      (fun x : ZMod p => ⟨x.val, ZMod.val_lt x⟩)
      ⟨fun x y h => ZMod.val_injective p (congrArg Fin.val h), fun y => ⟨(y.val : ZMod p), by
        apply Fin.ext
        simpa using ZMod.val_cast_of_lt y.isLt⟩⟩
    rw [← ev.sum_comp]
    apply univ.sum_congr rfl
    intro x hx
    rw [show (ev x).val = x.val by rfl, ZMod.natCast_zmod_val]]
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    have hle := Nat.le_of_dvd (by omega : 0 < 2) hdiv
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hdiv
    have : ¬ Odd (2 : ℕ) := by decide
    exact this (hp2 ▸ ho)
  have ha : (((2*k*a : ℤ) : ZMod p) = 0) ↔ p ∣ a := by
    simp [htwo, hkz, ZMod.natCast_eq_zero_iff]
  convert AddChar.sum_mulShift (((2*k*a : ℤ) : ZMod p))
    (ZMod.isPrimitive_stdAddChar p) using 1
  · apply Finset.sum_congr rfl
    intro x hx
    congr 1
    ring
  · simp only [ha, ZMod.card]
    split_ifs <;> simp

lemma qsum_range (k : ℤ) (N : ℕ) [NeZero N] :
    qsum k N = ∑ r ∈ range N, ZMod.stdAddChar ((k*r^2 : ℤ) : ZMod N) := by
  unfold qsum
  rw [← Fin.sum_univ_eq_sum_range]
  let ev : ZMod N ≃ Fin N := Equiv.ofBijective
    (fun x : ZMod N => ⟨x.val, ZMod.val_lt x⟩)
    ⟨fun x y h => ZMod.val_injective N (congrArg Fin.val h), fun y => ⟨(y.val : ZMod N), by
      apply Fin.ext
      simpa using ZMod.val_cast_of_lt y.isLt⟩⟩
  rw [← ev.sum_comp]
  apply univ.sum_congr rfl
  intro x hx
  rw [show (ev x).val = x.val by rfl]
  congr 1
  rw [← ZMod.natCast_zmod_val x]
  norm_num

lemma gauss_fiber (p A : ℕ) [NeZero p] [NeZero A] [NeZero (A*p)]
    (hAp : p ∣ A) (k : ℤ) (a b : ℕ) :
    ZMod.stdAddChar ((k * ((a + A*b : ℕ) : ℤ)^2 : ℤ) : ZMod (A*p)) =
      ZMod.stdAddChar ((k*(a:ℤ)^2 : ℤ) : ZMod (A*p)) *
        ZMod.stdAddChar ((2*k*(a:ℤ)*(b:ℤ) : ℤ) : ZMod p) := by
  obtain ⟨C, rfl⟩ := hAp
  have hpoly : k * ((a + (p*C)*b : ℕ) : ℤ)^2 =
      k*(a:ℤ)^2 + ((p*C:ℕ):ℤ)*(2*k*(a:ℤ)*(b:ℤ)) +
        (((p*C)*p : ℕ):ℤ) * (k*(C:ℤ)*(b:ℤ)^2) := by
    push_cast
    ring
  rw [hpoly]
  have hcross : ((((((p*C)*p : ℕ):ℤ) * (k*(C:ℤ)*(b:ℤ)^2) : ℤ)) : ZMod ((p*C)*p)) = 0 := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  simp only [Int.cast_add, hcross, add_zero]
  rw [AddChar.map_add_eq_mul, stdAddChar_scale_right]

lemma gauss_scale_square (p C : ℕ) [NeZero p] [NeZero C]
    [NeZero ((p*C)*p)] (k : ℤ) (c : ℕ) :
    ZMod.stdAddChar ((k * ((p*c : ℕ) : ℤ)^2 : ℤ) : ZMod ((p*C)*p)) =
      ZMod.stdAddChar ((k * (c:ℤ)^2 : ℤ) : ZMod C) := by
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  field_simp [NeZero.ne p, NeZero.ne C]

lemma qsum_rec_general (p C : ℕ) [NeZero p] [NeZero C]
    [NeZero (p*C)] [NeZero ((p*C)*p)] (hp : p.Prime) (ho : Odd p) (k : ℤ)
    (hpk : ¬(p:ℤ) ∣ k) :
    qsum k ((p*C)*p) = (p:ℂ) * qsum k C := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [qsum_range]
  rw [sum_range_mul_eq (p*C) p]
  simp_rw [gauss_fiber p (p*C) (by exact dvd_mul_right p C) k]
  simp_rw [← Finset.mul_sum]
  have hinner (a : ℕ) :
      (∑ b ∈ range p, ZMod.stdAddChar ((2*k*(a:ℤ)*(b:ℤ) : ℤ) : ZMod p)) =
        if p ∣ a then (p:ℂ) else 0 := by
    convert gauss_inner_sum p ho k hpk a using 1
    apply Finset.sum_congr rfl
    intro b hb
    congr 1
    norm_num
  simp_rw [hinner]
  simp_rw [mul_ite, mul_zero]
  rw [show (∑ a ∈ range (p*C),
        (if p ∣ a then ZMod.stdAddChar ((k*(a:ℤ)^2 : ℤ) : ZMod ((p*C)*p)) *
          (p:ℂ) else 0)) =
      ∑ a ∈ (range (p*C)).filter (p ∣ ·),
        (p:ℂ) * ZMod.stdAddChar ((k*(a:ℤ)^2 : ℤ) : ZMod ((p*C)*p)) by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a ha
    ring]
  rw [sum_range_filter_dvd (p*C) p (by simp) (NeZero.ne p)]
  simp_rw [gauss_scale_square p C k]
  rw [← Finset.mul_sum]
  rw [Nat.mul_div_cancel_left C (NeZero.pos p)]
  rw [← qsum_range]

lemma qsum_prime_closed (p : ℕ) (hp : p.Prime) (ho : Odd p) (k : ℤ)
    (hpk : ¬(p:ℤ) ∣ k) (α : ℕ) :
    @qsum k (p^α) ⟨pow_ne_zero α hp.ne_zero⟩ =
      if Even α then (p:ℂ)^(α/2)
      else (p:ℂ)^((α-1)/2) * @qsum k p ⟨hp.ne_zero⟩ := by
  let Q (j : ℕ) : ℂ := @qsum k (p^j) ⟨pow_ne_zero j hp.ne_zero⟩
  change Q α = _
  have hrec (j : ℕ) : Q (j+2) = (p:ℂ) * Q j := by
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : NeZero (p^j) := ⟨pow_ne_zero j hp.ne_zero⟩
    letI : NeZero (p*(p^j)) := ⟨mul_ne_zero hp.ne_zero (pow_ne_zero j hp.ne_zero)⟩
    letI : NeZero ((p*(p^j))*p) :=
      ⟨mul_ne_zero (mul_ne_zero hp.ne_zero (pow_ne_zero j hp.ne_zero)) hp.ne_zero⟩
    have h := qsum_rec_general p (p^j) hp ho k hpk
    simpa only [Q, pow_add, pow_two, mul_assoc, mul_comm, mul_left_comm] using h
  induction α using Nat.twoStepInduction with
  | zero =>
      have hsub : Subsingleton (ZMod 1) := (ZMod.subsingleton_iff).mpr rfl
      simp [Q, qsum]
      change ZMod.stdAddChar ((k : ZMod 1) * (default : ZMod 1)^2) = 1
      have hz : ((k : ZMod 1) * (default : ZMod 1)^2) = 0 := Subsingleton.elim _ _
      exact (congrArg (ZMod.stdAddChar : ZMod 1 → ℂ) hz).trans (by simp)
  | one => simp [Q]
  | more j ih0 ih1 =>
      rw [hrec j, ih0]
      by_cases he : Even j
      · have he2 : Even (j+2) := by
          rw [Nat.even_iff] at he ⊢
          omega
        simp only [if_pos he, if_pos he2]
        rw [show (j+2)/2 = j/2+1 by omega, pow_succ]
        ring
      · have he2 : ¬ Even (j+2) := by
          rw [Nat.even_iff] at he ⊢
          omega
        simp only [if_neg he, if_neg he2]
        rw [show (j+2-1)/2 = (j-1)/2+1 by
          rw [Nat.even_iff] at he
          omega, pow_succ]
        ring

end Apostol_Ch8_Ex16_Proof

open scoped Real
open Complex
open Apostol_Ch8_Ex16_Proof

/-! ### Exercise 8.16 -/
namespace Apostol_Ch8_Ex16

/-- `e(t) = e^{2πi t}`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * π * I * (t : ℂ))

/-- The quadratic Gauss sum `G(k; n) = ∑_{r=1}^{n} e^{2πi k r² / n}` (for `n > 0`). -/
noncomputable def quadGaussSum (k : ℤ) (n : ℕ) : ℂ :=
  ∑ r ∈ Finset.Icc 1 n, e (((k * (r : ℤ) ^ 2 : ℤ) : ℝ) / n)

private lemma quad_eq_qsum' (k : ℤ) (n : ℕ) (hn : n ≠ 0) :
    quadGaussSum k n = @qsum k n ⟨hn⟩ := by
  letI : NeZero n := ⟨hn⟩
  change (∑ r ∈ Finset.Icc 1 n, ee (((k * (r : ℤ)^2 : ℤ) : ℝ) / n)) = qsum k n
  exact quad_eq_qsum k n

/-- Exercise 8.16(a).  `G(k; mn) = G(km; n) · G(kn; m)` whenever `(m, n) = 1`.

In LaTeX: `G(k;mn) = G(km;n)\,G(kn;m)` when `(m,n)=1`.

(Apostol Ch.8, Ex. 16a) -/
theorem statement_a (k : ℤ) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hcop : Nat.Coprime m n) :
    quadGaussSum k (m * n) = quadGaussSum (k * m) n * quadGaussSum (k * n) m := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hmn0 : m*n ≠ 0 := mul_ne_zero hm0 hn0
  letI : NeZero m := ⟨hm0⟩
  letI : NeZero n := ⟨hn0⟩
  letI : NeZero (m*n) := ⟨hmn0⟩
  rw [quad_eq_qsum' k (m*n) hmn0, quad_eq_qsum' (k*m) n hn0,
    quad_eq_qsum' (k*n) m hm0]
  exact qsum_mul k m n hcop

/-- Exercise 8.16(b).  Let `p` be an odd prime, `p ∤ k`, `α ≥ 2`.  Then
`G(k; p^α) = p · G(k; p^{α-2})`, and consequently
`G(k; p^α) = p^{α/2}` if `α` is even, and `= p^{(α-1)/2} · G(k; p)` if `α` is odd.

In LaTeX: `G(k;p^{\alpha}) = p\,G(k;p^{\alpha-2})`, hence
`G(k;p^{\alpha}) = p^{\alpha/2}` for even `\alpha`, and
`= p^{(\alpha-1)/2} G(k;p)` for odd `\alpha`.

(Apostol Ch.8, Ex. 16b) -/
theorem statement_b (p : ℕ) (hp : p.Prime) (hodd : Odd p) (k : ℤ)
    (hpk : ¬ (p : ℤ) ∣ k) (α : ℕ) (hα : 2 ≤ α) :
    quadGaussSum k (p ^ α) = (p : ℂ) * quadGaussSum k (p ^ (α - 2)) ∧
    quadGaussSum k (p ^ α)
      = (if Even α then (p : ℂ) ^ (α / 2)
          else (p : ℂ) ^ ((α - 1) / 2) * quadGaussSum k p) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpow0 : p^α ≠ 0 := pow_ne_zero α hp0
  have hpow2 : p^(α-2) ≠ 0 := pow_ne_zero (α-2) hp0
  have hfac : p^α = (p * p^(α-2))*p := by
    have h := Nat.pow_sub_mul_pow p hα
    simp only [pow_two] at h
    nlinarith [h]
  constructor
  · rw [quad_eq_qsum' k (p^α) hpow0,
      quad_eq_qsum' k (p^(α-2)) hpow2]
    letI : NeZero p := ⟨hp0⟩
    letI : NeZero (p^(α-2)) := ⟨hpow2⟩
    letI : NeZero (p*p^(α-2)) := ⟨mul_ne_zero hp0 hpow2⟩
    letI : NeZero ((p*p^(α-2))*p) := ⟨by simpa [← hfac] using hpow0⟩
    simpa only [← hfac] using
      (qsum_rec_general p (p^(α-2)) hp hodd k hpk)
  · rw [quad_eq_qsum' k (p^α) hpow0, quad_eq_qsum' k p hp0]
    exact qsum_prime_closed p hp hodd k hpk α

end Apostol_Ch8_Ex16
