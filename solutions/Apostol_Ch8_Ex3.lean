/- @problem
id:          NT-0043
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch8_Ex3.lean
status:      in-review
targets:     statement_a, statement_b, statement_c
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/52
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped Real
open Complex

/-! ### Exercise 8.3 -/
namespace Apostol_Ch8_Ex3

/-- `e(t) = e^{2πi t}`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * π * I * (t : ℂ))

/-- Ramanujan's sum
`c_k(n) = ∑_{m mod k, (m,k)=1} e^{2πi m n / k}`. -/
noncomputable def ramanujan (k : ℕ) (n : ℤ) : ℂ :=
  ∑ m ∈ (Finset.range k).filter (fun m => Nat.gcd m k = 1), e ((m * n : ℝ) / k)

/-- The Mertens / Möbius partial sum `M(x) = ∑_{n ≤ x} μ(n)`, here for a natural bound. -/
noncomputable def M (x : ℕ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius j : ℂ)


lemma e_eq_std (k : ℕ) [NeZero k] (h : ℕ) (m : ℤ) :
    e (((h * m : ℤ) : ℝ) / k) = ZMod.stdAddChar ((h : ZMod k) * (m : ZMod k)) := by
  unfold e
  rw [show (h : ZMod k) * (m : ZMod k) = (((h : ℤ) * m : ℤ) : ZMod k) by norm_num,
    ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

lemma full_sum (k : ℕ) [NeZero k] (m : ℤ) :
    (∑ h ∈ Finset.range k, e (((h * m : ℤ) : ℝ) / k)) =
      if (m : ZMod k) = 0 then (k : ℂ) else 0 := by
  simp_rw [e_eq_std k _ m]
  rw [← Fin.sum_univ_eq_sum_range]
  change (∑ h : Fin k, ZMod.stdAddChar ((h.val : ZMod k) * (m : ZMod k))) = _
  rw [show (∑ h : Fin k, ZMod.stdAddChar ((h.val : ZMod k) * (m : ZMod k))) =
      ∑ x : ZMod k, ZMod.stdAddChar (x * (m : ZMod k)) by
    let ev : ZMod k ≃ Fin k := Equiv.ofBijective
      (fun x : ZMod k => ⟨x.val, ZMod.val_lt x⟩)
      ⟨fun x y h => ZMod.val_injective k (congrArg Fin.val h), fun y => ⟨(y.val : ZMod k), by
        apply Fin.ext
        simpa using ZMod.val_cast_of_lt y.isLt⟩⟩
    exact (ev.sum_comp (fun h : Fin k =>
      ZMod.stdAddChar ((h.val : ZMod k) * (m : ZMod k)))).symm.trans <| by
        apply Finset.univ.sum_congr rfl
        intro x hx
        congr 2
        rw [show (ev x).val = x.val by rfl, ZMod.natCast_zmod_val]]
  simpa [ZMod.card] using
    (AddChar.sum_mulShift (m : ZMod k) (ZMod.isPrimitive_stdAddChar k))

lemma sum_moebius_divisors (n : ℕ) (_hn : n ≠ 0) :
    (∑ d ∈ n.divisors, ArithmeticFunction.moebius d) = if n = 1 then 1 else 0 := by
  calc
    (∑ d ∈ n.divisors, ArithmeticFunction.moebius d) =
        ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) * ArithmeticFunction.zeta) n := by
          simpa only [ArithmeticFunction.coe_mul_zeta_apply]
    _ = (1 : ArithmeticFunction ℤ) n := by rw [ArithmeticFunction.moebius_mul_coe_zeta]
    _ = if n = 1 then 1 else 0 := ArithmeticFunction.one_apply

lemma coprime_indicator (h k : ℕ) (hk : k ≠ 0) :
    ((if Nat.gcd h k = 1 then 1 else 0) : ℂ) =
      ∑ d ∈ (Nat.gcd h k).divisors, (ArithmeticFunction.moebius d : ℂ) := by
  have hg : Nat.gcd h k ≠ 0 := fun hg => hk (Nat.gcd_eq_zero_iff.mp hg).2
  rw [show (∑ d ∈ (Nat.gcd h k).divisors, (ArithmeticFunction.moebius d : ℂ)) =
      ((∑ d ∈ (Nat.gcd h k).divisors, ArithmeticFunction.moebius d : ℤ) : ℂ) by simp]
  rw [sum_moebius_divisors _ hg]
  split <;> simp_all

lemma sum_range_filter_dvd {R : Type*} [AddCommMonoid R]
    (k d : ℕ) (hd : d ∣ k) (hd0 : d ≠ 0) (f : ℕ → R) :
    ∑ h ∈ (Finset.range k).filter (d ∣ ·), f h = ∑ j ∈ Finset.range (k / d), f (d * j) := by
  have hk : k = d * (k / d) := (Nat.mul_div_cancel' hd).symm
  apply Finset.sum_bij (fun h hh => h / d)
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_range] at hh
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hd0), mul_comm, ← hk]
    exact hh.1
  · intro a ha b hb hab
    simp only [Finset.mem_filter] at ha hb
    rw [← Nat.mul_div_cancel' ha.2, ← Nat.mul_div_cancel' hb.2, hab]
  · intro j hj
    simp only [Finset.mem_range] at hj
    refine ⟨d * j, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range, dvd_mul_right, and_true]
      rw [hk, Nat.mul_lt_mul_left (Nat.pos_of_ne_zero hd0)]
      exact hj
    · exact Nat.mul_div_cancel_left j (Nat.pos_of_ne_zero hd0)
  · intro h hh
    simp only [Finset.mem_filter] at hh
    rw [Nat.mul_div_cancel' hh.2]

lemma ramanujan_formula (k : ℕ) (hk : k ≠ 0) (m : ℕ) :
    (∑ h ∈ (Finset.range k).filter (fun h => Nat.gcd h k = 1), e ((h * m : ℝ) / k)) =
      ∑ d ∈ k.divisors,
        (ArithmeticFunction.moebius d : ℂ) *
          (if (k / d : ℕ) ∣ m then ((k / d : ℕ) : ℂ) else 0) := by
  letI : NeZero k := ⟨hk⟩
  simp_rw [show ∀ h : ℕ, e ((h * m : ℝ) / k) = e ((((h : ℤ) * (m : ℤ) : ℤ) : ℝ) / k) by
    intro h; congr 2; push_cast; ring]
  rw [Finset.sum_filter]
  simp_rw [show ∀ h : ℕ, (if Nat.gcd h k = 1 then e ((((h : ℤ) * (m : ℤ) : ℤ) : ℝ) / k) else 0) =
      ∑ d ∈ k.divisors, if d ∣ h then
        (ArithmeticFunction.moebius d : ℂ) * e ((((h : ℤ) * (m : ℤ) : ℤ) : ℝ) / k) else 0 by
    intro h
    have hi := congrArg (fun z : ℂ => z * e ((((h : ℤ) * (m : ℤ) : ℤ) : ℝ) / k))
      (coprime_indicator h k hk)
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_mul] at hi
    rw [hi]
    rw [show (∑ d ∈ (Nat.gcd h k).divisors,
        (ArithmeticFunction.moebius d : ℂ) * e ((((h : ℤ) * (m : ℤ) : ℤ) : ℝ) / k)) =
      ∑ d ∈ k.divisors, if d ∣ h then
        (ArithmeticFunction.moebius d : ℂ) * e ((((h : ℤ) * (m : ℤ) : ℤ) : ℝ) / k) else 0 by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨dh, dk⟩, hg⟩
          exact ⟨⟨dk, hk⟩, dh⟩
        · rintro ⟨⟨dk, hk'⟩, dh⟩
          exact ⟨⟨dh, dk⟩, fun hg => hk (Nat.gcd_eq_zero_iff.mp hg).2⟩
      · intro d hd
        rfl] ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← Finset.sum_filter]
  simp only [Nat.mem_divisors] at hd
  have hd0 : d ≠ 0 := by
    intro h0
    subst d
    exact hk (by simpa using hd.1)
  rw [sum_range_filter_dvd k d hd.1 hd0 (fun h =>
    (ArithmeticFunction.moebius d : ℂ) * e ((((h : ℤ) * (m : ℤ) : ℤ) : ℝ) / k))]
  rw [← Finset.mul_sum]
  congr 1
  have hkfac : k = d * (k / d) := (Nat.mul_div_cancel' hd.1).symm
  have hkd0 : k / d ≠ 0 := (Nat.div_pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hd.1) (Nat.pos_of_ne_zero hd0)).ne'
  simp_rw [show ∀ j : ℕ,
      e (((((d * j : ℕ) : ℤ) * (m : ℤ) : ℤ) : ℝ) / k) =
        e ((((j : ℤ) * (m : ℤ) : ℤ) : ℝ) / ((k / d : ℕ) : ℝ)) by
    intro j
    unfold e
    congr 1
    norm_num
    rw [show (k : ℂ) = (d : ℂ) * ((k / d : ℕ) : ℂ) by exact_mod_cast hkfac]
    field_simp [hd0, hkd0]]
  letI : NeZero (k / d) := ⟨hkd0⟩
  rw [full_sum (k / d) (m : ℤ)]
  simp only [Int.cast_natCast]
  simp [ZMod.natCast_eq_zero_iff]

lemma ramanujan_formula' (k : ℕ) (hk : k ≠ 0) (m : ℕ) :
    (∑ h ∈ (Finset.range k).filter (fun h => Nat.gcd h k = 1), e ((h * m : ℝ) / k)) =
      ∑ d ∈ k.divisors,
        (d : ℂ) * (ArithmeticFunction.moebius (k / d) : ℂ) *
          (if d ∣ m then 1 else 0) := by
  rw [ramanujan_formula k hk m]
  rw [← Nat.sum_divisorsAntidiagonal
    (f := fun d q => (ArithmeticFunction.moebius d : ℂ) *
      (if q ∣ m then (q : ℂ) else 0))]
  rw [Nat.sum_divisorsAntidiagonal'
    (f := fun d q => (ArithmeticFunction.moebius d : ℂ) *
      (if q ∣ m then (q : ℂ) else 0))]
  apply Finset.sum_congr rfl
  intro d hd
  split_ifs <;> ring

lemma ramanujan_nat (k : ℕ) (hk : k ≠ 0) (m : ℕ) :
    ramanujan k (m : ℤ) =
      ∑ d ∈ k.divisors,
        (d : ℂ) * (ArithmeticFunction.moebius (k / d) : ℂ) *
          (if d ∣ m then 1 else 0) := by
  unfold ramanujan
  rw [show (∑ h ∈ (Finset.range k).filter (fun h => Nat.gcd h k = 1),
      e ((h * (m : ℤ) : ℝ) / k)) =
      (∑ h ∈ (Finset.range k).filter (fun h => Nat.gcd h k = 1),
      e ((h * m : ℝ) / k)) by
    apply Finset.sum_congr rfl
    intro h hh
    congr 2]
  rw [ramanujan_formula' k hk m]

lemma sum_indicator (d n : ℕ) :
    (∑ m ∈ Finset.Icc 1 n, if d ∣ m then (1 : ℂ) else 0) = ((n / d : ℕ) : ℂ) := by
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj]
  rw [show Finset.Icc 1 n = Finset.Ioc 0 n by
    ext x
    simp [Nat.lt_iff_add_one_le]]
  exact Nat.Ioc_filter_dvd_card_eq_div n d

lemma Icc_eq_Ioc (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := by
  ext x
  simp [Nat.lt_iff_add_one_le]

lemma M_eq_Ioc (n : ℕ) : M n = ∑ j ∈ Finset.Ioc 0 n,
    (ArithmeticFunction.moebius j : ℂ) := by
  unfold M
  rw [Icc_eq_Ioc]

/-- Exercise 8.3(a).  With `c_k(m)` Ramanujan's sum and `M(x) = ∑_{n ≤ x} μ(n)`,
`∑_{k=1}^{n} c_k(m) = ∑_{d ∣ m} d · M(n/d)`.

In LaTeX: `\sum_{k=1}^{n} c_k(m) = \sum_{d\mid m} d\,M\!\left(\dfrac{n}{d}\right)`.

(Apostol Ch.8, Ex. 3a) -/
theorem statement_a (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, ramanujan k (m : ℤ))
      = ∑ d ∈ Nat.divisors m, (d : ℂ) * M (n / d) := by
  let f : ArithmeticFunction ℂ := ⟨fun d => if d ∣ m then (d : ℂ) else 0,
    by simp [Nat.ne_of_gt hm]⟩
  let mu : ArithmeticFunction ℂ := ⟨fun d => (ArithmeticFunction.moebius d : ℂ), by simp⟩
  rw [Icc_eq_Ioc]
  have H := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum f
    mu n
  calc
    (∑ k ∈ Finset.Ioc 0 n, ramanujan k (m : ℤ)) =
        ∑ k ∈ Finset.Ioc 0 n, (f * mu) k := Finset.sum_congr rfl (by
      intro k hk
      simp only [Finset.mem_Ioc] at hk
      rw [ramanujan_nat k hk.1.ne']
      simp only [ArithmeticFunction.mul_apply, f, mu]
      change (∑ d ∈ k.divisors, _ ) =
        ∑ x ∈ k.divisorsAntidiagonal,
          (if x.1 ∣ m then (x.1 : ℂ) else 0) *
            (ArithmeticFunction.moebius x.2 : ℂ)
      rw [Nat.sum_divisorsAntidiagonal
        (f := fun d q => (if d ∣ m then (d : ℂ) else 0) *
          (ArithmeticFunction.moebius q : ℂ))]
      apply Finset.sum_congr rfl
      intro d hd
      split_ifs <;> ring)
    _ = ∑ d ∈ Finset.Ioc 0 n, f d * ∑ q ∈ Finset.Ioc 0 (n / d), mu q := H
    _ = ∑ d ∈ Nat.divisors m, (d : ℂ) * M (n / d) := by
      simp only [f, mu]
      change (∑ d ∈ Finset.Ioc 0 n,
        (if d ∣ m then (d : ℂ) else 0) * M (n / d)) = _
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      apply Finset.sum_subset
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hd
        exact Nat.mem_divisors.mpr ⟨hd.2, Nat.ne_of_gt hm⟩
      · intro d hddiv hdnot
        have hdpos := Nat.pos_of_mem_divisors hddiv
        simp only [Finset.mem_filter, Finset.mem_Ioc, not_and] at hdnot
        have hnd : n / d = 0 := Nat.div_eq_of_lt (by
          by_contra hle
          push Not at hle
          exact hdnot (by omega) (Nat.dvd_of_mem_divisors hddiv))
        simp [hnd, M]

/-- Exercise 8.3(b).  Using (a), `M(m) = m ∑_{d ∣ m} (μ(m/d)/d) ∑_{k=1}^{d} c_k(d)`.

In LaTeX:
`M(m) = m\sum_{d\mid m}\dfrac{\mu(m/d)}{d}\sum_{k=1}^{d} c_k(d)`.

(Apostol Ch.8, Ex. 3b) -/
theorem statement_b (m : ℕ) (hm : 1 ≤ m) :
    M m
      = (m : ℂ) *
          ∑ d ∈ Nat.divisors m,
            ((ArithmeticFunction.moebius (m / d) : ℂ) / (d : ℂ)) *
              ∑ k ∈ Finset.Icc 1 d, ramanujan k (d : ℤ) := by
  let a : ArithmeticFunction ℂ := ⟨fun n => (n : ℂ) *
    (ArithmeticFunction.moebius n : ℂ), by simp⟩
  let ident : ArithmeticFunction ℂ := ⟨fun n => (n : ℂ), by simp⟩
  let mertens : ArithmeticFunction ℂ := ⟨M, by simp [M]⟩
  have ha : a * ident = 1 := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [ArithmeticFunction.mul_apply, a, ident]
      change (∑ x ∈ n.divisorsAntidiagonal,
        ((x.1 : ℂ) * (ArithmeticFunction.moebius x.1 : ℂ)) * (x.2 : ℂ)) = _
      rw [Nat.sum_divisorsAntidiagonal
        (f := fun d q => ((d : ℂ) * (ArithmeticFunction.moebius d : ℂ)) * (q : ℂ))]
      calc
        (∑ d ∈ n.divisors, (d : ℂ) * (ArithmeticFunction.moebius d : ℂ) *
            ((n / d : ℕ) : ℂ)) =
            (n : ℂ) * ∑ d ∈ n.divisors,
              (ArithmeticFunction.moebius d : ℂ) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro d hd
                have hfac : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
                calc
                  (d : ℂ) * (ArithmeticFunction.moebius d : ℂ) * ((n / d : ℕ) : ℂ) =
                      ((d : ℂ) * ((n / d : ℕ) : ℂ)) *
                        (ArithmeticFunction.moebius d : ℂ) := by ring
                  _ = (n : ℂ) * (ArithmeticFunction.moebius d : ℂ) := by
                    rw [show (d : ℂ) * ((n / d : ℕ) : ℂ) = (n : ℂ) by exact_mod_cast hfac]
        _ = (1 : ArithmeticFunction ℂ) n := by
          rw [show (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ)) =
              ((∑ d ∈ n.divisors, ArithmeticFunction.moebius d : ℤ) : ℂ) by simp,
            sum_moebius_divisors n hn]
          split_ifs with h
          · subst n
            simp
          · simp [h]
  have hconv : a * (ident * mertens) = mertens := by
    rw [← mul_assoc, ha, one_mul]
  have hmdiv : ∀ d ∈ m.divisors, d ≠ 0 := fun d hd =>
    (Nat.pos_of_mem_divisors hd).ne'
  calc
    M m = mertens m := rfl
    _ = (a * (ident * mertens)) m := by rw [hconv]
    _ = (m : ℂ) * ∑ d ∈ m.divisors,
        ((ArithmeticFunction.moebius (m / d) : ℂ) / (d : ℂ)) *
          ∑ q ∈ d.divisors, (q : ℂ) * M (d / q) := by
      simp only [ArithmeticFunction.mul_apply, a, ident, mertens]
      change (∑ x ∈ m.divisorsAntidiagonal,
        ((x.1 : ℂ) * (ArithmeticFunction.moebius x.1 : ℂ)) *
          ∑ y ∈ x.2.divisorsAntidiagonal, (y.1 : ℂ) * M y.2) = _
      rw [Nat.sum_divisorsAntidiagonal'
        (f := fun x d => ((x : ℂ) * (ArithmeticFunction.moebius x : ℂ)) *
          ∑ y ∈ d.divisorsAntidiagonal, (y.1 : ℂ) * M y.2)]
      apply Eq.symm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Nat.sum_divisorsAntidiagonal
        (f := fun q r => (q : ℂ) * M r)]
      have hd0 := hmdiv d hd
      have hfac : m = (m / d) * d := (Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)).symm
      have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
      rw [show (m : ℂ) = ((m / d : ℕ) : ℂ) * (d : ℂ) by exact_mod_cast hfac]
      field_simp [hdC]
    _ = (m : ℂ) *
          ∑ d ∈ Nat.divisors m,
            ((ArithmeticFunction.moebius (m / d) : ℂ) / (d : ℂ)) *
              ∑ k ∈ Finset.Icc 1 d, ramanujan k (d : ℤ) := by
      congr 1
      apply Finset.sum_congr rfl
      intro d hd
      rw [statement_a d d (Nat.pos_of_mem_divisors hd)
        (Nat.pos_of_mem_divisors hd)]

/-- Exercise 8.3(c).  `∑_{m=1}^{n} c_k(m) = ∑_{d ∣ k} d · μ(k/d) · ⌊n/d⌋`.

In LaTeX:
`\sum_{m=1}^{n} c_k(m) = \sum_{d\mid k} d\,\mu\!\left(\dfrac{k}{d}\right)
   \left\lfloor\dfrac{n}{d}\right\rfloor`.

(Apostol Ch.8, Ex. 3c) -/
theorem statement_c (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (∑ m ∈ Finset.Icc 1 n, ramanujan k (m : ℤ))
      = ∑ d ∈ Nat.divisors k,
          (d : ℂ) * (ArithmeticFunction.moebius (k / d) : ℂ) * ((n / d : ℕ) : ℂ) := by
  simp_rw [ramanujan_nat k (Nat.ne_of_gt hk)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← Finset.mul_sum]
  rw [sum_indicator]

end Apostol_Ch8_Ex3
