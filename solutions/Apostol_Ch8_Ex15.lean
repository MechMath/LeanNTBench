/- @problem
id:          NT-0040
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex15
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch8_Ex15.lean
status:      in-review
targets:     statement_intro, statement_a, statement_b, statement_c
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/49
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped Real
open Complex

/-! ### Exercise 8.15 -/
namespace Apostol_Ch8_Ex15

/-- `e(t) = e^{2πi t}`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * π * I * (t : ℂ))

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [ofReal_add, mul_add, Complex.exp_add]

private lemma e_div_eq_of_modEq (k : ℕ) (hk : 0 < k) (a b : ℤ)
    (hab : a ≡ b [ZMOD (k : ℤ)]) :
    e ((a : ℝ) / k) = e ((b : ℝ) / k) := by
  obtain ⟨z, hz⟩ := hab.dvd
  unfold e
  rw [show ((((a : ℝ) / k : ℝ) : ℂ)) = ((((b : ℝ) / k : ℝ) : ℂ)) - z by
    push_cast at hz ⊢
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
    field_simp [hk0]
    have hzc : (b : ℂ) - a = k * z := by exact_mod_cast hz
    linear_combination -hzc]
  rw [mul_sub, Complex.exp_sub]
  have hexp : Complex.exp (2 * (π : ℂ) * I * z) = 1 := by
    rw [show 2 * (π : ℂ) * I * z = (z : ℂ) * (2 * (π : ℂ) * I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I z
  rw [hexp, div_one]


noncomputable def unitResidueEquiv (k:ℕ) [NeZero k] :
 {h // h ∈ (Finset.range k).filter (fun h => Nat.gcd h k = 1)} ≃ (ZMod k)ˣ := by
  let F : {h // h ∈ (Finset.range k).filter (fun h => Nat.gcd h k = 1)} → (ZMod k)ˣ := fun h =>
    ZMod.unitOfCoprime h.1 (Nat.coprime_iff_gcd_eq_one.mpr (Finset.mem_filter.mp h.2).2)
  apply Equiv.ofBijective F
  constructor
  · intro a b hab
    apply Subtype.ext
    have hz : (a.1 : ZMod k) = b.1 := by exact congrArg (fun u : (ZMod k)ˣ => (u : ZMod k)) hab
    have hm := congrArg ZMod.val hz
    rw [ZMod.val_natCast, ZMod.val_natCast] at hm
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp a.2).1),
      Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp b.2).1)] at hm
    exact hm
  · intro u
    let h := u.1.val
    have hc : Nat.Coprime h k := ZMod.val_coe_unit_coprime u
    let a : {h // h ∈ (Finset.range k).filter (fun h => Nat.gcd h k = 1)} :=
      ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt u.1), hc.gcd_eq_one⟩⟩
    refine ⟨a, ?_⟩
    apply Units.ext
    change (h : ZMod k) = u.1
    exact ZMod.natCast_zmod_val u.1


private lemma unitResidueEquiv_coe (k : ℕ) [NeZero k]
    (h : {h // h ∈ (Finset.range k).filter (fun h => Nat.gcd h k = 1)}) :
    (((unitResidueEquiv k h : (ZMod k)ˣ) : ZMod k)) = (h.1 : ZMod k) := rfl

private lemma unitResidueEquiv_symm_coe (k : ℕ) [NeZero k] (u : (ZMod k)ˣ) :
    (((unitResidueEquiv k).symm u).1 : ZMod k) = (u : ZMod k) := by
  calc
    ((((unitResidueEquiv k).symm u).1 : ZMod k)) =
        (((unitResidueEquiv k ((unitResidueEquiv k).symm u) : (ZMod k)ˣ) : ZMod k)) := by
          exact (unitResidueEquiv_coe k _).symm
    _ = u := by simp

private noncomputable def intUnit (k : ℕ) (m : ℤ) (hm : Int.gcd m k = 1) :
    (ZMod k)ˣ :=
  (show IsUnit (m : ZMod k) from by
    let x : ZMod k := (Int.gcdA m k : ℤ)
    refine ⟨⟨(m : ZMod k), x, ?_, ?_⟩, rfl⟩
    · change (m : ZMod k) * (Int.gcdA m k : ℤ) = 1
      have hz := congrArg (fun z : ℤ => (z : ZMod k)) (Int.gcd_eq_gcd_ab m k)
      norm_num [hm] at hz
      exact hz.symm
    · rw [mul_comm]
      change (m : ZMod k) * (Int.gcdA m k : ℤ) = 1
      have hz := congrArg (fun z : ℤ => (z : ZMod k)) (Int.gcd_eq_gcd_ab m k)
      norm_num [hm] at hz
      exact hz.symm).unit

private lemma intUnit_coe (k : ℕ) (m : ℤ) (hm : Int.gcd m k = 1) :
    ((intUnit k m hm : (ZMod k)ˣ) : ZMod k) = (m : ZMod k) :=
  (show IsUnit (m : ZMod k) from by
    let x : ZMod k := (Int.gcdA m k : ℤ)
    refine ⟨⟨(m : ZMod k), x, ?_, ?_⟩, rfl⟩
    · change (m : ZMod k) * (Int.gcdA m k : ℤ) = 1
      have hz := congrArg (fun z : ℤ => (z : ZMod k)) (Int.gcd_eq_gcd_ab m k)
      norm_num [hm] at hz
      exact hz.symm
    · rw [mul_comm]
      change (m : ZMod k) * (Int.gcdA m k : ℤ) = 1
      have hz := congrArg (fun z : ℤ => (z : ZMod k)) (Int.gcd_eq_gcd_ab m k)
      norm_num [hm] at hz
      exact hz.symm).unit_spec

private noncomputable def crtUnits (a b : ℕ) (h : Nat.Coprime a b) :
    (ZMod (a * b))ˣ ≃* (ZMod a)ˣ × (ZMod b)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

private noncomputable def scaledCRT (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : Nat.Coprime a b) :
    {h // h ∈ (Finset.range (a * b)).filter (fun h => Nat.gcd h (a * b) = 1)} ≃
      ({h // h ∈ (Finset.range a).filter (fun h => Nat.gcd h a = 1)} ×
       {h // h ∈ (Finset.range b).filter (fun h => Nat.gcd h b = 1)}) := by
  letI : NeZero a := ⟨Nat.ne_of_gt ha⟩
  letI : NeZero b := ⟨Nat.ne_of_gt hb⟩
  letI : NeZero (a * b) := ⟨mul_ne_zero (Nat.ne_of_gt ha) (Nat.ne_of_gt hb)⟩
  let ua : (ZMod b)ˣ := ZMod.unitOfCoprime a hc
  let ub : (ZMod a)ˣ := ZMod.unitOfCoprime b hc.symm
  exact ((unitResidueEquiv (a * b)).trans (crtUnits a b hc)).trans
    (((Equiv.mulLeft ub⁻¹).prodCongr (Equiv.mulLeft ua⁻¹)).trans
      ((unitResidueEquiv a).symm.prodCongr (unitResidueEquiv b).symm))

private lemma crtUnits_fst (a b : ℕ) (hc : Nat.Coprime a b)
    (u : (ZMod (a * b))ˣ) :
    ((crtUnits a b hc u).1 : ZMod a) = ((u : ZMod (a * b)).cast : ZMod a) := by
  change (ZMod.chineseRemainder hc (u : ZMod (a * b))).1 = _
  simp [ZMod.chineseRemainder, ZMod.castHom]

private lemma crtUnits_snd (a b : ℕ) (hc : Nat.Coprime a b)
    (u : (ZMod (a * b))ˣ) :
    ((crtUnits a b hc u).2 : ZMod b) = ((u : ZMod (a * b)).cast : ZMod b) := by
  change (ZMod.chineseRemainder hc (u : ZMod (a * b))).2 = _
  simp [ZMod.chineseRemainder, ZMod.castHom]

private lemma scaledCRT_fst (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : Nat.Coprime a b)
    (x : {h // h ∈ (Finset.range (a * b)).filter
      (fun h => Nat.gcd h (a * b) = 1)}) :
    ((x.1 : ℤ) : ZMod a) =
      (b : ZMod a) * (((scaledCRT a b ha hb hc x).1.1 : ℤ) : ZMod a) := by
  letI : NeZero a := ⟨Nat.ne_of_gt ha⟩
  letI : NeZero b := ⟨Nat.ne_of_gt hb⟩
  letI : NeZero (a * b) := ⟨mul_ne_zero (Nat.ne_of_gt ha) (Nat.ne_of_gt hb)⟩
  let u := unitResidueEquiv (a * b) x
  let v := crtUnits a b hc u
  let ub : (ZMod a)ˣ := ZMod.unitOfCoprime b hc.symm
  have hub : (ub : ZMod a) = (b : ZMod a) := rfl
  have hx : (u : ZMod (a * b)) = (x.1 : ZMod (a * b)) :=
    unitResidueEquiv_coe (a * b) x
  have hv : (v.1 : ZMod a) = (x.1 : ZMod a) := by
    rw [crtUnits_fst, hx]
    simp
  have hs : (((scaledCRT a b ha hb hc x).1.1 : ℤ) : ZMod a) =
      ((ub⁻¹ * v.1 : (ZMod a)ˣ) : ZMod a) := by
    norm_cast
    change (((unitResidueEquiv a).symm (ub⁻¹ * v.1)).1 : ZMod a) = _
    exact unitResidueEquiv_symm_coe a _
  norm_cast at hs ⊢
  push_cast
  rw [hs, Units.val_mul, ← hub, ← hv]
  change (v.1 : ZMod a) = (ub : ZMod a) * (((ub⁻¹ : (ZMod a)ˣ) : ZMod a) * (v.1 : ZMod a))
  rw [← mul_assoc, Units.mul_inv, one_mul]

private lemma scaledCRT_snd (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : Nat.Coprime a b)
    (x : {h // h ∈ (Finset.range (a * b)).filter
      (fun h => Nat.gcd h (a * b) = 1)}) :
    ((x.1 : ℤ) : ZMod b) =
      (a : ZMod b) * (((scaledCRT a b ha hb hc x).2.1 : ℤ) : ZMod b) := by
  letI : NeZero a := ⟨Nat.ne_of_gt ha⟩
  letI : NeZero b := ⟨Nat.ne_of_gt hb⟩
  letI : NeZero (a * b) := ⟨mul_ne_zero (Nat.ne_of_gt ha) (Nat.ne_of_gt hb)⟩
  let u := unitResidueEquiv (a * b) x
  let v := crtUnits a b hc u
  let ua : (ZMod b)ˣ := ZMod.unitOfCoprime a hc
  have hua : (ua : ZMod b) = (a : ZMod b) := rfl
  have hx : (u : ZMod (a * b)) = (x.1 : ZMod (a * b)) :=
    unitResidueEquiv_coe (a * b) x
  have hv : (v.2 : ZMod b) = (x.1 : ZMod b) := by
    rw [crtUnits_snd, hx]
    simp
  have hs : (((scaledCRT a b ha hb hc x).2.1 : ℤ) : ZMod b) =
      ((ua⁻¹ * v.2 : (ZMod b)ˣ) : ZMod b) := by
    norm_cast
    change (((unitResidueEquiv b).symm (ua⁻¹ * v.2)).1 : ZMod b) = _
    exact unitResidueEquiv_symm_coe b _
  norm_cast at hs ⊢
  push_cast
  rw [hs, Units.val_mul, ← hua, ← hv]
  change (v.2 : ZMod b) = (ua : ZMod b) * (((ua⁻¹ : (ZMod b)ˣ) : ZMod b) * (v.2 : ZMod b))
  rw [← mul_assoc, Units.mul_inv, one_mul]

/-- Ramanujan's sum `c_k(m) = ∑_{h mod k, (h,k)=1} e^{2πi m h / k}`. -/
noncomputable def ramanujan (k : ℕ) (m : ℤ) : ℂ :=
  ∑ h ∈ (Finset.range k).filter (fun h => Nat.gcd h k = 1), e ((h * m : ℝ) / k)

/-- The Kloosterman sum
`K(m, n; k) = ∑_{h mod k, (h,k)=1} e^{2πi (m·h + n·h') / k}`, where `h'` is the
reciprocal of `h` mod `k`.  The reciprocal data is supplied as a function
`hinv : ℕ → ℤ` with `h · (hinv h) ≡ 1 (mod k)` for `(h, k) = 1`. -/
noncomputable def kloosterman (k : ℕ) (m n : ℤ) (hinv : ℕ → ℤ) : ℂ :=
  ∑ h ∈ (Finset.range k).filter (fun h => Nat.gcd h k = 1),
    e (((m * h + n * hinv h : ℤ) : ℝ) / k)

/-- Exercise 8.15 (intro).  When `k ∣ n` the Kloosterman sum reduces to Ramanujan's
sum `c_k(m)`.

In LaTeX: if `k \mid n` then `K(m,n;k) = c_k(m)`.

(Apostol Ch.8, Ex. 15 intro) -/
theorem statement_intro (k : ℕ) (hk : 1 ≤ k) (m n : ℤ) (hkn : (k : ℤ) ∣ n)
    (hinv : ℕ → ℤ)
    (hinv_spec : ∀ h, Nat.gcd h k = 1 → (h : ℤ) * hinv h ≡ 1 [ZMOD (k : ℤ)]) :
    kloosterman k m n hinv = ramanujan k m := by
  classical
  unfold kloosterman ramanujan
  apply Finset.sum_congr rfl
  intro h hh
  have hn : n * hinv h ≡ 0 [ZMOD (k : ℤ)] := by
    rw [Int.modEq_zero_iff_dvd]
    exact dvd_mul_of_dvd_left hkn _
  have hr : e (((h * m : ℤ) : ℝ) / k) =
      e (((m * (h : ℤ) : ℤ) : ℝ) / k) := by
    congr 2
    norm_num
    ring
  trans e (((m * (h : ℤ) : ℤ) : ℝ) / k)
  · apply e_div_eq_of_modEq k (Nat.zero_lt_of_lt hk)
    simpa using (Int.ModEq.add (Int.ModEq.refl (m * h)) hn)
  · convert hr.symm using 1 <;> norm_num

/-- Exercise 8.15(a).  Symmetry of the Kloosterman sum: `K(m, n; k) = K(n, m; k)`.

In LaTeX: `K(m,n;k) = K(n,m;k)`.

(Apostol Ch.8, Ex. 15a) -/
theorem statement_a (k : ℕ) (hk : 1 ≤ k) (m n : ℤ) (hinv : ℕ → ℤ)
    (hinv_spec : ∀ h, Nat.gcd h k = 1 → (h : ℤ) * hinv h ≡ 1 [ZMOD (k : ℤ)]) :
    kloosterman k m n hinv = kloosterman k n m hinv := by
  classical
  letI : NeZero k := ⟨Nat.ne_of_gt hk⟩
  let S := {h // h ∈ (Finset.range k).filter (fun h => Nat.gcd h k = 1)}
  rw [show kloosterman k m n hinv = ∑ h : S, e (((m*h.1+n*hinv h.1:ℤ):ℝ)/k) by
    unfold kloosterman
    exact Finset.sum_subtype _ (fun x => Iff.rfl) _]
  rw [show kloosterman k n m hinv = ∑ h : S, e (((n*h.1+m*hinv h.1:ℤ):ℝ)/k) by
    unfold kloosterman
    exact Finset.sum_subtype _ (fun x => Iff.rfl) _]
  let E := unitResidueEquiv k
  let invE : S ≃ S := (E.trans (Equiv.inv (ZMod k)ˣ)).trans E.symm
  have hE (a : S) : ((E a : (ZMod k)ˣ) : ZMod k) = (a.1 : ZMod k) := by
    rfl
  rw [← Equiv.sum_comp invE]
  apply Fintype.sum_congr
  intro h
  have heInv (a : S) : E (invE a) = (E a)⁻¹ := by
    change E (E.symm ((E a)⁻¹)) = (E a)⁻¹
    simp
  have hj0 (a : S) : ((invE a).1 : ℤ) ≡ hinv a.1 [ZMOD (k : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    norm_cast
    calc
      ((invE a).1 : ZMod k) = (E (invE a) : ZMod k) := (hE _).symm
      _ = ((E a)⁻¹ : (ZMod k)ˣ) := congrArg (fun u : (ZMod k)ˣ => (u : ZMod k)) (heInv a)
      _ = (hinv a.1 : ZMod k) := (Units.eq_inv_of_mul_eq_one_left (by
        change ((E a : (ZMod k)ˣ) : ZMod k) * (hinv a.1 : ZMod k) = 1
        rw [hE a]
        simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_one] using
          (ZMod.intCast_eq_intCast_iff _ _ _).mpr
            (hinv_spec a.1 (Finset.mem_filter.mp a.2).2))).symm
  have hj := hj0 h
  have hinvE : invE (invE h) = h := by
    apply E.injective
    rw [heInv, heInv, inv_inv]
  have hji : hinv (invE h).1 ≡ (h.1 : ℤ) [ZMOD (k : ℤ)] := by
    have ht := hj0 (invE h)
    rw [hinvE] at ht
    simpa [mul_assoc, mul_comm, mul_left_comm, add_comm, add_left_comm, add_assoc] using ht.symm
  have hsums : m * ((invE h).1 : ℤ) + n * hinv (invE h).1 ≡
      n * (h.1 : ℤ) + m * hinv h.1 [ZMOD (k : ℤ)] := by
    simpa [add_comm, add_left_comm, add_assoc, mul_comm] using
      (Int.ModEq.add (hj.mul_left m) (hji.mul_left n))
  exact e_div_eq_of_modEq k (Nat.zero_lt_of_lt hk) _ _ hsums


set_option maxHeartbeats 1000000 in
/-- Exercise 8.15(b).  `K(m, n; k) = K(1, m·n; k)` whenever `(m, k) = 1`.

In LaTeX: `K(m,n;k) = K(1,mn;k)` when `(m,k)=1`.

(Apostol Ch.8, Ex. 15b) -/
theorem statement_b (k : ℕ) (hk : 1 ≤ k) (m n : ℤ) (hm : Int.gcd m k = 1)
    (hinv : ℕ → ℤ)
    (hinv_spec : ∀ h, Nat.gcd h k = 1 → (h : ℤ) * hinv h ≡ 1 [ZMOD (k : ℤ)]) :
    kloosterman k m n hinv = kloosterman k 1 (m * n) hinv := by
  classical
  letI : NeZero k := ⟨Nat.ne_of_gt hk⟩
  let S := {h // h ∈ (Finset.range k).filter (fun h => Nat.gcd h k = 1)}
  let E := unitResidueEquiv k
  let um := intUnit k m hm
  let mulE : S ≃ S := (E.trans (Equiv.mulLeft um)).trans E.symm
  rw [show kloosterman k m n hinv = ∑ h : S,
      e (((m * h.1 + n * hinv h.1 : ℤ) : ℝ) / k) by
    unfold kloosterman
    exact Finset.sum_subtype _ (fun x => Iff.rfl) _]
  rw [show kloosterman k 1 (m * n) hinv = ∑ h : S,
      (e (((((h.1 : ℤ) + (m * n) * hinv h.1 : ℤ) : ℝ) / k)) : ℂ) by
    unfold kloosterman
    simp only [one_mul]
    exact Finset.sum_subtype _ (fun x => Iff.rfl)
      (fun h : ℕ => (e (((((h : ℤ) + (m * n) * hinv h : ℤ) : ℝ) / k)) : ℂ))]
  nth_rewrite 2 [← Equiv.sum_comp mulE]
  apply Fintype.sum_congr
  intro h
  have hmul : ((mulE h).1 : ℤ) ≡ m * h.1 [ZMOD (k : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    norm_cast
    calc
      ((mulE h).1 : ZMod k) = ((E (mulE h) : (ZMod k)ˣ) : ZMod k) := rfl
      _ = ((um * E h : (ZMod k)ˣ) : ZMod k) := by
        congr 1
        change E (E.symm (um * E h)) = um * E h
        simp
      _ = (m : ZMod k) * (h.1 : ZMod k) := by
        rw [Units.val_mul, intUnit_coe]
        rfl
      _ = ((m * h.1 : ℤ) : ZMod k) := by norm_num
  have hE (a : S) : ((E a : (ZMod k)ˣ) : ZMod k) = (a.1 : ZMod k) := rfl
  have heMul (a : S) : E (mulE a) = um * E a := by
    change E (E.symm (um * E a)) = um * E a
    simp
  have hinv_eq_inv (a : S) : (hinv a.1 : ZMod k) =
      (((E a)⁻¹ : (ZMod k)ˣ) : ZMod k) := by
    apply Units.eq_inv_of_mul_eq_one_left
    rw [hE]
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_one] using
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr
        (hinv_spec a.1 (Finset.mem_filter.mp a.2).2)
  have hinvmul : m * hinv (mulE h).1 ≡ hinv h.1 [ZMOD (k : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simpa only [Int.cast_mul] using (show
      (m : ZMod k) * (hinv (mulE h).1 : ZMod k) = (hinv h.1 : ZMod k) by
        rw [hinv_eq_inv, heMul, hinv_eq_inv, ← intUnit_coe k m hm]
        change (um : ZMod k) * (((um * E h)⁻¹ : (ZMod k)ˣ) : ZMod k) =
          (((E h)⁻¹ : (ZMod k)ˣ) : ZMod k)
        rw [mul_inv_rev, Units.val_mul]
        calc
          (um : ZMod k) * ((((E h)⁻¹ * um⁻¹ : (ZMod k)ˣ) : ZMod k)) =
              (((E h)⁻¹ : (ZMod k)ˣ) : ZMod k) *
                ((um : ZMod k) * (um⁻¹ : (ZMod k)ˣ)) := by simp only [Units.val_mul]; ring
          _ = (((E h)⁻¹ : (ZMod k)ˣ) : ZMod k) := by
            rw [show (um : ZMod k) * (um⁻¹ : (ZMod k)ˣ) = 1 from Units.mul_inv um,
              mul_one])
  apply e_div_eq_of_modEq k (Nat.zero_lt_of_lt hk)
  have hsums := Int.ModEq.add hmul (hinvmul.mul_left n)
  have ht : m * (n * hinv (mulE h).1) + (mulE h).1 ≡
      n * hinv h.1 + m * h.1 [ZMOD (k : ℤ)] := by
    simpa [mul_assoc, mul_comm, mul_left_comm, add_comm, add_left_comm, add_assoc] using hsums
  simpa [mul_assoc, mul_comm, mul_left_comm, add_comm, add_left_comm, add_assoc] using ht.symm

/-- Exercise 8.15(c).  Given `n, k₁, k₂` with `(k₁, k₂) = 1`, there exist integers
`n₁, n₂` with `n ≡ n₁ k₂² + n₂ k₁² (mod k₁ k₂)`, and then
`K(m, n; k₁ k₂) = K(m, n₁; k₁) · K(m, n₂; k₂)`.

In LaTeX: there exist `n_1, n_2` with `n \equiv n_1 k_2^2 + n_2 k_1^2 \pmod{k_1 k_2}`
and `K(m,n;k_1 k_2) = K(m,n_1;k_1)\,K(m,n_2;k_2)`.

(Apostol Ch.8, Ex. 15c) -/
theorem statement_c (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hcop : Nat.Coprime k₁ k₂) (m n : ℤ)
    (hinv : ℕ → ℤ) (hinv₁ : ℕ → ℤ) (hinv₂ : ℕ → ℤ)
    (hinv_spec : ∀ h, Nat.gcd h (k₁ * k₂) = 1 →
        (h : ℤ) * hinv h ≡ 1 [ZMOD ((k₁ * k₂ : ℕ) : ℤ)])
    (hinv₁_spec : ∀ h, Nat.gcd h k₁ = 1 → (h : ℤ) * hinv₁ h ≡ 1 [ZMOD (k₁ : ℤ)])
    (hinv₂_spec : ∀ h, Nat.gcd h k₂ = 1 → (h : ℤ) * hinv₂ h ≡ 1 [ZMOD (k₂ : ℤ)]) :
    ∃ n₁ n₂ : ℤ,
      n ≡ n₁ * (k₂ : ℤ) ^ 2 + n₂ * (k₁ : ℤ) ^ 2 [ZMOD ((k₁ * k₂ : ℕ) : ℤ)] ∧
      kloosterman (k₁ * k₂) m n hinv
        = kloosterman k₁ m n₁ hinv₁ * kloosterman k₂ m n₂ hinv₂ := by
  classical
  let n₁ : ℤ := n * Int.gcdA ((k₂ : ℤ) ^ 2) ((k₁ : ℤ) ^ 2)
  let n₂ : ℤ := n * Int.gcdB ((k₂ : ℤ) ^ 2) ((k₁ : ℤ) ^ 2)
  refine ⟨n₁, n₂, ?_, ?_⟩
  · rw [Int.modEq_iff_dvd]
    have hg : Int.gcd ((k₂ : ℤ) ^ 2) ((k₁ : ℤ) ^ 2) = 1 := by
      rw [Int.gcd_eq_natAbs]
      norm_num only [Int.natAbs_pow, Int.natAbs_natCast]
      exact Nat.coprime_iff_gcd_eq_one.mp ((hcop.symm.pow_left 2).pow_right 2)
    have hz := Int.gcd_eq_gcd_ab ((k₂ : ℤ) ^ 2) ((k₁ : ℤ) ^ 2)
    rw [hg] at hz
    rw [show n₁ * (k₂ : ℤ) ^ 2 + n₂ * (k₁ : ℤ) ^ 2 = n by
      dsimp [n₁, n₂]
      calc
        _ = n * ((k₂ : ℤ) ^ 2 * Int.gcdA ((k₂ : ℤ) ^ 2) ((k₁ : ℤ) ^ 2) +
            (k₁ : ℤ) ^ 2 * Int.gcdB ((k₂ : ℤ) ^ 2) ((k₁ : ℤ) ^ 2)) := by ring
        _ = n := by rw [← hz]; norm_num]
    simp
  · letI : NeZero k₁ := ⟨Nat.ne_of_gt hk₁⟩
    letI : NeZero k₂ := ⟨Nat.ne_of_gt hk₂⟩
    letI : NeZero (k₁ * k₂) := ⟨mul_ne_zero (Nat.ne_of_gt hk₁) (Nat.ne_of_gt hk₂)⟩
    let S := {h // h ∈ (Finset.range (k₁ * k₂)).filter
      (fun h => Nat.gcd h (k₁ * k₂) = 1)}
    let S₁ := {h // h ∈ (Finset.range k₁).filter (fun h => Nat.gcd h k₁ = 1)}
    let S₂ := {h // h ∈ (Finset.range k₂).filter (fun h => Nat.gcd h k₂ = 1)}
    let C : S ≃ S₁ × S₂ := scaledCRT k₁ k₂ hk₁ hk₂ hcop
    unfold kloosterman
    rw [show ((k₁ * k₂ : ℕ) : ℝ) = (k₁ : ℝ) * k₂ by norm_num]
    rw [Finset.sum_subtype _ (fun x => Iff.rfl)
      (fun h : ℕ => (e ((((m * h + n * hinv h : ℤ) : ℝ) / (k₁ * k₂))) : ℂ))]
    change (∑ h : S, e ((((m * h.1 + n * hinv h.1 : ℤ) : ℝ) /
      ((k₁ : ℝ) * k₂)))) = _
    trans ∑ p : S₁ × S₂, e ((((m * (C.symm p).1 + n * hinv (C.symm p).1 : ℤ) : ℝ) /
      ((k₁ : ℝ) * k₂)))
    · exact Fintype.sum_equiv C (fun h : S => e ((((m * h.1 + n * hinv h.1 : ℤ) : ℝ) /
        ((k₁ : ℝ) * k₂)))) _ (fun h => by rw [C.symm_apply_apply])
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_subtype (Finset.range k₁ |>.filter (fun h => Nat.gcd h k₁ = 1))
      (fun x => Iff.rfl)
      (fun h : ℕ => (e ((((m * h + n₁ * hinv₁ h : ℤ) : ℝ) / k₁)) : ℂ))]
    rw [Finset.sum_subtype (Finset.range k₂ |>.filter (fun h => Nat.gcd h k₂ = 1))
      (fun x => Iff.rfl)
      (fun h : ℕ => (e ((((m * h + n₂ * hinv₂ h : ℤ) : ℝ) / k₂)) : ℂ))]
    rw [Fintype.sum_mul_sum]
    apply Fintype.sum_congr
    intro a
    apply Fintype.sum_congr
    intro b
    rw [← e_add]
    let x : S := C.symm (a, b)
    have ha : ((x.1 : ℤ) : ZMod k₁) = ((k₂ : ℤ) : ZMod k₁) * (a.1 : ZMod k₁) := by
      have ht := scaledCRT_fst k₁ k₂ hk₁ hk₂ hcop x
      have hx : C x = (a, b) := C.apply_symm_apply _
      rw [show (scaledCRT k₁ k₂ hk₁ hk₂ hcop x).1 = a from congrArg Prod.fst hx] at ht
      simpa only [Int.cast_natCast, Int.cast_mul] using ht
    have hb : ((x.1 : ℤ) : ZMod k₂) = ((k₁ : ℤ) : ZMod k₂) * (b.1 : ZMod k₂) := by
      have ht := scaledCRT_snd k₁ k₂ hk₁ hk₂ hcop x
      have hx : C x = (a, b) := C.apply_symm_apply _
      rw [show (scaledCRT k₁ k₂ hk₁ hk₂ hcop x).2 = b from congrArg Prod.snd hx] at ht
      simpa only [Int.cast_natCast, Int.cast_mul] using ht
    have hia : (hinv x.1 : ZMod k₁) =
        (((k₂ : ZMod k₁) * (a.1 : ZMod k₁))⁻¹) := by
      norm_cast at ha ⊢
      rw [← ha]
      apply (ZMod.inv_eq_of_mul_eq_one k₁ (x.1 : ZMod k₁) (hinv x.1 : ZMod k₁) ?_).symm
      have hs := (hinv_spec x.1 (Finset.mem_filter.mp x.2).2).of_dvd
        (show (k₁ : ℤ) ∣ (k₁ * k₂ : ℕ) by
          norm_cast
          exact dvd_mul_right k₁ k₂)
      simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_one] using
        (ZMod.intCast_eq_intCast_iff _ _ _).mpr hs
    have hib : (hinv x.1 : ZMod k₂) =
        (((k₁ : ZMod k₂) * (b.1 : ZMod k₂))⁻¹) := by
      norm_cast at hb ⊢
      rw [← hb]
      apply (ZMod.inv_eq_of_mul_eq_one k₂ (x.1 : ZMod k₂) (hinv x.1 : ZMod k₂) ?_).symm
      have hs := (hinv_spec x.1 (Finset.mem_filter.mp x.2).2).of_dvd
        (show (k₂ : ℤ) ∣ (k₁ * k₂ : ℕ) by
          norm_cast
          exact dvd_mul_left k₂ k₁)
      simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_one] using
        (ZMod.intCast_eq_intCast_iff _ _ _).mpr hs
    have hiaUnit : (a.1 : ZMod k₁) * (hinv₁ a.1 : ZMod k₁) = 1 := by
      simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_one] using
        (ZMod.intCast_eq_intCast_iff _ _ _).mpr
          (hinv₁_spec a.1 (Finset.mem_filter.mp a.2).2)
    have hibUnit : (b.1 : ZMod k₂) * (hinv₂ b.1 : ZMod k₂) = 1 := by
      simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_one] using
        (ZMod.intCast_eq_intCast_iff _ _ _).mpr
          (hinv₂_spec b.1 (Finset.mem_filter.mp b.2).2)
    have haInv : ((k₂ : ZMod k₁) * (hinv x.1 : ZMod k₁)) =
        (hinv₁ a.1 : ZMod k₁) := by
      have hc : (a.1 : ZMod k₁) * ((k₂ : ZMod k₁) * (hinv x.1 : ZMod k₁)) = 1 := by
        calc
          _ = ((k₂ : ZMod k₁) * (a.1 : ZMod k₁)) * (hinv x.1 : ZMod k₁) := by ring
          _ = (x.1 : ZMod k₁) * (hinv x.1 : ZMod k₁) := by
            simpa only [Int.cast_mul, Int.cast_natCast] using
              congrArg (fun z : ZMod k₁ => z * (hinv x.1 : ZMod k₁)) ha.symm
          _ = 1 := by
            simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_one] using
              (ZMod.intCast_eq_intCast_iff _ _ _).mpr
                ((hinv_spec x.1 (Finset.mem_filter.mp x.2).2).of_dvd
                  (show (k₁ : ℤ) ∣ (k₁ * k₂ : ℕ) by norm_cast; exact dvd_mul_right k₁ k₂))
      let ua := unitResidueEquiv k₁ a
      have hu : (ua : ZMod k₁) = (a.1 : ZMod k₁) := unitResidueEquiv_coe k₁ a
      have hc' : (ua : ZMod k₁) * ((k₂ : ZMod k₁) * (hinv x.1 : ZMod k₁)) = 1 := by
        rw [hu]; exact hc
      have hia' : (ua : ZMod k₁) * (hinv₁ a.1 : ZMod k₁) = 1 := by
        rw [hu]; exact hiaUnit
      exact (Units.eq_inv_of_mul_eq_one_left hc').trans
        (Units.eq_inv_of_mul_eq_one_left hia').symm
    have hbInv : ((k₁ : ZMod k₂) * (hinv x.1 : ZMod k₂)) =
        (hinv₂ b.1 : ZMod k₂) := by
      have hc : (b.1 : ZMod k₂) * ((k₁ : ZMod k₂) * (hinv x.1 : ZMod k₂)) = 1 := by
        calc
          _ = ((k₁ : ZMod k₂) * (b.1 : ZMod k₂)) * (hinv x.1 : ZMod k₂) := by ring
          _ = (x.1 : ZMod k₂) * (hinv x.1 : ZMod k₂) := by
            simpa only [Int.cast_mul, Int.cast_natCast] using
              congrArg (fun z : ZMod k₂ => z * (hinv x.1 : ZMod k₂)) hb.symm
          _ = 1 := by
            simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_one] using
              (ZMod.intCast_eq_intCast_iff _ _ _).mpr
                ((hinv_spec x.1 (Finset.mem_filter.mp x.2).2).of_dvd
                  (show (k₂ : ℤ) ∣ (k₁ * k₂ : ℕ) by norm_cast; exact dvd_mul_left k₂ k₁))
      let ub := unitResidueEquiv k₂ b
      have hu : (ub : ZMod k₂) = (b.1 : ZMod k₂) := unitResidueEquiv_coe k₂ b
      have hc' : (ub : ZMod k₂) * ((k₁ : ZMod k₂) * (hinv x.1 : ZMod k₂)) = 1 := by
        rw [hu]; exact hc
      have hib' : (ub : ZMod k₂) * (hinv₂ b.1 : ZMod k₂) = 1 := by
        rw [hu]; exact hibUnit
      exact (Units.eq_inv_of_mul_eq_one_left hc').trans
        (Units.eq_inv_of_mul_eq_one_left hib').symm
    let A : ℤ := m * x.1 + n * hinv x.1
    let B : ℤ := (k₂ : ℤ) * (m * a.1 + n₁ * hinv₁ a.1) +
      (k₁ : ℤ) * (m * b.1 + n₂ * hinv₂ b.1)
    have hn : n = n₁ * (k₂ : ℤ) ^ 2 + n₂ * (k₁ : ℤ) ^ 2 := by
      dsimp [n₁, n₂]
      have hz := Int.gcd_eq_gcd_ab ((k₂ : ℤ) ^ 2) ((k₁ : ℤ) ^ 2)
      have hg : Int.gcd ((k₂ : ℤ) ^ 2) ((k₁ : ℤ) ^ 2) = 1 := by
        rw [Int.gcd_eq_natAbs]
        norm_num only [Int.natAbs_pow, Int.natAbs_natCast]
        exact Nat.coprime_iff_gcd_eq_one.mp ((hcop.symm.pow_left 2).pow_right 2)
      rw [hg] at hz
      calc
        n = n * ((k₂ : ℤ) ^ 2 * Int.gcdA ((k₂ : ℤ) ^ 2) ((k₁ : ℤ) ^ 2) +
          (k₁ : ℤ) ^ 2 * Int.gcdB ((k₂ : ℤ) ^ 2) ((k₁ : ℤ) ^ 2)) := by rw [← hz]; norm_num
        _ = _ := by ring
    have hmod1 : (A : ZMod k₁) = (B : ZMod k₁) := by
      dsimp [A, B]
      have hn' := congrArg (fun z : ℤ => (z : ZMod k₁)) hn
      simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at hn'
      have hk1 : (k₁ : ZMod k₁) = 0 := by simp
      rw [hk1, zero_pow (by norm_num), mul_zero, add_zero] at hn'
      push_cast
      have ha' : (x.1 : ZMod k₁) = (k₂ : ZMod k₁) * (a.1 : ZMod k₁) := by
        simpa only [Int.cast_natCast] using ha
      rw [ha', hn', hk1]
      push_cast at haInv
      rw [← haInv]
      ring
    have hmod2 : (A : ZMod k₂) = (B : ZMod k₂) := by
      dsimp [A, B]
      have hn' := congrArg (fun z : ℤ => (z : ZMod k₂)) hn
      simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at hn'
      have hk2 : (k₂ : ZMod k₂) = 0 := by simp
      rw [hk2, zero_pow (by norm_num), mul_zero, zero_add] at hn'
      push_cast
      have hb' : (x.1 : ZMod k₂) = (k₁ : ZMod k₂) * (b.1 : ZMod k₂) := by
        simpa only [Int.cast_natCast] using hb
      rw [hb', hn', hk2]
      push_cast at hbInv
      rw [← hbInv]
      ring
    have hAB : (k₁ * k₂ : ℤ) ∣ B - A := by
      apply IsCoprime.mul_dvd hcop.isCoprime
      · exact ((ZMod.intCast_eq_intCast_iff A B k₁).mp hmod1).dvd
      · exact ((ZMod.intCast_eq_intCast_iff A B k₂).mp hmod2).dvd
    have hmod : A ≡ B [ZMOD ((k₁ * k₂ : ℕ) : ℤ)] :=
      Int.modEq_iff_dvd.mpr (by simpa only [Int.natCast_mul] using hAB)
    have he := e_div_eq_of_modEq (k₁ * k₂)
      (mul_pos (Nat.zero_lt_of_lt hk₁) (Nat.zero_lt_of_lt hk₂)) A B hmod
    have hfrac : (B : ℝ) / ((k₁ * k₂ : ℕ) : ℝ) =
        ((m * a.1 + n₁ * hinv₁ a.1 : ℤ) : ℝ) / k₁ +
        ((m * b.1 + n₂ * hinv₂ b.1 : ℤ) : ℝ) / k₂ := by
      dsimp [B]
      push_cast
      have hk₁0 : (k₁ : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk₁)
      have hk₂0 : (k₂ : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk₂)
      field_simp
    calc
      _ = e ((A : ℝ) / ((k₁ * k₂ : ℕ) : ℝ)) := by
        simp only [A, x, Nat.cast_mul]
      _ = e ((B : ℝ) / ((k₁ * k₂ : ℕ) : ℝ)) := he
      _ = _ := congrArg e hfrac

end Apostol_Ch8_Ex15
