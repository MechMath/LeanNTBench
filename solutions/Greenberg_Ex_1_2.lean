/- @problem
id:          NT-0207
book:        Greenberg
source:      Greenberg, Iwasawa Theory for Elliptic Curves, Exercise 1.2
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Greenberg_Ex_1_2.lean
status:      in-review
targets:     ex_1_2
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/217
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Greenberg_Ex_1_2

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace GreenbergAut

private abbrev Q (p : ℕ) [Fact p.Prime] : Type :=
  ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup

private def integerSubmodule (p : ℕ) [Fact p.Prime] : Submodule ℤ_[p] ℚ_[p] where
  carrier := PadicInt.subring p
  add_mem' := (PadicInt.subring p).add_mem
  zero_mem' := (PadicInt.subring p).zero_mem
  smul_mem' := by
    intro a x hx
    change ‖a • x‖ ≤ 1
    rw [Algebra.smul_def, norm_mul]
    calc
      ‖(a : ℚ_[p])‖ * ‖x‖ ≤ 1 * ‖x‖ :=
        mul_le_mul_of_nonneg_right a.property (norm_nonneg _)
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hx (by norm_num)
      _ = 1 := by ring

private noncomputable instance (p : ℕ) [Fact p.Prime] : Module ℤ_[p] (Q p) :=
  inferInstanceAs (Module ℤ_[p] (ℚ_[p] ⧸ integerSubmodule p))

private noncomputable def j (p n : ℕ) [Fact p.Prime] : ℤ_[p] →+ Q p where
  toFun z := QuotientAddGroup.mk (((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p]))
  map_zero' := by simp
  map_add' a b := by
    simp only [PadicInt.coe_add, mul_add]
    rfl

private theorem j_torsion (p n : ℕ) [Fact p.Prime] (z : ℤ_[p]) :
    (p ^ n) • j p n z = 0 := by
  letI : (PadicInt.subring p).toAddSubgroup.Normal :=
    AddSubgroup.normal_of_comm _
  change (p ^ n) • (QuotientAddGroup.mk _ : Q p) = 0
  rw [← QuotientAddGroup.mk_nsmul]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  change ((p ^ n : ℕ) • (((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p]))) ∈
    (PadicInt.subring p).toAddSubgroup
  have hp : ((p ^ n : ℕ) : ℚ_[p]) ≠ 0 := by
    exact_mod_cast pow_ne_zero n (Nat.ne_of_gt (Fact.out : p.Prime).pos)
  have heq : (p ^ n : ℕ) • (((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p])) = z := by
    rw [nsmul_eq_mul]
    field_simp [hp]
  rw [heq]
  exact z.property

private theorem j_eq_zero_iff (p n : ℕ) [Fact p.Prime] (z : ℤ_[p]) :
    j p n z = 0 ↔ PadicInt.toZModPow n z = 0 := by
  letI : (PadicInt.subring p).toAddSubgroup.Normal :=
    AddSubgroup.normal_of_comm _
  change (QuotientAddGroup.mk _ : Q p) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  change ‖(((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p]))‖ ≤ 1 ↔ _
  have hp : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) := by
    exact zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hnorm : ‖(((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p]))‖ =
      ‖z‖ / ((p : ℝ) ^ (-(n : ℤ))) := by
    rw [norm_mul, norm_inv, Nat.cast_pow, Padic.norm_p_pow]
    simp only [PadicInt.norm_def, div_eq_mul_inv]
    ring
  rw [hnorm, div_le_iff₀ hp, one_mul, PadicInt.norm_le_pow_iff_mem_span_pow,
    ← PadicInt.ker_toZModPow, RingHom.mem_ker]

private noncomputable def T (p n : ℕ) [Fact p.Prime] : AddSubgroup (Q p) :=
  (nsmulAddMonoidHom (p ^ n)).ker

private theorem j_surj_T (p n : ℕ) [Fact p.Prime] (q : Q p) (hq : q ∈ T p n) :
    ∃ z : ℤ_[p], j p n z = q := by
  letI : (PadicInt.subring p).toAddSubgroup.Normal :=
    AddSubgroup.normal_of_comm _
  induction q using QuotientAddGroup.induction_on with
  | _ x =>
    have hq' : (p ^ n) • (QuotientAddGroup.mk x : Q p) = 0 := hq
    rw [← QuotientAddGroup.mk_nsmul] at hq'
    have hz : (p ^ n) • x ∈ (PadicInt.subring p).toAddSubgroup :=
      (QuotientAddGroup.eq_zero_iff _).mp hq'
    let z : ℤ_[p] := ⟨(p ^ n) • x, hz⟩
    refine ⟨z, ?_⟩
    change (QuotientAddGroup.mk (((p ^ n : ℕ) : ℚ_[p])⁻¹ * ((p ^ n) • x)) : Q p) =
      QuotientAddGroup.mk x
    have hp : ((p ^ n : ℕ) : ℚ_[p]) ≠ 0 := by
      exact_mod_cast pow_ne_zero n (Nat.ne_of_gt (Fact.out : p.Prime).pos)
    congr 1
    rw [nsmul_eq_mul]
    field_simp [hp]

private theorem zmod_surj (p n : ℕ) [Fact p.Prime] :
    Function.Surjective (PadicInt.toZModPow n : ℤ_[p] → ZMod (p ^ n)) := by
  intro a
  refine ⟨(a.val : ℤ_[p]), ?_⟩
  simp only [map_natCast, ZMod.natCast_zmod_val]

private theorem q_primary (p : ℕ) [Fact p.Prime] (a : Q p) :
    ∃ n : ℕ, p ^ n • a = 0 := by
  letI : (PadicInt.subring p).toAddSubgroup.Normal := AddSubgroup.normal_of_comm _
  induction a using QuotientAddGroup.induction_on with
  | _ x =>
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p
      (show 0 < (‖x‖ + 1)⁻¹ by positivity)
    refine ⟨n, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    change ‖(p ^ n : ℕ) • x‖ ≤ 1
    rw [nsmul_eq_mul, norm_mul, Nat.cast_pow, Padic.norm_p_pow]
    have hlt : (p : ℝ) ^ (-(n : ℤ)) * (‖x‖ + 1) < 1 := by
      rw [inv_eq_one_div] at hn
      exact (lt_div_iff₀ (by positivity)).mp hn
    nlinarith [norm_nonneg x,
      zpow_nonneg (show (0 : ℝ) ≤ p by positivity) (-(n : ℤ))]

private theorem j_eq_smul (p n : ℕ) [Fact p.Prime] (z : ℤ_[p]) :
    j p n z = z • j p n 1 := by
  have hsmul (x : ℚ_[p]) :
      z • (QuotientAddGroup.mk x : Q p) = QuotientAddGroup.mk (z • x) := by
    rfl
  simp only [j, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [hsmul]
  congr 1
  simp [Algebra.smul_def, mul_comm]

private theorem j_eq_iff_digits (p n : ℕ) [Fact p.Prime] (z w : ℤ_[p]) :
    j p n z = j p n w ↔
      PadicInt.toZModPow n z = PadicInt.toZModPow n w := by
  rw [← sub_eq_zero, ← map_sub, j_eq_zero_iff,
    map_sub, sub_eq_zero]

private theorem j_succ_mul_p (p n : ℕ) [Fact p.Prime] (z : ℤ_[p]) :
    p • j p (n + 1) z = j p n z := by
  change p • (QuotientAddGroup.mk
      (((p ^ (n + 1) : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p])) : Q p) =
    QuotientAddGroup.mk (((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p]))
  rw [← QuotientAddGroup.mk_nsmul]
  congr 1
  rw [nsmul_eq_mul]
  have hp : (p : ℚ_[p]) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : ((p ^ n : ℕ) : ℚ_[p]) ≠ 0 := by
    exact_mod_cast pow_ne_zero n (Nat.ne_of_gt (Fact.out : p.Prime).pos)
  push_cast
  rw [pow_succ]
  field_simp

private theorem j_shift (p m k : ℕ) [Fact p.Prime] (z : ℤ_[p]) :
    p ^ k • j p (m + k) z = j p m z := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_nsmul]
      rw [show m + (k + 1) = (m + k) + 1 by omega,
        j_succ_mul_p p (m + k) z]
      exact ih

private theorem exists_padic_of_compatible_digits (p : ℕ) [Fact p.Prime]
    (a : ∀ n : ℕ, ZMod (p ^ n))
    (ha : ∀ m n (_h : m ≤ n),
      ZMod.cast (a n) = a m) :
    ∃ z : ℤ_[p], ∀ n, PadicInt.toZModPow n z = a n := by
  let f : ∀ n : ℕ, Polynomial ℤ →+* ZMod (p ^ n) :=
    fun n => Polynomial.eval₂RingHom (Int.castRingHom _) (a n)
  have hf : ∀ m n (h : m ≤ n),
      (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))).comp (f n) = f m := by
    intro m n h
    apply Polynomial.ringHom_ext
    · intro z
      simp [f]
    · simpa [f] using ha m n h
  refine ⟨PadicInt.lift hf Polynomial.X, ?_⟩
  intro n
  have hh := congrArg (fun F : Polynomial ℤ →+* ZMod (p ^ n) => F Polynomial.X)
    (PadicInt.lift_spec hf n)
  simpa [f] using hh

private theorem addEnd_is_scalar (p : ℕ) [Fact p.Prime] (f : Q p →+ Q p) :
    ∃ z : ℤ_[p], ∀ q : Q p, f q = z • q := by
  have hT (n : ℕ) : f (j p n 1) ∈ T p n := by
    change p ^ n • f (j p n 1) = 0
    rw [← f.map_nsmul, j_torsion, map_zero]
  let w (n : ℕ) : ℤ_[p] := Classical.choose
    (j_surj_T p n (f (j p n 1)) (hT n))
  have hw (n : ℕ) : j p n (w n) = f (j p n 1) :=
    Classical.choose_spec (j_surj_T p n (f (j p n 1)) (hT n))
  let a (n : ℕ) : ZMod (p ^ n) := PadicInt.toZModPow n (w n)
  have ha (m n : ℕ) (h : m ≤ n) : ZMod.cast (a n) = a m := by
    have hh : j p m (w n) = j p m (w m) := by
      have hs := j_shift p m (n - m) (w n)
      rw [Nat.add_sub_of_le h] at hs
      calc
        j p m (w n) = p ^ (n - m) • j p n (w n) := hs.symm
        _ = p ^ (n - m) • f (j p n 1) := by rw [hw]
        _ = f (p ^ (n - m) • j p n 1) := (f.map_nsmul _ _).symm
        _ = f (j p m 1) := by
          have hs1 := j_shift p m (n - m) (1 : ℤ_[p])
          rw [Nat.add_sub_of_le h] at hs1
          rw [hs1]
        _ = j p m (w m) := (hw m).symm
    exact (PadicInt.cast_toZModPow m n h (w n)).trans
      ((j_eq_iff_digits p m (w n) (w m)).mp hh)
  obtain ⟨z, hz⟩ := exists_padic_of_compatible_digits p a ha
  have hgen (n : ℕ) : f (j p n 1) = j p n z := by
    rw [← hw]
    exact (j_eq_iff_digits p n (w n) z).mpr ((hz n).symm)
  refine ⟨z, ?_⟩
  intro q
  obtain ⟨n, hn⟩ := q_primary p q
  obtain ⟨x, hx⟩ := j_surj_T p n q hn
  let k : ℕ := (PadicInt.toZModPow n x).val
  have hk : j p n (k : ℤ_[p]) = j p n x :=
    (j_eq_iff_digits p n (k : ℤ_[p]) x).mpr (by
      simp [k])
  have hq : q = k • j p n 1 := by
    rw [← hx, ← hk, j_eq_smul]
    exact Nat.cast_smul_eq_nsmul ℤ_[p] k (j p n 1)
  rw [hq, f.map_nsmul, hgen, j_eq_smul]
  exact smul_comm k z (j p n 1)

noncomputable def endEquiv (p : ℕ) [Fact p.Prime] :
    ℤ_[p] ≃+* AddMonoid.End (Q p) := by
  apply RingEquiv.ofBijective (Module.toAddMonoidEnd ℤ_[p] (Q p))
  constructor
  · intro z w h
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    apply (j_eq_iff_digits p n z w).mp
    have he := congrArg (fun f : AddMonoid.End (Q p) => f (j p n 1)) h
    change z • j p n 1 = w • j p n 1 at he
    calc
      j p n z = z • j p n 1 := j_eq_smul p n z
      _ = w • j p n 1 := he
      _ = j p n w := (j_eq_smul p n w).symm
  · intro f
    obtain ⟨z, hz⟩ := addEnd_is_scalar p f
    refine ⟨z, ?_⟩
    apply AddMonoidHom.ext
    intro q
    exact (hz q).symm

theorem endEquiv_apply (p : ℕ) [Fact p.Prime] (z : ℤ_[p]) (q : Q p) :
    endEquiv p z q = z • q := rfl

theorem endEquiv_symm_apply (p : ℕ) [Fact p.Prime] (f : AddMonoid.End (Q p))
    (q : Q p) : f q = (endEquiv p).symm f • q := by
  rw [← endEquiv_apply, (endEquiv p).apply_symm_apply]

noncomputable def endMatrixEquiv (p r : ℕ) [Fact p.Prime] :
    AddMonoid.End (Fin r → Q p) ≃+* Matrix (Fin r) (Fin r) ℤ_[p] :=
  (addMonoidEndRingEquivInt (Fin r → Q p)).trans
    ((endVecRingEquivMatrixEnd (Fin r) ℤ (Q p)).trans
      (((addMonoidEndRingEquivInt (Q p)).symm.trans (endEquiv p).symm).mapMatrix))

private def autUnits (B : Type) [AddCommGroup B] :
    AddAut B ≃* (AddMonoid.End B)ˣ where
  toFun e :=
    { val := e.toAddMonoidHom
      inv := e.symm.toAddMonoidHom
      val_inv := by
        apply AddMonoidHom.ext
        intro x
        exact e.apply_symm_apply x
      inv_val := by
        apply AddMonoidHom.ext
        intro x
        exact e.symm_apply_apply x }
  invFun u :=
    { toFun := u.val
      invFun := u.inv
      left_inv := by
        intro x
        have hh := congrArg (fun f : AddMonoid.End B => f x) u.inv_val
        exact hh
      right_inv := by
        intro x
        have hh := congrArg (fun f : AddMonoid.End B => f x) u.val_inv
        exact hh
      map_add' := u.val.map_add }
  left_inv e := by
    apply AddEquiv.ext
    intro x
    rfl
  right_inv u := by
    apply Units.ext
    rfl
  map_mul' e f := by
    apply Units.ext
    rfl

end GreenbergAut

namespace Greenberg.IwasawaBenchmark

open scoped Classical TensorProduct WeierstrassCurve.Affine

section Greenberg_1_2

/-- **Exercise 1.2.** Suppose `A ≅ (ℚ_p/ℤ_p)^r` for some `r ≥ 1`.  Prove that the
automorphism group of `A` is isomorphic to `GL_r(ℤ_p)`.

`(ℚ_p/ℤ_p)` is modeled by `ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup`; `Aut(A)`
is `A ≃+ A` made a group via `AddAut`. -/
theorem ex_1_2 (p : ℕ) [Fact p.Prime] (r : ℕ) (hr : 1 ≤ r)
    (A : Type) [AddCommGroup A]
    (hA : Nonempty (A ≃+ (Fin r → (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup)))) :
    Nonempty (AddAut A ≃* GL (Fin r) ℤ_[p]) := by
  classical
  have _ := hr
  let e := hA.some
  exact ⟨(AddAut.congr e).trans
    ((GreenbergAut.autUnits (Fin r → GreenbergAut.Q p)).trans
      (Units.mapEquiv (GreenbergAut.endMatrixEquiv p r).toMulEquiv))⟩

end Greenberg_1_2

end Greenberg.IwasawaBenchmark

end Greenberg_Ex_1_2
