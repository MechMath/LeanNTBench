import Mathlib
open Filter Asymptotics
namespace NT0063Audit
noncomputable def a (n : ℕ) : ℝ := if n=1 then 1 else 0
noncomputable def A (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n
lemma nonnegative (n : ℕ) : 0 ≤ a n := by simp only [a]; split_ifs <;> norm_num
lemma convolution (x : ℝ) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (⌊x/n⌋₊:ℝ)) = ⌊x⌋₊ := by
  simp only [a, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_Icc, le_refl,
    true_and, Nat.cast_one, div_one]
  split_ifs with h
  · rfl
  · have : ⌊x⌋₊=0 := by omega
    simp [this]
lemma eventual_one : A =ᶠ[atTop] (fun _ => 1) := by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hf : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  simp [A,a,hf]
lemma hypothesis :
    (fun x : ℝ =>
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (⌊x/n⌋₊:ℝ)) -
        ((0:ℝ)*x*Real.log x + 1*x)) =o[atTop] (fun x : ℝ => x/Real.log x) := by
  have hb : (fun x : ℝ => (⌊x⌋₊:ℝ)-x) =O[atTop] (fun _ => (1:ℝ)) := by
    apply isBigO_iff.mpr
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    simpa [Real.norm_eq_abs] using Nat.abs_floor_sub_le hx
  have hl : (fun _ : ℝ => (1:ℝ)) =o[atTop] (fun x : ℝ => x/Real.log x) := by
    apply (isLittleO_iff_tendsto' ?_).mpr
    · simpa [one_div, inv_div] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    · filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
      have hx0 : x ≠ 0 := by linarith
      have hl0 : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
      exact fun h => False.elim ((div_ne_zero hx0 hl0) h)
  simpa only [convolution, zero_mul, zero_add, one_mul] using hb.trans_isLittleO hl
lemma not_old_conclusion : ¬ A ~[atTop] (fun _ : ℝ => (0:ℝ)) := by
  intro h
  have hz := isEquivalent_zero_iff_eventually_zero.mp h
  have hh := eventual_one.symm.trans hz
  have he : (1:ℝ)=0 := (Filter.eventually_const.mp hh)
  norm_num at he
lemma corrected_limit : Tendsto (fun x : ℝ => A x / x) atTop (nhds 0) := by
  apply (tendsto_congr' (eventual_one.mono fun x hx => congrArg (fun a : ℝ => a/x) hx)).mpr
  simpa only [one_div] using tendsto_inv_atTop_zero
end NT0063Audit
#print axioms NT0063Audit.hypothesis
#print axioms NT0063Audit.not_old_conclusion
#print axioms NT0063Audit.corrected_limit
