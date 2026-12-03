/- @problem
id:          NT-0034
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex15
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch6_Ex15.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/43
upstream:
reviewed_by:
defects:
-/
import Mathlib


namespace Apostol_Ch6_Ex15

private lemma shifted_period_sum {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k)
    (hχ : χ ≠ 1) (x : ZMod k) :
    ∑ i ∈ Finset.range k, χ (x + (i : ZMod k)) = 0 := by
  have heq : ∀ i : Fin k, (ZMod.finEquiv k) i = (i.val : ZMod k) := by
    intro i
    apply ZMod.val_injective k
    cases k with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n =>
        simp [ZMod.finEquiv, RingEquiv.refl, MulEquiv.refl, Equiv.refl,
          ZMod.val_natCast_of_lt i.isLt]
        rfl
  rw [← Fin.sum_univ_eq_sum_range]
  let e : Fin k ≃ ZMod k := Equiv.trans (ZMod.finEquiv k).toEquiv (Equiv.addLeft x)
  calc
    (∑ i : Fin k, χ (x + (i.val : ZMod k))) = ∑ y : ZMod k, χ y := by
      exact Fintype.sum_equiv e _ _ (by
        intro i
        simp [e, Equiv.addLeft, heq])
    _ = 0 := MulChar.sum_eq_zero_of_ne_one hχ

private lemma shifted_unit_count {k : ℕ} [NeZero k] (x : ZMod k) :
    ∑ i ∈ Finset.range k, (if IsUnit (x + (i : ZMod k)) then (1 : ℝ) else 0) =
      (Nat.totient k : ℝ) := by
  have heq : ∀ i : Fin k, (ZMod.finEquiv k) i = (i.val : ZMod k) := by
    intro i
    apply ZMod.val_injective k
    cases k with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n =>
        simp [ZMod.finEquiv, RingEquiv.refl, MulEquiv.refl, Equiv.refl,
          ZMod.val_natCast_of_lt i.isLt]
        rfl
  rw [← Fin.sum_univ_eq_sum_range]
  let e : Fin k ≃ ZMod k := Equiv.trans (ZMod.finEquiv k).toEquiv (Equiv.addLeft x)
  calc
    (∑ i : Fin k, (if IsUnit (x + (i.val : ZMod k)) then (1 : ℝ) else 0)) =
        ∑ y : ZMod k, (if IsUnit y then (1 : ℝ) else 0) := by
      exact Fintype.sum_equiv e _ _ (by
        intro i
        simp [e, Equiv.addLeft, heq])
    _ = (Nat.totient k : ℝ) := by
      classical
      rw [Finset.sum_boole]
      have hcard :
          (Finset.univ.filter (IsUnit : ZMod k → Prop)).card =
            Fintype.card {y : ZMod k // IsUnit y} := by
        rw [← Finset.card_subtype]
        simp
      rw [hcard]
      exact_mod_cast (calc
        Fintype.card {y : ZMod k // IsUnit y} = Fintype.card (ZMod k)ˣ := by
          apply Fintype.card_congr
          exact Equiv.ofBijective
            (fun y : {y : ZMod k // IsUnit y} => y.property.unit)
            ⟨(fun u v h => Subtype.ext (by
                calc
                  u.val = ↑u.property.unit := (IsUnit.unit_spec u.property).symm
                  _ = ↑v.property.unit := congrArg Units.val h
                  _ = v.val := IsUnit.unit_spec v.property)),
             (fun u => ⟨⟨u.val, u.isUnit⟩, by
                apply Units.ext
                simp⟩)⟩
        _ = k.totient := ZMod.card_units_eq_totient k)


private lemma shifted_prefix_bound {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k)
    (hχ : χ ≠ 1) (x : ZMod k) (r : ℕ) (hr : r ≤ k) :
    ‖∑ i ∈ Finset.range r, χ (x + (i : ZMod k))‖ ≤ (Nat.totient k : ℝ) / 2 := by
  classical
  let f : ℕ → ℂ := fun i => χ (x + (i : ZMod k))
  let g : ℕ → ℝ := fun i => if IsUnit (x + (i : ZMod k)) then 1 else 0
  let p := ∑ i ∈ Finset.range r, g i
  let t := ∑ i ∈ Finset.range (k - r), g (r + i)
  have hnorm (i : ℕ) : ‖f i‖ = g i := by
    dsimp [f, g]
    by_cases hi : IsUnit (x + (i : ZMod k))
    · rw [← hi.unit_spec, χ.unit_norm_eq_one hi.unit]
      rw [if_pos hi.unit.isUnit]
    · simp [hi, χ.map_nonunit hi]
  have hp : ‖∑ i ∈ Finset.range r, f i‖ ≤ p := by
    calc
      ‖∑ i ∈ Finset.range r, f i‖ ≤ ∑ i ∈ Finset.range r, ‖f i‖ := norm_sum_le _ _
      _ = p := by simp [p, hnorm]
  have ht : ‖∑ i ∈ Finset.range (k - r), f (r + i)‖ ≤ t := by
    calc
      ‖∑ i ∈ Finset.range (k - r), f (r + i)‖ ≤
          ∑ i ∈ Finset.range (k - r), ‖f (r + i)‖ := norm_sum_le _ _
      _ = t := by simp [t, hnorm]
  have hsum : (∑ i ∈ Finset.range r, f i) +
      (∑ i ∈ Finset.range (k - r), f (r + i)) = 0 := by
    have hdecomp : (∑ i ∈ Finset.range r, f i) +
        (∑ i ∈ Finset.range (k - r), f (r + i)) = ∑ i ∈ Finset.range k, f i := by
      calc
        _ = ∑ i ∈ Finset.range (r + (k - r)), f i := by rw [← Finset.sum_range_add]
        _ = ∑ i ∈ Finset.range k, f i := by rw [Nat.add_sub_of_le hr]
    rw [hdecomp]
    exact shifted_period_sum χ hχ x
  have hcounts : p + t = (Nat.totient k : ℝ) := by
    have hdecomp : p + t = ∑ i ∈ Finset.range k, g i := by
      dsimp [p, t]
      calc
        _ = ∑ i ∈ Finset.range (r + (k - r)), g i := by rw [← Finset.sum_range_add]
        _ = ∑ i ∈ Finset.range k, g i := by rw [Nat.add_sub_of_le hr]
    rw [hdecomp]
    exact shifted_unit_count x
  have hneg : (∑ i ∈ Finset.range r, f i) = -∑ i ∈ Finset.range (k - r), f (r + i) :=
    eq_neg_of_add_eq_zero_left hsum
  have htail : ‖∑ i ∈ Finset.range r, f i‖ ≤ t := by
    rw [hneg, norm_neg]
    exact ht
  have hp0 : 0 ≤ p := by
    apply Finset.sum_nonneg
    intro i hi
    dsimp [g]
    split_ifs <;> norm_num
  change ‖∑ i ∈ Finset.range r, f i‖ ≤ (Nat.totient k : ℝ) / 2
  linarith

private lemma shifted_range_bound {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k)
    (hχ : χ ≠ 1) (x : ZMod k) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, χ (x + (i : ZMod k))‖ ≤ (Nat.totient k : ℝ) / 2 := by
  have hkpos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : n ≤ k
      · exact shifted_prefix_bound χ hχ x n hn
      · have hkn : k ≤ n := Nat.le_of_not_ge hn
        have hsplit : (∑ i ∈ Finset.range n, χ (x + (i : ZMod k))) =
            (∑ i ∈ Finset.range k, χ (x + (i : ZMod k))) +
              (∑ i ∈ Finset.range (n - k), χ (x + ((k + i : ℕ) : ZMod k))) := by
          calc
            _ = ∑ i ∈ Finset.range (k + (n - k)), χ (x + (i : ZMod k)) := by
              rw [Nat.add_sub_of_le hkn]
            _ = _ := Finset.sum_range_add (fun i => χ (x + (i : ZMod k))) k (n - k)
        have hlt : n - k < n := by omega
        have ht := ih (n - k) hlt
        rw [hsplit, shifted_period_sum χ hχ x, zero_add]
        simpa [Nat.cast_add] using ht

/-- Exercise 6.15. Let `χ` be any nonprincipal Dirichlet character mod `k`.
Then for all integers `a < b`,
`|∑_{n=a}^{b} χ(n)| ≤ φ(k)/2`.

Here `∑_{n=a}^{b}` is the sum over the contiguous integer range `[a,b]`, and
`χ(n)` denotes `χ` evaluated at the residue class of `n` mod `k`.

(Apostol Ch.6, Ex. 15) -/
theorem statement {k : ℕ} (hk : 0 < k) (χ : DirichletCharacter ℂ k) (hχ : χ ≠ 1)
    (a b : ℤ) (hab : a < b) :
    ‖∑ n ∈ Finset.Icc a b, χ ((n : ZMod k))‖ ≤ (Nat.totient k : ℝ) / 2 := by
  let L := (b - a).toNat
  have hba : (L : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
  letI : NeZero k := ⟨by omega⟩
  have hsum : (∑ n ∈ Finset.Icc a b, χ ((n : ZMod k))) =
      ∑ i ∈ Finset.range (L + 1), χ ((a + (i : ℤ) : ℤ) : ZMod k) := by
    apply Finset.sum_bij (fun n hn => (n - a).toNat)
    · intro n hn
      have hna : a ≤ n := (Finset.mem_Icc.mp hn).1
      have hnb : n ≤ b := (Finset.mem_Icc.mp hn).2
      simp only [Finset.mem_range]
      have hnnon : 0 ≤ n - a := by omega
      have hle : (n - a).toNat ≤ L := by
        change (n - a).toNat ≤ (b - a).toNat
        exact Int.toNat_le_toNat (by omega)
      omega
    · intro n hn m hm hnm
      have hni := Finset.mem_Icc.mp hn
      have hmi := Finset.mem_Icc.mp hm
      have hnnon : 0 ≤ n - a := by omega
      have hmnon : 0 ≤ m - a := by omega
      have hnmZ : ((n - a).toNat : ℤ) = ((m - a).toNat : ℤ) :=
        congrArg (fun z : ℕ => (z : ℤ)) hnm
      rw [Int.toNat_of_nonneg hnnon] at hnmZ
      rw [Int.toNat_of_nonneg hmnon] at hnmZ
      omega
    · intro i hi
      have hiL : i ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hiZ : (i : ℤ) ≤ (L : ℤ) := by exact_mod_cast hiL
      refine ⟨a + (i : ℤ), ?_, ?_⟩
      · rw [Finset.mem_Icc]
        constructor
        · exact le_add_of_nonneg_right (Int.natCast_nonneg i)
        · calc
            a + (i : ℤ) ≤ a + (L : ℤ) := by simpa [add_comm] using add_le_add_left hiZ a
            _ = b := by omega
      · simp
    · intro n hn
      have hna : a ≤ n := (Finset.mem_Icc.mp hn).1
      have hnnon : 0 ≤ n - a := by omega
      rw [Int.toNat_of_nonneg hnnon]
      congr 1
      ring
  rw [hsum]
  simpa [L, Int.cast_add, Int.cast_natCast, add_comm] using
    shifted_range_bound χ hχ ((a : ℤ) : ZMod k) (L + 1)

end Apostol_Ch6_Ex15
