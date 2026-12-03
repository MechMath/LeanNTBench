/- @problem
id:          NT-0315
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex16
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_IV_6_Ex16.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/325
upstream:
reviewed_by:
defects:
-/
import Common.ClassField.Microprime
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Padics.ProperSpace
import Common.LocalClassField.ProfiniteIntegerCore
import Mathlib.Data.ZMod.QuotientRing
import Common.ClassField.FrobeniusCharacter


/- Proof-only profinite subgroup classification adapted from Naganori Yamaguchi,
Common/LocalClassField/ProfiniteInteger.lean, Apache-2.0. Inlined here. -/
set_option autoImplicit false

namespace NT0315Profinite
open ClassFormation

/-!
# normalized degree and Frobenius theory: the profinite integers

This file supplies the source-producing facts about `ℤ̂` used to normalize the
surjection in the opening datum of abstract valuation theory.  In particular,
multiplication by a positive integer identifies `ℤ̂` with the closed subgroup
`n ℤ̂`, which is the kernel of reduction modulo `n`.
-/

noncomputable section

/-- Distinct natural powers of the canonical positive generator of `ℤ̂` are
distinct.  This common exponent-uniqueness fact is independent of the later
reciprocity constructions that use it. -/
theorem proCIntegerOne_pow_nat_injective :
    Function.Injective (fun n : ℕ =>
      (Multiplicative.ofAdd (1 : ZHat)) ^ n) := by
  intro a b hab
  let m := a + b + 1
  have hm : 0 < m := by simp [m]
  have ha : a < m := by omega
  have hb : b < m := by omega
  have habAdd := congrArg Multiplicative.toAdd hab
  have habAdd' : a • (1 : ZHat) = b • (1 : ZHat) := by
    simpa using habAdd
  have habRed := congrArg (fun z : ZHat => zHatReduction m hm z) habAdd'
  have hredOne : zHatReduction m hm (1 : ZHat) = 1 :=
    rfl
  change zHatReduction m hm (a • (1 : ZHat)) =
      zHatReduction m hm (b • (1 : ZHat)) at habRed
  rw [map_nsmul, map_nsmul, hredOne] at habRed
  have hval := congrArg ZMod.val habRed
  simpa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using hval

/-- Multiplication by `n` on the additive group of the profinite integers. -/
def zHatMulNat (n : ℕ) : ContinuousAddMonoidHom ZHat ZHat where
  toFun := fun x => n • x
  map_zero' := nsmul_zero n
  map_add' := fun x y => nsmul_add x y n
  continuous_toFun := continuous_nsmul n

/-- The defining evaluation formula for `zHatMulNat` is `zHatMulNat n x = n • x`. -/
@[simp]
theorem zHatMulNat_apply (n : ℕ) (x : ZHat) :
    zHatMulNat n x = n • x :=
  rfl

private theorem zmod_cast_eq_of_nsmul_eq
    {n m : ℕ} (hn : 0 < n) {a b : ZMod (n * m)}
    (h : n • a = n • b) :
    ZMod.castHom (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) (ZMod m) a =
      ZMod.castHom (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) (ZMod m) b := by
  rcases ZMod.intCast_surjective a with ⟨a, rfl⟩
  rcases ZMod.intCast_surjective b with ⟨b, rfl⟩
  rw [ZMod.castHom_apply, ZMod.castHom_apply]
  rw [ZMod.cast_intCast
      (R := ZMod m) (n := n * m) (m := m)
      (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) a,
    ZMod.cast_intCast
      (R := ZMod m) (n := n * m) (m := m)
      (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) b]
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hzero : (n • ((a - b : ℤ) : ZMod (n * m))) = 0 := by
    rw [Int.cast_sub, nsmul_sub, h, sub_self]
  have hdiv : ((n * m : ℕ) : ℤ) ∣ (n : ℤ) * (a - b) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [nsmul_eq_mul, Int.cast_natCast, Int.cast_mul] using hzero
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  apply (mul_dvd_mul_iff_left hn0).mp
  simpa [Nat.cast_mul] using hdiv

/-- Multiplication by a positive integer is injective on `ℤ̂`. -/
theorem zHatMulNat_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (zHatMulNat n) := by
  intro x y hxy
  apply ZHat.ext
  intro m hm
  have hnm : 0 < n * m := Nat.mul_pos hn hm
  have hdiv : m ∣ n * m := ⟨n, by simp [Nat.mul_comm]⟩
  have hj : n • zHatReduction (n * m) hnm x =
      n • zHatReduction (n * m) hnm y := by
    simpa only [zHatMulNat_apply, map_nsmul] using
      congrArg (fun z : ZHat => zHatReduction (n * m) hnm z) hxy
  rw [← zHatReduction_transition hm hnm hdiv x,
    ← zHatReduction_transition hm hnm hdiv y]
  exact zmod_cast_eq_of_nsmul_eq hn hj

/-- The image `n ℤ̂` is closed. -/
theorem isClosed_zHatMulNat_range (n : ℕ) :
    IsClosed ((zHatMulNat n).toAddMonoidHom.range : Set ZHat) := by
  rw [AddMonoidHom.coe_range]
  exact (isCompact_range (map_continuous (zHatMulNat n))).isClosed

/-- Establishes the identity `zHatReduction n hn ((Int.castRingHom ZHat) a) = (a : ZMod n)`. -/
@[simp]
theorem zHatReduction_int (n : ℕ) (hn : 0 < n) (a : ℤ) :
    zHatReduction n hn
        ((Int.castRingHom ZHat) a) =
      (a : ZMod n) :=
  rfl

/-- Reduction modulo a positive integer is onto. -/
theorem zHatReduction_surjective (n : ℕ) (hn : 0 < n) :
    Function.Surjective (zHatReduction n hn) := by
  intro a
  rcases ZMod.intCast_surjective a with ⟨a, rfl⟩
  exact ⟨(Int.castRingHom ZHat) a, rfl⟩

/--
Establishes the identity `zHatMulNat n ((Int.castRingHom ZHat) a) = (Int.castRingHom ZHat) ((n :
ℤ) * a)`.
-/
@[simp]
theorem zHatMulNat_int (n : ℕ) (a : ℤ) :
    zHatMulNat n ((Int.castRingHom ZHat) a) =
      (Int.castRingHom ZHat) ((n : ℤ) * a) := by
  apply ZHat.ext
  intro m hm
  change n • (a : ZMod m) = (((n : ℤ) * a : ℤ) : ZMod m)
  simp [nsmul_eq_mul]

/-- The subgroup `n ℤ̂` is exactly the kernel of reduction modulo `n`. -/
theorem zHatMulNat_range_eq_ker_reduction (n : ℕ) (hn : 0 < n) :
    (zHatMulNat n).toAddMonoidHom.range =
      (zHatReduction n hn).toAddMonoidHom.ker := by
  apply AddSubgroup.ext
  intro y
  constructor
  · rintro ⟨x, rfl⟩
    change zHatReduction n hn (zHatMulNat n x) = 0
    change n • zHatReduction n hn x = 0
    simp [nsmul_eq_mul]
  · intro hy
    let K : Set ZHat :=
      ((zHatReduction n hn).toAddMonoidHom.ker : Set ZHat)
    let D : Set ZHat :=
      Set.range (Int.castRingHom ZHat)
    have hKopen : IsOpen K := by
      change IsOpen ((zHatReduction n hn) ⁻¹' ({0} : Set (ZMod n)))
      have hzeroOpen : IsOpen ({0} : Set (ZMod n)) := isOpen_discrete _
      exact hzeroOpen.preimage (map_continuous (zHatReduction n hn))
    have hDdense : Dense D := by
      exact denseRange_intCast_zHat
    have hKD : K ∩ D ⊆
        ((zHatMulNat n).toAddMonoidHom.range : Set ZHat) := by
      rintro _ ⟨hzK, a, rfl⟩
      have ha0 : (a : ZMod n) = 0 := by
        simpa [K] using hzK
      have hna : (n : ℤ) ∣ a :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd a n).mp ha0
      rcases hna with ⟨b, rfl⟩
      refine ⟨(Int.castRingHom ZHat) b, ?_⟩
      exact zHatMulNat_int n b
    have hyClosure : y ∈ closure (K ∩ D) :=
      (hDdense.open_subset_closure_inter hKopen) hy
    exact (closure_minimal hKD (isClosed_zHatMulNat_range n)) hyClosure

/-- The additive index of `n ℤ̂` in `ℤ̂` is `n`. -/
theorem zHatMulNat_range_index (n : ℕ) (hn : 0 < n) :
    (zHatMulNat n).toAddMonoidHom.range.index = n := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [zHatMulNat_range_eq_ker_reduction n hn,
    AddSubgroup.index_ker]
  rw [AddMonoidHom.range_eq_top_of_surjective
    (zHatReduction n hn).toAddMonoidHom (zHatReduction_surjective n hn)]
  calc
    Nat.card (↑(⊤ : AddSubgroup (ZMod n))) = Nat.card (ZMod n) :=
      Nat.card_congr
        { toFun := fun x => x.1
          invFun := fun x => ⟨x, AddSubgroup.mem_top x⟩
          left_inv := fun x => Subtype.ext rfl
          right_inv := fun _ => rfl }
    _ = n := Nat.card_zmod n

/-- Every additive subgroup of finite nonzero index in `ℤ̂` is the expected
principal subgroup.  Closedness is not needed: the quotient is abelian, so its
cardinality annihilates every quotient class, and comparison of indices forces
equality. -/
theorem zHatAddSubgroup_eq_mulNat_range_of_index_ne_zero
    (H : AddSubgroup ZHat) (hH : H.index ≠ 0) :
    H = (zHatMulNat H.index).toAddMonoidHom.range := by
  have hle : (zHatMulNat H.index).toAddMonoidHom.range ≤ H := by
    rintro y ⟨x, rfl⟩
    exact H.nsmul_index_mem x
  have hrangeIndex :
      (zHatMulNat H.index).toAddMonoidHom.range.index = H.index :=
    zHatMulNat_range_index H.index (Nat.pos_of_ne_zero hH)
  have hrel :
      (zHatMulNat H.index).toAddMonoidHom.range.relIndex H = 1 := by
    have heq :
        (zHatMulNat H.index).toAddMonoidHom.range.relIndex H * H.index =
          H.index :=
      (AddSubgroup.relIndex_mul_index hle).trans hrangeIndex
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hH)
    simpa only [one_mul] using heq
  exact le_antisymm (AddSubgroup.relIndex_eq_one.mp hrel) hle

/-- Index-explicit form of the classification of finite-index additive
subgroups of `ℤ̂`. -/
theorem zHatAddSubgroup_eq_mulNat_range_of_index_eq
    (H : AddSubgroup ZHat) {n : ℕ} (hn : 0 < n) (hindex : H.index = n) :
    H = (zHatMulNat n).toAddMonoidHom.range := by
  subst n
  exact zHatAddSubgroup_eq_mulNat_range_of_index_ne_zero H
    (Nat.ne_of_gt hn)

/-- A subgroup with finite quotient is the subgroup obtained by multiplying by
its index. -/
theorem zHatAddSubgroup_eq_mulNat_range_of_finite_quotient
    (H : AddSubgroup ZHat) [Finite (ZHat ⧸ H)] :
    H = (zHatMulNat H.index).toAddMonoidHom.range :=
  zHatAddSubgroup_eq_mulNat_range_of_index_ne_zero H
    H.index_ne_zero_of_finite

/-- Multiplication by `n > 0` identifies `ℤ̂` continuously with its image. -/
noncomputable def zHatMulNatRangeEquiv (n : ℕ) (hn : 0 < n) :
    ZHat ≃ₜ+ (zHatMulNat n).toAddMonoidHom.range := by
  let e : ZHat ≃+ (zHatMulNat n).toAddMonoidHom.range :=
    AddMonoidHom.ofInjective (zHatMulNat_injective hn)
  have he : Continuous e := by
    change Continuous fun x : ZHat =>
      (⟨zHatMulNat n x, ⟨x, rfl⟩⟩ : (zHatMulNat n).toAddMonoidHom.range)
    exact Continuous.subtype_mk (map_continuous (zHatMulNat n)) fun x => ⟨x, rfl⟩
  let h : ZHat ≃ₜ (zHatMulNat n).toAddMonoidHom.range :=
    he.homeoOfEquivCompactToT2
  exact
    { e with
      continuous_toFun := h.continuous
      continuous_invFun := h.symm.continuous }

/-- Division by `n` on the subgroup `n ℤ̂`. -/
noncomputable def zHatDivide (n : ℕ) (hn : 0 < n) :
    ContinuousAddMonoidHom ((zHatMulNat n).toAddMonoidHom.range) ZHat :=
  (zHatMulNatRangeEquiv n hn).symm

/-- Establishes the identity `zHatMulNat n (zHatDivide n hn y) = y.1`. -/
@[simp]
theorem zHatMulNat_zHatDivide (n : ℕ) (hn : 0 < n)
    (y : (zHatMulNat n).toAddMonoidHom.range) :
    zHatMulNat n (zHatDivide n hn y) = y.1 := by
  change ((zHatMulNatRangeEquiv n hn)
    ((zHatMulNatRangeEquiv n hn).symm y)).1 = y.1
  exact congrArg Subtype.val ((zHatMulNatRangeEquiv n hn).apply_symm_apply y)

/-- Establishes the identity `zHatDivide n hn ⟨zHatMulNat n x, ⟨x, rfl⟩⟩ = x`. -/
@[simp]
theorem zHatDivide_zHatMulNat (n : ℕ) (hn : 0 < n) (x : ZHat) :
    zHatDivide n hn
      ⟨zHatMulNat n x, ⟨x, rfl⟩⟩ = x := by
  change (zHatMulNatRangeEquiv n hn).symm
    ((zHatMulNatRangeEquiv n hn) x) = x
  exact (zHatMulNatRangeEquiv n hn).symm_apply_apply x

end
end NT0315Profinite


namespace LeanNTBench.ClassField
noncomputable section

/-- Multiplication by a nonzero natural number has open range in the product
of all p-adic integer rings. -/
theorem zp_nsmul_range_isOpen (n : ℕ) (hn : n ≠ 0) :
    IsOpen (Set.range (fun z : ZP Set.univ => n • z)) := by
  let S : Set {p : Nat.Primes // p ∈ (Set.univ : Set Nat.Primes)} :=
    {p | (p.1 : ℕ) ∣ n}
  have hS : S.Finite := by
    refine ((Set.finite_le_nat n).preimage (f := fun p => (p.1 : ℕ)) ?_).subset ?_
    · intro p hp q hq he
      exact Subtype.ext (Subtype.ext he)
    · intro p hp
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hp
  let U : ∀ p : {p : Nat.Primes // p ∈ (Set.univ : Set Nat.Primes)}, Set ℤ_[p.1.1] :=
    fun p => if (p.1 : ℕ) ∣ n then (Ideal.span {(n : ℤ_[p.1.1])} : Set ℤ_[p.1.1]) else Set.univ
  have hUopen : ∀ p ∈ S, IsOpen (U p) := by
    intro p hp
    simp only [S, Set.mem_setOf_eq] at hp
    rw [show U p = (Ideal.span {(n : ℤ_[p.1.1])} : Set ℤ_[p.1.1]) by simp [U, hp]]
    apply IsDiscreteValuationRing.isOpen_iff.mpr
    intro heq
    exact (Nat.cast_ne_zero.mpr hn) (Ideal.span_singleton_eq_bot.mp heq)
  have hpi : IsOpen (S.pi U) := isOpen_set_pi hS hUopen
  have hsub : S.pi U ⊆ Set.range (fun z : ZP Set.univ => n • z) := by
    intro x hx
    let z : ZP Set.univ := fun p =>
      if hp : (p.1 : ℕ) ∣ n then
        Classical.choose (Ideal.mem_span_singleton.mp
          (show x p ∈ Ideal.span {(n : ℤ_[p.1.1])} by
            simpa [U, hp] using hx p (by simpa [S] using hp)))
      else
        Classical.choose (isUnit_iff_exists_inv.mp (PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd p.1.2).mpr hp)))) * x p
    refine ⟨z, funext fun p => ?_⟩
    by_cases hp : (p.1 : ℕ) ∣ n
    · have hz := Classical.choose_spec
        (Ideal.mem_span_singleton.mp
          (show x p ∈ Ideal.span {(n : ℤ_[p.1.1])} by
            simpa [U, hp] using hx p (by simpa [S] using hp)))
      simpa [z, hp, nsmul_eq_mul, mul_comm] using hz.symm
    · have hu : IsUnit (n : ℤ_[p.1.1]) := by
        exact PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
          ((Nat.Prime.coprime_iff_not_dvd p.1.2).mpr hp))
      change (n : ℤ_[p.1.1]) * z p = x p
      rw [show z p = Classical.choose (isUnit_iff_exists_inv.mp hu) * x p by simp [z, hp]]
      rw [← mul_assoc, (Classical.choose_spec (isUnit_iff_exists_inv.mp hu)), one_mul]
  have hzero : (0 : ZP Set.univ) ∈ S.pi U := by
    rw [Set.mem_pi]
    intro p hp
    simp [U]
  exact AddSubgroup.isOpen_of_mem_nhds
    (AddMonoidHom.range (nsmulAddMonoidHom (α := ZP Set.univ) n))
    (Filter.mem_of_superset (hpi.mem_nhds hzero) hsub)

end
end LeanNTBench.ClassField



namespace LeanNTBench.ClassField
noncomputable section

theorem zp_finite_approximation (s : Finset {p : Nat.Primes // p ∈ (Set.univ : Set Nat.Primes)})
    (k : ∀ p : {p : Nat.Primes // p ∈ (Set.univ : Set Nat.Primes)}, ℕ)
    (x : ZP Set.univ) :
    ∃ a : ℕ, ∀ p ∈ s,
      PadicInt.toZModPow (k p) (a : ℤ_[p.1.1]) =
        PadicInt.toZModPow (k p) (x p) := by
  let m : {p : Nat.Primes // p ∈ (Set.univ : Set Nat.Primes)} → ℕ :=
    fun p => p.1.1 ^ k p
  let b : {p : Nat.Primes // p ∈ (Set.univ : Set Nat.Primes)} → ℕ :=
    fun p => (x p).appr (k p)
  have hm : ∀ p ∈ s, m p ≠ 0 := by
    intro p hp
    exact pow_ne_zero _ p.1.2.ne_zero
  have hcop : (s : Set _).Pairwise (Function.onFun Nat.Coprime m) := by
    intro p hp q hq hpq
    apply Nat.Coprime.pow
    exact (Nat.coprime_primes p.1.2 q.1.2).mpr (fun heq =>
      hpq (Subtype.ext (Subtype.ext heq)))
  let a := Nat.chineseRemainderOfFinset b m s hm hcop
  refine ⟨a.1, ?_⟩
  intro p hp
  have hmod := a.2 p hp
  simp only [m, b] at hmod
  have hcast : (a.1 : ZMod (p.1.1 ^ k p)) = ((x p).appr (k p) : ZMod (p.1.1 ^ k p)) := by
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  simpa [PadicInt.toZModPow, PadicInt.toZModHom] using hcast

private theorem padic_congruence_mem_open
    (p : {p : Nat.Primes // p ∈ (Set.univ : Set Nat.Primes)})
    (x : ℤ_[p.1.1]) (U : Set ℤ_[p.1.1])
    (hU : IsOpen U) (hx : x ∈ U) :
    ∃ k : ℕ, ∀ y : ℤ_[p.1.1],
      PadicInt.toZModPow k y = PadicInt.toZModPow k x → y ∈ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p.1.1 hε
  refine ⟨k, fun y hy => hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  apply lt_of_le_of_lt _ hk
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, hy, sub_self]


/-- The ordinary nonnegative integers are dense in the product of all p-adic
integer rings. The simultaneous approximation is the finite Chinese remainder
theorem, with no imposed compatibility between different primes. -/
theorem zp_nat_diagonal_dense :
    DenseRange (fun n : ℕ => (n : ZP Set.univ)) := by
  rw [DenseRange, dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨x, hx⟩ := hUne
  obtain ⟨s, V, hV, hsU⟩ := isOpen_pi_iff.mp hU x hx
  let k : {p : Nat.Primes // p ∈ (Set.univ : Set Nat.Primes)} → ℕ :=
    fun p => if hp : p ∈ s then
      Classical.choose (padic_congruence_mem_open p (x p) (V p)
        (hV p hp).1 (hV p hp).2)
    else 0
  obtain ⟨a, ha⟩ := zp_finite_approximation s k x
  refine ⟨(a : ZP Set.univ), hsU ?_, ⟨a, rfl⟩⟩
  intro p hp
  have hk := ha p hp
  have hkdef : k p = Classical.choose (padic_congruence_mem_open p (x p) (V p)
      (hV p hp).1 (hV p hp).2) := by simp [k, Finset.mem_coe.mp hp]
  rw [hkdef] at hk
  have hstep := Classical.choose_spec (padic_congruence_mem_open p (x p) (V p)
    (hV p hp).1 (hV p hp).2)
  exact hstep _ (by simpa using hk)

theorem zp_diagonal_multiples_closure (n : ℕ) :
    closure (Set.range (fun k : ℕ => (n * k : ZP Set.univ))) =
      Set.range (fun z : ZP Set.univ => n • z) := by
  let f : ZP Set.univ → ZP Set.univ := fun z => n • z
  have hf : Continuous f := continuous_nsmul n
  have hclosed : IsClosedMap f := hf.isClosedMap
  calc
    closure (Set.range (fun k : ℕ => (n * k : ZP Set.univ))) =
        closure (f '' Set.range (fun k : ℕ => (k : ZP Set.univ))) := by
          congr 1
          ext x
          simp only [Set.mem_range, Set.mem_image]
          constructor
          · rintro ⟨k, rfl⟩
            exact ⟨(k : ZP Set.univ), ⟨k, rfl⟩, by simp [f, nsmul_eq_mul]⟩
          · rintro ⟨z, ⟨k, rfl⟩, rfl⟩
            exact ⟨k, by simp [f, nsmul_eq_mul]⟩
    _ = f '' closure (Set.range (fun k : ℕ => (k : ZP Set.univ))) :=
      hclosed.closure_image_eq_of_continuous hf _
    _ = Set.range f := by rw [zp_nat_diagonal_dense.closure_range]; simp

theorem zp_degree_isOpenMap {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    (d : G →* Multiplicative (ZP Set.univ))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d) :
    IsOpenMap d :=
  (MonoidHom.isOpenQuotientMap_of_isQuotientMap
    (IsQuotientMap.of_surjective_continuous hd_surj hd_cont)).isOpenMap

private theorem zpowers_kernel_closure_contains_degree_preimage
    {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    (d : G →* Multiplicative (ZP Set.univ))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (M : OpenSubgroup G) (s : G) (hs : s ∈ M) :
    (M : Set G) ∩ d ⁻¹' closure (Set.range (fun k : ℤ => d (s ^ k))) ⊆
      closure ((Subgroup.zpowers s ⊔ (M.toSubgroup ⊓ d.ker) : Subgroup G) : Set G) := by
  intro g hg
  have hgc : g ∈ closure (d ⁻¹' Set.range (fun k : ℤ => d (s ^ k))) :=
    (zp_degree_isOpenMap d hd_cont hd_surj).preimage_closure_subset_closure_preimage hg.2
  have hgi : g ∈ closure ((M : Set G) ∩ d ⁻¹' Set.range (fun k : ℤ => d (s ^ k))) :=
    by simpa only [Set.inter_comm] using M.isOpen.closure_inter ⟨hgc, hg.1⟩
  apply (closure_mono ?_) hgi
  rintro x ⟨hxM, k, hk⟩
  have hspow : s ^ k ∈ M.toSubgroup := M.toSubgroup.zpow_mem hs k
  have hker : x * (s ^ k)⁻¹ ∈ d.ker := by
    change d (x * (s ^ k)⁻¹) = 1
    rw [map_mul, map_inv, ← hk, mul_inv_cancel]
  have hMker : x * (s ^ k)⁻¹ ∈ M.toSubgroup ⊓ d.ker :=
    ⟨M.toSubgroup.mul_mem hxM (M.toSubgroup.inv_mem hspow), hker⟩
  have hsup : (x * (s ^ k)⁻¹) * s ^ k ∈
      Subgroup.zpowers s ⊔ (M.toSubgroup ⊓ d.ker) :=
    (Subgroup.zpowers s ⊔ (M.toSubgroup ⊓ d.ker)).mul_mem
      ((le_sup_right : M.toSubgroup ⊓ d.ker ≤
        Subgroup.zpowers s ⊔ (M.toSubgroup ⊓ d.ker)) hMker)
      ((le_sup_left : Subgroup.zpowers s ≤
        Subgroup.zpowers s ⊔ (M.toSubgroup ⊓ d.ker))
        (Subgroup.zpow_mem (Subgroup.zpowers s) (Subgroup.mem_zpowers s) k))
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using hsup

theorem zpowers_unramified_closure_isOpen
    {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    (d : G →* Multiplicative (ZP Set.univ))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (M : OpenSubgroup G) (s : G) (q : ℕ) (hq : q ≠ 0) (hsq : s ^ q ∈ M)
    (n : ℕ) (hn : n ≠ 0)
    (hds : d s = Multiplicative.ofAdd (n : ZP Set.univ)) :
    IsOpen (closure ((Subgroup.zpowers s ⊔ unramifiedSubgroup d M : Subgroup G) : Set G)) := by
  let K : Subgroup G :=
    (Subgroup.zpowers s ⊔ unramifiedSubgroup d M).topologicalClosure
  let t : G := s ^ q
  have hdt : d t = Multiplicative.ofAdd (q * n : ZP Set.univ) := by
    dsimp [t]
    rw [map_pow, hds]
    change Multiplicative.ofAdd (q • (n : ZP Set.univ)) =
      Multiplicative.ofAdd (q * n : ZP Set.univ)
    simp [nsmul_eq_mul]
  have hqn : q * n ≠ 0 := mul_ne_zero hq hn
  have hrange : Set.range
      (fun z : ZP Set.univ => Multiplicative.ofAdd ((q * n) • z)) ⊆
      closure (Set.range (fun k : ℤ => d (t ^ k))) := by
    have hsmall : Set.range
        (fun k : ℕ => Multiplicative.ofAdd ((q * n) * k : ZP Set.univ)) ⊆
        Set.range (fun k : ℤ => d (t ^ k)) := by
      rintro _ ⟨k, rfl⟩
      refine ⟨(k : ℤ), ?_⟩
      change d (t ^ (k : ℤ)) =
        Multiplicative.ofAdd ((q * n) * k : ZP Set.univ)
      rw [zpow_natCast, map_pow, hdt]
      change Multiplicative.ofAdd (k • (q * n : ZP Set.univ)) =
        Multiplicative.ofAdd ((q * n) * k : ZP Set.univ)
      simp [nsmul_eq_mul, mul_comm]
    intro y hy
    obtain ⟨z, rfl⟩ := hy
    have hz : Multiplicative.ofAdd ((q * n) • z) ∈
        closure (Set.range
          (fun k : ℕ => Multiplicative.ofAdd ((q * n) * k : ZP Set.univ))) := by
      change (q * n) • z ∈ closure
        (Set.range (fun k : ℕ => ((q * n) * k : ZP Set.univ)))
      convert (show (q * n) • z ∈
        Set.range (fun w : ZP Set.univ => (q * n) • w) from ⟨z, rfl⟩) using 1
      simpa only [Nat.cast_mul, mul_assoc] using
        zp_diagonal_multiples_closure (q * n)
    exact closure_mono hsmall hz
  have hpre0 : ((M : Set G) ∩ d ⁻¹'
      Set.range (fun z : ZP Set.univ => Multiplicative.ofAdd ((q * n) • z))) ⊆
      closure ((Subgroup.zpowers t ⊔ (M.toSubgroup ⊓ d.ker) : Subgroup G) : Set G) := by
    intro g hg
    exact zpowers_kernel_closure_contains_degree_preimage d hd_cont hd_surj M t
      (by simpa [t] using hsq) ⟨hg.1, hrange hg.2⟩
  have hauxle : Subgroup.zpowers t ⊔ (M.toSubgroup ⊓ d.ker) ≤
      Subgroup.zpowers s ⊔ unramifiedSubgroup d M := by
    apply sup_le
    · apply Subgroup.zpowers_le.mpr
      exact (le_sup_left : Subgroup.zpowers s ≤
        Subgroup.zpowers s ⊔ unramifiedSubgroup d M)
        (Subgroup.pow_mem (Subgroup.zpowers s) (Subgroup.mem_zpowers s) q)
    · exact le_sup_right
  have hpre : ((M : Set G) ∩ d ⁻¹'
      Set.range (fun z : ZP Set.univ => Multiplicative.ofAdd ((q * n) • z))) ⊆ (K : Set G) := by
    exact hpre0.trans (closure_mono hauxle)
  have hopenpre : IsOpen ((M : Set G) ∩ d ⁻¹'
      Set.range (fun z : ZP Set.univ => Multiplicative.ofAdd ((q * n) • z))) := by
    have hopen : IsOpen (Set.range
        (fun z : ZP Set.univ => Multiplicative.ofAdd ((q * n) • z))) :=
      zp_nsmul_range_isOpen (q * n) hqn
    exact M.isOpen.inter (hopen.preimage hd_cont)
  have hone : (1 : G) ∈ ((M : Set G) ∩ d ⁻¹'
      Set.range (fun z : ZP Set.univ => Multiplicative.ofAdd ((q * n) • z))) := by
    refine ⟨M.one_mem, ⟨0, ?_⟩⟩
    simp
  have hKopen : IsOpen (K : Set G) :=
    Subgroup.isOpen_of_mem_nhds K
      (Filter.mem_of_superset (hopenpre.mem_nhds hone) hpre)
  simpa [K, Subgroup.topologicalClosure_coe] using hKopen

end
end LeanNTBench.ClassField


namespace LeanNTBench.ClassField
noncomputable section

open scoped Topology

private def zHatReductionRing (n : ℕ) (hn : 0 < n) :
    ClassFormation.ZHat →+* ZMod n where
  toFun := ClassFormation.zHatReduction n hn
  map_zero' := by rfl
  map_one' := ClassFormation.zHatReduction_one n hn
  map_add' := by intros; rfl
  map_mul' := by intros; rfl

private def zHatToPadic (p : Nat.Primes) :
    ClassFormation.ZHat →+* ℤ_[p.1] := by
  letI : Fact p.1.Prime := ⟨p.2⟩
  let f : (k : ℕ) → ClassFormation.ZHat →+* ZMod (p.1 ^ k) :=
    fun k => zHatReductionRing (p.1 ^ k) (pow_pos p.2.pos k)
  have hcompat : ∀ (k1 k2 : ℕ) (hk : k1 ≤ k2),
      (ZMod.castHom (pow_dvd_pow p.1 hk) (ZMod (p.1 ^ k1))).comp (f k2) = f k1 := by
    intro k1 k2 hk
    ext x
    exact ClassFormation.zHatReduction_transition
      (pow_pos p.2.pos k1) (pow_pos p.2.pos k2) (pow_dvd_pow p.1 hk) x
  exact PadicInt.lift hcompat

private theorem zHatToPadic_spec (p : Nat.Primes) (k : ℕ) (x : ClassFormation.ZHat) :
    PadicInt.toZModPow k (zHatToPadic p x) =
      ClassFormation.zHatReduction (p.1 ^ k) (pow_pos p.2.pos k) x := by
  letI : Fact p.1.Prime := ⟨p.2⟩
  unfold zHatToPadic
  simp only
  rw [← RingHom.comp_apply, PadicInt.lift_spec]
  rfl

private theorem zHatToPadic_intCast (p : Nat.Primes) (a : ℤ) :
    zHatToPadic p (a : ClassFormation.ZHat) = (a : ℤ_[p.1]) := by
  letI : Fact p.1.Prime := ⟨p.2⟩
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  rw [zHatToPadic_spec, ClassFormation.zHatReduction_intCast]
  exact (map_intCast (PadicInt.toZModPow (p := p.1) k) a).symm

private def zHatToZP : ClassFormation.ZHat →+* ZP Set.univ :=
  Pi.ringHom (fun p => zHatToPadic p.1)

@[simp] private theorem zHatToZP_intCast (a : ℤ) :
    zHatToZP (a : ClassFormation.ZHat) = (a : ZP Set.univ) := by
  funext p
  exact zHatToPadic_intCast p.1 a

private theorem zHatToPadic_continuous (p : Nat.Primes) :
    Continuous (zHatToPadic p) := by
  letI : Fact p.1.Prime := ⟨p.2⟩
  apply continuous_of_continuousAt_zero (zHatToPadic p).toAddMonoidHom
  rw [ContinuousAt]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p.1 hε
  let U : Set ClassFormation.ZHat :=
    {x | ClassFormation.zHatReduction (p.1 ^ k) (pow_pos p.2.pos k) x = 0}
  have hU : U ∈ 𝓝 (0 : ClassFormation.ZHat) := by
    exact ((isOpen_discrete ({0} : Set (ZMod (p.1 ^ k)))).preimage
      (ClassFormation.zHatReduction (p.1 ^ k) (pow_pos p.2.pos k)).continuous).mem_nhds
      (by simp)
  filter_upwards [hU] with x hx
  have hz : PadicInt.toZModPow k (zHatToPadic p x) = 0 := by
    rw [zHatToPadic_spec]
    exact hx
  have hn : ‖zHatToPadic p x‖ ≤ (p.1 : ℝ) ^ (-(k : ℤ)) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker]
    exact hz
  simpa [dist_eq_norm] using lt_of_le_of_lt hn hk

private theorem zHatToZP_continuous : Continuous zHatToZP := by
  apply continuous_pi
  intro p
  exact zHatToPadic_continuous p.1

private theorem zHatToZP_surjective : Function.Surjective zHatToZP := by
  have hclosed : IsClosed (Set.range zHatToZP) :=
    by simpa only [Set.image_univ] using
      zHatToZP_continuous.isClosedMap _ isClosed_univ
  have hincl : Set.range (fun n : ℕ => (n : ZP Set.univ)) ⊆
      Set.range zHatToZP := by
    rintro _ ⟨n, rfl⟩
    exact ⟨(n : ClassFormation.ZHat), by simp⟩
  have hall : Set.range zHatToZP = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    calc
      Set.univ = closure (Set.range (fun n : ℕ => (n : ZP Set.univ))) :=
        zp_nat_diagonal_dense.closure_range.symm
      _ ⊆ closure (Set.range zHatToZP) := closure_mono hincl
      _ = Set.range zHatToZP := hclosed.closure_eq
  exact Set.range_eq_univ.mp hall

private theorem zHatReduction_crt (n : ℕ) (hn : 0 < n)
    (p : n.primeFactors) (x : ClassFormation.ZHat) :
    ZMod.equivPi n (Nat.ne_of_gt hn) (ClassFormation.zHatReduction n hn x) p =
      ClassFormation.zHatReduction (p.1 ^ n.factorization p.1)
        (pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _) x := by
  let f : ClassFormation.ZHat → ZMod (p.1 ^ n.factorization p.1) :=
    fun x => ZMod.equivPi n (Nat.ne_of_gt hn)
      (ClassFormation.zHatReduction n hn x) p
  let g : ClassFormation.ZHat → ZMod (p.1 ^ n.factorization p.1) :=
    fun x => ClassFormation.zHatReduction (p.1 ^ n.factorization p.1)
      (pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _) x
  have hf : Continuous f := by
    have h : Continuous (fun z : ZMod n => ZMod.equivPi n (Nat.ne_of_gt hn) z p) :=
      continuous_of_discreteTopology
    exact h.comp (ClassFormation.zHatReduction n hn).continuous
  have hg : Continuous g :=
    (ClassFormation.zHatReduction (p.1 ^ n.factorization p.1)
      (pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _)).continuous
  have hcast : Set.EqOn f g (Set.range (Int.castRingHom ClassFormation.ZHat)) := by
    rintro _ ⟨a, rfl⟩
    change ZMod.equivPi n (Nat.ne_of_gt hn)
      (ClassFormation.zHatReduction n hn (a : ClassFormation.ZHat)) p =
      ClassFormation.zHatReduction (p.1 ^ n.factorization p.1)
        (pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _) (a : ClassFormation.ZHat)
    rw [ClassFormation.zHatReduction_intCast,
      ClassFormation.zHatReduction_intCast]
    exact congrFun (map_intCast (ZMod.equivPi n (Nat.ne_of_gt hn)).toRingHom a) p
  have h := hcast.closure hf hg
    (show x ∈ closure (Set.range (Int.castRingHom ClassFormation.ZHat)) by
      rw [ClassFormation.denseRange_intCast_zHat.closure_range]
      trivial)
  exact h

private theorem zHatToZP_injective : Function.Injective zHatToZP := by
  intro x y hxy
  apply ClassFormation.ZHat.ext
  intro n hn
  apply (ZMod.equivPi n (Nat.ne_of_gt hn)).injective
  funext p
  let pp : Nat.Primes := ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩
  have hcoord : zHatToPadic pp x = zHatToPadic pp y :=
    congrFun hxy ⟨pp, Set.mem_univ pp⟩
  have hmod := congrArg (PadicInt.toZModPow (n.factorization p.1)) hcoord
  rw [zHatToPadic_spec, zHatToPadic_spec] at hmod
  rw [zHatReduction_crt n hn p x, zHatReduction_crt n hn p y]
  exact hmod

/-- The actual equivalence between the all-moduli closure and the product of
p-adic integer rings. -/
def zpZHatEquiv : ZP Set.univ ≃ₜ+ ClassFormation.ZHat := by
  let e : ClassFormation.ZHat ≃ ZP Set.univ :=
    Equiv.ofBijective zHatToZP ⟨zHatToZP_injective, zHatToZP_surjective⟩
  let eadd : ClassFormation.ZHat ≃+ ZP Set.univ :=
    { e with map_add' := fun x y => map_add zHatToZP x y }
  have hecont : Continuous (e : ClassFormation.ZHat → ZP Set.univ) :=
    zHatToZP_continuous
  have heinv : Continuous eadd.symm := by
    change Continuous e.symm
    exact hecont.continuous_symm_of_equiv_compact_to_t2
  let econt : ClassFormation.ZHat ≃ₜ+ ZP Set.univ :=
    { eadd with
      continuous_toFun := zHatToZP_continuous
      continuous_invFun := heinv }
  exact econt.symm

@[simp] theorem zpZHatEquiv_intCast (a : ℤ) :
    zpZHatEquiv (a : ZP Set.univ) = (a : ClassFormation.ZHat) := by
  apply zpZHatEquiv.symm.injective
  simp only [ContinuousAddEquiv.symm_apply_apply]
  change (a : ZP Set.univ) = zHatToZP (a : ClassFormation.ZHat)
  simp

/-- Multiplicative presentation used by the degree datum. -/
def zpZHatMulEquiv : Multiplicative (ZP Set.univ) ≃ₜ*
    Multiplicative ClassFormation.ZHat := by
  let e := zpZHatEquiv.toAddEquiv.toMultiplicative
  refine { e with continuous_toFun := ?_, continuous_invFun := ?_ }
  · exact continuous_ofAdd.comp (zpZHatEquiv.continuous.comp continuous_toAdd)
  · exact continuous_ofAdd.comp (zpZHatEquiv.symm.continuous.comp continuous_toAdd)

@[simp] theorem zpZHatMulEquiv_intCast (a : ℤ) :
    zpZHatMulEquiv (Multiplicative.ofAdd (a : ZP Set.univ)) =
      Multiplicative.ofAdd (a : ClassFormation.ZHat) := by
  exact congrArg Multiplicative.ofAdd (zpZHatEquiv_intCast a)

end
end LeanNTBench.ClassField


namespace NT0315ZHatClassification

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B.IV_6_common
open ClassFormation
noncomputable section

def modelZPEquiv : ZHatModel ≃+ ZP Set.univ where
  toFun z p := z p.1
  invFun z p := z ⟨p, Set.mem_univ p⟩
  left_inv z := by funext p; rfl
  right_inv z := by funext p; rfl
  map_add' x y := by funext p; rfl

def modelZHatEquiv : ZHatModel ≃+ ZHat :=
  modelZPEquiv.trans zpZHatEquiv.toAddEquiv

theorem modelZHatEquiv_intCast (a : ℤ) :
    modelZHatEquiv (a : ZHatModel) = (a : ZHat) := by
  change zpZHatEquiv (modelZPEquiv (a : ZHatModel)) = (a : ZHat)
  have h : modelZPEquiv (a : ZHatModel) = (a : ZP Set.univ) := by
    funext p
    rfl
  rw [h, zpZHatEquiv_intCast]

theorem modelZHatEquiv_nsmul (n : ℕ) (z : ZHatModel) :
    modelZHatEquiv (n • z) = n • modelZHatEquiv z :=
  map_nsmul modelZHatEquiv n z

def modelMul (n : ℕ) : ZHatModel →+ ZHatModel :=
  n • AddMonoidHom.id ZHatModel

theorem modelMul_apply (n : ℕ) (z : ZHatModel) : modelMul n z = n • z :=
  rfl

theorem subgroup_eq_mul_range (H : AddSubgroup ZHatModel)
    (hH : H.index ≠ 0) : H = (modelMul H.index).range := by
  let E := modelZHatEquiv
  have hidx : (H.map E.toAddMonoidHom).index = H.index :=
    H.index_map_equiv E
  have hclass := NT0315Profinite.zHatAddSubgroup_eq_mulNat_range_of_index_ne_zero
    (H.map E.toAddMonoidHom) (by rw [hidx]; exact hH)
  rw [hidx] at hclass
  ext z
  constructor
  · intro hz
    have hzE : E z ∈ H.map E.toAddMonoidHom := ⟨z, hz, rfl⟩
    rw [hclass] at hzE
    obtain ⟨w, hw⟩ := hzE
    refine ⟨E.symm w, ?_⟩
    change NT0315Profinite.zHatMulNat H.index w = E z at hw
    change H.index • E.symm w = z
    apply E.injective
    rw [map_nsmul, E.apply_symm_apply]
    exact hw
  · rintro ⟨w, hw⟩
    have hwE : E z ∈ H.map E.toAddMonoidHom := by
      rw [hclass]
      refine ⟨E w, ?_⟩
      change H.index • w = z at hw
      change NT0315Profinite.zHatMulNat H.index (E w) = E z
      rw [NT0315Profinite.zHatMulNat_apply, ← map_nsmul]
      exact congrArg E hw
    obtain ⟨v, hv, hEq⟩ := hwE
    exact E.injective hEq ▸ hv

def divideB (B : AddSubgroup ZHatModel) (hB : B.index ≠ 0) :
    B →+ ZHat := by
  let E := modelZHatEquiv
  let n := B.index
  let f : B →+ ZHat := E.toAddMonoidHom.comp B.subtype
  have hf (b : B) : f b ∈ (NT0315Profinite.zHatMulNat n).toAddMonoidHom.range := by
    have hmem : b.1 ∈ (modelMul B.index).range :=
      (subgroup_eq_mul_range B hB).le b.2
    obtain ⟨w, hw⟩ := hmem
    refine ⟨E w, ?_⟩
    change n • w = b.1 at hw
    change NT0315Profinite.zHatMulNat n (E w) = E b.1
    rw [NT0315Profinite.zHatMulNat_apply, ← map_nsmul]
    exact congrArg E hw
  exact (NT0315Profinite.zHatDivide n (Nat.pos_of_ne_zero hB)).toAddMonoidHom.comp
    (f.codRestrict (NT0315Profinite.zHatMulNat n).toAddMonoidHom.range hf)

theorem divideB_spec (B : AddSubgroup ZHatModel) (hB : B.index ≠ 0)
    (b : B) : NT0315Profinite.zHatMulNat B.index (divideB B hB b) = modelZHatEquiv b.1 := by
  unfold divideB
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.codRestrict_apply,
    AddSubgroup.subtype_apply]
  exact NT0315Profinite.zHatMulNat_zHatDivide _ _ _

theorem divideB_surjective (B : AddSubgroup ZHatModel) (hB : B.index ≠ 0) :
    Function.Surjective (divideB B hB) := by
  intro z
  let w : ZHatModel := modelZHatEquiv.symm z
  have hw : B.index • w ∈ B := by
    exact (subgroup_eq_mul_range B hB).symm.le ⟨w, rfl⟩
  let b : B := ⟨B.index • w, hw⟩
  refine ⟨b, ?_⟩
  apply NT0315Profinite.zHatMulNat_injective (Nat.pos_of_ne_zero hB)
  rw [divideB_spec]
  change modelZHatEquiv (B.index • w) = NT0315Profinite.zHatMulNat B.index z
  rw [map_nsmul, NT0315Profinite.zHatMulNat_apply]
  simp [w]

def reduceB (A B : AddSubgroup ZHatModel) (hB : B.index ≠ 0)
    (hf : A.relIndex B ≠ 0) : B →+ ZMod (A.relIndex B) :=
  (zHatReduction (A.relIndex B) (Nat.pos_of_ne_zero hf)).toAddMonoidHom.comp
    (divideB B hB)

theorem reduceB_surjective (A B : AddSubgroup ZHatModel) (hB : B.index ≠ 0)
    (hf : A.relIndex B ≠ 0) : Function.Surjective (reduceB A B hB hf) := by
  exact (NT0315Profinite.zHatReduction_surjective _ (Nat.pos_of_ne_zero hf)).comp
    (divideB_surjective B hB)

theorem reduceB_ker (A B : AddSubgroup ZHatModel) (hAB : A ≤ B)
    (hB : B.index ≠ 0) (hf : A.relIndex B ≠ 0) :
    (reduceB A B hB hf).ker = A.comap B.subtype := by
  let n := B.index
  let f := A.relIndex B
  have hAindex : A.index = f * n := (AddSubgroup.relIndex_mul_index hAB).symm
  have hA : A.index ≠ 0 := by rw [hAindex]; exact mul_ne_zero hf hB
  have hclassA := subgroup_eq_mul_range A hA
  ext b
  constructor
  · intro hb
    have hred : zHatReduction f (Nat.pos_of_ne_zero hf) (divideB B hB b) = 0 := hb
    have hmem : divideB B hB b ∈ (NT0315Profinite.zHatMulNat f).toAddMonoidHom.range := by
      rw [NT0315Profinite.zHatMulNat_range_eq_ker_reduction f (Nat.pos_of_ne_zero hf)]
      exact hred
    obtain ⟨w, hw⟩ := hmem
    have hEb : modelZHatEquiv b.1 = (f * n) • w := by
      rw [← divideB_spec B hB b, ← hw]
      change n • (f • w) = (f * n) • w
      rw [smul_smul, mul_comm]
    have hbVal : b.1 = A.index • modelZHatEquiv.symm w := by
      apply modelZHatEquiv.injective
      rw [hAindex, map_nsmul, modelZHatEquiv.apply_symm_apply]
      exact hEb
    have hmemA : b.1 ∈ A := by
      apply hclassA.symm.le
      exact ⟨modelZHatEquiv.symm w, hbVal.symm⟩
    exact hmemA
  · intro hb
    have hbA : b.1 ∈ (modelMul A.index).range := hclassA.le hb
    obtain ⟨w, hw⟩ := hbA
    have hdiv : divideB B hB b = f • modelZHatEquiv w := by
      apply NT0315Profinite.zHatMulNat_injective (Nat.pos_of_ne_zero hB)
      rw [divideB_spec B hB b, NT0315Profinite.zHatMulNat_apply]
      change A.index • w = b.1 at hw
      rw [← hw, hAindex, map_nsmul, mul_comm f n, mul_smul]
    change zHatReduction f (Nat.pos_of_ne_zero hf) (divideB B hB b) = 0
    rw [hdiv, map_nsmul]
    simp

def quotientClass (A B : AddSubgroup ZHatModel) (hAB : A ≤ B)
    (hB : B.index ≠ 0) (hf : A.relIndex B ≠ 0) :
    (B ⧸ A.comap B.subtype) ≃+ ZMod (A.relIndex B) := by
  let r := reduceB A B hB hf
  have hker : r.ker = A.comap B.subtype := reduceB_ker A B hAB hB hf
  let e : (B ⧸ A.comap B.subtype) →+ ZMod (A.relIndex B) :=
    QuotientAddGroup.lift (A.comap B.subtype) r (by rw [← hker])
  apply AddEquiv.ofBijective e
  constructor
  · intro x y hxy
    induction x using Quotient.inductionOn' with | _ x =>
      induction y using Quotient.inductionOn' with | _ y =>
        apply QuotientAddGroup.eq.mpr
        change -x + y ∈ A.comap B.subtype
        rw [← hker]
        change r (-x + y) = 0
        simpa only [map_add, map_neg, neg_add_eq_zero] using hxy
  · intro z
    obtain ⟨b, hb⟩ := reduceB_surjective A B hB hf z
    exact ⟨QuotientAddGroup.mk b, hb⟩

theorem quotientClass_apply (A B : AddSubgroup ZHatModel) (hAB : A ≤ B)
    (hB : B.index ≠ 0) (hf : A.relIndex B ≠ 0) (b : B) :
    quotientClass A B hAB hB hf (QuotientAddGroup.mk b) =
      reduceB A B hB hf b := by
  unfold quotientClass
  rfl

theorem modelZHatEquiv_natCast (n : ℕ) :
    modelZHatEquiv (n : ZHatModel) = (n : ZHat) := by
  change zpZHatEquiv (modelZPEquiv (n : ZHatModel)) = (n : ZHat)
  have h : modelZPEquiv (n : ZHatModel) = (n : ZP Set.univ) := by
    funext p
    rfl
  rw [h]
  simpa using zpZHatEquiv_intCast (n : ℤ)

theorem quotientClass_spec (A B : AddSubgroup ZHatModel) (hAB : A ≤ B)
    (hB : B.index ≠ 0) (hf : A.relIndex B ≠ 0) (b : B) :
    (QuotientAddGroup.mk b.1 : ZHatModel ⧸ A) =
      QuotientAddGroup.mk
        (B.index • ((quotientClass A B hAB hB hf
          (QuotientAddGroup.mk b)).val : ZHatModel)) := by
  let f := A.relIndex B
  rw [quotientClass_apply]
  letI : NeZero f := ⟨hf⟩
  have hdiff : divideB B hB b -
      ((zHatReduction f (Nat.pos_of_ne_zero hf) (divideB B hB b)).val : ZHat) ∈
      (NT0315Profinite.zHatMulNat f).toAddMonoidHom.range := by
    rw [NT0315Profinite.zHatMulNat_range_eq_ker_reduction f (Nat.pos_of_ne_zero hf)]
    change zHatReduction f (Nat.pos_of_ne_zero hf)
      (divideB B hB b -
        ((zHatReduction f (Nat.pos_of_ne_zero hf) (divideB B hB b)).val : ZHat)) = 0
    rw [map_sub]
    have hcast : zHatReduction f (Nat.pos_of_ne_zero hf)
        (((zHatReduction f (Nat.pos_of_ne_zero hf) (divideB B hB b)).val : ℕ) : ZHat) =
        zHatReduction f (Nat.pos_of_ne_zero hf) (divideB B hB b) := by
      have := NT0315Profinite.zHatReduction_int f (Nat.pos_of_ne_zero hf)
        ((zHatReduction f (Nat.pos_of_ne_zero hf) (divideB B hB b)).val : ℤ)
      simpa using this.trans (by
        simpa only [Int.cast_natCast] using
          ZMod.natCast_zmod_val
            (zHatReduction f (Nat.pos_of_ne_zero hf) (divideB B hB b)))
    rw [hcast]
    simp
  obtain ⟨w, hw⟩ := hdiff
  apply QuotientAddGroup.eq.mpr
  have hval : b.1 = B.index • modelZHatEquiv.symm (divideB B hB b) := by
    apply modelZHatEquiv.injective
    rw [map_nsmul, modelZHatEquiv.apply_symm_apply]
    exact (divideB_spec B hB b).symm
  have hdiffModel : b.1 - B.index •
      ((reduceB A B hB hf b).val : ZHatModel) =
      A.index • modelZHatEquiv.symm w := by
    rw [hval]
    have heq : divideB B hB b -
        ((reduceB A B hB hf b).val : ZHat) =
        f • w := by simpa [NT0315Profinite.zHatMulNat_apply] using hw.symm
    apply modelZHatEquiv.injective
    rw [map_sub, map_nsmul, map_nsmul, modelZHatEquiv_natCast,
      modelZHatEquiv.apply_symm_apply]
    rw [← smul_sub, heq, smul_smul, mul_comm]
    rw [← AddSubgroup.relIndex_mul_index hAB]
    rw [map_nsmul, modelZHatEquiv.apply_symm_apply]
  change -(b.1) + B.index • _ ∈ A
  have hmem : b.1 - B.index •
      ((reduceB A B hB hf b).val : ZHatModel) ∈ A := by
    have hclass := subgroup_eq_mul_range A (by
      rw [← AddSubgroup.relIndex_mul_index hAB]
      exact mul_ne_zero hf hB)
    apply hclass.symm.le
    exact ⟨modelZHatEquiv.symm w, hdiffModel.symm⟩
  convert A.neg_mem hmem using 1
  abel


end
end NT0315ZHatClassification


/- The coset and deck-quotient construction below is adapted from the
standalone reference proof `solutions/Neukirch_ANT_IV_6_Ex8.lean` (NT-0321),
specialized here to the shared `BSet` interface. -/

namespace Neukirch_ANT_IV_6_Ex16
namespace Sec6B.IV_6_ex16

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B.IV_6_common
open DegreeModulation CategoryTheory

universe u v

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private noncomputable def cosetRight (H K : Subgroup G) (hHK : H ≤ K)
    [hN : (H.subgroupOf K).Normal] (t : G) (ht : t ∈ K) : G ⧸ H → G ⧸ H :=
  fun q => Quotient.liftOn' q (fun g : G => (QuotientGroup.mk (g * t⁻¹) : G ⧸ H))
    (by
    intro a b hab
    have habH : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
    have habK : a⁻¹ * b ∈ K := hHK habH
    have hq : (⟨a⁻¹ * b, habK⟩ : K) ∈ H.subgroupOf K := habH
    have hc := hN.conj_mem (⟨a⁻¹ * b, habK⟩ : K) hq (⟨t, ht⟩ : K)
    have hcH : t * (a⁻¹ * b) * t⁻¹ ∈ H := by
      simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv,
        inv_inv] using hc
    apply QuotientGroup.eq.mpr
    convert hcH using 1 <;> group)

private theorem cosetRight_mk (H K : Subgroup G) (hHK : H ≤ K)
    [hN : (H.subgroupOf K).Normal] (t : G) (ht : t ∈ K) (g : G) :
    cosetRight G H K hHK t ht (QuotientGroup.mk g) = QuotientGroup.mk (g * t⁻¹) := rfl

private theorem cosetRight_smul (H K : Subgroup G) (hHK : H ≤ K)
    [hN : (H.subgroupOf K).Normal] (t : G) (ht : t ∈ K) (g : G) (q : G ⧸ H) :
    cosetRight G H K hHK t ht (g • q) = g • cosetRight G H K hHK t ht q := by
  refine Quotient.inductionOn' q ?_
  intro a
  change QuotientGroup.mk (g * a * t⁻¹) = QuotientGroup.mk (g * (a * t⁻¹))
  congr 1
  group

private theorem cosetRight_bijective (H K : Subgroup G) (hHK : H ≤ K)
    [hN : (H.subgroupOf K).Normal] (t : G) (ht : t ∈ K) :
    Function.Bijective (cosetRight G H K hHK t ht) := by
  let s := cosetRight G H K hHK t⁻¹ (K.inv_mem ht)
  have hs (q : G ⧸ H) : s (cosetRight G H K hHK t ht q) = q := by
    refine Quotient.inductionOn' q ?_
    intro a
    change QuotientGroup.mk ((a * t⁻¹) * (t⁻¹)⁻¹) = QuotientGroup.mk a
    congr 1
    group
  have ht' (q : G ⧸ H) : cosetRight G H K hHK t ht (s q) = q := by
    refine Quotient.inductionOn' q ?_
    intro a
    change QuotientGroup.mk ((a * (t⁻¹)⁻¹) * t⁻¹) = QuotientGroup.mk a
    congr 1
    group
  exact ⟨Function.LeftInverse.injective hs, Function.RightInverse.surjective ht'⟩

private noncomputable def quotientOrbitEquiv (α : Type v) [MulAction G α]
    (x : α) (htrans : ∀ a b : α, ∃ g : G, g • a = b) : G ⧸ MulAction.stabilizer G x ≃ α :=
  Equiv.ofBijective (MulAction.ofQuotientStabilizer G x) ⟨
    MulAction.injective_ofQuotientStabilizer G x,
    fun y => let ⟨g, hg⟩ := htrans x y; ⟨QuotientGroup.mk g, by simpa using hg⟩⟩

private theorem quotientOrbitEquiv_smul (α : Type v) [MulAction G α]
    (x : α) (htrans : ∀ a b : α, ∃ g : G, g • a = b) (g : G)
    (q : G ⧸ MulAction.stabilizer G x) :
    quotientOrbitEquiv G α x htrans (g • q) = g • quotientOrbitEquiv G α x htrans q :=
  MulAction.ofQuotientStabilizer_smul G x g q

private noncomputable def deckOfStabilizer {X Y : BSet G}
    (htransX : ∀ a b : X.carrier, ∃ g : G, g • a = b)
    (f : X ⟶ Y) (x : X.carrier)
    (hHK : MulAction.stabilizer G x ≤ MulAction.stabilizer G (f.1 x))
    [((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal]
    (t : G) (ht : t ∈ MulAction.stabilizer G (f.1 x)) : ↥(deck G f) := by
  classical
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f.1 x)
  let E := quotientOrbitEquiv G X.carrier x htransX
  let R : (G ⧸ H) ≃ (G ⧸ H) := Equiv.ofBijective
    (cosetRight G H K hHK t ht) (cosetRight_bijective G H K hHK t ht)
  let e : Equiv.Perm X.carrier := E.symm.trans (R.trans E)
  refine ⟨e, ?_⟩
  constructor
  · intro g a
    change E (R (E.symm (g • a))) = g • E (R (E.symm a))
    have hE (q : G ⧸ H) : E (g • q) = g • E q := by
      simpa [E] using quotientOrbitEquiv_smul G X.carrier x htransX g q
    rw [← hE]
    apply congrArg E
    have hsymm : E.symm (g • a) = g • E.symm a := by
      apply E.injective
      simp only [Equiv.apply_symm_apply]
      rw [hE, Equiv.apply_symm_apply]
    rw [hsymm]
    exact cosetRight_smul G H K hHK t ht g (E.symm a)
  · intro a
    obtain ⟨g, rfl⟩ := htransX x a
    have hs : E.symm (g • x) = QuotientGroup.mk g := by
      apply E.injective
      simp [E, quotientOrbitEquiv]
    change f.1 (E (R (E.symm (g • x)))) = f.1 (g • x)
    rw [hs]
    change f.1 (E (R (QuotientGroup.mk g))) = f.1 (g • x)
    rw [show R (QuotientGroup.mk g) = QuotientGroup.mk (g * t⁻¹) by
      simp [R, cosetRight_mk]]
    change f.1 ((g * t⁻¹) • x) = f.1 (g • x)
    rw [f.2, f.2, mul_smul]
    have htfix : t • f.1 x = f.1 x := MulAction.mem_stabilizer_iff.mp ht
    have htinverse : t⁻¹ • f.1 x = f.1 x := by
      calc
        t⁻¹ • f.1 x = t⁻¹ • (t • f.1 x) := congrArg (t⁻¹ • ·) htfix.symm
        _ = f.1 x := inv_smul_smul t _
    rw [htinverse]

@[simp] private theorem deckOfStabilizer_apply_base {X Y : BSet G}
    (htransX : ∀ a b : X.carrier, ∃ g : G, g • a = b)
    (f : X ⟶ Y) (x : X.carrier)
    (hHK : MulAction.stabilizer G x ≤ MulAction.stabilizer G (f.1 x))
    [((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal]
    (t : G) (ht : t ∈ MulAction.stabilizer G (f.1 x)) :
    (deckOfStabilizer G htransX f x hHK t ht).1 x = t⁻¹ • x := by
  classical
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f.1 x)
  let E := quotientOrbitEquiv G X.carrier x htransX
  let R : (G ⧸ H) ≃ (G ⧸ H) := Equiv.ofBijective
    (cosetRight G H K hHK t ht) (cosetRight_bijective G H K hHK t ht)
  change E (R (E.symm x)) = t⁻¹ • x
  have hs : E.symm x = QuotientGroup.mk (1 : G) := by
    apply E.injective
    simp [E, quotientOrbitEquiv]
  rw [hs]
  change E (R (QuotientGroup.mk (1 : G))) = t⁻¹ • x
  rw [show R (QuotientGroup.mk (1 : G)) = QuotientGroup.mk ((1 : G) * t⁻¹) by
    simp [R, cosetRight_mk]]
  simp only [one_mul]
  change MulAction.ofQuotientStabilizer G x
    (QuotientGroup.mk t⁻¹) = t⁻¹ • x
  exact MulAction.ofQuotientStabilizer_mk G x t⁻¹

private theorem stabilizer_le {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    MulAction.stabilizer G x ≤ MulAction.stabilizer G (f.1 x) := by
  intro σ hσ
  change σ • f.1 x = f.1 x
  rw [← f.2 σ x, hσ]

private theorem degree_one (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ) : d 1 = 0 := by
  have h := hd 1 1
  rw [one_mul] at h
  exact (add_left_cancel (a := d 1) (by simpa using h.symm))

private theorem degree_inv (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ) (g : G) :
    d g⁻¹ = -d g := by
  have h := hd g g⁻¹
  rw [mul_inv_cancel, degree_one G d hd] at h
  rw [add_comm] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The stabilizer quotient is abelian once unramifiedness has identified the
two inertia subgroups. This is the algebraic step that lets the canonical deck
quotient be used without retaining an opposite group. -/
private theorem stabilizerQuotient_commutative
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (hI : dKernel G d hd ⊓ MulAction.stabilizer G x =
      dKernel G d hd ⊓ MulAction.stabilizer G (f.1 x))
    (hnormal : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal) :
    ∀ a b : ↥(MulAction.stabilizer G (f.1 x)) ⧸
        (MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x)),
      a * b = b * a := by
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f.1 x)
  have hHK : H ≤ K := stabilizer_le G f x
  let N := H.subgroupOf K
  letI : N.Normal := hnormal
  intro a b
  refine Quotient.inductionOn₂' a b ?_
  intro s t
  apply QuotientGroup.eq.mpr
  change ((s : K) * (t : K))⁻¹ * ((t : K) * (s : K)) ∈ N
  have hk : ((s : G) * (t : G))⁻¹ * ((t : G) * (s : G)) ∈ dKernel G d hd := by
    change d (((s : G) * (t : G))⁻¹ * ((t : G) * (s : G))) = 0
    simp only [hd, degree_inv G d hd]
    abel
  have hK : ((s : G) * (t : G))⁻¹ * ((t : G) * (s : G)) ∈ K := by
    exact K.mul_mem (K.inv_mem (K.mul_mem s.2 t.2)) (K.mul_mem t.2 s.2)
  have hi : ((s : G) * (t : G))⁻¹ * ((t : G) * (s : G)) ∈
      dKernel G d hd ⊓ H := by
    rw [hI]
    exact ⟨hk, hK⟩
  exact hi.2

private theorem galois_of_normal {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (x : X.carrier)
    (hnormal : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal) : IsGaloisMap G f := by
  classical
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f.1 x)
  have hHK : H ≤ K := stabilizer_le G f x
  letI : (H.subgroupOf K).Normal := hnormal
  refine ⟨hX, hY, ?_⟩
  intro a b hab
  obtain ⟨g, hg⟩ := hX.2 x a
  obtain ⟨h, hh⟩ := hX.2 x b
  have hpoints : g • f.1 x = h • f.1 x := by
    rw [← f.2, ← f.2, hg, hh, hab]
  let t := h⁻¹ * g
  have ht : t ∈ K := by
    apply MulAction.mem_stabilizer_iff.mpr
    dsimp [t]
    rw [mul_smul, hpoints, inv_smul_smul]
  let e := deckOfStabilizer G hX.2 f x hHK t ht
  refine ⟨e.1, e.2, ?_⟩
  rw [← hg, ← hh]
  change e.1 (g • x) = h • x
  rw [e.2.1, deckOfStabilizer_apply_base]
  dsimp [t]
  simp [mul_smul]

private theorem deckQuotientEquiv {X Y : BSet G} (hX : IsConn G X)
    (f : X ⟶ Y) (x : X.carrier)
    (hnormal : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal) :
    ∃ φ : (↥(MulAction.stabilizer G (f.1 x)) ⧸
        (MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x))) ≃*
        ↥(deck G f),
      ∀ σ : ↥(MulAction.stabilizer G (f.1 x)),
        (φ (QuotientGroup.mk σ)).1 x = (σ : G)⁻¹ • x := by
  classical
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f.1 x)
  have hHK : H ≤ K := stabilizer_le G f x
  let N := H.subgroupOf K
  letI : N.Normal := hnormal
  have dext (d₁ d₂ : ↥(deck G f)) (hx : d₁.1 x = d₂.1 x) : d₁ = d₂ := by
    apply Subtype.ext
    apply Equiv.ext
    intro a
    obtain ⟨g, rfl⟩ := hX.2 x a
    rw [d₁.2.1, d₂.2.1, hx]
  let ψ : K →* ↥(deck G f) := {
    toFun := fun t => deckOfStabilizer G hX.2 f x hHK t.1 t.2
    map_one' := by
      apply dext
      simp
    map_mul' := by
      intro a b
      apply dext
      change (deckOfStabilizer G hX.2 f x hHK (a * b).1 (mul_mem a.2 b.2)).1 x =
        ((deckOfStabilizer G hX.2 f x hHK a.1 a.2) *
          (deckOfStabilizer G hX.2 f x hHK b.1 b.2)).1 x
      rw [deckOfStabilizer_apply_base]
      change (a.1 * b.1)⁻¹ • x =
        (deckOfStabilizer G hX.2 f x hHK a.1 a.2).1
          ((deckOfStabilizer G hX.2 f x hHK b.1 b.2).1 x)
      rw [deckOfStabilizer_apply_base, (deckOfStabilizer G hX.2 f x hHK a.1 a.2).2.1,
        deckOfStabilizer_apply_base]
      simp [mul_smul]
  }
  have hNker : N ≤ ψ.ker := by
    intro n hn
    apply MonoidHom.mem_ker.mpr
    apply dext
    change (deckOfStabilizer G hX.2 f x hHK n.1 n.2).1 x = x
    rw [deckOfStabilizer_apply_base]
    have hnfix : (n : G) • x = x := MulAction.mem_stabilizer_iff.mp hn
    calc
      (n : G)⁻¹ • x = (n : G)⁻¹ • ((n : G) • x) :=
        congrArg ((n : G)⁻¹ • ·) hnfix.symm
      _ = x := inv_smul_smul (n : G) x
  let φ0 : (K ⧸ N) →* ↥(deck G f) := QuotientGroup.lift N ψ hNker
  have hsurj : Function.Surjective φ0 := by
    intro e
    obtain ⟨g, hg⟩ := hX.2 x (e.1 x)
    have hgK : g ∈ K := by
      apply MulAction.mem_stabilizer_iff.mpr
      rw [← f.2, hg, e.2.2]
    refine ⟨QuotientGroup.mk ⟨g⁻¹, K.inv_mem hgK⟩, ?_⟩
    apply dext
    change (deckOfStabilizer G hX.2 f x hHK g⁻¹ (K.inv_mem hgK)).1 x = e.1 x
    rw [deckOfStabilizer_apply_base]
    simpa using hg
  have hinj : Function.Injective φ0 := by
    intro q₁ q₂ hq
    revert hq
    refine Quotient.inductionOn₂' q₁ q₂ ?_
    intro a b hab
    apply QuotientGroup.eq.mpr
    have hbase := congrArg (fun e : ↥(deck G f) => e.1 x) hab
    have hbase' : (a : G)⁻¹ • x = (b : G)⁻¹ • x := by
      simpa [φ0, QuotientGroup.lift_mk, ψ] using hbase
    have hba : (b : G) * (a : G)⁻¹ ∈ H := by
      apply MulAction.mem_stabilizer_iff.mpr
      rw [mul_smul, hbase', smul_inv_smul]
    have hqN : (⟨(b : G) * (a : G)⁻¹, hHK hba⟩ : K) ∈ N := hba
    have hc := (show N.Normal from inferInstance).conj_mem
      (⟨(b : G) * (a : G)⁻¹, hHK hba⟩ : K) hqN
      (⟨(a : G)⁻¹, K.inv_mem a.2⟩ : K)
    change ((a : K)⁻¹ * b) ∈ N
    have hc' := Subgroup.mem_subgroupOf.mp hc
    change (a : G)⁻¹ * ((b : G) * (a : G)⁻¹) * ((a : G)⁻¹)⁻¹ ∈ H at hc'
    simpa [mul_assoc] using hc'
  let φ : (K ⧸ N) ≃* ↥(deck G f) := MulEquiv.ofBijective φ0 ⟨hinj, hsurj⟩
  refine ⟨φ, ?_⟩
  intro σ
  change (deckOfStabilizer G hX.2 f x hHK σ.1 σ.2).1 x = (σ : G)⁻¹ • x
  exact deckOfStabilizer_apply_base G hX.2 f x hHK σ.1 σ.2

private def degreeHom (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ) : G →* Multiplicative ZHatModel where
  toFun σ := Multiplicative.ofAdd (d σ)
  map_one' := congrArg Multiplicative.ofAdd (degree_one G d hd)
  map_mul' σ τ := congrArg Multiplicative.ofAdd (hd σ τ)

private theorem dImg_eq_image (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X : BSet G} (x : X.carrier) :
    (dImg G d x : Set ZHatModel) =
      d '' (MulAction.stabilizer G x : Set G) := by
  let h : Additive ↥(MulAction.stabilizer G x) →+ ZHatModel := {
    toFun := fun σ => d σ.toMul.1
    map_zero' := degree_one G d hd
    map_add' := fun σ τ => hd σ.toMul.1 τ.toMul.1 }
  have hr : (h.range : Set ZHatModel) =
      d '' (MulAction.stabilizer G x : Set G) := by
    ext z
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨σ.toMul.1, σ.toMul.2, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨Additive.ofMul ⟨σ, hσ⟩, rfl⟩
  change (AddSubgroup.closure (d '' (MulAction.stabilizer G x : Set G)) :
      Set ZHatModel) = _
  rw [← hr]
  exact congrArg (fun A : AddSubgroup ZHatModel => (A : Set ZHatModel))
    (AddSubgroup.closure_eq h.range)

private theorem dImg_mono (d : G → ZHatModel)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    dImg G d x ≤ dImg G d (f.1 x) := by
  apply AddSubgroup.closure_mono
  exact Set.image_mono (stabilizer_le G f x)

private noncomputable def stabilizerDegreeHom (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    ↥(MulAction.stabilizer G (f.1 x)) →*
      Multiplicative (↥(dImg G d (f.1 x)) ⧸
        (dImg G d x).addSubgroupOf (dImg G d (f.1 x))) := by
  let Dy := dImg G d (f.1 x)
  let Dx := dImg G d x
  have hxy : Dx ≤ Dy := dImg_mono G d f x
  let h : Additive ↥(MulAction.stabilizer G (f.1 x)) →+ Dy := {
    toFun := fun σ => ⟨d σ.toMul.1, by
      apply AddSubgroup.subset_closure
      exact ⟨σ.toMul.1, σ.toMul.2, rfl⟩⟩
    map_zero' := Subtype.ext (degree_one G d hd)
    map_add' := fun σ τ => Subtype.ext (hd σ.toMul.1 τ.toMul.1) }
  refine {
    toFun := fun σ => Multiplicative.ofAdd
      (QuotientAddGroup.mk (h (Additive.ofMul σ)))
    map_one' := by
      exact congrArg (fun z => Multiplicative.ofAdd (QuotientAddGroup.mk z))
        (h.map_zero)
    map_mul' := by
      intro σ τ
      exact congrArg (fun z => Multiplicative.ofAdd (QuotientAddGroup.mk z))
        (h.map_add (Additive.ofMul σ) (Additive.ofMul τ)) }

private theorem stabilizerDegreeHom_surjective (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    Function.Surjective (stabilizerDegreeHom G d hd f x) := by
  intro z
  let Dy := dImg G d (f.1 x)
  let Dx := dImg G d x
  letI : (Dx.addSubgroupOf Dy).Normal := inferInstance
  change ∃ σ, stabilizerDegreeHom G d hd f x σ = z
  let q : Dy ⧸ Dx.addSubgroupOf Dy := Multiplicative.toAdd z
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective q
  have hz : z = Multiplicative.ofAdd (QuotientAddGroup.mk a) := by
    change q = QuotientAddGroup.mk a
    exact ha.symm
  subst z
  obtain ⟨σ, hσ, hdσ⟩ : ∃ σ : G,
      σ ∈ MulAction.stabilizer G (f.1 x) ∧ d σ = a.1 := by
    have ha : (a : ZHatModel) ∈ dImg G d (f.1 x) := a.2
    change (a : ZHatModel) ∈ (dImg G d (f.1 x) : Set ZHatModel) at ha
    rw [dImg_eq_image G d hd] at ha
    rcases ha with ⟨σ, hσ, hdσ⟩
    exact ⟨σ, hσ, hdσ⟩
  refine ⟨⟨σ, hσ⟩, ?_⟩
  change QuotientAddGroup.mk (⟨d σ, _⟩ : Dy) = QuotientAddGroup.mk a
  exact congrArg QuotientAddGroup.mk (Subtype.ext hdσ)

private theorem stabilizerDegreeHom_ker (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (hunram : Unramified G d hd f x) :
    (stabilizerDegreeHom G d hd f x).ker =
      (MulAction.stabilizer G x).subgroupOf
        (MulAction.stabilizer G (f.1 x)) := by
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f.1 x)
  let Dx := dImg G d x
  let Dy := dImg G d (f.1 x)
  have hI : dKernel G d hd ⊓ H = dKernel G d hd ⊓ K := by
    apply le_antisymm
    · exact inf_le_inf_left _ (stabilizer_le G f x)
    · have hi : inertiaSub G d hd (f.1 x) ≤ inertiaSub G d hd x := by
        apply Subgroup.relIndex_eq_one.mp
        simpa [Unramified, ramIdx] using hunram
      exact hi
  ext σ
  constructor
  · intro hσ
    have hdσ : d σ.1 ∈ Dx := by
      have hq :
          QuotientAddGroup.mk (s := Dx.addSubgroupOf Dy) (⟨d σ.1, by
            apply AddSubgroup.subset_closure
            exact ⟨σ.1, σ.2, rfl⟩⟩ : Dy) = 0 := by
        simpa [stabilizerDegreeHom] using hσ
      exact (AddSubgroup.mem_addSubgroupOf).mp
        ((QuotientAddGroup.eq_zero_iff _).mp hq)
    change d σ.1 ∈ (dImg G d x : Set ZHatModel) at hdσ
    rw [dImg_eq_image G d hd] at hdσ
    obtain ⟨τ, hτ, hdeg⟩ := hdσ
    have hker : σ.1 * τ⁻¹ ∈ dKernel G d hd := by
      change d (σ.1 * τ⁻¹) = 0
      rw [hd, degree_inv G d hd, hdeg, add_neg_cancel]
    have hK : σ.1 * τ⁻¹ ∈ K := K.mul_mem σ.2 (K.inv_mem ((stabilizer_le G f x) hτ))
    have hH : σ.1 * τ⁻¹ ∈ H := by
      have hi : σ.1 * τ⁻¹ ∈ dKernel G d hd ⊓ H := by
        rw [hI]
        exact ⟨hker, hK⟩
      exact hi.2
    have hh := H.mul_mem hH hτ
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hh
  · intro hσ
    apply MonoidHom.mem_ker.mpr
    have hdσ : d σ.1 ∈ Dx := by
      apply AddSubgroup.subset_closure
      exact ⟨σ.1, hσ, rfl⟩
    change Multiplicative.ofAdd
      (QuotientAddGroup.mk (⟨d σ.1, _⟩ : Dy)) = 1
    exact congrArg Multiplicative.ofAdd
      ((QuotientAddGroup.eq_zero_iff _).mpr hdσ)

private noncomputable def stabilizerDegreeEquiv (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (hunram : Unramified G d hd f x)
    (hnormal : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal) :
    (↥(MulAction.stabilizer G (f.1 x)) ⧸
      (MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x))) ≃*
    Multiplicative (↥(dImg G d (f.1 x)) ⧸
      (dImg G d x).addSubgroupOf (dImg G d (f.1 x))) := by
  let N := (MulAction.stabilizer G x).subgroupOf
    (MulAction.stabilizer G (f.1 x))
  letI : N.Normal := hnormal
  exact QuotientGroup.liftEquiv N (stabilizerDegreeHom_surjective G d hd f x)
    (stabilizerDegreeHom_ker G d hd f x hunram).symm

@[simp] private theorem stabilizerDegreeEquiv_mk (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (hunram : Unramified G d hd f x)
    (hnormal : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal)
    (σ : ↥(MulAction.stabilizer G (f.1 x))) :
    stabilizerDegreeEquiv G d hd f x hunram hnormal (QuotientGroup.mk σ) =
      stabilizerDegreeHom G d hd f x σ := by
  letI : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal := hnormal
  exact QuotientGroup.liftEquiv_mk
    ((MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f.1 x)))
    (stabilizerDegreeHom_surjective G d hd f x)
    (stabilizerDegreeHom_ker G d hd f x hunram).symm σ

private theorem stabilizer_index_ne_zero {X : BSet G} (x : X.carrier) :
    (MulAction.stabilizer G x).index ≠ 0 := by
  let H := MulAction.stabilizer G x
  haveI : Finite (G ⧸ H) :=
    Finite.of_injective (MulAction.ofQuotientStabilizer G x)
      (MulAction.injective_ofQuotientStabilizer G x)
  exact H.index_ne_zero_of_finite

private theorem dImg_index_ne_zero (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_surj : Function.Surjective d)
    {X : BSet G} (x : X.carrier) : (dImg G d x).index ≠ 0 := by
  let H := MulAction.stabilizer G x
  let H' : AddSubgroup (Additive G) := H.toAddSubgroup
  let D : Additive G →+ ZHatModel := {
    toFun := fun σ => d σ.toMul
    map_zero' := degree_one G d hd
    map_add' := fun σ τ => hd σ.toMul τ.toMul }
  have hD : Function.Surjective D := by
    intro z
    obtain ⟨σ, hσ⟩ := hd_surj z
    exact ⟨Additive.ofMul σ, hσ⟩
  have hmap : H'.map D = dImg G d x := by
    apply SetLike.ext
    intro z
    change z ∈ (H'.map D : Set ZHatModel) ↔
      z ∈ (dImg G d x : Set ZHatModel)
    rw [dImg_eq_image G d hd]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨σ.toMul, hσ, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨Additive.ofMul σ, hσ, rfl⟩
  have hdvd : (dImg G d x).index ∣ H.index := by
    rw [← hmap, ← Subgroup.index_toAddSubgroup]
    exact H'.index_map_dvd hD
  exact ne_zero_of_dvd_ne_zero (stabilizer_index_ne_zero G x) hdvd

private theorem deckDegree_relation (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (hnormal : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal)
    (φ : (↥(MulAction.stabilizer G (f.1 x)) ⧸
      (MulAction.stabilizer G x).subgroupOf
        (MulAction.stabilizer G (f.1 x))) ≃* ↥(deck G f))
    (hφ : ∀ t : ↥(MulAction.stabilizer G (f.1 x)),
      (φ (QuotientGroup.mk t)).1 x = (t : G)⁻¹ • x)
    (ε : ↥(deck G f)) (σ : G)
    (hσ : σ ∈ MulAction.stabilizer G (f.1 x))
    (he : ε.1 x = σ • x) :
    ∃ t : ↥(MulAction.stabilizer G (f.1 x)),
      φ (QuotientGroup.mk t) = ε ∧ d ((t : G) * σ) ∈ dImg G d x := by
  letI : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal := hnormal
  obtain ⟨t, ht⟩ := QuotientGroup.mk_surjective (φ.symm ε)
  have hte : φ (QuotientGroup.mk t) = ε := by
    rw [ht]
    simp
  refine ⟨t, hte, ?_⟩
  have htx : (t : G) * σ ∈ MulAction.stabilizer G x := by
    apply MulAction.mem_stabilizer_iff.mpr
    rw [mul_smul, ← he, ← hte, hφ]
    exact smul_inv_smul (t : G) x
  apply AddSubgroup.subset_closure
  exact ⟨(t : G) * σ, htx, rfl⟩

private theorem stabilizer_normal_of_unramified
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (hunram : Unramified G d hd f x) :
    ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f.1 x))).Normal := by
  let U := MulAction.stabilizer G x
  let V := MulAction.stabilizer G (f.1 x)
  have hUV : U ≤ V := stabilizer_le G f x
  have hI : dKernel G d hd ⊓ U = dKernel G d hd ⊓ V := by
    apply le_antisymm
    · exact inf_le_inf_left _ hUV
    · have hi : inertiaSub G d hd (f.1 x) ≤ inertiaSub G d hd x := by
        apply Subgroup.relIndex_eq_one.mp
        simpa [Unramified, ramIdx] using hunram
      exact hi
  rw [Subgroup.normal_subgroupOf_iff hUV]
  intro a b ha hb
  have hk : b * a * b⁻¹ * a⁻¹ ∈ dKernel G d hd := by
    change d (b * a * b⁻¹ * a⁻¹) = 0
    simp only [hd, degree_inv G d hd]
    abel
  have hv : b * a * b⁻¹ * a⁻¹ ∈ V :=
    V.mul_mem (V.mul_mem (V.mul_mem hb (hUV ha)) (V.inv_mem hb))
      (V.inv_mem (hUV ha))
  have hu : b * a * b⁻¹ * a⁻¹ ∈ U := by
    have hi : b * a * b⁻¹ * a⁻¹ ∈ dKernel G d hd ⊓ U := by
      rw [hI]
      exact ⟨hk, hv⟩
    exact hi.2
  have hm := U.mul_mem hu ha
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using hm

private def negAddEquiv (A : Type*) [AddCommGroup A] : A ≃+ A where
  toFun a := -a
  invFun a := -a
  left_inv a := neg_neg a
  right_inv a := neg_neg a
  map_add' a b := neg_add a b

theorem statement
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (X Y : BSet G) (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (x : X.carrier) (hunram : Unramified G d hd f x) :
    IsGaloisMap G f ∧
    ∃ (e : ↥(deck G f) ≃* Multiplicative (ZMod (inertiaDeg G d f x)))
      (φ : ↥(deck G f)),
      IsInducedDegreeCharacter G d f x e.toMonoidHom ∧
      e φ = Multiplicative.ofAdd (1 : ZMod (inertiaDeg G d f x)) := by
  classical
  let A := dImg G d x
  let B := dImg G d (f.1 x)
  have hAB : A ≤ B := dImg_mono G d f x
  have hB : B.index ≠ 0 := dImg_index_ne_zero G d hd hd_surj (f.1 x)
  have hf : A.relIndex B ≠ 0 := by
    intro hz
    have := AddSubgroup.relIndex_mul_index hAB
    rw [hz, zero_mul] at this
    exact (dImg_index_ne_zero G d hd hd_surj x) this.symm
  have hn := stabilizer_normal_of_unramified G d hd f x hunram
  obtain ⟨φ, hφ⟩ := deckQuotientEquiv G hX f x hn
  let qdeg := stabilizerDegreeEquiv G d hd f x hunram hn
  let qclass := NT0315ZHatClassification.quotientClass A B hAB hB hf
  let qclassMul := qclass.toMultiplicative
  let qneg := (negAddEquiv (ZMod (A.relIndex B))).toMultiplicative
  let e : ↥(deck G f) ≃* Multiplicative (ZMod (A.relIndex B)) :=
    φ.symm.trans (qdeg.trans (qclassMul.trans qneg))
  have hechar : IsInducedDegreeCharacter G d f x e.toMonoidHom := by
    intro ε σ hσ he
    obtain ⟨t, hte, hdeg⟩ := deckDegree_relation G d hd f x hn φ hφ ε σ hσ he
    have hsum : (QuotientAddGroup.mk (d σ) : ZHatModel ⧸ A) =
        QuotientAddGroup.mk (-(d (t : G))) := by
      apply QuotientAddGroup.eq.mpr
      change -d σ + -d (t : G) ∈ A
      have hneg : -(d ((t : G) * σ)) ∈ A := A.neg_mem hdeg
      simpa only [hd, neg_add_rev, add_comm] using hneg
    rw [hsum]
    have hspec := NT0315ZHatClassification.quotientClass_spec A B hAB hB hf
      (⟨-d (t : G), B.neg_mem (by
        apply AddSubgroup.subset_closure
        exact ⟨(t : G), t.2, rfl⟩)⟩ : B)
    rw [hspec]
    have hcoord : qclass (QuotientAddGroup.mk
        (⟨-d (t : G), B.neg_mem (by
          apply AddSubgroup.subset_closure
          exact ⟨(t : G), t.2, rfl⟩)⟩ : B)) =
        Multiplicative.toAdd (e ε) := by
      subst ε
      let bt : B := ⟨d (t : G), by
        apply AddSubgroup.subset_closure
        exact ⟨(t : G), t.2, rfl⟩⟩
      have hnegmk : (QuotientAddGroup.mk (⟨-d (t : G), B.neg_mem bt.2⟩ : B) :
          B ⧸ A.comap B.subtype) = -(QuotientAddGroup.mk bt) := rfl
      rw [hnegmk, map_neg]
      have heval : Multiplicative.toAdd (e (φ (QuotientGroup.mk t))) =
          -(qclass (QuotientAddGroup.mk bt)) := by
        change Multiplicative.toAdd
          (qneg (qclassMul (qdeg (φ.symm (φ (QuotientGroup.mk t)))))) = _
        rw [φ.symm_apply_apply, stabilizerDegreeEquiv_mk]
        change -(qclass (QuotientAddGroup.mk
          (⟨d (t : G), by
            apply AddSubgroup.subset_closure
            exact ⟨(t : G), t.2, rfl⟩⟩ : B))) = _
        rfl
      rw [heval]
    simpa [absoluteDegree, A, B] using
      congrArg (fun z : ZMod (A.relIndex B) =>
        (QuotientAddGroup.mk (B.index • (z.val : ZHatModel)) : ZHatModel ⧸ A)) hcoord
  refine ⟨galois_of_normal G hX hY f x hn, ?_⟩
  have hone : Function.Surjective e := e.surjective
  obtain ⟨frobenius, hfrob⟩ := hone
    (Multiplicative.ofAdd (1 : ZMod (A.relIndex B)))
  exact ⟨e, frobenius, hechar, hfrob⟩

end Sec6B.IV_6_ex16
end Neukirch_ANT_IV_6_Ex16

