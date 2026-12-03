import Mathlib

open scoped Topology TensorProduct

universe u

namespace AM_10_ex6

theorem statement (A : Type u) [CommRing A] [IsNoetherianRing A] (a : Ideal A) :
    a ≤ (⊥ : Ideal A).jacobson ↔
      ∀ m : Ideal A, m.IsMaximal → IsClosed[a.adicTopology] (m : Set A) := by
  constructor
  · intro ha m hm
    have ham : a ≤ m := by
      intro x hx
      have hxj : x ∈ (⊥ : Ideal A).jacobson := ha hx
      rw [Ideal.jacobson_bot, Ring.jacobson_eq_sInf_isMaximal] at hxj
      have hxall : ∀ J : Ideal A, J.IsMaximal → x ∈ J := by
        simpa only [Ideal.jacobson_bot, Ring.jacobson_eq_sInf_isMaximal,
          Ideal.mem_sInf] using hxj
      exact hxall m hm
    letI : TopologicalSpace A := a.adicTopology
    have hopena : IsOpen (a : Set A) := by
      have hpow : IsOpen ((a ^ 1 : Ideal A) : Set A) := (a.openAddSubgroup 1).isOpen
      simpa only [pow_one] using hpow
    have hopenm : IsOpen (m : Set A) := Ideal.isOpen_of_isOpen_subideal ham hopena
    exact AddSubgroup.isClosed_of_isOpen m.toAddSubgroup hopenm
  · intro h x hx
    letI : TopologicalSpace A := a.adicTopology
    apply Ideal.mem_sInf.mpr
    intro m hm
    have hmmax : m.IsMaximal := hm.2
    by_contra hxnot
    have hprime : m.IsPrime := hmmax.isPrime
    have hcl : (1 : A) ∈ closure[a.adicTopology] (m : Set A) := by
      rw [mem_closure_iff_nhds_basis' (a.hasBasis_nhds_adic 1)]
      intro n _
      have hxn : x ^ n ∉ m := by
        intro hpow
        have hxmem := hprime.mem_of_pow_mem n hpow
        exact hxnot hxmem
      obtain ⟨y, i, hi, hyi⟩ := hmmax.exists_inv hxn
      refine ⟨i, ?_⟩
      constructor
      · refine ⟨-(y * x ^ n), ?_, ?_⟩
        · exact (a ^ n).neg_mem ((a ^ n).mul_mem_left y (a.pow_mem_pow hx n))
        · change 1 + -(y * x ^ n) = i
          rw [← hyi]
          ring
      · exact hi
    have hclosed := (h m hmmax)
    have h1m : (1 : A) ∈ (m : Set A) := hclosed.closure_subset hcl
    exact hmmax.ne_top (m.eq_top_iff_one.mpr h1m)

end AM_10_ex6
