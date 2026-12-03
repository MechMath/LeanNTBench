/- @problem
id:          NT-0097
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex3
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/AtiyahMacdonald_Ch10_Ex3.lean
status:      staging
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/106
upstream:
reviewed_by:
defects:
-/
import Mathlib

universe u

namespace AM_10_ex3

theorem statement_a (A : Type u) [CommRing A] [IsNoetherianRing A] (a : Ideal A)
    (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    (⨅ n : ℕ, a ^ (n + 1) • (⊤ : Submodule A M)) =
      ⨅ (m : Ideal A) (hm : m.IsMaximal) (_ : a ≤ m),
        LinearMap.ker
          (LocalizedModule.mkLinearMap (m.primeCompl (hp := hm.isPrime)) M) := by
  classical
  ext x
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro hx m hm ham
    have hx' : x ∈ ⨅ n : ℕ, a ^ n • (⊤ : Submodule A M) := by
      rw [Submodule.mem_iInf]
      intro n
      cases n with
      | zero => simp
      | succ n => exact hx n
    obtain ⟨r, hrx⟩ := (a.mem_iInf_smul_pow_eq_bot_iff x).mp hx'
    refine (LocalizedModule.mem_ker_mkLinearMap_iff).2 ?_
    refine ⟨1 - (r : A), ?_, ?_⟩
    · change 1 - (r : A) ∉ m
      intro h
      have : (1 : A) ∈ m := by
        have hrm : (r : A) ∈ m := ham r.property
        simpa [sub_add_cancel] using m.add_mem h hrm
      exact hm.ne_top (m.eq_top_iff_one.mpr this)
    · simp [sub_smul, hrx]
  · intro hx
    let J : Ideal A := (Submodule.span A {x}).annihilator
    have hJtop : a ⊔ J = ⊤ := by
      by_contra hne
      obtain ⟨m, hm, hjm⟩ := Ideal.exists_le_maximal (a ⊔ J) hne
      have ham : a ≤ m := le_sup_left.trans hjm
      have hxker := hx m hm ham
      obtain ⟨r, hr, hrx⟩ := LocalizedModule.mem_ker_mkLinearMap_iff.mp hxker
      have hrJ : r ∈ J := (Submodule.mem_annihilator_span_singleton _ _).2 hrx
      exact hr ((le_sup_right.trans hjm) hrJ)
    have hone : (1 : A) ∈ a ⊔ J := by rw [hJtop]; simp
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hone
    have hxeq : x = u • x := by
      calc
        x = (1 : A) • x := (one_smul A x).symm
        _ = (u + v) • x := by rw [← huv]
        _ = u • x := by
          rw [add_smul, (Submodule.mem_annihilator_span_singleton _ _).1 hv, add_zero]
    have hxpow : ∀ n : ℕ, x ∈ a ^ n • (⊤ : Submodule A M) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [pow_succ', Submodule.mul_smul]
          rw [hxeq]
          exact Submodule.smul_mem_smul hu ih
    intro n
    exact hxpow (n + 1)

theorem statement_b (A : Type u) [CommRing A] [IsNoetherianRing A] (a : Ideal A)
    (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    Subsingleton (AdicCompletion a M) ↔
      Module.support A M ∩ PrimeSpectrum.zeroLocus (a : Set A) = ∅ := by
  classical
  constructor
  · intro h
    letI : Subsingleton (AdicCompletion a M) := h
    haveI : Subsingleton (M ⧸ (a ^ 1 • (⊤ : Submodule A M))) :=
      (AdicCompletion.eval_surjective a M 1).subsingleton
    have hs : Module.support A (M ⧸ (a • (⊤ : Submodule A M))) = ∅ := by
      apply Module.support_eq_empty_iff.mpr
      simpa [pow_one] using (inferInstance :
        Subsingleton (M ⧸ (a ^ 1 • (⊤ : Submodule A M))))
    simpa [Module.support_quotient] using hs
  · intro h
    have hs : Module.support A (M ⧸ (a • (⊤ : Submodule A M))) = ∅ := by
      rw [Module.support_quotient]
      exact h
    haveI : Subsingleton (M ⧸ (a • (⊤ : Submodule A M))) :=
      Module.support_eq_empty_iff.mp hs
    have ha : a • (⊤ : Submodule A M) = ⊤ := by
      apply le_antisymm le_top
      intro x hx
      have hzero : Submodule.mkQ (a • (⊤ : Submodule A M)) x = 0 :=
        Subsingleton.elim _ _
      exact (Submodule.Quotient.mk_eq_zero _).mp hzero
    have hpow : ∀ n : ℕ, a ^ n • (⊤ : Submodule A M) = ⊤ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          simp [pow_succ', Submodule.mul_smul, ih, ha]
    refine ⟨?_⟩
    intro x y
    apply AdicCompletion.ext
    intro n
    haveI : Subsingleton (M ⧸ (a ^ n • (⊤ : Submodule A M))) := by
      rw [hpow n]
      infer_instance
    exact Subsingleton.elim _ _

end AM_10_ex3
