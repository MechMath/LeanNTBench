import Mathlib

/- ═══════════ [AM 5.7] complement closed under multiplication ⟹ integrally
   closed (Ch 5, Ex 7) ═══════════ -/

namespace AM_5_ex7

open Polynomial

/-- **A&M, Ch 5, Ex 7.** "Let `A` be a subring of a ring `B`, such that the set
`B − A` is closed under multiplication. Show that `A` is integrally closed
in `B`." -/
theorem statement {B : Type*} [CommRing B] (A : Subring B)
    (h : ∀ x y : B, x ∉ A → y ∉ A → x * y ∉ A) :
    ∀ x : B, IsIntegral A x → x ∈ A := by
  intro x hx
  by_contra hxA
  by_cases hA : Nontrivial A
  · letI : Nontrivial A := hA
    have h01B : (0 : B) ≠ 1 := by
      intro he
      exact (zero_ne_one : (0 : A) ≠ 1) (Subtype.ext he)
    letI : Nontrivial B := ⟨⟨0, 1, h01B⟩⟩
    obtain ⟨f, hf, hfx⟩ := hx
    have aux : ∀ d : ℕ, ∀ q : A[X], q.Monic → q.natDegree = d → aeval x q = 0 → False := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro q hq hdeg hroot
        by_cases hd0 : d = 0
        · have hqone : q = 1 := hq.natDegree_eq_zero.mp (hdeg.trans hd0)
          rw [hqone] at hroot
          simp at hroot
        · by_cases hd1 : d = 1
          · have hqeq : q = X + C (q.coeff 0) := hq.eq_X_add_C (hdeg.trans hd1)
            rw [hqeq] at hroot
            have hlinear : x + algebraMap A B (q.coeff 0) = 0 := by
              simpa only [map_add, aeval_X, aeval_C] using hroot
            have hxmem : x ∈ A := by
              have hxval : x = -(algebraMap A B (q.coeff 0)) := by linear_combination hlinear
              rw [hxval]
              exact A.neg_mem (q.coeff 0).property
            exact hxA hxmem
          · have hdpos : 0 < d := by omega
            have hqmonic : q.divX.Monic := by
              unfold Monic
              rw [leadingCoeff, coeff_divX, natDegree_divX_eq_natDegree_tsub_one,
                Nat.sub_add_cancel (by omega : 1 ≤ q.natDegree)]
              exact hq
            let y : B := aeval x q.divX
            have hEval : aeval x (X * q.divX + C (q.coeff 0)) = aeval x q :=
              congrArg (aeval x) (X_mul_divX_add q)
            have hEval' : x * aeval x q.divX + algebraMap A B (q.coeff 0) = aeval x q := by
              simpa only [map_add, map_mul, aeval_X, aeval_C] using hEval
            have hrel : x * y + algebraMap A B (q.coeff 0) = 0 := by
              calc
                x * y + algebraMap A B (q.coeff 0) = aeval x q := by simpa [y] using hEval'
                _ = 0 := hroot
            have hyMem : y ∈ A := by
              by_contra hy
              have hout := h x y hxA hy
              have hin : x * y ∈ A := by
                have heq : x * y = -(algebraMap A B (q.coeff 0)) := by linear_combination hrel
                rw [heq]
                exact A.neg_mem (q.coeff 0).property
              exact hout hin
            let a : A := ⟨y, hyMem⟩
            let q' : A[X] := q.divX - C a
            have hq'degpos : 0 < q.divX.natDegree := by
              rw [natDegree_divX_eq_natDegree_tsub_one]
              rw [hdeg]
              omega
            have hdegC : degree (C a) < degree q.divX :=
              degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hq'degpos)
            have hq'monic : q'.Monic := by
              change leadingCoeff (q.divX - C a) = 1
              rw [leadingCoeff_sub_of_degree_lt hdegC]
              exact hqmonic
            have hroot' : aeval x q' = 0 := by
              change aeval x (q.divX - C a) = 0
              simp only [map_sub, aeval_C]
              change aeval x q.divX - y = 0
              simp [y]
            have hq'deg : q'.natDegree < d := by
              change (q.divX - C a).natDegree < d
              rw [natDegree_sub_C, natDegree_divX_eq_natDegree_tsub_one, hdeg]
              omega
            exact ih q'.natDegree hq'deg q' hq'monic rfl hroot'
    exact aux f.natDegree f hf rfl hfx
  · haveI : Subsingleton A := not_nontrivial_iff_subsingleton.mp hA
    have h01 : (0 : B) = 1 := congrArg (fun a : A => (a : B)) (Subsingleton.elim 0 1)
    haveI : Subsingleton B := subsingleton_of_zero_eq_one h01
    have hxzero : x = 0 := Subsingleton.elim x 0
    have hxmem : x ∈ A := by
      rw [hxzero]
      exact A.zero_mem
    exact hxA hxmem

end AM_5_ex7
