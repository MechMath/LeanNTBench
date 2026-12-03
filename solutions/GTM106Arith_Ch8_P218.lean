/- @problem
id:          NT-0176
book:        GTM106_Arith
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. 3/5/7/8, P218
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/GTM106Arith_Ch8_P218.lean
status:      staging
targets:     thm_3_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/186
upstream:
reviewed_by:
defects:
-/
import Mathlib

set_option maxErrors 800

namespace GTM106.NumberTheoryBenchmark.Ch8

open scoped Classical
open scoped Pointwise
open WeierstrassCurve NumberField

/-! ## §VIII.3 The Descent Procedure -/

/-- (P218, Theorem 3.1, **Descent Theorem**).  *Let `A` be an abelian group with a
(height) function `h : A → ℝ` such that:*
(i)  *for each `Q ∈ A` there is a constant `C₁` (depending on `A` and `Q`) with
     `h(P+Q) ≤ 2 h(P) + C₁` for all `P ∈ A`;*
(ii) *there are an integer `m ≥ 2` and a constant `C₂` (depending on `A`) with
     `h(mP) ≥ m² h(P) − C₂` for all `P ∈ A`;*
(iii)*for every constant `C₃` the set `{P ∈ A : h(P) ≤ C₃}` is finite.*
*Suppose further that for the integer `m` in (ii) the quotient group `A/mA` is
finite.  Then `A` is finitely generated.* -/
theorem thm_3_1
    {A : Type*} [AddCommGroup A] (h : A → ℝ) {m : ℤ} (hm : 2 ≤ m)
    (h_i : ∀ Q : A, ∃ C₁ : ℝ, ∀ P : A, h (P + Q) ≤ 2 * h P + C₁)
    (h_ii : ∃ C₂ : ℝ, ∀ P : A, h (m • P) ≥ (m : ℝ) ^ 2 * h P - C₂)
    (h_iii : ∀ C₃ : ℝ, {P : A | h P ≤ C₃}.Finite)
    (hAmA : Finite (A ⧸ (zsmulAddGroupHom (α := A) m).range)) :
    AddGroup.FG A := by
  classical
  let f : A →+ A := zsmulAddGroupHom m
  let q : A →+ A ⧸ f.range := QuotientAddGroup.mk' f.range
  let qi : A ⧸ f.range → A := Function.surjInv (QuotientAddGroup.mk'_surjective f.range)
  let s : Set A := Set.range qi
  let c : A → ℝ := fun g => Classical.choose (h_i (-g))
  have hc (g x : A) : h x ≤ 2 * h (g + x) + c g := by
    have hh := Classical.choose_spec (h_i (-g)) (g + x)
    have hh' : h ((g + x) + -g) ≤ 2 * h (g + x) + c g := by
      simpa [c] using hh
    simpa [add_assoc] using hh'
  have hs : s.Finite := by
    letI : Finite (A ⧸ f.range) := by simpa [f] using hAmA
    exact Set.finite_range qi
  obtain ⟨g, hg, hmax⟩ := s.exists_max_image c hs (Set.range_nonempty qi)
  have hcover : s + (f.range : Set A) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    apply Set.mem_add.mpr
    refine ⟨qi (q x), ⟨q x, rfl⟩, x - qi (q x), ?_, ?_⟩
    · have heq : q (qi (q x)) = q x := Function.surjInv_eq
        (QuotientAddGroup.mk'_surjective f.range) (q x)
      have hdiff : qi (q x) - x ∈ f.range :=
        (QuotientAddGroup.eq_iff_sub_mem).mp heq
      have hmem : x - qi (q x) ∈ f.range := by
        have := f.range.neg_mem hdiff
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
      exact hmem
    · abel
  rcases h_ii with ⟨C₂, h₂⟩
  let C := max C₂ (c g)
  have hC₂ : C₂ ≤ C := le_max_left _ _
  have hCg : c g ≤ C := le_max_right _ _
  letI : Northcott h := ⟨h_iii⟩
  refine AddGroup.fg_of_descent
      (f := f) (s := s) (h := h) (a := 2) (b := (m : ℝ) ^ 2) (c := C)
      (hf := ?_) (ha := by norm_num) (H₀ := ?_) (hs := hs) (H₁ := hcover)
      (H₂ := ?_) (H₃ := ?_)
  · intro U y hy
    rcases AddSubgroup.mem_map.mp hy with ⟨x, hx, rfl⟩
    simpa [f] using U.zsmul_mem hx m
  · have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  · intro r hr x
    calc
      h x ≤ 2 * h (r + x) + c r := hc r x
      _ ≤ 2 * h (r + x) + c g := by linarith [hmax r hr]
      _ ≤ 2 * h (r + x) + C := by linarith
  · intro x
    calc
      (m : ℝ) ^ 2 * h x - C ≤ (m : ℝ) ^ 2 * h x - C₂ := by linarith
      _ ≤ h (f x) := by simpa [f] using h₂ x

end GTM106.NumberTheoryBenchmark.Ch8
