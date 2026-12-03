/- @problem
id:          NT-0395
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, Lemma.3.1
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_Ch3_Lemma_3_1.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/395
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate.RationalPoints.Ch3

open WeierstrassCurve Filter Topology

def cubic (a b c : ℤ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := (a : ℚ)
  a₃ := 0
  a₄ := (b : ℚ)
  a₆ := (c : ℚ)

abbrev Point (a b c : ℤ) : Type := (cubic a b c).toAffine.Point

def H (x : ℚ) : ℕ := max x.num.natAbs x.den

def xCoord {a b c : ℤ} : Point a b c → ℚ
  | .zero => 0
  | .some x _ _ => x

noncomputable def smallh {a b c : ℤ} (P : Point a b c) : ℝ :=
  Real.log (H (xCoord P))

namespace Lemma_3_1

private theorem finite_rationals_height (κ : ℕ) : {x : ℚ | H x ≤ κ}.Finite := by
  classical
  let A : Finset ℤ := Finset.Icc (-(κ : ℤ)) (κ : ℤ)
  let B : Finset ℕ := Finset.Icc 1 κ
  let P : Finset (ℤ × ℕ) := A ×ˢ B
  let f : ℤ × ℕ → ℚ := fun p => (p.1 : ℚ) / p.2
  let S : Set ℚ := {x | H x ≤ κ}
  have hsub : S ⊆ (P.image f : Finset ℚ) := by
    intro x hx
    have hnum : x.num.natAbs ≤ κ := (Nat.le_max_left _ _).trans hx
    have hden : x.den ≤ κ := (Nat.le_max_right _ _).trans hx
    have hsq : x.num * x.num ≤ (κ : ℤ) * κ := by
      have hcast : x.num.natAbs ≤ Int.natAbs (κ : ℤ) := by simpa using hnum
      exact (Int.natAbs_le_iff_mul_self_le).mp hcast
    have hnumlo : -(κ : ℤ) ≤ x.num := by nlinarith
    have hnumhi : x.num ≤ (κ : ℤ) := by nlinarith
    have hdenpos : 1 ≤ x.den := x.den_pos
    have hp : (x.num, x.den) ∈ P := by
      simp only [P, Finset.mem_product, A, B, Finset.mem_Icc]
      exact ⟨⟨hnumlo, hnumhi⟩, ⟨hdenpos, hden⟩⟩
    refine Finset.mem_image.mpr ⟨(x.num, x.den), hp, ?_⟩
    simp only [f]
    exact Rat.num_div_den x
  exact (P.image f).finite_toSet.subset hsub

private def yCoord {a b c : ℤ} : Point a b c → Option ℚ
  | .zero => none
  | .some _ y _ => some y

/-- (P66, Lemma 3.1).  *Let `C` be a non-singular cubic curve with integer
coefficients, and let `h(P) = log H(x(P))` be the "small h" height of a rational
point.  For every real number `M`, the set `{P ∈ C(ℚ) : h(P) ≤ M}` is finite.* -/
theorem statement (a b c : ℤ) [(cubic a b c).IsElliptic] (M : ℝ) :
    {P : Point a b c | smallh P ≤ M}.Finite := by
  classical
  let S : Set (Point a b c) := {P | smallh P ≤ M}
  let K : ℕ := Nat.ceil (Real.exp M)
  have hxbound (x : ℚ) (hx : x ∈ xCoord '' S) : H x ≤ K := by
    rcases hx with ⟨P, hP, rfl⟩
    have hlog : Real.log (H (xCoord P)) ≤ M := by
      simpa [S, smallh] using hP
    have hHpos : 0 < (H (xCoord P) : ℝ) := by
      have hden : 1 ≤ (xCoord P).den := (xCoord P).den_pos
      have hH : 1 ≤ H (xCoord P) := hden.trans (Nat.le_max_right _ _)
      exact_mod_cast hH
    have hreal : (H (xCoord P) : ℝ) ≤ Real.exp M :=
      (Real.log_le_iff_le_exp hHpos).mp hlog
    have hceil : (Real.exp M) ≤ (K : ℝ) := by
      exact Nat.le_ceil (Real.exp M)
    exact_mod_cast hreal.trans hceil
  have hX : (xCoord '' S).Finite := by
    apply (finite_rationals_height K).subset
    intro x hx
    exact hxbound x hx
  have hrootfinite (x : ℚ) :
      {y : ℚ | Polynomial.IsRoot ((Polynomial.X : Polynomial ℚ) ^ 2 -
        Polynomial.C (x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x + (c : ℚ))) y}.Finite := by
    exact Polynomial.finite_setOf_isRoot
      (Polynomial.X_pow_sub_C_ne_zero (by norm_num) _)
  let T (x : ℚ) : Set (Option ℚ) :=
    {none} ∪ Option.some '' {y : ℚ | Polynomial.IsRoot
      ((Polynomial.X : Polynomial ℚ) ^ 2 -
        Polynomial.C (x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x + (c : ℚ))) y}
  have hTfinite (x : ℚ) : (T x).Finite := by
    apply Set.Finite.union
    · exact Set.finite_singleton none
    · exact (hrootfinite x).image Option.some
  have hmaps (x : ℚ) (hx : x ∈ xCoord '' S) :
      Set.MapsTo yCoord (S ∩ xCoord ⁻¹' {x}) (T x) := by
    intro P hP
    rcases hP with ⟨hPS, hPx⟩
    cases P with
    | zero =>
        simp [yCoord, T]
    | some x' y hp =>
        have hxx : x' = x := by simpa [xCoord] using hPx
        subst x'
        have heq := (WeierstrassCurve.Affine.equation_iff
          (W := (cubic a b c).toAffine) x y).mp hp.1
        simp [cubic] at heq
        have hyroot : Polynomial.IsRoot ((Polynomial.X : Polynomial ℚ) ^ 2 -
            Polynomial.C (x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x + (c : ℚ))) y := by
          rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_C]
          nlinarith [heq]
        exact Set.mem_union_right _ ⟨y, hyroot, rfl⟩
  have hinj (x : ℚ) : Set.InjOn yCoord (S ∩ xCoord ⁻¹' {x}) := by
    intro P hP Q hQ hy
    cases P <;> cases Q <;> simp_all [yCoord, xCoord]
  exact hX.of_finite_fibers xCoord fun x hx =>
    (hTfinite x).of_injOn (hmaps x hx) (hinj x)

end Lemma_3_1

end SilvermanTate.RationalPoints.Ch3
