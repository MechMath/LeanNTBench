/- @problem
id:          NT-0411
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, ST.2.1.OrderTwoThree
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_ST_2_1_OrderTwoThree.lean
status:      in-review
targets:     statement_a, statement_b, statement_c, statement_d
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/411
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_ST_2_1_OrderTwoThree



/- ═══════════════ [P37] Theorem 2.1 — points of order two and three on y² = x³ + ax² + bx + c ═══════════════ -/

namespace ST_2_1_OrderTwoThree

open scoped Classical
open WeierstrassCurve Polynomial

/-!
The nonsingular cubic `C : y² = f(x) = x³ + ax² + bx + c` over `ℂ`.

NOTE (per the source): parts (b) and (d) count COMPLEX points, so the whole item
is stated over `ℂ`. Nonsingularity is encoded literally as the book's
parenthetical definition: `f` does not have a double (complex) root, i.e.
`Squarefree f`.

FIDELITY: the group of points is Mathlib's `W.toAffine.Point` (affine nonsingular
points plus the point at infinity `O = 0`); "order" is `addOrderOf`; "points of
order dividing `m`" form the kernel of multiplication by `m`, encoded as the
additive subgroup `(zsmulAddGroupHom m).ker`.
-/

/-- The curve `y² = x³ + ax² + bx + c` as a Weierstrass curve over `ℂ`. -/
noncomputable def W (a b c : ℂ) : WeierstrassCurve ℂ := ⟨0, a, 0, b, c⟩

/-- The cubic `f(x) = x³ + ax² + bx + c`. -/
noncomputable def f (a b c : ℂ) : Polynomial ℂ :=
  X ^ 3 + C a * X ^ 2 + C b * X + C c

/-- The polynomial `ψ₃(x) = 3x⁴ + 4ax³ + 6bx² + 12cx + (4ac - b²)`. -/
noncomputable def ψ₃ (a b c : ℂ) : Polynomial ℂ :=
  3 * X ^ 4 + 4 * C a * X ^ 3 + 6 * C b * X ^ 2 + 12 * C c * X + C (4 * a * c - b ^ 2)

/-- The subgroup of points `P` of `C` with `m • P = O`, i.e. of order dividing `m`. -/
noncomputable def divisionPoints (a b c : ℂ) (m : ℤ) :
    AddSubgroup (W a b c).toAffine.Point :=
  (zsmulAddGroupHom m).ker

private theorem f_degree (a b c : ℂ) : (f a b c).natDegree = 3 := by
  unfold f
  compute_degree <;> norm_num

private theorem simple_root (a b c : ℂ) (hns : Squarefree (f a b c))
    (x : ℂ) (hx : (f a b c).eval x = 0) : 3*x^2+2*a*x+b ≠ 0 := by
  have hs : (f a b c).Separable := PerfectField.separable_iff_squarefree.mpr hns
  have hh := hs.eval₂_derivative_ne_zero (RingHom.id ℂ) (by simpa using hx)
  simpa [f, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_pow, mul_assoc, mul_left_comm] using hh

private theorem root_point (a b c : ℂ) (hns : Squarefree (f a b c))
    (x y : ℂ) (hxy : y^2 = (f a b c).eval x) : (W a b c).toAffine.Nonsingular x y := by
  rw [Affine.nonsingular_iff']
  constructor
  · simpa [Affine.equation_iff, W, WeierstrassCurve.toAffine, f] using hxy
  · by_cases hy : y = 0
    · left
      have hx : (f a b c).eval x = 0 := by rw [hy] at hxy; simpa using hxy.symm
      simp only [W, WeierstrassCurve.toAffine, zero_mul, zero_sub]
      change -(3*x^2+2*a*x+b) ≠ 0
      exact neg_ne_zero.mpr (simple_root a b c hns x hx)
    · right
      simpa [W, WeierstrassCurve.toAffine] using mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hy

private theorem elementary_rank_two (p : ℕ) [Fact p.Prime]
    (A : Type*) [AddCommGroup A] (hcard : Nat.card A = p^2)
    (hexp : ∀ x : A, p • x = 0) : Nonempty (A ≃+ ZMod p × ZMod p) := by
  classical
  letI : Finite A := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  letI := Fintype.ofFinite A
  letI modA : Module (ZMod p) A := AddCommGroup.zmodModule hexp
  letI finA : Module.Finite (ZMod p) A := Module.Finite.of_finite
  have hh : p ^ Module.finrank (ZMod p) A = p^2 := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card] at hcard
    exact hcard
  have hd : Module.finrank (ZMod p) A = 2 :=
    Nat.pow_right_injective (Fact.out : p.Prime).two_le hh
  letI freeA : Module.Free (ZMod p) A := Module.Free.of_divisionRing (ZMod p) A
  let bas : Module.Basis (Fin 2) (ZMod p) A :=
    (@Module.finBasis (ZMod p) A (inferInstance) (inferInstance)
      (inferInstance : AddCommMonoid A) modA freeA finA).reindex (finCongr hd)
  exact ⟨(bas.equivFun.trans (LinearEquiv.finTwoArrow (ZMod p) (ZMod p))).toAddEquiv⟩

/-- [P37] Theorem 2.1(a): a point `P = (x, y) ≠ O` on `C` has order two if and
only if `y = 0`. -/
theorem statement_a (a b c : ℂ) (hns : Squarefree (f a b c)) (x y : ℂ)
    (h : (W a b c).toAffine.Nonsingular x y) :
    addOrderOf (Affine.Point.some x y h) = 2 ↔ y = 0 := by
  have hP : Affine.Point.some x y h ≠ 0 := Affine.Point.some_ne_zero h
  rw [addOrderOf_eq_prime_iff, and_iff_left hP, two_nsmul, add_eq_zero_iff_eq_neg]
  simp only [
    Affine.Point.neg_some, Affine.Point.some.injEq, true_and]
  simp only [Affine.negY, W, WeierstrassCurve.toAffine, zero_mul, sub_zero]
  constructor
  · intro hy; linear_combination (1 / 2 : ℂ) * hy
  · intro hy; rw [hy]; simp


/-- [P37] Theorem 2.1(b): `C` has exactly four points of order dividing two, and
these four points form a group that is a product of two cyclic groups of order two. -/
theorem statement_b (a b c : ℂ) (hns : Squarefree (f a b c)) :
    Nat.card (divisionPoints a b c 2) = 4 ∧
      Nonempty (divisionPoints a b c 2 ≃+ ZMod 2 × ZMod 2) := by
  classical
  have hf0 : f a b c ≠ 0 := by
    intro hh
    have := f_degree a b c
    rw [hh, Polynomial.natDegree_zero] at this
    contradiction
  have hr (x : ℂ) : x ∈ (f a b c).rootSet ℂ ↔ (f a b c).eval x = 0 := by
    simpa using (Polynomial.mem_rootSet_of_ne (S := ℂ) (a := x) hf0)
  let g : Option ((f a b c).rootSet ℂ) → divisionPoints a b c 2
    | none => ⟨0, by simp [divisionPoints]⟩
    | some x =>
      let hx := root_point a b c hns x.1 0 (by simpa using ((hr x.1).mp x.2).symm)
      ⟨Affine.Point.some x.1 0 hx, by
        change (2 : ℤ) • Affine.Point.some x.1 0 hx = 0
        have ho := (statement_a a b c hns x.1 0 hx).mpr rfl
        have hh := addOrderOf_nsmul_eq_zero (Affine.Point.some x.1 0 hx)
        rw [ho] at hh
        exact_mod_cast hh⟩
  have hgi : Function.Injective g := by
    intro z w he
    have hh := congrArg Subtype.val he
    cases z with
    | none => cases w <;> simp_all [g, Affine.Point.zero_def]
    | some z =>
      cases w with
      | none => simp_all [g, Affine.Point.zero_def]
      | some w =>
        simp only [g, Affine.Point.some.injEq] at hh
        exact congrArg some (Subtype.ext hh.1)
  have hgs : Function.Surjective g := by
    rintro ⟨P, hP⟩
    cases P with
    | zero => exact ⟨none, rfl⟩
    | some x y h =>
      have hz : (2 : ℕ) • Affine.Point.some x y h = 0 := by exact_mod_cast hP
      have ho : addOrderOf (Affine.Point.some x y h) = 2 :=
        addOrderOf_eq_prime hz (Affine.Point.some_ne_zero h)
      have hy := (statement_a a b c hns x y h).mp ho
      subst y
      have hx : (f a b c).eval x = 0 := by
        have hh := h.1
        rw [Affine.equation_iff] at hh
        simpa [W, WeierstrassCurve.toAffine, f] using hh.symm
      exact ⟨some ⟨x, (hr x).mpr hx⟩, rfl⟩
  have hc : Nat.card (divisionPoints a b c 2) = 4 := by
    rw [← Nat.card_congr (Equiv.ofBijective g ⟨hgi,hgs⟩), Nat.card_eq_fintype_card,
      Fintype.card_option,
      Polynomial.card_rootSet_eq_natDegree (PerfectField.separable_iff_squarefree.mpr hns)
        (IsAlgClosed.splits _), f_degree]
  refine ⟨hc, elementary_rank_two 2 (divisionPoints a b c 2) (by simpa using hc) ?_⟩
  intro P
  apply Subtype.ext
  have hh := P.2
  change (2 : ℤ) • (P : (W a b c).toAffine.Point) = 0 at hh
  exact_mod_cast hh


/-- [P37] Theorem 2.1(c): a point `P = (x, y) ≠ O` on `C` has order three if and
only if `x` is a root of `ψ₃(x) = 3x⁴ + 4ax³ + 6bx² + 12cx + 4ac - b²`. -/
theorem statement_c (a b c : ℂ) (hns : Squarefree (f a b c)) (x y : ℂ)
    (h : (W a b c).toAffine.Nonsingular x y) :
    addOrderOf (Affine.Point.some x y h) = 3 ↔ (ψ₃ a b c).IsRoot x := by
  classical
  have hP : Affine.Point.some x y h ≠ 0 := Affine.Point.some_ne_zero h
  have heq : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x + c := by
    simpa [Affine.equation_iff, W, WeierstrassCurve.toAffine] using h.1
  have hpsi : (ψ₃ a b c).IsRoot x ↔
      3*x^4 + 4*a*x^3 + 6*b*x^2 + 12*c*x + (4*a*c-b^2) = 0 := by
    simp [Polynomial.IsRoot, ψ₃]
  rw [hpsi]
  by_cases hy : y = 0
  · have horder : addOrderOf (Affine.Point.some x y h) = 2 :=
      (statement_a a b c hns x y h).mpr hy
    rw [horder]
    simp only [show (2 : ℕ) ≠ 3 by decide, false_iff]
    have hn : 3*x^2+2*a*x+b ≠ 0 := by
      have hn := (Affine.nonsingular_iff' _ _).mp h
      simp only [W, WeierstrassCurve.toAffine, zero_mul, hy, mul_zero,
        add_zero, ne_eq, not_true_eq_false, or_false, zero_sub, neg_ne_zero] at hn
      exact hn.2
    intro hz
    have hh : (3*x^2+2*a*x+b)^2 = 0 := by
      rw [hy] at heq
      linear_combination -hz - (12*x+4*a)*heq
    exact hn (eq_zero_of_pow_eq_zero hh)
  · have hy' : y ≠ (W a b c).toAffine.negY x y := by
      simp only [Affine.negY, W, WeierstrassCurve.toAffine, zero_mul, sub_zero]
      intro hy'; apply hy; linear_combination (1 / 2 : ℂ) * hy'
    rw [addOrderOf_eq_prime_iff, and_iff_left hP]
    have hthree : (3 : ℕ) • Affine.Point.some x y h = 0 ↔
        Affine.Point.some x y h + Affine.Point.some x y h = -Affine.Point.some x y h := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, one_nsmul, two_nsmul,
        add_eq_zero_iff_eq_neg]
    rw [hthree, Affine.Point.add_self_of_Y_ne hy', Affine.Point.neg_some,
      Affine.Point.some.injEq]
    have hs : (W a b c).toAffine.slope x x y y =
        (3*x^2+2*a*x+b)/(2*y) := by
      rw [Affine.slope, if_pos rfl, if_neg hy']
      simp only [W, WeierstrassCurve.toAffine, Affine.negY, zero_mul, sub_zero]
      congr 1; ring
    dsimp only [W, WeierstrassCurve.toAffine] at hs
    simp only [Affine.addY, Affine.negAddY, Affine.negY, W,
      WeierstrassCurve.toAffine, zero_mul, sub_zero]
    constructor
    · rintro ⟨hx, _⟩
      simp only [Affine.addX, hs, zero_mul, add_zero] at hx
      field_simp [hy] at hx
      linear_combination -hx - (12*x+4*a)*heq
    · intro hz
      have hx : (W a b c).toAffine.addX x x ((W a b c).toAffine.slope x x y y) = x := by
        simp only [Affine.addX, hs, W, WeierstrassCurve.toAffine, zero_mul, add_zero]
        field_simp [hy]
        linear_combination -hz - (12*x+4*a)*heq
      dsimp only [W, WeierstrassCurve.toAffine] at hx
      exact ⟨hx, by rw [hx]; ring⟩


private theorem psi_degree (a b c : ℂ) : (ψ₃ a b c).natDegree = 4 := by
  unfold ψ₃
  compute_degree <;> norm_num

private theorem psi_root_f_ne (a b c : ℂ) (hns : Squarefree (f a b c))
    (x : ℂ) (hx : (ψ₃ a b c).eval x = 0) : (f a b c).eval x ≠ 0 := by
  intro hf
  have hn := simple_root a b c hns x hf
  simp only [ψ₃, f, eval_add, eval_mul, eval_pow, eval_X, eval_C,
    eval_ofNat] at hx hf
  have hh : (3*x^2+2*a*x+b)^2 = 0 := by
    linear_combination -hx + (12*x+4*a)*hf
  exact hn (eq_zero_of_pow_eq_zero hh)

private theorem psi_separable (a b c : ℂ) (hns : Squarefree (f a b c)) :
    (ψ₃ a b c).Separable := by
  rw [Polynomial.separable_def]
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ
    (ψ₃ a b c) (ψ₃ a b c).derivative).mpr
  intro x
  by_cases hx : (ψ₃ a b c).eval x = 0
  · right
    have hn := mul_ne_zero (by norm_num : (12 : ℂ) ≠ 0) (psi_root_f_ne a b c hns x hx)
    convert hn using 1
    simp [ψ₃, f, Polynomial.derivative_pow]
    ring
  · left; simpa using hx

private theorem square_roots_card (z : ℂ) (hz : z ≠ 0) :
    Fintype.card ((X^2-C z : Polynomial ℂ).rootSet ℂ) = 2 := by
  rw [Polynomial.card_rootSet_eq_natDegree
    (Polynomial.separable_X_pow_sub_C z (by norm_num) hz) (IsAlgClosed.splits _)]
  exact Polynomial.natDegree_X_pow_sub_C

/-- [P37] Theorem 2.1(d): `C` has exactly nine points of order dividing three, and
these nine points form a group that is a product of two cyclic groups of order three. -/
theorem statement_d (a b c : ℂ) (hns : Squarefree (f a b c)) :
    Nat.card (divisionPoints a b c 3) = 9 ∧
      Nonempty (divisionPoints a b c 3 ≃+ ZMod 3 × ZMod 3) := by
  classical
  have hp0 : ψ₃ a b c ≠ 0 := by
    intro hh
    have := psi_degree a b c
    rw [hh, Polynomial.natDegree_zero] at this
    contradiction
  have hrx (x : ℂ) : x ∈ (ψ₃ a b c).rootSet ℂ ↔ (ψ₃ a b c).eval x = 0 := by
    simpa using (Polynomial.mem_rootSet_of_ne (S := ℂ) (a := x) hp0)
  have hry (x y : ℂ) : y ∈ (X^2-C ((f a b c).eval x) : Polynomial ℂ).rootSet ℂ ↔
      y^2 = (f a b c).eval x := by
    rw [Polynomial.Monic.mem_rootSet (Polynomial.monic_X_pow_sub_C _ (by decide))]
    simp [sub_eq_zero]
  let R := (ψ₃ a b c).rootSet ℂ
  let S (x : R) := (X^2-C ((f a b c).eval x.1) : Polynomial ℂ).rootSet ℂ
  let g : Option ((x : R) × S x) → divisionPoints a b c 3
    | none => ⟨0, by simp [divisionPoints]⟩
    | some xy =>
      let hx := root_point a b c hns xy.1.1 xy.2.1 ((hry _ _).mp xy.2.2)
      ⟨Affine.Point.some xy.1.1 xy.2.1 hx, by
        change (3 : ℤ) • Affine.Point.some xy.1.1 xy.2.1 hx = 0
        have ho := (statement_c a b c hns xy.1.1 xy.2.1 hx).mpr ((hrx _).mp xy.1.2)
        have hh := addOrderOf_nsmul_eq_zero (Affine.Point.some xy.1.1 xy.2.1 hx)
        rw [ho] at hh
        exact_mod_cast hh⟩
  have hgi : Function.Injective g := by
    intro z w he
    have hh := congrArg Subtype.val he
    cases z with
    | none => cases w <;> simp_all [g, Affine.Point.zero_def]
    | some z =>
      cases w with
      | none => simp_all [g, Affine.Point.zero_def]
      | some w =>
        rcases z with ⟨x,y⟩
        rcases w with ⟨x',y'⟩
        simp only [g, Affine.Point.some.injEq] at hh
        have hxx : x = x' := Subtype.ext hh.1
        subst x'
        exact congrArg some (Sigma.ext rfl (heq_of_eq (Subtype.ext hh.2)))
  have hgs : Function.Surjective g := by
    rintro ⟨P, hP⟩
    cases P with
    | zero => exact ⟨none, rfl⟩
    | some x y h =>
      have hz : (3 : ℕ) • Affine.Point.some x y h = 0 := by exact_mod_cast hP
      have ho : addOrderOf (Affine.Point.some x y h) = 3 :=
        addOrderOf_eq_prime hz (Affine.Point.some_ne_zero h)
      have hx := (statement_c a b c hns x y h).mp ho
      have hy : y^2 = (f a b c).eval x := by
        simpa [Affine.equation_iff, W, WeierstrassCurve.toAffine, f] using h.1
      exact ⟨some ⟨⟨x, (hrx x).mpr hx⟩, ⟨y, (hry x y).mpr hy⟩⟩, rfl⟩
  have hc : Nat.card (divisionPoints a b c 3) = 9 := by
    rw [← Nat.card_congr (Equiv.ofBijective g ⟨hgi,hgs⟩), Nat.card_eq_fintype_card,
      Fintype.card_option, Fintype.card_sigma]
    have hs (x : R) : Fintype.card (S x) = 2 :=
      square_roots_card _ (psi_root_f_ne a b c hns x.1 ((hrx _).mp x.2))
    simp only [hs, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hr : Fintype.card R = 4 := by
      rw [Polynomial.card_rootSet_eq_natDegree (psi_separable a b c hns)
        (IsAlgClosed.splits _), psi_degree]
    rw [hr]
  refine ⟨hc, elementary_rank_two 3 (divisionPoints a b c 3) (by simpa using hc) ?_⟩
  intro P
  apply Subtype.ext
  have hh := P.2
  change (3 : ℤ) • (P : (W a b c).toAffine.Point) = 0 at hh
  exact_mod_cast hh


end ST_2_1_OrderTwoThree

end SilvermanTate_ST_2_1_OrderTwoThree
