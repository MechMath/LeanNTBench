/- @problem
id:          NT-0179
book:        GTM106_Arith
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. 3/5/7/8, P138a
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/GTM106Arith_Ch5_P138a.lean
status:      in-review
targets:     thm_1_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/189
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace GTM106Arith_Ch5_P138a


set_option maxErrors 800

/-!
Proof support for Hasse's theorem.  The degree-sequence interface below follows Manin's
 elementary proof.  Its statement is adapted from `ManinSequence.lean` by Adam Kiezun,
 Muse Spark 1.3, @toskua, Avocado, and Codex (Apache-2.0), at
 https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/AlgebraicGeometry/EllipticCurve/ManinSequence.lean .
The arithmetic proof here is self-contained.
-/

/-- The integer-valued degree sequence used in Manin's elementary proof of the Hasse bound. -/
structure ManinDegreeData (q N : ℕ) where
  d : ℤ → ℕ
  zero : d 0 = q
  negOne : d (-1) = N
  recurrence : ∀ n, d (n - 1) + d (n + 1) = 2 * d n + 2
  noAdjacentZeros : ∀ n, d n = 0 → d (n + 1) = 0 → False

namespace ManinDegreeData

variable {q N : ℕ}

/-- A monic integer quadratic which is nonnegative at every integer and has no adjacent integer
zeros has nonpositive discriminant.  Splitting according to the parity of its middle coefficient
avoids any appeal to real roots. -/
lemma sq_le_four_mul_of_nonneg_of_noAdjacentZeros {q a : ℤ}
    (hnonneg : ∀ n : ℤ, 0 ≤ n ^ 2 + a * n + q)
    (hadj : ∀ n : ℤ, n ^ 2 + a * n + q = 0 →
      (n + 1) ^ 2 + a * (n + 1) + q = 0 → False) :
    a ^ 2 ≤ 4 * q := by
  rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · nlinarith [hnonneg (-k)]
  · by_cases hq : q = k * (k + 1)
    · exact (hadj (-k - 1) (by nlinarith [hq]) (by nlinarith [hq])).elim
    · have hne : (-k) ^ 2 + (2 * k + 1) * (-k) + q ≠ 0 := by
        intro hzero
        apply hq
        nlinarith [hzero]
      have hpos : 0 < (-k) ^ 2 + (2 * k + 1) * (-k) + q :=
        lt_of_le_of_ne (hnonneg (-k)) (Ne.symm hne)
      nlinarith [hpos]

/-- The degree sequence is the quadratic polynomial with constant term `q` and linear coefficient
`q + 1 - N`. -/
lemma d_eq_quadratic (D : ManinDegreeData q N) (n : ℤ) :
    (D.d n : ℤ) = n ^ 2 + ((q : ℤ) + 1 - (N : ℤ)) * n + (q : ℤ) := by
  let a : ℤ := (q : ℤ) + 1 - (N : ℤ)
  let P : ℤ → Prop := fun n => (D.d n : ℤ) = n ^ 2 + a * n + (q : ℤ)
  have hrec (n : ℤ) :
      (D.d (n - 1) : ℤ) + (D.d (n + 1) : ℤ) = 2 * (D.d n : ℤ) + 2 := by
    exact_mod_cast D.recurrence n
  have hzero : (D.d 0 : ℤ) = (q : ℤ) := by exact_mod_cast D.zero
  have hnegOne : (D.d (-1) : ℤ) = (N : ℤ) := by exact_mod_cast D.negOne
  have hPzero : P 0 := by
    simp only [P]
    rw [hzero]
    ring
  have hPnegOne : P (-1) := by
    simp only [P]
    rw [hnegOne]
    dsimp [a]
    ring
  have hpair : ∀ n : ℤ, P n ∧ P (n - 1) := by
    intro n
    induction n using Int.induction_on with
    | zero => simpa using And.intro hPzero hPnegOne
    | succ n ih =>
        refine ⟨?_, ?_⟩
        · dsimp [P] at ih ⊢
          have hr := hrec (n : ℤ)
          push_cast at hr ⊢
          nlinarith [ih.1, ih.2]
        · simpa using ih.1
    | pred n ih =>
        refine ⟨?_, ?_⟩
        · simpa using ih.2
        · dsimp [P] at ih ⊢
          have hr :
              (D.d (-(n : ℤ) - 1 - 1) : ℤ) + (D.d (-(n : ℤ)) : ℤ) =
                2 * (D.d (-(n : ℤ) - 1) : ℤ) + 2 := by
            convert hrec (-(n : ℤ) - 1) using 1 <;> ring
          push_cast at hr ⊢
          nlinarith [ih.1, ih.2]
  exact (hpair n).1

/-- Manin's arithmetic step: the two initial values and the recurrence imply the squared Hasse
bound. -/
lemma hasse_bound (D : ManinDegreeData q N) :
    ((q : ℤ) + 1 - (N : ℤ)) ^ 2 ≤ 4 * (q : ℤ) := by
  let a : ℤ := (q : ℤ) + 1 - (N : ℤ)
  have hnonneg (n : ℤ) : 0 ≤ n ^ 2 + a * n + (q : ℤ) := by
    exact (Int.natCast_nonneg (D.d n)).trans_eq (D.d_eq_quadratic n)
  have hadj (n : ℤ) (hn : n ^ 2 + a * n + (q : ℤ) = 0)
      (hn1 : (n + 1) ^ 2 + a * (n + 1) + (q : ℤ) = 0) : False := by
    apply D.noAdjacentZeros n
    · exact_mod_cast (D.d_eq_quadratic n).trans hn
    · exact_mod_cast (D.d_eq_quadratic (n + 1)).trans hn1
  exact sq_le_four_mul_of_nonneg_of_noAdjacentZeros hnonneg hadj

end ManinDegreeData

namespace GTM106.NumberTheoryBenchmark.Ch5

open scoped Classical
open WeierstrassCurve PowerSeries

/-! ## V.1  Number of Rational Points -/

end GTM106.NumberTheoryBenchmark.Ch5

end GTM106Arith_Ch5_P138a

namespace MathlibExt.AlgebraicGeometry.EllipticCurve

abbrev ManinDegreeData (q N : ℕ) := GTM106Arith_Ch5_P138a.ManinDegreeData q N

namespace ManinDegreeData

/-- Build degree data from a nonnegative quadratic formula with no adjacent integer zeros. -/
def ofQuadratic (q N : ℕ) (a : ℤ) (ha : a = (q : ℤ) + 1 - (N : ℤ))
    (hnonneg : ∀ n, 0 ≤ n ^ 2 + a * n + q)
    (hnoAdjacent : ∀ n, n ^ 2 + a * n + q = 0 →
      (n + 1) ^ 2 + a * (n + 1) + q = 0 → False) : ManinDegreeData q N where
  d n := (n ^ 2 + a * n + q).toNat
  zero := by simp
  negOne := by
    have h := hnonneg (-1)
    apply Int.ofNat_injective
    change (((-1 : ℤ) ^ 2 + a * (-1) + q).toNat : ℤ) = (N : ℤ)
    rw [Int.toNat_of_nonneg h]
    simp [ha]
    ring
  recurrence n := by
    have hm := hnonneg (n - 1)
    have hn := hnonneg n
    have hp := hnonneg (n + 1)
    apply Int.ofNat_injective
    change ((((n - 1) ^ 2 + a * (n - 1) + q).toNat : ℕ) : ℤ) +
        (((n + 1) ^ 2 + a * (n + 1) + q).toNat : ℕ) =
      2 * (((n ^ 2 + a * n + q).toNat : ℕ) : ℤ) + 2
    rw [Int.toNat_of_nonneg hm, Int.toNat_of_nonneg hn, Int.toNat_of_nonneg hp]
    ring
  noAdjacentZeros n hn hn1 := by
    apply hnoAdjacent n
    · exact le_antisymm (Int.toNat_eq_zero.mp hn) (hnonneg n)
    · exact le_antisymm (Int.toNat_eq_zero.mp hn1) (hnonneg (n + 1))

lemma hasse_bound {q N : ℕ} (D : ManinDegreeData q N) :
    ((q : ℤ) + 1 - (N : ℤ)) ^ 2 ≤ 4 * (q : ℤ) :=
  GTM106Arith_Ch5_P138a.ManinDegreeData.hasse_bound D

end ManinDegreeData
end MathlibExt.AlgebraicGeometry.EllipticCurve

/- ===== BEGIN adapted source: sympy/polys/agca/elliptic_curve/point_count.lean ===== -/

/-!
# Point counts of elliptic curves over finite fields

This file defines the Frobenius trace of an elliptic curve over a finite field through its rational
point count. It also supplies a finiteness instance for the canonical affine point type.
-/

open Polynomial

namespace WeierstrassCurve.Affine

universe u

variable {R : Type u} [CommRing R] (W : Affine R)

namespace Point

/-- The nonsingular points of a Weierstrass curve over a finite commutative ring form a finite
type. The point at infinity is included. -/
instance instFinitePoint [Finite R] : Finite W.Point := by
  let _ : Finite (WithZero {xy : Prod R R // W.Nonsingular xy.1 xy.2}) :=
    inferInstanceAs (Finite (Option {xy : Prod R R // W.Nonsingular xy.1 xy.2}))
  exact Finite.of_injective W.nonsingularPointEquiv W.nonsingularPointEquiv.injective

end Point

variable {F : Type u} [Field F]

/-- The Frobenius trace of an elliptic curve over a finite field, defined by
`a_q(E) = q + 1 - #E(𝔽_q)`. The point at infinity belongs to `W.Point`. -/
noncomputable def frobeniusTrace (W : Affine F) [Finite F] : ℤ :=
  (Nat.card F : ℤ) + 1 - (Nat.card W.Point : ℤ)

variable (W : Affine F)

theorem frobeniusTrace_eq [Finite F] :
    W.frobeniusTrace = (Nat.card F : ℤ) + 1 - (Nat.card W.Point : ℤ) :=
  rfl

/-- The rational-point count is one plus the number of affine solutions to the Weierstrass
equation; the extra point is the point at infinity. -/
theorem natCard_point_eq_natCard_affineSolutions_add_one [Finite F] [W.IsElliptic] :
    Nat.card W.Point = Nat.card {xy : Prod F F // W.Equation xy.1 xy.2} + 1 := by
  calc
    Nat.card W.Point =
        Nat.card (WithZero {xy : Prod F F // W.Equation xy.1 xy.2}) :=
      Nat.card_congr W.pointEquiv
    _ = Nat.card {xy : Prod F F // W.Equation xy.1 xy.2} + 1 := by
      change Nat.card (Option {xy : Prod F F // W.Equation xy.1 xy.2}) = _
      exact Finite.card_option

private noncomputable def nt0179_point_count_equationPolynomial (x : F) : F[X] :=
  X ^ 2 + C (W.a₁ * x + W.a₃) * X -
    C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)

private lemma nt0179_point_count_equationPolynomial_ne_zero (x : F) : nt0179_point_count_equationPolynomial W x ≠ 0 := by
  apply Polynomial.Monic.ne_zero
  unfold nt0179_point_count_equationPolynomial
  monicity <;> norm_num

private lemma nt0179_point_count_equationPolynomial_natDegree (x : F) :
    (nt0179_point_count_equationPolynomial W x).natDegree = 2 := by
  unfold nt0179_point_count_equationPolynomial
  compute_degree <;> norm_num

private lemma nt0179_point_count_equation_iff_eval_equationPolynomial (x y : F) :
    W.Equation x y ↔ (nt0179_point_count_equationPolynomial W x).eval y = 0 := by
  rw [equation_iff]
  simp only [nt0179_point_count_equationPolynomial, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C]
  constructor <;> intro h <;> linear_combination h

private lemma nt0179_point_count_equationFiber_natCard_le_two [Finite F] (x : F) :
    Nat.card {y : F // W.Equation x y} ≤ 2 := by
  rw [show Nat.card {y : F // W.Equation x y} =
      Set.ncard {y : F | W.Equation x y} from rfl]
  rw [show {y : F | W.Equation x y} = (nt0179_point_count_equationPolynomial W x).rootSet F by
    ext y
    rw [Polynomial.mem_rootSet, and_iff_right (nt0179_point_count_equationPolynomial_ne_zero W x)]
    simpa [aeval_def] using nt0179_point_count_equation_iff_eval_equationPolynomial W x y]
  calc
    ((nt0179_point_count_equationPolynomial W x).rootSet F).ncard ≤
        (nt0179_point_count_equationPolynomial W x).natDegree :=
      Polynomial.ncard_rootSet_le _ _
    _ = 2 := nt0179_point_count_equationPolynomial_natDegree W x

private def nt0179_point_count_affineSolutionsEquivSigma :
    {xy : Prod F F // W.Equation xy.1 xy.2} ≃ Σ x : F, {y : F // W.Equation x y} where
  toFun xy := ⟨xy.1.1, xy.1.2, xy.2⟩
  invFun xy := ⟨(xy.1, xy.2.1), xy.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A Weierstrass equation over a finite field has at most two affine points over each
`x`-coordinate, plus the point at infinity. -/
theorem natCard_point_le_two_mul_natCard_add_one [Finite F] :
    Nat.card W.Point ≤ 2 * Nat.card F + 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  let encode : W.Point → Option {xy : Prod F F // W.Equation xy.1 xy.2}
    | .zero => none
    | .some x y h => some ⟨(x, y), h.1⟩
  have hinj : Function.Injective encode := by
    intro P Q h
    cases P <;> cases Q <;> simp_all [encode]
  calc
    Nat.card W.Point ≤ Nat.card (Option {xy : Prod F F // W.Equation xy.1 xy.2}) :=
      Nat.card_le_card_of_injective encode hinj
    _ = Nat.card {xy : Prod F F // W.Equation xy.1 xy.2} + 1 :=
      Finite.card_option
    _ =
        (∑ x : F, Nat.card {y : F // W.Equation x y}) + 1 := by
      rw [Nat.card_congr (nt0179_point_count_affineSolutionsEquivSigma W), Nat.card_sigma]
    _ ≤ (∑ _x : F, 2) + 1 := by
      gcongr with x
      exact nt0179_point_count_equationFiber_natCard_le_two W x
    _ = 2 * Nat.card F + 1 := by simp [Nat.card_eq_fintype_card, mul_comm]

/-- The point-count formula rearranged as `#E(𝔽_q) = q + 1 - a_q(E)`. -/
theorem natCard_point_eq_natCard_add_one_sub_frobeniusTrace [Finite F] :
    (Nat.card W.Point : ℤ) = (Nat.card F : ℤ) + 1 - W.frobeniusTrace := by
  rw [frobeniusTrace]
  ring

/-- The point count and Frobenius trace sum to `q + 1`. -/
theorem natCard_point_add_frobeniusTrace_eq [Finite F] :
    (Nat.card W.Point : ℤ) + W.frobeniusTrace = (Nat.card F : ℤ) + 1 := by
  rw [frobeniusTrace]
  ring

end WeierstrassCurve.Affine

/- ===== END adapted source: sympy/polys/agca/elliptic_curve/point_count.lean ===== -/

/- ===== BEGIN adapted source: sympy/polys/agca/elliptic_curve/manin_projective_degree.lean ===== -/

/-!
# Projective numerator degrees for Manin's proof

This file isolates the characteristic-free commutative algebra used to recover the numerator
degrees of two rational functions from primitive projective product and sum coordinates.
-/

namespace EllipticCurve.ManinProjectiveDegree

noncomputable section

open Polynomial

universe u

variable {K : Type u} [Field K]

private local instance : DecidableEq K := Classical.decEq K
private local instance : DecidableEq K[X] := Classical.decEq K[X]

/-- Three homogeneous coordinates are primitive when they generate the unit ideal. -/
def PrimitiveTriple (a b c : K[X]) : Prop :=
  ∃ u v w : K[X], u * a + v * b + w * c = 1

private lemma nt0179_projective_degree_common_dvd_isUnit_of_isCoprime {p a b : K[X]}
    (hab : IsCoprime a b) (hpa : p ∣ a) (hpb : p ∣ b) : IsUnit p := by
  rcases hpa with ⟨a', ha⟩
  rcases hpb with ⟨b', hb⟩
  rcases hab with ⟨u, v, huv⟩
  refine isUnit_iff_exists_inv.mpr ⟨u * a' + v * b', ?_⟩
  calc
    p * (u * a' + v * b') = u * (p * a') + v * (p * b') := by ring
    _ = 1 := by rw [← ha, ← hb, huv]

private lemma nt0179_projective_degree_gcd_three_isUnit_of_no_common_irreducible {a b c : K[X]}
    (hc : c ≠ 0)
    (h : ∀ p : K[X], Irreducible p → p ∣ a → p ∣ b → p ∣ c → False) :
    IsUnit (EuclideanDomain.gcd a (EuclideanDomain.gcd b c)) := by
  by_contra hunit
  have hg0 : EuclideanDomain.gcd a (EuclideanDomain.gcd b c) ≠ 0 := by
    simp only [ne_eq, EuclideanDomain.gcd_eq_zero_iff]
    tauto
  obtain ⟨p, hp, hpg⟩ := WfDvdMonoid.exists_irreducible_factor hunit hg0
  apply h p hp
  · exact hpg.trans (EuclideanDomain.gcd_dvd_left _ _)
  · exact hpg.trans ((EuclideanDomain.gcd_dvd_right _ _).trans
      (EuclideanDomain.gcd_dvd_left _ _))
  · exact hpg.trans ((EuclideanDomain.gcd_dvd_right _ _).trans
      (EuclideanDomain.gcd_dvd_right _ _))

/-- Three polynomials are primitive if no irreducible polynomial divides all three. -/
theorem primitiveTriple_of_no_common_irreducible {a b c : K[X]}
    (hc : c ≠ 0)
    (h : ∀ p : K[X], Irreducible p → p ∣ a → p ∣ b → p ∣ c → False) :
    PrimitiveTriple a b c := by
  have hgcd := nt0179_projective_degree_gcd_three_isUnit_of_no_common_irreducible hc h
  rcases isUnit_iff_exists_inv.mp hgcd with ⟨z, hz⟩
  refine ⟨EuclideanDomain.gcdA a (EuclideanDomain.gcd b c) * z,
    EuclideanDomain.gcdA b c *
      EuclideanDomain.gcdB a (EuclideanDomain.gcd b c) * z,
    EuclideanDomain.gcdB b c *
      EuclideanDomain.gcdB a (EuclideanDomain.gcd b c) * z, ?_⟩
  rw [← hz]
  rw [EuclideanDomain.gcd_eq_gcd_ab a (EuclideanDomain.gcd b c),
    EuclideanDomain.gcd_eq_gcd_ab b c]
  ring

private lemma nt0179_projective_degree_primitiveTriple_linearCombination {a b c : K[X]}
    (h : PrimitiveTriple a b c) :
    ∃ u v w : K[X], u * a + v * b + w * c = 1 := by
  exact h

private lemma nt0179_projective_degree_dvd_of_primitiveTriple {a b c p x : K[X]}
    (h : PrimitiveTriple a b c)
    (ha : p ∣ x * a) (hb : p ∣ x * b) (hc : p ∣ x * c) : p ∣ x := by
  obtain ⟨u, v, w, huv⟩ := nt0179_projective_degree_primitiveTriple_linearCombination h
  have hdvd : p ∣ u * (x * a) + v * (x * b) + w * (x * c) :=
    ((ha.mul_left u).add (hb.mul_left v)).add (hc.mul_left w)
  have heq : u * (x * a) + v * (x * b) + w * (x * c) = x := by
    calc
      u * (x * a) + v * (x * b) + w * (x * c) =
          x * (u * a + v * b + w * c) := by ring
      _ = x := by rw [huv, mul_one]
  rwa [heq] at hdvd

private lemma nt0179_projective_degree_primitive_numeratorTriple {a b c d : K[X]}
    (hab : IsCoprime a b) (hcd : IsCoprime c d)
    (hb : b ≠ 0) (hd : d ≠ 0) :
    PrimitiveTriple (a * c) (a * d + b * c) (b * d) := by
  apply primitiveTriple_of_no_common_irreducible (mul_ne_zero hb hd)
  intro p hp hpac hpsum hpbd
  have hprime := hp.prime
  rcases hprime.dvd_mul.mp hpac with hpa | hpc
  · rcases hprime.dvd_mul.mp hpbd with hpb | hpd
    · exact hp.not_isUnit (nt0179_projective_degree_common_dvd_isUnit_of_isCoprime hab hpa hpb)
    · have hpad : p ∣ a * d := hpa.mul_right d
      have hpbc : p ∣ b * c := by
        have hdvd := hpsum.sub hpad
        have heq : (a * d + b * c) - a * d = b * c := by ring
        rwa [heq] at hdvd
      rcases hprime.dvd_mul.mp hpbc with hpb | hpc
      · exact hp.not_isUnit (nt0179_projective_degree_common_dvd_isUnit_of_isCoprime hab hpa hpb)
      · exact hp.not_isUnit (nt0179_projective_degree_common_dvd_isUnit_of_isCoprime hcd hpc hpd)
  · rcases hprime.dvd_mul.mp hpbd with hpb | hpd
    · have hpbc : p ∣ b * c := hpb.mul_right c
      have hpad : p ∣ a * d := by
        have hdvd := hpsum.sub hpbc
        have heq : (a * d + b * c) - b * c = a * d := by ring
        rwa [heq] at hdvd
      rcases hprime.dvd_mul.mp hpad with hpa | hpd
      · exact hp.not_isUnit (nt0179_projective_degree_common_dvd_isUnit_of_isCoprime hab hpa hpb)
      · exact hp.not_isUnit (nt0179_projective_degree_common_dvd_isUnit_of_isCoprime hcd hpc hpd)
    · exact hp.not_isUnit (nt0179_projective_degree_common_dvd_isUnit_of_isCoprime hcd hpc hpd)

private lemma nt0179_projective_degree_ratFunc_num_denom_mul (x y : RatFunc K) :
    algebraMap K[X] (RatFunc K) (x.num * y.num) /
        algebraMap K[X] (RatFunc K) (x.denom * y.denom) = x * y := by
  rw [map_mul, map_mul, ← div_mul_div_comm]
  rw [RatFunc.num_div_denom, RatFunc.num_div_denom]

private lemma nt0179_projective_degree_ratFunc_num_denom_add (x y : RatFunc K) :
    algebraMap K[X] (RatFunc K)
          (x.num * y.denom + x.denom * y.num) /
        algebraMap K[X] (RatFunc K) (x.denom * y.denom) = x + y := by
  rw [map_add, map_mul, map_mul, map_mul]
  calc
    _ = algebraMap K[X] (RatFunc K) x.num /
          algebraMap K[X] (RatFunc K) x.denom +
        algebraMap K[X] (RatFunc K) y.num /
          algebraMap K[X] (RatFunc K) y.denom := by
      field_simp [RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x),
        RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero y)]
    _ = x + y := by
      rw [RatFunc.num_div_denom, RatFunc.num_div_denom]

/-- A primitive projective presentation of the product and sum of two nonzero rational
functions has first-coordinate degree equal to the sum of their numerator degrees. -/
theorem projective_first_natDegree {u v h : K[X]}
    (hprimitive : PrimitiveTriple u v h)
    (hh : h ≠ 0) {x y : RatFunc K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hprod : algebraMap K[X] (RatFunc K) u /
      algebraMap K[X] (RatFunc K) h = x * y)
    (hsum : algebraMap K[X] (RatFunc K) v /
      algebraMap K[X] (RatFunc K) h = x + y) :
    u.natDegree = x.num.natDegree + y.num.natDegree := by
  let a := x.num
  let b := x.denom
  let c := y.num
  let d := y.denom
  have ha : a ≠ 0 := RatFunc.num_ne_zero hx
  have hb : b ≠ 0 := RatFunc.denom_ne_zero x
  have hc : c ≠ 0 := RatFunc.num_ne_zero hy
  have hd : d ≠ 0 := RatFunc.denom_ne_zero y
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  have hfractionProd :
      algebraMap K[X] (RatFunc K) (a * c) /
          algebraMap K[X] (RatFunc K) (b * d) =
        algebraMap K[X] (RatFunc K) u /
          algebraMap K[X] (RatFunc K) h := by
    rw [nt0179_projective_degree_ratFunc_num_denom_mul]
    exact hprod.symm
  have hfractionSum :
      algebraMap K[X] (RatFunc K) (a * d + b * c) /
          algebraMap K[X] (RatFunc K) (b * d) =
        algebraMap K[X] (RatFunc K) v /
          algebraMap K[X] (RatFunc K) h := by
    rw [nt0179_projective_degree_ratFunc_num_denom_add]
    exact hsum.symm
  have hcross0 : (a * c) * h = u * (b * d) := by
    apply RatFunc.algebraMap_injective K
    simpa only [map_mul] using
      (div_eq_div_iff (RatFunc.algebraMap_ne_zero hbd)
        (RatFunc.algebraMap_ne_zero hh)).mp hfractionProd
  have hcross1 : (a * d + b * c) * h = v * (b * d) := by
    apply RatFunc.algebraMap_injective K
    simpa only [map_mul] using
      (div_eq_div_iff (RatFunc.algebraMap_ne_zero hbd)
        (RatFunc.algebraMap_ne_zero hh)).mp hfractionSum
  have hnumPrimitive :
      PrimitiveTriple (a * c) (a * d + b * c) (b * d) :=
    nt0179_projective_degree_primitive_numeratorTriple (RatFunc.isCoprime_num_denom x)
      (RatFunc.isCoprime_num_denom y) hb hd
  have hh_dvd_bd : h ∣ b * d := by
    apply nt0179_projective_degree_dvd_of_primitiveTriple hprimitive
    · refine ⟨a * c, ?_⟩
      calc
        (b * d) * u = u * (b * d) := by ring
        _ = (a * c) * h := hcross0.symm
        _ = h * (a * c) := by ring
    · refine ⟨a * d + b * c, ?_⟩
      calc
        (b * d) * v = v * (b * d) := by ring
        _ = (a * d + b * c) * h := hcross1.symm
        _ = h * (a * d + b * c) := by ring
    · exact ⟨b * d, by ring⟩
  have hbd_dvd_h : b * d ∣ h := by
    apply nt0179_projective_degree_dvd_of_primitiveTriple hnumPrimitive
    · refine ⟨u, ?_⟩
      calc
        h * (a * c) = (a * c) * h := by ring
        _ = u * (b * d) := hcross0
        _ = (b * d) * u := by ring
    · refine ⟨v, ?_⟩
      calc
        h * (a * d + b * c) = (a * d + b * c) * h := by ring
        _ = v * (b * d) := hcross1
        _ = (b * d) * v := by ring
    · exact ⟨h, by ring⟩
  have hdegreeH : h.natDegree = (b * d).natDegree := by
    have hdegree := Polynomial.degree_eq_degree_of_associated
      (associated_of_dvd_dvd hh_dvd_bd hbd_dvd_h)
    rw [degree_eq_natDegree hh, degree_eq_natDegree hbd] at hdegree
    exact WithBot.coe_eq_coe.mp hdegree
  have hu : u ≠ 0 := by
    intro hu
    rw [hu, zero_mul] at hcross0
    exact mul_ne_zero (mul_ne_zero ha hc) hh hcross0
  have hdegreeCross := congrArg Polynomial.natDegree hcross0
  rw [Polynomial.natDegree_mul (mul_ne_zero ha hc) hh,
    Polynomial.natDegree_mul hu hbd,
    Polynomial.natDegree_mul ha hc,
    Polynomial.natDegree_mul hb hd] at hdegreeCross
  rw [Polynomial.natDegree_mul hb hd] at hdegreeH
  dsimp only [a, b, c, d] at hdegreeCross hdegreeH ⊢
  omega

end

end EllipticCurve.ManinProjectiveDegree

/- ===== END adapted source: sympy/polys/agca/elliptic_curve/manin_projective_degree.lean ===== -/

/- ===== BEGIN adapted source: sympy/atlas/AlgebraicGeometry/EllipticCurve/VariableChangePoint.lean ===== -/
/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/AlgebraicGeometry/EllipticCurve/VariableChangePoint.lean -/

/-
Authors: Adam Kiezun, Muse Spark 1.3, @toskua, Avocado, Codex
-/

/-!
# Variable changes on affine Weierstrass points

This file transports affine solutions and rational points along an admissible variable change.
-/

namespace WeierstrassCurve.VariableChange

universe u

variable {F : Type u} [Field F]

/-- The affine-coordinate map associated to an admissible Weierstrass variable change. -/
def mapAffineCoordinates (C : WeierstrassCurve.VariableChange F) (xy : F × F) : F × F :=
  (C.u ^ 2 * xy.1 + C.r,
    C.u ^ 3 * xy.2 + C.u ^ 2 * C.s * xy.1 + C.t)

theorem mapAffineCoordinates_mul (C C' : WeierstrassCurve.VariableChange F) (xy : F × F) :
    mapAffineCoordinates (C * C') xy =
      mapAffineCoordinates C' (mapAffineCoordinates C xy) := by
  ext <;> simp only [mapAffineCoordinates, WeierstrassCurve.VariableChange.mul_def, Units.val_mul]
  · ring
  · ring

@[simp]
theorem mapAffineCoordinates_inv_apply (C : WeierstrassCurve.VariableChange F) (xy : F × F) :
    mapAffineCoordinates C⁻¹ (mapAffineCoordinates C xy) = xy := by
  rw [← mapAffineCoordinates_mul]
  simp [mapAffineCoordinates, WeierstrassCurve.VariableChange.one_def]

@[simp]
theorem mapAffineCoordinates_apply_inv (C : WeierstrassCurve.VariableChange F) (xy : F × F) :
    mapAffineCoordinates C (mapAffineCoordinates C⁻¹ xy) = xy := by
  rw [← mapAffineCoordinates_mul]
  simp [mapAffineCoordinates, WeierstrassCurve.VariableChange.one_def]

/-- Affine coordinates form an equivalence under an admissible Weierstrass variable change. -/
def affineCoordinatesEquiv (C : WeierstrassCurve.VariableChange F) : F × F ≃ F × F where
  toFun := mapAffineCoordinates C
  invFun := mapAffineCoordinates C⁻¹
  left_inv := mapAffineCoordinates_inv_apply C
  right_inv := mapAffineCoordinates_apply_inv C

/-- The affine-coordinate map carries the changed Weierstrass equation to the original one. -/
theorem equation_mapAffineCoordinates_iff (C : WeierstrassCurve.VariableChange F) (W : WeierstrassCurve F)
    (xy : F × F) :
    (C • W).toAffine.Equation xy.1 xy.2 ↔
      W.toAffine.Equation (mapAffineCoordinates C xy).1
        (mapAffineCoordinates C xy).2 := by
  rcases xy with ⟨x, y⟩
  change (C • W).toAffine.Equation x y ↔
    W.toAffine.Equation
      (C.u ^ 2 * x + C.r)
      (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t)
  rw [(C • W).toAffine.equation_iff_variableChange,
    W.toAffine.equation_iff_variableChange]
  rw [← mul_smul]
  simp only [WeierstrassCurve.Affine.equation_zero, WeierstrassCurve.variableChange_a₆]
  simp only [WeierstrassCurve.VariableChange.mul_def, one_mul, mul_zero, zero_add, Units.val_inv_eq_inv_val,
    inv_pow, mul_eq_zero, inv_eq_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, pow_eq_zero_iff, Units.ne_zero, false_or, inv_one,
    Units.val_one, one_pow]
  constructor <;> intro h <;> ring_nf at h ⊢ <;> exact h

/-- Affine solutions of Weierstrass equations are equivalent under a variable change. -/
def affineEquationEquiv (C : WeierstrassCurve.VariableChange F) (W : WeierstrassCurve F) :
    {xy : F × F // (C • W).toAffine.Equation xy.1 xy.2} ≃
      {xy : F × F // W.toAffine.Equation xy.1 xy.2} where
  toFun xy :=
    ⟨mapAffineCoordinates C xy.1,
      (equation_mapAffineCoordinates_iff C W xy.1).mp xy.2⟩
  invFun xy :=
    ⟨mapAffineCoordinates C⁻¹ xy.1, by
      rw [equation_mapAffineCoordinates_iff]
      simpa using xy.2⟩
  left_inv xy := by
    apply Subtype.ext
    exact mapAffineCoordinates_inv_apply C xy.1
  right_inv xy := by
    apply Subtype.ext
    exact mapAffineCoordinates_apply_inv C xy.1

/-- Rational points of elliptic Weierstrass equations are equivalent under a variable change. -/
noncomputable def pointEquiv (C : WeierstrassCurve.VariableChange F) (W : WeierstrassCurve F)
    [W.IsElliptic] :
    (C • W).toAffine.Point ≃ W.toAffine.Point :=
  (C • W).toAffine.pointEquiv |>.trans
    ((affineEquationEquiv C W).optionCongr.trans W.toAffine.pointEquiv.symm)
end WeierstrassCurve.VariableChange

/- ===== END adapted source: sympy/atlas/AlgebraicGeometry/EllipticCurve/VariableChangePoint.lean ===== -/

/- ===== BEGIN adapted source: Lemma/Scheme/EllipticCurve/VariableChangePoint.lean ===== -/
open WeierstrassCurve.VariableChange


namespace WeierstrassCurve.VariableChange

/--
[natCard_point_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/AlgebraicGeometry/EllipticCurve/VariableChangePoint.lean)
-/
lemma natCard_point_eq
  {F : Type u} [Field F] [Finite F]
  {C : WeierstrassCurve.VariableChange F}
  {W : WeierstrassCurve F} [W.IsElliptic] :
-- imply
  Nat.card ((C • W).toAffine.Point) = Nat.card W.toAffine.Point :=
-- proof
  Nat.card_congr (pointEquiv C W)

end WeierstrassCurve.VariableChange

/--
[mapAffineCoordinates_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/AlgebraicGeometry/EllipticCurve/VariableChangePoint.lean)
-/
lemma mapAffineCoordinates_one
  {F : Type u} [Field F]
  {xy : F × F} :
-- imply
  mapAffineCoordinates (1 : WeierstrassCurve.VariableChange F) xy = xy := by
-- proof
  ext <;> simp [mapAffineCoordinates, WeierstrassCurve.VariableChange.one_def]


/--
[mapAffineCoordinates_mul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/AlgebraicGeometry/EllipticCurve/VariableChangePoint.lean)
-/
private lemma nt0179_variable_change_lemmas_mapAffineCoordinates_mul_eq
  {F : Type u} [Field F]
  {C C' : WeierstrassCurve.VariableChange F}
  {xy : F × F} :
-- imply
  mapAffineCoordinates (C * C') xy =
    mapAffineCoordinates C' (mapAffineCoordinates C xy) := by
-- proof
  apply WeierstrassCurve.VariableChange.mapAffineCoordinates_mul C C' xy

/--
[mapAffineCoordinates_inv_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/AlgebraicGeometry/EllipticCurve/VariableChangePoint.lean)
-/
private lemma nt0179_variable_change_lemmas_mapAffineCoordinates_inv_apply_eq
  {F : Type u} [Field F]
  {C : WeierstrassCurve.VariableChange F}
  {xy : F × F} :
-- imply
  mapAffineCoordinates C⁻¹ (mapAffineCoordinates C xy) = xy := by
-- proof
  apply WeierstrassCurve.VariableChange.mapAffineCoordinates_inv_apply C xy

/--
[mapAffineCoordinates_apply_inv](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/AlgebraicGeometry/EllipticCurve/VariableChangePoint.lean)
-/
private lemma nt0179_variable_change_lemmas_mapAffineCoordinates_apply_inv_eq
  {F : Type u} [Field F]
  {C : WeierstrassCurve.VariableChange F}
  {xy : F × F} :
-- imply
  mapAffineCoordinates C (mapAffineCoordinates C⁻¹ xy) = xy := by
-- proof
  apply WeierstrassCurve.VariableChange.mapAffineCoordinates_apply_inv C xy

/--
[equation_mapAffineCoordinates_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/AlgebraicGeometry/EllipticCurve/VariableChangePoint.lean)
-/
private lemma nt0179_variable_change_lemmas_equation_mapAffineCoordinates_iff_eq
  {F : Type u} [Field F]
  {C : WeierstrassCurve.VariableChange F}
  {W : WeierstrassCurve F}
  {xy : F × F} :
-- imply
  (C • W).toAffine.Equation xy.1 xy.2 ↔
    W.toAffine.Equation (mapAffineCoordinates C xy).1
    (mapAffineCoordinates C xy).2 := by
-- proof
  apply WeierstrassCurve.VariableChange.equation_mapAffineCoordinates_iff C W xy


-- created on 2026-10-20
-- updated on 2026-10-23

/- ===== END adapted source: Lemma/Scheme/EllipticCurve/VariableChangePoint.lean ===== -/

/- ===== BEGIN adapted source: ../CompatAddSubMap.lean ===== -/
/- Compatibility proof support adapted from Michael Stoll's Apache-2.0
`Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap`. -/
namespace WeierstrassCurve
section AddSubMapCompat
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

open MvPolynomial

local notation "s" => (MvPolynomial.X (R := R) (0 : Fin 3))
local notation "t" => (MvPolynomial.X (R := R) (1 : Fin 3))
local notation "u" => (MvPolynomial.X (R := R) (2 : Fin 3))

/-- The polynomial map on coordinate vectors giving
`(x(P) * x(Q) : x(P) + x(Q) : 1) ↦ (x(P+Q) * x(P-Q) : x(P+Q) + x(P-Q) : 1)`
for points `P`, `Q` on the Weierstrass curve `W`. -/
noncomputable def addSubMap : Fin 3 → MvPolynomial (Fin 3) R :=
  ![s ^ 2 - MvPolynomial.C W.b₄ * s * u - MvPolynomial.C W.b₆ * t * u - MvPolynomial.C W.b₈ * u ^ 2,
    MvPolynomial.C 2 * t * s + MvPolynomial.C W.b₂ * s * u + MvPolynomial.C W.b₄ * t * u + MvPolynomial.C W.b₆ * u ^ 2,
    t ^ 2 - MvPolynomial.C 4 * s * u]

/-- The coefficient polynomials in linear combinations of the polynomials in `addSubMap`
that result in the fourth powers of the variables, multiplied by `W.Δ`. -/
noncomputable def addSubMapCoeff : Fin 3 × Fin 3 → MvPolynomial (Fin 3) R :=
  ![![MvPolynomial.C (-W.b₂ ^ 2 * W.b₈ + 9 * W.b₂ * W.b₄ * W.b₆ - 8 * W.b₄ ^ 3 - 27 * W.b₆ ^ 2) * s ^ 2 +
        MvPolynomial.C (2 * W.b₂ * W.b₄ * W.b₈ - 2 * W.b₄ ^ 2 * W.b₆ - 10 * W.b₆ * W.b₈) * s * t +
        MvPolynomial.C (-W.b₂ * W.b₆ * W.b₈ + W.b₄ * W.b₆ ^ 2) * s * u +
        MvPolynomial.C (3 * W.b₄ ^ 2 * W.b₈ - 3 * W.b₄ * W.b₆ ^ 2) * t ^ 2 +
        MvPolynomial.C (3 * W.b₄ * W.b₆ * W.b₈ - 3 * W.b₆ ^ 3) * t * u,
      MvPolynomial.C (-W.b₂ * W.b₄ * W.b₈ + W.b₄ ^ 2 * W.b₆ + 5 * W.b₆ * W.b₈) * s ^ 2 +
        MvPolynomial.C (2 * W.b₂ * W.b₆ * W.b₈ - 2 * W.b₄ * W.b₆ ^ 2 - 10 * W.b₈ ^ 2) * s * t +
        MvPolynomial.C (-W.b₂ * W.b₈ ^ 2 + W.b₄ * W.b₆ * W.b₈) * s * u +
        MvPolynomial.C (3 * W.b₄ * W.b₆ * W.b₈ - 3 * W.b₆ ^ 3) * t ^ 2 +
        MvPolynomial.C (3 * W.b₄ * W.b₈ ^ 2 - 3 * W.b₆ ^ 2 * W.b₈) * t * u,
      MvPolynomial.C (W.b₂ * W.b₆ * W.b₈ - 8 * W.b₄ ^ 2 * W.b₈ + 7 * W.b₄ * W.b₆ ^ 2) * s ^ 2 +
        MvPolynomial.C (-6 * W.b₄ * W.b₆ * W.b₈ + 6 * W.b₆ ^ 3) * s * t +
        MvPolynomial.C (-8 * W.b₄ * W.b₈ ^ 2 + 8 * W.b₆ ^ 2 * W.b₈) * s * u],
    ![MvPolynomial.C (96 * W.b₆) * s * t + MvPolynomial.C (12 * W.b₂ * W.b₆ - 64 * W.b₈) * t ^ 2 +
        MvPolynomial.C (16 * W.b₄ * W.b₆) * t * u,
      MvPolynomial.C (-48 * W.b₆) * s ^ 2 + MvPolynomial.C (32 * W.b₈) * s * t +
        MvPolynomial.C (-4 * W.b₂ * W.b₈ + 16 * W.b₄ * W.b₆) * t ^ 2 + MvPolynomial.C (16 * W.b₄ * W.b₈) * t * u,
      MvPolynomial.C (-12 * W.b₂ * W.b₆) * s ^ 2 + MvPolynomial.C (8 * W.b₂ * W.b₈ - 32 * W.b₄ * W.b₆) * s * t +
        MvPolynomial.C (-12 * W.b₆ ^ 2) * s * u +
        MvPolynomial.C (-W.b₂ ^ 2 * W.b₈ + 9 * W.b₂ * W.b₄ * W.b₆ - 8 * W.b₄ ^ 3 - 27 * W.b₆ ^ 2) * t ^ 2 +
        MvPolynomial.C (4 * W.b₂ * W.b₄ * W.b₈ - 4 * W.b₂ * W.b₆ ^ 2) * t * u],
    ![MvPolynomial.C (-12) * t ^ 2 + MvPolynomial.C (-4 * W.b₂) * t * u + MvPolynomial.C (W.b₂ ^ 2 - 32 * W.b₄) * u ^ 2,
      MvPolynomial.C 6 * s * t + MvPolynomial.C (-W.b₂) * s * u + MvPolynomial.C (-5 * W.b₄) * t * u + MvPolynomial.C (W.b₂ * W.b₄ - 27 * W.b₆) * u ^ 2,
      MvPolynomial.C (-8 * W.b₄) * s * u + MvPolynomial.C (-12 * W.b₆) * t * u + MvPolynomial.C (W.b₄ ^ 2 - 28 * W.b₈) * u ^ 2]].uncurry

variable [W.IsElliptic]

lemma addSubMapCoeff_condition (x : Fin 3 → R) (i : Fin 3) :
    ∑ j : Fin 3, (MvPolynomial.C (↑W.Δ'⁻¹ : R) * addSubMapCoeff W (i, j)).eval x *
      (addSubMap W j).eval x = x i ^ 4 := by
  simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, mul_assoc]
  rw [← Finset.mul_sum, Units.inv_mul_eq_iff_eq_mul, Fin.sum_univ_three, addSubMap, addSubMapCoeff,
    Function.uncurry_apply_pair, coe_Δ', Δ]
  fin_cases i <;> simp <;> grind only [b_relation]
end AddSubMapCompat
end WeierstrassCurve

/- ===== END adapted source: ../CompatAddSubMap.lean ===== -/

/- ===== BEGIN adapted source: ../CompatDuplication.lean ===== -/
/- Compatibility proof support adapted from the duplication formulas in
`Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula` (Apache-2.0). -/
namespace WeierstrassCurve.Affine

variable {R : Type*} [CommRing R] {W' : Affine R}

lemma den_duplication_eq {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ =
      (2 * y + W'.a₁ * x + W'.a₃) ^ 2 := by
  have Heq := (W'.equation_iff x y).mp h
  simp only [b₂, b₄, b₆]
  linear_combination -4 * Heq

lemma den_duplication_eq_zero_iff [IsReduced R] {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = 0 ↔
      y = W'.negY x y := by
  rw [den_duplication_eq h, sq_eq_zero_iff, negY]
  grind only

variable {F : Type*} [Field F] [DecidableEq F] {W : Affine F}

/-- The explicit duplication formula for the `x`-coordinate when `2*P ≠ 0`. -/
lemma addX_self_of_Y_ne {x y : F} (h : W.Equation x y) (hn : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) =
      (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
  have aux {a b c : F} (h : a ≠ 0) : a ^ 2 * (b * (c / a)) = a * b * c := by field
  have hn' := (den_duplication_eq_zero_iff h).not.mpr hn
  refine mul_left_cancel₀ hn' ?_
  have hn'' : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    rw [den_duplication_eq h] at hn'
    grind
  rw [mul_div_cancel₀ _ hn', addX, sub_sub, sub_sub, mul_sub, mul_add]
  simp only [slope, ↓reduceIte, hn]
  rw [negY, show y - (-y - W.a₁ * x - W.a₃) = 2 * y + W.a₁ * x + W.a₃ by ring, div_pow]
  nth_rewrite 1 2 [den_duplication_eq h]
  rw [mul_div_cancel₀ _ <| pow_ne_zero 2 hn'', aux hn'', b₂, b₄, b₆, b₈]
  linear_combination -W.a₁ ^ 2 * (W.equation_iff x y).mp h

end WeierstrassCurve.Affine

/- ===== END adapted source: ../CompatDuplication.lean ===== -/

/- ===== BEGIN adapted source: ../ManinTwistMerged.lean ===== -/
/- Merged from the two named ManinTwist sources; private support is restored in dependency order. -/
namespace MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwist













open Polynomial
open EllipticCurve.ManinProjectiveDegree


noncomputable section

universe u

variable {F : Type u} [Field F]


/- 0:0 nt0179_odd_merged_cubic -/
private def nt0179_odd_merged_cubic (W : WeierstrassCurve F) : F[X] :=
  X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆


/- 0:1 nt0179_odd_merged_cubic_ne_zero -/
private lemma nt0179_odd_merged_cubic_ne_zero (W : WeierstrassCurve F) : nt0179_odd_merged_cubic W ≠ 0 := by
  intro h
  have hcoeff := congrArg (fun p : F[X] ↦ p.coeff 3) h
  simp [nt0179_odd_merged_cubic] at hcoeff


/- 1:0 nt0179_odd_merged_cubic_monic -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_cubic_monic (W : WeierstrassCurve F) : (nt0179_odd_merged_cubic W).Monic := by
  unfold nt0179_odd_merged_cubic
  monicity <;> norm_num


end

/- 1:1 nt0179_odd_merged_cubic_natDegree -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_cubic_natDegree (W : WeierstrassCurve F) : (nt0179_odd_merged_cubic W).natDegree = 3 := by
  unfold nt0179_odd_merged_cubic
  compute_degree <;> norm_num


end

/- 0:2 nt0179_odd_merged_cubic_degree -/
private lemma nt0179_odd_merged_cubic_degree (W : WeierstrassCurve F) : (nt0179_odd_merged_cubic W).degree = 3 := by
  rw [degree_eq_natDegree (nt0179_odd_merged_cubic_ne_zero W), nt0179_odd_merged_cubic_natDegree]
  norm_num


/- 0:3 nt0179_odd_merged_cubic_discr -/
private lemma nt0179_odd_merged_cubic_discr (W : WeierstrassCurve F) :
    (nt0179_odd_merged_cubic W).discr =
      W.a₂ ^ 2 * W.a₄ ^ 2 - 4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆ -
        27 * W.a₆ ^ 2 + 18 * W.a₂ * W.a₄ * W.a₆ := by
  rw [Polynomial.discr_of_degree_eq_three (nt0179_odd_merged_cubic_degree W)]
  norm_num [nt0179_odd_merged_cubic]


/- 0:4 nt0179_odd_merged_duplicationNumerator -/
private def nt0179_odd_merged_duplicationNumerator (W : WeierstrassCurve F) : F[X] :=
  X ^ 4 - C (2 * W.a₄) * X ^ 2 - C (8 * W.a₆) * X +
    C (W.a₄ ^ 2 - 4 * W.a₂ * W.a₆)


/- 0:5 nt0179_odd_merged_delta_eq_sixteen_mul_cubic_discr -/
private lemma nt0179_odd_merged_delta_eq_sixteen_mul_cubic_discr
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] :
    W.Δ = 16 * (nt0179_odd_merged_cubic W).discr := by
  rw [WeierstrassCurve.Δ_of_isCharNeTwoNF, nt0179_odd_merged_cubic_discr]
  ring


/- 0:6 nt0179_odd_merged_cubic_discr_ne_zero -/
private lemma nt0179_odd_merged_cubic_discr_ne_zero (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] : (nt0179_odd_merged_cubic W).discr ≠ 0 := by
  intro h
  have hΔ : W.Δ ≠ 0 := by
    rw [← W.coe_Δ']
    exact Units.ne_zero W.Δ'
  apply hΔ
  rw [nt0179_odd_merged_delta_eq_sixteen_mul_cubic_discr, h, mul_zero]


/- 0:7 nt0179_odd_merged_cubic_separable -/
private lemma nt0179_odd_merged_cubic_separable (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] : (nt0179_odd_merged_cubic W).Separable := by
  rw [Polynomial.separable_def]
  have hdegDeriv : (nt0179_odd_merged_cubic W).derivative.natDegree ≤ 2 := by
    simpa [nt0179_odd_merged_cubic_natDegree] using Polynomial.natDegree_derivative_le (nt0179_odd_merged_cubic W)
  have hres :
      Polynomial.resultant (nt0179_odd_merged_cubic W) (nt0179_odd_merged_cubic W).derivative 3 2 =
        -(nt0179_odd_merged_cubic W).discr := by
    have h := Polynomial.resultant_deriv (f := nt0179_odd_merged_cubic W) (by
      rw [nt0179_odd_merged_cubic_degree]
      norm_num)
    rw [nt0179_odd_merged_cubic_natDegree] at h
    norm_num [nt0179_odd_merged_cubic_monic W] at h
    exact h
  have hresne :
      Polynomial.resultant (nt0179_odd_merged_cubic W) (nt0179_odd_merged_cubic W).derivative 3 2 ≠ 0 := by
    rw [hres]
    exact neg_ne_zero.mpr (nt0179_odd_merged_cubic_discr_ne_zero W)
  obtain ⟨p, q, _, _, hpq⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant
      (nt0179_odd_merged_cubic W) (nt0179_odd_merged_cubic W).derivative (m := 3) (n := 2)
        (nt0179_odd_merged_cubic_natDegree W).le hdegDeriv (by omega)
  refine ⟨C (Polynomial.resultant (nt0179_odd_merged_cubic W) (nt0179_odd_merged_cubic W).derivative 3 2)⁻¹ * p,
    C (Polynomial.resultant (nt0179_odd_merged_cubic W) (nt0179_odd_merged_cubic W).derivative 3 2)⁻¹ * q, ?_⟩
  calc
    (C (Polynomial.resultant (nt0179_odd_merged_cubic W) (nt0179_odd_merged_cubic W).derivative 3 2)⁻¹ * p) *
          nt0179_odd_merged_cubic W +
        (C (Polynomial.resultant (nt0179_odd_merged_cubic W) (nt0179_odd_merged_cubic W).derivative 3 2)⁻¹ * q) *
          (nt0179_odd_merged_cubic W).derivative =
        C (Polynomial.resultant (nt0179_odd_merged_cubic W) (nt0179_odd_merged_cubic W).derivative 3 2)⁻¹ *
          (nt0179_odd_merged_cubic W * p + (nt0179_odd_merged_cubic W).derivative * q) := by ring
    _ = 1 := by rw [hpq, ← map_mul, inv_mul_cancel₀ hresne, map_one]


/- 1:2 nt0179_odd_merged_duplicationNumerator_eq -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_duplicationNumerator_eq (W : WeierstrassCurve F) :
  nt0179_odd_merged_duplicationNumerator W =
    (nt0179_odd_merged_cubic W).derivative ^ 2 -
      C 4 * (C W.a₂ + C 2 * X) * nt0179_odd_merged_cubic W := by
  simp only [nt0179_odd_merged_duplicationNumerator, nt0179_odd_merged_cubic, derivative_add, derivative_pow,
    derivative_X, derivative_C, derivative_mul, map_ofNat]
  simp only [C_eq_natCast, C_ofNat, map_mul, map_sub, map_pow]
  ring


end

/- 0:8 nt0179_odd_merged_isCoprime_cubic_duplicationNumerator -/
private lemma nt0179_odd_merged_isCoprime_cubic_duplicationNumerator
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] :
    IsCoprime (nt0179_odd_merged_cubic W) (nt0179_odd_merged_duplicationNumerator W) := by
  have hc : IsCoprime (nt0179_odd_merged_cubic W) ((nt0179_odd_merged_cubic W).derivative ^ 2) :=
    ((Polynomial.separable_def (nt0179_odd_merged_cubic W)).mp (nt0179_odd_merged_cubic_separable W)).pow_right
  obtain ⟨u, v, huv⟩ := hc
  let k : F[X] := C 4 * (C W.a₂ + C 2 * X)
  refine ⟨u + v * k, v, ?_⟩
  rw [nt0179_odd_merged_duplicationNumerator_eq]
  change (u + v * k) * nt0179_odd_merged_cubic W +
    v * ((nt0179_odd_merged_cubic W).derivative ^ 2 - k * nt0179_odd_merged_cubic W) = 1
  calc
    (u + v * k) * nt0179_odd_merged_cubic W +
        v * ((nt0179_odd_merged_cubic W).derivative ^ 2 - k * nt0179_odd_merged_cubic W) =
      u * nt0179_odd_merged_cubic W + v * (nt0179_odd_merged_cubic W).derivative ^ 2 := by ring
    _ = 1 := huv


/- 0:9 nt0179_odd_merged_cubicRat -/
private def nt0179_odd_merged_cubicRat (W : WeierstrassCurve F) : RatFunc F :=
  algebraMap F[X] (RatFunc F) (nt0179_odd_merged_cubic W)


/- 0:10 nt0179_odd_merged_cubicRat_ne_zero -/
private lemma nt0179_odd_merged_cubicRat_ne_zero (W : WeierstrassCurve F) : nt0179_odd_merged_cubicRat W ≠ 0 := by
  exact RatFunc.algebraMap_ne_zero (nt0179_odd_merged_cubic_ne_zero W)


/- 0:11 nt0179_odd_merged_cubicRat_eq -/
private lemma nt0179_odd_merged_cubicRat_eq (W : WeierstrassCurve F) :
    nt0179_odd_merged_cubicRat W = RatFunc.X ^ 3 + RatFunc.C W.a₂ * RatFunc.X ^ 2 +
      RatFunc.C W.a₄ * RatFunc.X + RatFunc.C W.a₆ := by
  simp [nt0179_odd_merged_cubicRat, nt0179_odd_merged_cubic, RatFunc.algebraMap_X]


/- 0:12 nt0179_odd_merged_twist -/
private def nt0179_odd_merged_twist (W : WeierstrassCurve F) : WeierstrassCurve (RatFunc F) :=
  ⟨0, RatFunc.C W.a₂ * nt0179_odd_merged_cubicRat W, 0, RatFunc.C W.a₄ * nt0179_odd_merged_cubicRat W ^ 2,
    RatFunc.C W.a₆ * nt0179_odd_merged_cubicRat W ^ 3⟩

private instance (W : WeierstrassCurve F) : (nt0179_odd_merged_twist W).IsCharNeTwoNF :=
  ⟨rfl, rfl⟩


/- 0:13 nt0179_odd_merged_twist_discriminant -/
private lemma nt0179_odd_merged_twist_discriminant (W : WeierstrassCurve F) [W.IsCharNeTwoNF] :
    (nt0179_odd_merged_twist W).Δ = nt0179_odd_merged_cubicRat W ^ 6 * RatFunc.C W.Δ := by
  rw [WeierstrassCurve.Δ_of_isCharNeTwoNF,
    WeierstrassCurve.Δ_of_isCharNeTwoNF]
  simp only [nt0179_odd_merged_twist, map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat]
  ring

private instance (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] :
    (nt0179_odd_merged_twist W).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, nt0179_odd_merged_twist_discriminant, isUnit_iff_ne_zero]
  apply mul_ne_zero (pow_ne_zero 6 (nt0179_odd_merged_cubicRat_ne_zero W))
  have hΔ : W.Δ ≠ 0 := by
    rw [← W.coe_Δ']
    exact Units.ne_zero W.Δ'
  simpa using RatFunc.C_injective.ne hΔ


/- 0:14 nt0179_odd_merged_q_equation -/
private lemma nt0179_odd_merged_q_equation (W : WeierstrassCurve F) [W.IsCharNeTwoNF] :
    (nt0179_odd_merged_twist W).toAffine.Equation
      (nt0179_odd_merged_cubicRat W * RatFunc.X) (nt0179_odd_merged_cubicRat W ^ 2) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [nt0179_odd_merged_twist]
  rw [nt0179_odd_merged_cubicRat_eq]
  ring


/- 0:15 nt0179_odd_merged_Q -/
private def nt0179_odd_merged_Q (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] :
    (nt0179_odd_merged_twist W).toAffine.Point :=
  WeierstrassCurve.Affine.Point.mk (nt0179_odd_merged_q_equation W)


/- 0:16 nt0179_odd_merged_card_odd -/
private lemma nt0179_odd_merged_card_odd [Finite F] (hchar : ringChar F ≠ 2) : Odd (Nat.card F) := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  rw [@Nat.card_eq_fintype_card F fintypeF]
  obtain ⟨p, hpF, n, hp, hcard⟩ := @FiniteField.card' F _ fintypeF
  let _ : CharP F p := hpF
  have hpne : p ≠ 2 := by
    intro h
    apply hchar
    rw [ringChar.eq F p, h]
  rw [hcard]
  exact hp.odd_of_ne_two hpne |>.pow


/- 0:17 nt0179_odd_merged_twice_half_card_add_three -/
private lemma nt0179_odd_merged_twice_half_card_add_three [Finite F] (hchar : ringChar F ≠ 2) :
    2 * ((Nat.card F + 3) / 2) = Nat.card F + 3 := by
  obtain ⟨k, hk⟩ := nt0179_odd_merged_card_odd hchar
  omega


/- 0:18 nt0179_odd_merged_aeval_cubic_X_pow_card -/
private lemma nt0179_odd_merged_aeval_cubic_X_pow_card [Finite F] (W : WeierstrassCurve F) :
    aeval (RatFunc.X ^ Nat.card F) (nt0179_odd_merged_cubic W) = nt0179_odd_merged_cubicRat W ^ Nat.card F := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  rw [@Nat.card_eq_fintype_card F fintypeF]
  calc
    aeval (RatFunc.X ^ Fintype.card F) (nt0179_odd_merged_cubic W) =
        aeval RatFunc.X (Polynomial.expand F (Fintype.card F) (nt0179_odd_merged_cubic W)) := by
      rw [Polynomial.expand_aeval]
    _ = aeval RatFunc.X (nt0179_odd_merged_cubic W ^ Fintype.card F) := by
      rw [FiniteField.expand_card]
    _ = nt0179_odd_merged_cubicRat W ^ Fintype.card F := by
      simp [nt0179_odd_merged_cubicRat, RatFunc.aeval_X_left_eq_algebraMap]


/- 0:19 nt0179_odd_merged_pZeroX -/
private def nt0179_odd_merged_pZeroX [Finite F] (W : WeierstrassCurve F) : RatFunc F :=
  nt0179_odd_merged_cubicRat W * RatFunc.X ^ Nat.card F


/- 0:20 nt0179_odd_merged_pZeroY -/
private def nt0179_odd_merged_pZeroY [Finite F] (W : WeierstrassCurve F) : RatFunc F :=
  nt0179_odd_merged_cubicRat W ^ ((Nat.card F + 3) / 2)


/- 0:21 nt0179_odd_merged_pZero_equation -/
private lemma nt0179_odd_merged_pZero_equation [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] :
    (nt0179_odd_merged_twist W).toAffine.Equation (nt0179_odd_merged_pZeroX W) (nt0179_odd_merged_pZeroY W) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [nt0179_odd_merged_twist, nt0179_odd_merged_pZeroX, nt0179_odd_merged_pZeroY]
  have hcubic := nt0179_odd_merged_aeval_cubic_X_pow_card W
  simp only [nt0179_odd_merged_cubic, map_add, map_mul, map_pow, aeval_X, aeval_C] at hcubic
  rw [← pow_mul]
  rw [show (Nat.card F + 3) / 2 * 2 = Nat.card F + 3 by
    rw [mul_comm, nt0179_odd_merged_twice_half_card_add_three hchar]]
  simp only [zero_mul, add_zero]
  calc
    nt0179_odd_merged_cubicRat W ^ (Nat.card F + 3) =
        nt0179_odd_merged_cubicRat W ^ 3 * nt0179_odd_merged_cubicRat W ^ Nat.card F := by
      rw [pow_add]
      ring
    _ = nt0179_odd_merged_cubicRat W ^ 3 *
        ((RatFunc.X ^ Nat.card F) ^ 3 +
          algebraMap F (RatFunc F) W.a₂ * (RatFunc.X ^ Nat.card F) ^ 2 +
          algebraMap F (RatFunc F) W.a₄ * RatFunc.X ^ Nat.card F +
          algebraMap F (RatFunc F) W.a₆) := by
      rw [← hcubic]
    _ = _ := by
      simp only [RatFunc.algebraMap_eq_C]
      ring


/- 0:22 nt0179_odd_merged_P₀ -/
private def nt0179_odd_merged_P₀ [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] :
    (nt0179_odd_merged_twist W).toAffine.Point :=
  WeierstrassCurve.Affine.Point.mk (nt0179_odd_merged_pZero_equation hchar W)

private local instance : DecidableEq F := Classical.decEq F


/- 0:23 nt0179_odd_merged_point -/
private def nt0179_odd_merged_point [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] (n : ℤ) :
    (nt0179_odd_merged_twist W).toAffine.Point :=
  nt0179_odd_merged_P₀ hchar W + n • nt0179_odd_merged_Q W


/- 0:24 nt0179_odd_merged_paperX -/
private def nt0179_odd_merged_paperX (W : WeierstrassCurve F) (x : RatFunc F) : RatFunc F :=
  x / nt0179_odd_merged_cubicRat W


/- 0:25 nt0179_odd_merged_paperY -/
private def nt0179_odd_merged_paperY (W : WeierstrassCurve F) (y : RatFunc F) : RatFunc F :=
  y / nt0179_odd_merged_cubicRat W ^ 2


/- 0:26 nt0179_odd_merged_badAtInfinity -/
private def nt0179_odd_merged_badAtInfinity (W : WeierstrassCurve F) :
    (nt0179_odd_merged_twist W).toAffine.Point → Prop
  | 0 => False
  | .some x _ _ => (nt0179_odd_merged_paperX W x).intDegree ≤ 0


/- 0:27 nt0179_odd_merged_paper_coordinates_equation -/
private lemma nt0179_odd_merged_paper_coordinates_equation (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] {x y : RatFunc F}
    (hxy : (nt0179_odd_merged_twist W).toAffine.Nonsingular x y) :
    nt0179_odd_merged_cubicRat W * nt0179_odd_merged_paperY W y ^ 2 =
      nt0179_odd_merged_paperX W x ^ 3 + RatFunc.C W.a₂ * nt0179_odd_merged_paperX W x ^ 2 +
        RatFunc.C W.a₄ * nt0179_odd_merged_paperX W x + RatFunc.C W.a₆ := by
  have heq := hxy.1
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [nt0179_odd_merged_twist] at heq
  unfold nt0179_odd_merged_paperX nt0179_odd_merged_paperY
  field_simp [nt0179_odd_merged_cubicRat_ne_zero W]
  linear_combination heq


/- 1:3 nt0179_odd_merged_product_formula -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_product_formula {R : Type*} [CommRing R]
  (a b c t f g : R) :
  let cubicAtT := t ^ 3 + a * t ^ 2 + b * t + c
  let common :=
    (t * g + f) * (b * g + t * f) + 2 * g * (a * t * f + c * g)
  common ^ 2 -
    4 * cubicAtT * g * (f ^ 3 + a * f ^ 2 * g + b * f * g ^ 2 + c * g ^ 3) =
    (t * g - f) ^ 2 *
      ((t * f - b * g) ^ 2 - 4 * c * g * ((t + a) * g + f)) := by
  dsimp only
  ring


end

/- 1:4 nt0179_odd_merged_intDegree_cubicRat -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_intDegree_cubicRat (W : WeierstrassCurve F) :
  (nt0179_odd_merged_cubicRat W).intDegree = 3 := by
  rw [nt0179_odd_merged_cubicRat, RatFunc.intDegree_polynomial, nt0179_odd_merged_cubic_natDegree]
  norm_num


end

/- 1:5 nt0179_odd_merged_intDegree_pow -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_intDegree_pow {x : RatFunc F} (hx : x ≠ 0) (n : ℕ) :
  (x ^ n).intDegree = (n : ℤ) * x.intDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero n hx) hx, ih]
    push_cast
    ring


end

/- 1:6 nt0179_odd_merged_intDegree_add_le_of_le -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_intDegree_add_le_of_le {x y : RatFunc F} {m : ℤ}
  (hm : 0 ≤ m) (hx : x.intDegree ≤ m) (hy : y.intDegree ≤ m) :
  (x + y).intDegree ≤ m := by
  by_cases hxy : x + y = 0
  · simp [hxy, hm]
  by_cases hy0 : y = 0
  · simpa [hy0] using hx
  exact (RatFunc.intDegree_add_le hy0 hxy).trans (max_le hx hy)


end

/- 1:7 nt0179_odd_merged_intDegree_add_sub_le_of_le -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_intDegree_add_sub_le_of_le {x y z : RatFunc F} {m : ℤ}
  (hm : 0 ≤ m) (hx : x.intDegree ≤ m) (hy : y.intDegree ≤ m)
  (hz : z.intDegree ≤ m) : (x + y - z).intDegree ≤ m := by
  rw [sub_eq_add_neg]
  apply nt0179_odd_merged_intDegree_add_le_of_le (x := x + y) (y := -z) hm
  · exact nt0179_odd_merged_intDegree_add_le_of_le (x := x) (y := y) hm hx hy
  · rw [RatFunc.intDegree_neg]
    exact hz


end

/- 1:8 nt0179_odd_merged_intDegree_mul_le_of_le -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_intDegree_mul_le_of_le {x y : RatFunc F} {m n : ℤ}
  (hmn : 0 ≤ m + n) (hx : x.intDegree ≤ m) (hy : y.intDegree ≤ n) :
  (x * y).intDegree ≤ m + n := by
  by_cases hx0 : x = 0
  · simp [hx0, hmn]
  by_cases hy0 : y = 0
  · simp [hy0, hmn]
  rw [RatFunc.intDegree_mul hx0 hy0]
  exact add_le_add hx hy


end

/- 1:9 nt0179_odd_merged_intDegree_pow_le_zero -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_intDegree_pow_le_zero {x : RatFunc F} (hx : x.intDegree ≤ 0) (n : ℕ) :
  (x ^ n).intDegree ≤ 0 := by
  by_cases hx0 : x = 0
  · cases n <;> simp [hx0]
  rw [nt0179_odd_merged_intDegree_pow hx0]
  exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) hx


end

/- 1:10 nt0179_odd_merged_intDegree_cubic_paperX_le_zero -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_intDegree_cubic_paperX_le_zero (W : WeierstrassCurve F)
  {x : RatFunc F} (hx : x.intDegree ≤ 0) :
  (x ^ 3 + RatFunc.C W.a₂ * x ^ 2 + RatFunc.C W.a₄ * x +
    RatFunc.C W.a₆).intDegree ≤ 0 := by
  have hx3 : (x ^ 3).intDegree ≤ 0 := nt0179_odd_merged_intDegree_pow_le_zero hx 3
  have hx2 : (x ^ 2).intDegree ≤ 0 := nt0179_odd_merged_intDegree_pow_le_zero hx 2
  have ha2 : (RatFunc.C W.a₂ * x ^ 2).intDegree ≤ 0 := by
    simpa using nt0179_odd_merged_intDegree_mul_le_of_le (x := RatFunc.C W.a₂) (y := x ^ 2)
      (m := 0) (n := 0) (by norm_num) (by simp) hx2
  have ha4 : (RatFunc.C W.a₄ * x).intDegree ≤ 0 := by
    simpa using nt0179_odd_merged_intDegree_mul_le_of_le (x := RatFunc.C W.a₄) (y := x)
      (m := 0) (n := 0) (by norm_num) (by simp) hx
  have h₁ := nt0179_odd_merged_intDegree_add_le_of_le (m := 0) (by norm_num) hx3 ha2
  have h₂ := nt0179_odd_merged_intDegree_add_le_of_le (m := 0) (by norm_num) h₁ ha4
  exact nt0179_odd_merged_intDegree_add_le_of_le (m := 0) (by norm_num) h₂ (by simp)


end

/- 0:28 nt0179_odd_merged_intDegree_cubicRat_mul_paperY_le_one -/
private lemma nt0179_odd_merged_intDegree_cubicRat_mul_paperY_le_one
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic]
    {x y : RatFunc F} (hxy : (nt0179_odd_merged_twist W).toAffine.Nonsingular x y)
    (hx : (nt0179_odd_merged_paperX W x).intDegree ≤ 0) :
    (nt0179_odd_merged_cubicRat W * nt0179_odd_merged_paperY W y).intDegree ≤ 1 := by
  let r := nt0179_odd_merged_paperX W x
  let s := nt0179_odd_merged_paperY W y
  change (nt0179_odd_merged_cubicRat W * s).intDegree ≤ 1
  by_cases hs0 : s = 0
  · simp [s, hs0]
  have hA : nt0179_odd_merged_cubicRat W ≠ 0 := nt0179_odd_merged_cubicRat_ne_zero W
  have hAs : nt0179_odd_merged_cubicRat W * s ≠ 0 := mul_ne_zero hA hs0
  have heq := nt0179_odd_merged_paper_coordinates_equation W hxy
  change nt0179_odd_merged_cubicRat W * s ^ 2 =
    r ^ 3 + RatFunc.C W.a₂ * r ^ 2 + RatFunc.C W.a₄ * r + RatFunc.C W.a₆ at heq
  have hr : r.intDegree ≤ 0 := hx
  have hcubic := nt0179_odd_merged_intDegree_cubic_paperX_le_zero W hr
  have hproduct :
      (nt0179_odd_merged_cubicRat W *
        (r ^ 3 + RatFunc.C W.a₂ * r ^ 2 + RatFunc.C W.a₄ * r +
          RatFunc.C W.a₆)).intDegree ≤ 3 := by
    have := nt0179_odd_merged_intDegree_mul_le_of_le (x := nt0179_odd_merged_cubicRat W)
      (y := r ^ 3 + RatFunc.C W.a₂ * r ^ 2 + RatFunc.C W.a₄ * r +
        RatFunc.C W.a₆) (m := 3) (n := 0) (by norm_num)
      (by rw [nt0179_odd_merged_intDegree_cubicRat]) hcubic
    norm_num at this ⊢
    exact this
  have hsquare : (nt0179_odd_merged_cubicRat W * s) ^ 2 =
      nt0179_odd_merged_cubicRat W *
        (r ^ 3 + RatFunc.C W.a₂ * r ^ 2 + RatFunc.C W.a₄ * r +
          RatFunc.C W.a₆) := by
    calc
      (nt0179_odd_merged_cubicRat W * s) ^ 2 = nt0179_odd_merged_cubicRat W * (nt0179_odd_merged_cubicRat W * s ^ 2) := by ring
      _ = _ := by rw [heq]
  rw [← hsquare, nt0179_odd_merged_intDegree_pow hAs] at hproduct
  norm_num at hproduct ⊢
  omega


/- 0:29 nt0179_odd_merged_paperX_Q_coordinate -/
private lemma nt0179_odd_merged_paperX_Q_coordinate (W : WeierstrassCurve F) :
    nt0179_odd_merged_paperX W (nt0179_odd_merged_cubicRat W * RatFunc.X) = RatFunc.X := by
  unfold nt0179_odd_merged_paperX
  field_simp [nt0179_odd_merged_cubicRat_ne_zero W]


/- 0:30 nt0179_odd_merged_paperX_addX_Q_eq -/
private lemma nt0179_odd_merged_paperX_addX_Q_eq (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] {x y : RatFunc F}
    (hx : x ≠ nt0179_odd_merged_cubicRat W * RatFunc.X) :
    nt0179_odd_merged_paperX W
        ((nt0179_odd_merged_twist W).toAffine.addX x (nt0179_odd_merged_cubicRat W * RatFunc.X)
          ((nt0179_odd_merged_twist W).toAffine.slope x (nt0179_odd_merged_cubicRat W * RatFunc.X) y
            (nt0179_odd_merged_cubicRat W ^ 2))) =
      nt0179_odd_merged_cubicRat W *
          ((nt0179_odd_merged_paperY W y - 1) / (nt0179_odd_merged_paperX W x - RatFunc.X)) ^ 2 -
        RatFunc.C W.a₂ - nt0179_odd_merged_paperX W x - RatFunc.X := by
  rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
  simp only [WeierstrassCurve.Affine.addX, nt0179_odd_merged_twist]
  unfold nt0179_odd_merged_paperX nt0179_odd_merged_paperY
  field_simp [nt0179_odd_merged_cubicRat_ne_zero W, hx]
  ring


/- 0:31 nt0179_odd_merged_paperX_addX_Q_canceled -/
private lemma nt0179_odd_merged_paperX_addX_Q_canceled (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] {x y : RatFunc F}
    (hxy : (nt0179_odd_merged_twist W).toAffine.Nonsingular x y)
    (hx : x ≠ nt0179_odd_merged_cubicRat W * RatFunc.X) :
    nt0179_odd_merged_paperX W
        ((nt0179_odd_merged_twist W).toAffine.addX x (nt0179_odd_merged_cubicRat W * RatFunc.X)
          ((nt0179_odd_merged_twist W).toAffine.slope x (nt0179_odd_merged_cubicRat W * RatFunc.X) y
            (nt0179_odd_merged_cubicRat W ^ 2))) =
      ((RatFunc.X + nt0179_odd_merged_paperX W x) *
          (RatFunc.C W.a₄ + RatFunc.X * nt0179_odd_merged_paperX W x) +
        2 * (RatFunc.C W.a₂ * RatFunc.X * nt0179_odd_merged_paperX W x + RatFunc.C W.a₆) -
        2 * nt0179_odd_merged_cubicRat W * nt0179_odd_merged_paperY W y) /
      (RatFunc.X - nt0179_odd_merged_paperX W x) ^ 2 := by
  rw [nt0179_odd_merged_paperX_addX_Q_eq W hx]
  have heq := nt0179_odd_merged_paper_coordinates_equation W hxy
  have hden : nt0179_odd_merged_paperX W x - RatFunc.X ≠ 0 := by
    intro h
    apply hx
    have hpaper : nt0179_odd_merged_paperX W x = RatFunc.X := sub_eq_zero.mp h
    unfold nt0179_odd_merged_paperX at hpaper
    calc
      x = RatFunc.X * nt0179_odd_merged_cubicRat W := (div_eq_iff (nt0179_odd_merged_cubicRat_ne_zero W)).mp hpaper
      _ = nt0179_odd_merged_cubicRat W * RatFunc.X := mul_comm _ _
  rw [nt0179_odd_merged_cubicRat_eq W] at heq ⊢
  field_simp [hden, sub_ne_zero.mpr (Ne.symm <| sub_ne_zero.mp hden)]
  linear_combination (nt0179_odd_merged_paperX W x - RatFunc.X) ^ 2 * heq

set_option maxHeartbeats 500000 in


/- 1:11 nt0179_odd_merged_intDegree_canceled_numerator_le_two -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_intDegree_canceled_numerator_le_two
  (A r s : RatFunc F) (a b c : F) (hr : r.intDegree ≤ 0)
  (hAs : (A * s).intDegree ≤ 1) :
  ((RatFunc.X + r) * (RatFunc.C b + RatFunc.X * r) +
    2 * (RatFunc.C a * RatFunc.X * r + RatFunc.C c) -
    2 * A * s).intDegree ≤ 2 := by
  have hXr : (RatFunc.X * r).intDegree ≤ 1 := by
    simpa using nt0179_odd_merged_intDegree_mul_le_of_le (x := RatFunc.X) (y := r)
      (m := 1) (n := 0) (by norm_num) (by simp) hr
  have hXadd : (RatFunc.X + r).intDegree ≤ 1 :=
    nt0179_odd_merged_intDegree_add_le_of_le (m := 1) (by norm_num) (by simp) (hr.trans (by norm_num))
  have hbXr : (RatFunc.C b + RatFunc.X * r).intDegree ≤ 1 :=
    nt0179_odd_merged_intDegree_add_le_of_le (m := 1) (by norm_num) (by simp) hXr
  have hfirst :
    ((RatFunc.X + r) * (RatFunc.C b + RatFunc.X * r)).intDegree ≤ 2 := by
    simpa using nt0179_odd_merged_intDegree_mul_le_of_le
      (x := RatFunc.X + r) (y := RatFunc.C b + RatFunc.X * r)
      (m := 1) (n := 1) (by norm_num) hXadd hbXr
  have haXr : (RatFunc.C a * RatFunc.X * r).intDegree ≤ 1 := by
    have haX : (RatFunc.C a * RatFunc.X).intDegree ≤ 1 := by
      simpa using nt0179_odd_merged_intDegree_mul_le_of_le (x := RatFunc.C a) (y := RatFunc.X)
        (m := 0) (n := 1) (by norm_num) (by simp) (by simp)
    simpa [mul_assoc] using nt0179_odd_merged_intDegree_mul_le_of_le
      (x := RatFunc.C a * RatFunc.X) (y := r)
      (m := 1) (n := 0) (by norm_num) haX hr
  have hmiddleInside :
    (RatFunc.C a * RatFunc.X * r + RatFunc.C c).intDegree ≤ 1 :=
    nt0179_odd_merged_intDegree_add_le_of_le (m := 1) (by norm_num) haXr (by simp)
  have hmiddle :
    (2 * (RatFunc.C a * RatFunc.X * r + RatFunc.C c)).intDegree ≤ 1 := by
    rw [show 2 * (RatFunc.C a * RatFunc.X * r + RatFunc.C c) =
      (RatFunc.C a * RatFunc.X * r + RatFunc.C c) +
        (RatFunc.C a * RatFunc.X * r + RatFunc.C c) by ring]
    exact nt0179_odd_merged_intDegree_add_le_of_le (m := 1) (by norm_num) hmiddleInside hmiddleInside
  have hlast : (2 * A * s).intDegree ≤ 1 := by
    rw [show 2 * A * s = A * s + A * s by ring]
    exact nt0179_odd_merged_intDegree_add_le_of_le (m := 1) (by norm_num) hAs hAs
  exact nt0179_odd_merged_intDegree_add_sub_le_of_le
    (x := (RatFunc.X + r) * (RatFunc.C b + RatFunc.X * r))
    (y := 2 * (RatFunc.C a * RatFunc.X * r + RatFunc.C c))
    (z := 2 * A * s) (m := 2) (by norm_num) hfirst
      (hmiddle.trans (by norm_num)) (hlast.trans (by norm_num))


end

/- 1:12 nt0179_odd_merged_intDegree_X_sub_eq_one -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_intDegree_X_sub_eq_one {r : RatFunc F} (hr : r.intDegree ≤ 0) :
  (RatFunc.X - r).intDegree = 1 := by
  have hneg : (-r).intDegree ≤ 1 := by
    rw [RatFunc.intDegree_neg]
    exact hr.trans (by norm_num)
  have hdiffLe : (RatFunc.X - r).intDegree ≤ 1 := by
    rw [sub_eq_add_neg]
    exact nt0179_odd_merged_intDegree_add_le_of_le (x := RatFunc.X) (y := -r)
      (m := 1) (by norm_num) (by simp) hneg
  have hdiffNotLe : ¬(RatFunc.X - r).intDegree ≤ 0 := by
    intro hdiff
    have hbad : (RatFunc.X : RatFunc F).intDegree ≤ 0 := by
      rw [show (RatFunc.X : RatFunc F) = (RatFunc.X - r) + r by ring]
      exact nt0179_odd_merged_intDegree_add_le_of_le (x := RatFunc.X - r) (y := r)
        (m := 0) (by norm_num) hdiff hr
    norm_num at hbad
  omega


end

/- 1:13 nt0179_odd_merged_intDegree_canceled_expression_le_zero -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_intDegree_canceled_expression_le_zero
  (A r s : RatFunc F) (a b c : F) (hr : r.intDegree ≤ 0)
  (hAs : (A * s).intDegree ≤ 1) :
  (((RatFunc.X + r) * (RatFunc.C b + RatFunc.X * r) +
    2 * (RatFunc.C a * RatFunc.X * r + RatFunc.C c) - 2 * A * s) /
    (RatFunc.X - r) ^ 2).intDegree ≤ 0 := by
  let numerator :=
    (RatFunc.X + r) * (RatFunc.C b + RatFunc.X * r) +
      2 * (RatFunc.C a * RatFunc.X * r + RatFunc.C c) - 2 * A * s
  have hnumerator : numerator.intDegree ≤ 2 := by
    dsimp only [numerator]
    exact nt0179_odd_merged_intDegree_canceled_numerator_le_two A r s a b c hr hAs
  have hdiffDegree : (RatFunc.X - r).intDegree = 1 := nt0179_odd_merged_intDegree_X_sub_eq_one hr
  have hdiffNe : RatFunc.X - r ≠ 0 := by
    intro h
    rw [h] at hdiffDegree
    simp at hdiffDegree
  have hdenDegree : ((RatFunc.X - r) ^ 2).intDegree = 2 := by
    rw [nt0179_odd_merged_intDegree_pow hdiffNe, hdiffDegree]
    norm_num
  change (numerator / (RatFunc.X - r) ^ 2).intDegree ≤ 0
  by_cases hn0 : numerator = 0
  · simp [hn0]
  rw [RatFunc.intDegree_div hn0 (pow_ne_zero 2 hdiffNe), hdenDegree]
  omega


end

/- 0:32 nt0179_odd_merged_intDegree_paperX_addX_Q_le_zero -/
private lemma nt0179_odd_merged_intDegree_paperX_addX_Q_le_zero
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic]
    {x y : RatFunc F} (hxy : (nt0179_odd_merged_twist W).toAffine.Nonsingular x y)
    (hx : x ≠ nt0179_odd_merged_cubicRat W * RatFunc.X)
    (hdegree : (nt0179_odd_merged_paperX W x).intDegree ≤ 0) :
    (nt0179_odd_merged_paperX W
      ((nt0179_odd_merged_twist W).toAffine.addX x (nt0179_odd_merged_cubicRat W * RatFunc.X)
        ((nt0179_odd_merged_twist W).toAffine.slope x (nt0179_odd_merged_cubicRat W * RatFunc.X) y
          (nt0179_odd_merged_cubicRat W ^ 2)))).intDegree ≤ 0 := by
  rw [nt0179_odd_merged_paperX_addX_Q_canceled W hxy hx]
  exact nt0179_odd_merged_intDegree_canceled_expression_le_zero
    (nt0179_odd_merged_cubicRat W) (nt0179_odd_merged_paperX W x) (nt0179_odd_merged_paperY W y) W.a₂ W.a₄ W.a₆ hdegree
      (nt0179_odd_merged_intDegree_cubicRat_mul_paperY_le_one W hxy hdegree)


/- 0:33 nt0179_odd_merged_badAtInfinity_add_Q -/
private lemma nt0179_odd_merged_badAtInfinity_add_Q (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] {nt0179_odd_merged_P : (nt0179_odd_merged_twist W).toAffine.Point}
    (hP : nt0179_odd_merged_badAtInfinity W nt0179_odd_merged_P) : nt0179_odd_merged_badAtInfinity W (nt0179_odd_merged_P + nt0179_odd_merged_Q W) := by
  cases nt0179_odd_merged_P with
  | zero => simp [nt0179_odd_merged_badAtInfinity] at hP
  | some x y hxy =>
      change (nt0179_odd_merged_paperX W x).intDegree ≤ 0 at hP
      have hx : x ≠ nt0179_odd_merged_cubicRat W * RatFunc.X := by
        intro hx
        have hpaper : nt0179_odd_merged_paperX W x = RatFunc.X := by
          rw [hx, nt0179_odd_merged_paperX_Q_coordinate]
        rw [hpaper] at hP
        norm_num at hP
      have hvertical :
          ¬(x = nt0179_odd_merged_cubicRat W * RatFunc.X ∧
            y = (nt0179_odd_merged_twist W).toAffine.negY (nt0179_odd_merged_cubicRat W * RatFunc.X)
              (nt0179_odd_merged_cubicRat W ^ 2)) := fun h ↦ hx h.1
      rw [show nt0179_odd_merged_Q W = .some (nt0179_odd_merged_cubicRat W * RatFunc.X) (nt0179_odd_merged_cubicRat W ^ 2) _ from rfl]
      rw [WeierstrassCurve.Affine.Point.add_some hvertical]
      exact nt0179_odd_merged_intDegree_paperX_addX_Q_le_zero W hxy hx hP


/- 1:14 nt0179_odd_merged_badAtInfinity_neg -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_badAtInfinity_neg (W : WeierstrassCurve F)
  [W.IsCharNeTwoNF] [W.IsElliptic] (nt0179_odd_merged_P : (nt0179_odd_merged_twist W).toAffine.Point) :
  nt0179_odd_merged_badAtInfinity W (-nt0179_odd_merged_P) ↔ nt0179_odd_merged_badAtInfinity W nt0179_odd_merged_P := by
  cases nt0179_odd_merged_P with
  | zero => rfl
  | some x y hxy =>
    rw [WeierstrassCurve.Affine.Point.neg_some]
    rfl


end

/- 0:34 nt0179_odd_merged_badAtInfinity_sub_Q -/
private lemma nt0179_odd_merged_badAtInfinity_sub_Q (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] {nt0179_odd_merged_P : (nt0179_odd_merged_twist W).toAffine.Point}
    (hP : nt0179_odd_merged_badAtInfinity W nt0179_odd_merged_P) : nt0179_odd_merged_badAtInfinity W (nt0179_odd_merged_P - nt0179_odd_merged_Q W) := by
  have hnegP : nt0179_odd_merged_badAtInfinity W (-nt0179_odd_merged_P) := (nt0179_odd_merged_badAtInfinity_neg W nt0179_odd_merged_P).mpr hP
  have hadd := nt0179_odd_merged_badAtInfinity_add_Q W hnegP
  rw [show nt0179_odd_merged_P - nt0179_odd_merged_Q W = -(-nt0179_odd_merged_P + nt0179_odd_merged_Q W) by abel]
  exact (nt0179_odd_merged_badAtInfinity_neg W (-nt0179_odd_merged_P + nt0179_odd_merged_Q W)).mpr hadd


/- 0:35 nt0179_odd_merged_badAtInfinity_add_Q_iff -/
private lemma nt0179_odd_merged_badAtInfinity_add_Q_iff (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] (nt0179_odd_merged_P : (nt0179_odd_merged_twist W).toAffine.Point) :
    nt0179_odd_merged_badAtInfinity W (nt0179_odd_merged_P + nt0179_odd_merged_Q W) ↔ nt0179_odd_merged_badAtInfinity W nt0179_odd_merged_P := by
  refine ⟨fun h ↦ ?_, nt0179_odd_merged_badAtInfinity_add_Q W⟩
  have hsub := nt0179_odd_merged_badAtInfinity_sub_Q W h
  simpa using hsub


/- 0:36 nt0179_odd_merged_paperX_pZeroX -/
private lemma nt0179_odd_merged_paperX_pZeroX [Finite F] (W : WeierstrassCurve F) :
    nt0179_odd_merged_paperX W (nt0179_odd_merged_pZeroX W) = RatFunc.X ^ Nat.card F := by
  unfold nt0179_odd_merged_paperX nt0179_odd_merged_pZeroX
  field_simp [nt0179_odd_merged_cubicRat_ne_zero W]


/- 0:37 nt0179_odd_merged_pZero_not_badAtInfinity -/
private lemma nt0179_odd_merged_pZero_not_badAtInfinity [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] :
    ¬nt0179_odd_merged_badAtInfinity W (nt0179_odd_merged_P₀ hchar W) := by
  intro hbad
  change (nt0179_odd_merged_paperX W (nt0179_odd_merged_pZeroX W)).intDegree ≤ 0 at hbad
  rw [nt0179_odd_merged_paperX_pZeroX, nt0179_odd_merged_intDegree_pow RatFunc.X_ne_zero] at hbad
  simp only [RatFunc.intDegree_X, mul_one] at hbad
  have hcard : (0 : ℤ) < Nat.card F := by exact_mod_cast Nat.card_pos
  omega


/- 1:15 nt0179_odd_merged_point_add_one -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_point_add_one [Finite F] (hchar : ringChar F ≠ 2)
  (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] (n : ℤ) :
  nt0179_odd_merged_point hchar W (n + 1) = nt0179_odd_merged_point hchar W n + nt0179_odd_merged_Q W := by
  rw [nt0179_odd_merged_point, nt0179_odd_merged_point, add_one_zsmul]
  abel


end

/- 0:38 nt0179_odd_merged_point_not_badAtInfinity -/
private lemma nt0179_odd_merged_point_not_badAtInfinity [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] (n : ℤ) :
    ¬nt0179_odd_merged_badAtInfinity W (nt0179_odd_merged_point hchar W n) := by
  refine Int.inductionOn' n 0 ?_ ?_ ?_
  · simpa [nt0179_odd_merged_point] using nt0179_odd_merged_pZero_not_badAtInfinity hchar W
  · intro k _ hk hbad
    apply hk
    apply (nt0179_odd_merged_badAtInfinity_add_Q_iff W (nt0179_odd_merged_point hchar W k)).mp
    rw [← nt0179_odd_merged_point_add_one hchar W k]
    exact hbad
  · intro k _ hk hbad
    apply hk
    have hstep := nt0179_odd_merged_point_add_one hchar W (k - 1)
    rw [show k - 1 + 1 = k by ring] at hstep
    rw [hstep]
    exact (nt0179_odd_merged_badAtInfinity_add_Q_iff W (nt0179_odd_merged_point hchar W (k - 1))).mpr hbad


/- 0:39 nt0179_odd_merged_d -/
private def nt0179_odd_merged_d [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] (n : ℤ) : ℕ :=
  match nt0179_odd_merged_point hchar W n with
  | 0 => 0
  | .some x _ _ => (RatFunc.num (x / nt0179_odd_merged_cubicRat W)).natDegree


/- 0:40 nt0179_odd_merged_num_natDegree_gt_denom_natDegree -/
private lemma nt0179_odd_merged_num_natDegree_gt_denom_natDegree [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic]
    {n : ℤ} {x y : RatFunc F}
    {hxy : (nt0179_odd_merged_twist W).toAffine.Nonsingular x y}
    (hn : nt0179_odd_merged_point hchar W n = .some x y hxy) :
    (RatFunc.denom (x / nt0179_odd_merged_cubicRat W)).natDegree <
      (RatFunc.num (x / nt0179_odd_merged_cubicRat W)).natDegree := by
  have hnotBad := nt0179_odd_merged_point_not_badAtInfinity hchar W n
  have hnotLe : ¬(nt0179_odd_merged_paperX W x).intDegree ≤ 0 := by
    intro hdegree
    apply hnotBad
    rw [hn]
    exact hdegree
  have hpos : 0 < (nt0179_odd_merged_paperX W x).intDegree := lt_of_not_ge hnotLe
  unfold nt0179_odd_merged_paperX RatFunc.intDegree at hpos
  omega


/- 0:41 nt0179_odd_merged_d_zero -/
private lemma nt0179_odd_merged_d_zero [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] :
    nt0179_odd_merged_d hchar W 0 = Nat.card F := by
  rw [nt0179_odd_merged_d, nt0179_odd_merged_point]
  simp only [zero_zsmul, add_zero, nt0179_odd_merged_P₀, WeierstrassCurve.Affine.Point.mk]
  have hx : nt0179_odd_merged_pZeroX W / nt0179_odd_merged_cubicRat W = RatFunc.X ^ Nat.card F := by
    rw [div_eq_iff (nt0179_odd_merged_cubicRat_ne_zero W)]
    simp only [nt0179_odd_merged_pZeroX]
    ring
  rw [hx]
  change
    (RatFunc.num ((algebraMap F[X] (RatFunc F) X) ^ Nat.card F)).natDegree =
      Nat.card F
  rw [← map_pow, RatFunc.num_algebraMap, Polynomial.natDegree_X_pow]


/- 0:42 nt0179_odd_merged_d_eq_zero_iff_point_eq_zero -/
private lemma nt0179_odd_merged_d_eq_zero_iff_point_eq_zero [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic]
    (n : ℤ) :
    nt0179_odd_merged_d hchar W n = 0 ↔ nt0179_odd_merged_point hchar W n = 0 := by
  cases hp : nt0179_odd_merged_point hchar W n with
  | zero =>
      constructor
      · exact fun _ ↦ WeierstrassCurve.Affine.Point.zero_def.symm
      · intro _
        simp [nt0179_odd_merged_d, hp]
  | some x y hxy =>
      have hdeg := nt0179_odd_merged_num_natDegree_gt_denom_natDegree hchar W hp
      constructor
      · intro hd
        simp only [nt0179_odd_merged_d, hp] at hd
        omega
      · exact fun hpzero ↦ (WeierstrassCurve.Affine.Point.some_ne_zero hxy hpzero).elim


/- 1:16 nt0179_odd_merged_Q_ne_zero -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_Q_ne_zero (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] :
  nt0179_odd_merged_Q W ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero _


end

/- 0:43 nt0179_odd_merged_noAdjacentZeros -/
private lemma nt0179_odd_merged_noAdjacentZeros [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] :
    ∀ n, nt0179_odd_merged_d hchar W n = 0 → nt0179_odd_merged_d hchar W (n + 1) = 0 → False := by
  intro n hn hn1
  have hp := (nt0179_odd_merged_d_eq_zero_iff_point_eq_zero hchar W n).mp hn
  have hp1 := (nt0179_odd_merged_d_eq_zero_iff_point_eq_zero hchar W (n + 1)).mp hn1
  apply nt0179_odd_merged_Q_ne_zero W
  have hs := nt0179_odd_merged_point_add_one hchar W n
  rw [hp, hp1] at hs
  simpa using hs.symm


/- 0:44 nt0179_odd_merged_frobeniusPolynomial -/
private def nt0179_odd_merged_frobeniusPolynomial [Finite F] : F[X] :=
  X ^ Nat.card F - X


/- 0:45 nt0179_odd_merged_eulerPolynomial -/
private def nt0179_odd_merged_eulerPolynomial [Finite F] (W : WeierstrassCurve F) : F[X] :=
  nt0179_odd_merged_cubic W ^ ((Nat.card F - 1) / 2)


/- 0:46 nt0179_odd_merged_minusOneNumerator -/
private def nt0179_odd_merged_minusOneNumerator [Finite F] (W : WeierstrassCurve F) : F[X] :=
  nt0179_odd_merged_cubic W * (nt0179_odd_merged_eulerPolynomial W + 1) ^ 2 -
    (C W.a₂ + X ^ Nat.card F + X) * nt0179_odd_merged_frobeniusPolynomial ^ 2


/- 0:47 nt0179_odd_merged_card_gt_three -/
private lemma nt0179_odd_merged_card_gt_three [Finite F] (hchar : ringChar F ≠ 2)
    (hcard : Nat.card F ≠ 3) : 3 < Nat.card F := by
  obtain ⟨k, hk⟩ := nt0179_odd_merged_card_odd hchar
  have hlarge := Finite.one_lt_card (α := F)
  omega


/- 0:48 nt0179_odd_merged_twice_half_card_sub_one -/
private lemma nt0179_odd_merged_twice_half_card_sub_one [Finite F] (hchar : ringChar F ≠ 2) :
    2 * ((Nat.card F - 1) / 2) = Nat.card F - 1 := by
  obtain ⟨k, hk⟩ := nt0179_odd_merged_card_odd hchar
  omega


/- 0:49 nt0179_odd_merged_twice_half_card_add_one -/
private lemma nt0179_odd_merged_twice_half_card_add_one [Finite F] (hchar : ringChar F ≠ 2) :
    2 * ((Nat.card F + 1) / 2) = Nat.card F + 1 := by
  obtain ⟨k, hk⟩ := nt0179_odd_merged_card_odd hchar
  omega


/- 1:17 nt0179_odd_merged_cubic_pow_card -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_cubic_pow_card [Finite F] (W : WeierstrassCurve F) :
  nt0179_odd_merged_cubic W ^ Nat.card F =
    X ^ (3 * Nat.card F) + C W.a₂ * X ^ (2 * Nat.card F) +
      C W.a₄ * X ^ Nat.card F + C W.a₆ := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  rw [← FiniteField.expand_card]
  simp only [nt0179_odd_merged_cubic, map_add, map_mul, map_pow, Polynomial.expand_X,
    Polynomial.expand_C]
  ring


end

/- 0:50 nt0179_odd_merged_minusOneNumerator_eq -/
private lemma nt0179_odd_merged_minusOneNumerator_eq [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) :
    nt0179_odd_merged_minusOneNumerator W =
      X ^ (2 * Nat.card F + 1) + X ^ (Nat.card F + 2) +
        C (2 * W.a₂) * X ^ (Nat.card F + 1) +
        C W.a₄ * X ^ Nat.card F +
        C 2 * nt0179_odd_merged_cubic W ^ ((Nat.card F + 1) / 2) + C W.a₄ * X +
        C (2 * W.a₆) := by
  have heven := nt0179_odd_merged_twice_half_card_sub_one (F := F) hchar
  have hpower :
      nt0179_odd_merged_cubic W * nt0179_odd_merged_eulerPolynomial W ^ 2 = nt0179_odd_merged_cubic W ^ Nat.card F := by
    rw [nt0179_odd_merged_eulerPolynomial, ← pow_mul]
    rw [show (Nat.card F - 1) / 2 * 2 = Nat.card F - 1 by
      rw [mul_comm, heven]]
    calc
      nt0179_odd_merged_cubic W * nt0179_odd_merged_cubic W ^ (Nat.card F - 1) =
          nt0179_odd_merged_cubic W ^ (Nat.card F - 1 + 1) := (pow_succ' _ _).symm
      _ = nt0179_odd_merged_cubic W ^ Nat.card F := by
        congr
        have hpos := Nat.card_pos (α := F)
        omega
  have hmiddle :
      nt0179_odd_merged_cubic W * (C 2 * nt0179_odd_merged_eulerPolynomial W) =
        C 2 * nt0179_odd_merged_cubic W ^ ((Nat.card F + 1) / 2) := by
    rw [nt0179_odd_merged_eulerPolynomial]
    have hadd : (Nat.card F - 1) / 2 + 1 = (Nat.card F + 1) / 2 := by
      obtain ⟨k, hk⟩ := nt0179_odd_merged_card_odd hchar
      omega
    rw [show nt0179_odd_merged_cubic W * (C 2 * nt0179_odd_merged_cubic W ^ ((Nat.card F - 1) / 2)) =
      C 2 * nt0179_odd_merged_cubic W ^ ((Nat.card F - 1) / 2 + 1) by ring]
    rw [hadd]
  unfold nt0179_odd_merged_minusOneNumerator
  rw [show (nt0179_odd_merged_eulerPolynomial W + 1) ^ 2 =
    nt0179_odd_merged_eulerPolynomial W ^ 2 + C 2 * nt0179_odd_merged_eulerPolynomial W + 1 by
      rw [Polynomial.C_ofNat]
      ring]
  rw [mul_add, mul_add, hpower, hmiddle, mul_one, nt0179_odd_merged_cubic_pow_card]
  unfold nt0179_odd_merged_frobeniusPolynomial
  simp only [nt0179_odd_merged_cubic, map_mul, map_ofNat]
  ring


/- 1:18 nt0179_odd_merged_natDegree_add_le_of_le -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_natDegree_add_le_of_le {p q : F[X]} {n : ℕ}
  (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
  (p + q).natDegree ≤ n :=
  (Polynomial.natDegree_add_le p q).trans (max_le hp hq)


end

/- 0:51 nt0179_odd_merged_minusOneNumerator_natDegree -/
private lemma nt0179_odd_merged_minusOneNumerator_natDegree [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    (hcard : Nat.card F ≠ 3) :
    (nt0179_odd_merged_minusOneNumerator W).natDegree = 2 * Nat.card F + 1 := by
  have hq := nt0179_odd_merged_card_gt_three (F := F) hchar hcard
  have hhalf := nt0179_odd_merged_twice_half_card_add_one (F := F) hchar
  let remainder : F[X] :=
    X ^ (Nat.card F + 2) +
      (C (2 * W.a₂) * X ^ (Nat.card F + 1) +
        (C W.a₄ * X ^ Nat.card F +
          (C 2 * nt0179_odd_merged_cubic W ^ ((Nat.card F + 1) / 2) +
            (C W.a₄ * X + C (2 * W.a₆)))))
  have hremainder : remainder.natDegree ≤ 2 * Nat.card F := by
    dsimp only [remainder]
    apply nt0179_odd_merged_natDegree_add_le_of_le
    · rw [Polynomial.natDegree_X_pow]
      omega
    apply nt0179_odd_merged_natDegree_add_le_of_le
    · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    apply nt0179_odd_merged_natDegree_add_le_of_le
    · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    apply nt0179_odd_merged_natDegree_add_le_of_le
    · calc
        (C 2 * nt0179_odd_merged_cubic W ^ ((Nat.card F + 1) / 2)).natDegree ≤
            (nt0179_odd_merged_cubic W ^ ((Nat.card F + 1) / 2)).natDegree :=
          Polynomial.natDegree_C_mul_le _ _
        _ = (Nat.card F + 1) / 2 * 3 := by
          rw [Polynomial.natDegree_pow, nt0179_odd_merged_cubic_natDegree]
        _ ≤ 2 * Nat.card F := by omega
    apply nt0179_odd_merged_natDegree_add_le_of_le
    · simpa only [pow_one] using
        (Polynomial.natDegree_C_mul_X_pow_le W.a₄ 1).trans (by omega)
    · rw [Polynomial.natDegree_C]
      omega
  have heq :
      nt0179_odd_merged_minusOneNumerator W = X ^ (2 * Nat.card F + 1) + remainder := by
    rw [nt0179_odd_merged_minusOneNumerator_eq hchar]
    dsimp only [remainder]
    ring
  rw [heq]
  have hlt :
      remainder.natDegree < (X ^ (2 * Nat.card F + 1) : F[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    omega
  calc
    (X ^ (2 * Nat.card F + 1) + remainder).natDegree =
        (X ^ (2 * Nat.card F + 1) : F[X]).natDegree :=
      Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt
    _ = 2 * Nat.card F + 1 := Polynomial.natDegree_X_pow _


/- 0:52 nt0179_odd_merged_pZeroX_ne_qX -/
private lemma nt0179_odd_merged_pZeroX_ne_qX [Finite F] (W : WeierstrassCurve F) :
    nt0179_odd_merged_pZeroX W ≠ nt0179_odd_merged_cubicRat W * RatFunc.X := by
  intro h
  have hpow : RatFunc.X ^ Nat.card F = RatFunc.X :=
    mul_left_cancel₀ (nt0179_odd_merged_cubicRat_ne_zero W) h
  have hdegree := congrArg RatFunc.intDegree hpow
  rw [nt0179_odd_merged_intDegree_pow RatFunc.X_ne_zero, RatFunc.intDegree_X] at hdegree
  simp only [mul_one] at hdegree
  have hcard := Finite.one_lt_card (α := F)
  omega


/- 0:53 nt0179_odd_merged_paperY_pZeroY -/
private lemma nt0179_odd_merged_paperY_pZeroY [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) :
    nt0179_odd_merged_paperY W (nt0179_odd_merged_pZeroY W) = nt0179_odd_merged_cubicRat W ^ ((Nat.card F - 1) / 2) := by
  have hexponent :
      (Nat.card F + 3) / 2 = (Nat.card F - 1) / 2 + 2 := by
    obtain ⟨k, hk⟩ := nt0179_odd_merged_card_odd hchar
    omega
  unfold nt0179_odd_merged_paperY nt0179_odd_merged_pZeroY
  rw [hexponent, pow_add]
  field_simp [nt0179_odd_merged_cubicRat_ne_zero W]


/- 0:54 nt0179_odd_merged_cubic_mul_eulerPolynomial -/
private lemma nt0179_odd_merged_cubic_mul_eulerPolynomial [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F) :
    nt0179_odd_merged_cubic W * nt0179_odd_merged_eulerPolynomial W = nt0179_odd_merged_cubic W ^ ((Nat.card F + 1) / 2) := by
  unfold nt0179_odd_merged_eulerPolynomial
  rw [show nt0179_odd_merged_cubic W * nt0179_odd_merged_cubic W ^ ((Nat.card F - 1) / 2) =
    nt0179_odd_merged_cubic W ^ ((Nat.card F - 1) / 2 + 1) by
      exact (pow_succ' _ _).symm]
  congr 1
  obtain ⟨k, hk⟩ := nt0179_odd_merged_card_odd hchar
  omega


/- 0:55 nt0179_odd_merged_minusOneNumerator_canceled_eq -/
private lemma nt0179_odd_merged_minusOneNumerator_canceled_eq [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F) :
    nt0179_odd_merged_minusOneNumerator W =
      (X + X ^ Nat.card F) * (C W.a₄ + X * X ^ Nat.card F) +
        C 2 * (C W.a₂ * X * X ^ Nat.card F + C W.a₆) +
        C 2 * nt0179_odd_merged_cubic W * nt0179_odd_merged_eulerPolynomial W := by
  rw [nt0179_odd_merged_minusOneNumerator_eq hchar]
  rw [show C 2 * nt0179_odd_merged_cubic W * nt0179_odd_merged_eulerPolynomial W =
    C 2 * (nt0179_odd_merged_cubic W * nt0179_odd_merged_eulerPolynomial W) by ring]
  rw [nt0179_odd_merged_cubic_mul_eulerPolynomial hchar]
  simp only [nt0179_odd_merged_cubic, map_mul, map_ofNat]
  ring


/- 0:56 nt0179_odd_merged_paperY_neg_pZeroY -/
private lemma nt0179_odd_merged_paperY_neg_pZeroY [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) :
    nt0179_odd_merged_paperY W ((nt0179_odd_merged_twist W).toAffine.negY (nt0179_odd_merged_pZeroX W) (nt0179_odd_merged_pZeroY W)) =
      -(nt0179_odd_merged_cubicRat W ^ ((Nat.card F - 1) / 2)) := by
  simp only [WeierstrassCurve.Affine.negY, nt0179_odd_merged_twist, zero_mul, sub_zero]
  rw [show nt0179_odd_merged_paperY W (-nt0179_odd_merged_pZeroY W) = -nt0179_odd_merged_paperY W (nt0179_odd_merged_pZeroY W) by
    unfold nt0179_odd_merged_paperY
    exact neg_div _ _]
  rw [nt0179_odd_merged_paperY_pZeroY hchar W]


/- 0:57 nt0179_odd_merged_algebraMap_minusOneNumerator -/
private lemma nt0179_odd_merged_algebraMap_minusOneNumerator [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F) :
    algebraMap F[X] (RatFunc F) (nt0179_odd_merged_minusOneNumerator W) =
      (RatFunc.X + RatFunc.X ^ Nat.card F) *
          (RatFunc.C W.a₄ + RatFunc.X * RatFunc.X ^ Nat.card F) +
        2 * (RatFunc.C W.a₂ * RatFunc.X * RatFunc.X ^ Nat.card F +
          RatFunc.C W.a₆) +
        2 * nt0179_odd_merged_cubicRat W * nt0179_odd_merged_cubicRat W ^ ((Nat.card F - 1) / 2) := by
  rw [nt0179_odd_merged_minusOneNumerator_canceled_eq hchar]
  simp only [map_add, map_mul, map_pow, map_ofNat, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C, nt0179_odd_merged_cubicRat, nt0179_odd_merged_eulerPolynomial]


/- 1:19 nt0179_odd_merged_algebraMap_frobeniusPolynomial -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_algebraMap_frobeniusPolynomial [Finite F] :
  algebraMap F[X] (RatFunc F) (nt0179_odd_merged_frobeniusPolynomial : F[X]) =
    RatFunc.X ^ Nat.card F - RatFunc.X := by
  simp [nt0179_odd_merged_frobeniusPolynomial, RatFunc.algebraMap_X]


end

/- 0:58 nt0179_odd_merged_paperX_negPZero_add_Q -/
private lemma nt0179_odd_merged_paperX_negPZero_add_Q [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] :
    nt0179_odd_merged_paperX W
        ((nt0179_odd_merged_twist W).toAffine.addX (nt0179_odd_merged_pZeroX W) (nt0179_odd_merged_cubicRat W * RatFunc.X)
          ((nt0179_odd_merged_twist W).toAffine.slope (nt0179_odd_merged_pZeroX W) (nt0179_odd_merged_cubicRat W * RatFunc.X)
            ((nt0179_odd_merged_twist W).toAffine.negY (nt0179_odd_merged_pZeroX W) (nt0179_odd_merged_pZeroY W))
            (nt0179_odd_merged_cubicRat W ^ 2))) =
      algebraMap F[X] (RatFunc F) (nt0179_odd_merged_minusOneNumerator W) /
        algebraMap F[X] (RatFunc F) (nt0179_odd_merged_frobeniusPolynomial : F[X]) ^ 2 := by
  have hp : (nt0179_odd_merged_twist W).toAffine.Nonsingular (nt0179_odd_merged_pZeroX W) (nt0179_odd_merged_pZeroY W) :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      (nt0179_odd_merged_pZero_equation hchar W)
  have hneg : (nt0179_odd_merged_twist W).toAffine.Nonsingular (nt0179_odd_merged_pZeroX W)
      ((nt0179_odd_merged_twist W).toAffine.negY (nt0179_odd_merged_pZeroX W) (nt0179_odd_merged_pZeroY W)) :=
    ((nt0179_odd_merged_twist W).toAffine.nonsingular_neg _ _).mpr hp
  rw [nt0179_odd_merged_paperX_addX_Q_canceled W hneg (nt0179_odd_merged_pZeroX_ne_qX W)]
  rw [nt0179_odd_merged_paperX_pZeroX, nt0179_odd_merged_paperY_neg_pZeroY hchar W]
  rw [nt0179_odd_merged_algebraMap_minusOneNumerator hchar, nt0179_odd_merged_algebraMap_frobeniusPolynomial]
  ring


/- 0:59 nt0179_odd_merged_point_neg_one_eq_some -/
private lemma nt0179_odd_merged_point_neg_one_eq_some [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] :
    ∃ y hxy, nt0179_odd_merged_point hchar W (-1) =
      .some
        ((nt0179_odd_merged_twist W).toAffine.addX (nt0179_odd_merged_pZeroX W) (nt0179_odd_merged_cubicRat W * RatFunc.X)
          ((nt0179_odd_merged_twist W).toAffine.slope (nt0179_odd_merged_pZeroX W) (nt0179_odd_merged_cubicRat W * RatFunc.X)
            ((nt0179_odd_merged_twist W).toAffine.negY (nt0179_odd_merged_pZeroX W) (nt0179_odd_merged_pZeroY W))
            (nt0179_odd_merged_cubicRat W ^ 2))) y hxy := by
  have hp : (nt0179_odd_merged_twist W).toAffine.Nonsingular (nt0179_odd_merged_pZeroX W) (nt0179_odd_merged_pZeroY W) :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      (nt0179_odd_merged_pZero_equation hchar W)
  have hneg : (nt0179_odd_merged_twist W).toAffine.Nonsingular (nt0179_odd_merged_pZeroX W)
      ((nt0179_odd_merged_twist W).toAffine.negY (nt0179_odd_merged_pZeroX W) (nt0179_odd_merged_pZeroY W)) :=
    ((nt0179_odd_merged_twist W).toAffine.nonsingular_neg _ _).mpr hp
  have hnegP :
      -nt0179_odd_merged_P₀ hchar W = .some (nt0179_odd_merged_pZeroX W)
        ((nt0179_odd_merged_twist W).toAffine.negY (nt0179_odd_merged_pZeroX W) (nt0179_odd_merged_pZeroY W)) hneg := by
    rw [show nt0179_odd_merged_P₀ hchar W = .some (nt0179_odd_merged_pZeroX W) (nt0179_odd_merged_pZeroY W) hp from rfl]
    rw [WeierstrassCurve.Affine.Point.neg_some]
  have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne
    (W := (nt0179_odd_merged_twist W).toAffine) (nt0179_odd_merged_pZeroX_ne_qX W)
    (h₁ := hneg)
    (h₂ := WeierstrassCurve.Affine.equation_iff_nonsingular.mp (nt0179_odd_merged_q_equation W))
  rw [← hnegP, ← show nt0179_odd_merged_Q W = .some (nt0179_odd_merged_cubicRat W * RatFunc.X)
    (nt0179_odd_merged_cubicRat W ^ 2) _ from rfl] at hadd
  have hpoint : nt0179_odd_merged_point hchar W (-1) = -(-nt0179_odd_merged_P₀ hchar W + nt0179_odd_merged_Q W) := by
    unfold nt0179_odd_merged_point
    simp only [neg_one_zsmul]
    abel
  rw [hpoint, hadd, WeierstrassCurve.Affine.Point.neg_some]
  exact ⟨_, _, rfl⟩


/- 0:60 nt0179_odd_merged_squareFiber -/
private def nt0179_odd_merged_squareFiber (W : WeierstrassCurve F) (x : F) :=
  {y : F // y ^ 2 = (nt0179_odd_merged_cubic W).eval x}


/- 0:61 squareFiberFinite -/
private instance squareFiberFinite [Finite F] (W : WeierstrassCurve F)
    (x : F) : Finite (nt0179_odd_merged_squareFiber W x) := by
  unfold nt0179_odd_merged_squareFiber
  infer_instance


/- 0:62 nt0179_odd_merged_eval_eulerPolynomial -/
private lemma nt0179_odd_merged_eval_eulerPolynomial [Fintype F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) (x : F) :
    (nt0179_odd_merged_eulerPolynomial W).eval x =
      ((quadraticChar F) ((nt0179_odd_merged_cubic W).eval x) : F) := by
  have hhalf :
      Fintype.card F / 2 = (Fintype.card F - 1) / 2 := by
    rw [← Nat.card_eq_fintype_card]
    obtain ⟨k, hk⟩ := nt0179_odd_merged_card_odd hchar
    omega
  have hcriterion :=
    quadraticChar_eq_pow_of_char_ne_two' hchar ((nt0179_odd_merged_cubic W).eval x)
  rw [hhalf] at hcriterion
  unfold nt0179_odd_merged_eulerPolynomial
  rw [eval_pow, Nat.card_eq_fintype_card]
  exact hcriterion.symm


/- 0:63 nt0179_odd_merged_eval_eulerPolynomial_eq_zero -/
private lemma nt0179_odd_merged_eval_eulerPolynomial_eq_zero [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F) (x : F)
    (hzero : (nt0179_odd_merged_cubic W).eval x = 0) :
    (nt0179_odd_merged_eulerPolynomial W).eval x = 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [nt0179_odd_merged_eval_eulerPolynomial hchar, hzero]
  simp


/- 0:64 nt0179_odd_merged_eval_eulerPolynomial_eq_one -/
private lemma nt0179_odd_merged_eval_eulerPolynomial_eq_one [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F) (x : F)
    (hzero : (nt0179_odd_merged_cubic W).eval x ≠ 0)
    (hsquare : IsSquare ((nt0179_odd_merged_cubic W).eval x)) :
    (nt0179_odd_merged_eulerPolynomial W).eval x = 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [nt0179_odd_merged_eval_eulerPolynomial hchar]
  rw [(quadraticChar_one_iff_isSquare hzero).mpr hsquare]
  simp


/- 0:65 nt0179_odd_merged_eval_eulerPolynomial_eq_neg_one -/
private lemma nt0179_odd_merged_eval_eulerPolynomial_eq_neg_one [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F) (x : F)
    (hsquare : ¬IsSquare ((nt0179_odd_merged_cubic W).eval x)) :
    (nt0179_odd_merged_eulerPolynomial W).eval x = -1 := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [nt0179_odd_merged_eval_eulerPolynomial hchar]
  rw [quadraticChar_neg_one_iff_not_isSquare.mpr hsquare]
  simp


/- 1:20 nt0179_odd_merged_two_ne_zero_of_ringChar_ne_two -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_two_ne_zero_of_ringChar_ne_two (hchar : ringChar F ≠ 2) :
  (2 : F) ≠ 0 := by
  let _ : CharP F (ringChar F) := ringChar.charP F
  intro htwo
  have hdvd : ringChar F ∣ 2 :=
    (CharP.cast_eq_zero_iff F (ringChar F) 2).mp htwo
  obtain hone | htwoChar := (Nat.dvd_prime Nat.prime_two).mp hdvd
  · have hcast : ((1 : ℕ) : F) = 0 :=
    (CharP.cast_eq_zero_iff F (ringChar F) 1).mpr (by simp [hone])
    exact (one_ne_zero : (1 : F) ≠ 0) (by simpa only [Nat.cast_one] using hcast)
  · exact hchar htwoChar


end

/- 1:21 nt0179_odd_merged_squareFiber_natCard_eq_one -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_squareFiber_natCard_eq_one [Finite F] (W : WeierstrassCurve F)
  (x : F) (hzero : (nt0179_odd_merged_cubic W).eval x = 0) :
  Nat.card (nt0179_odd_merged_squareFiber W x) = 1 := by
  let _ : Nonempty (nt0179_odd_merged_squareFiber W x) :=
    ⟨⟨0, by simp [hzero]⟩⟩
  let _ : Subsingleton (nt0179_odd_merged_squareFiber W x) := ⟨by
    intro y z
    apply Subtype.ext
    have hy : y.1 = 0 := sq_eq_zero_iff.mp (by simpa [hzero] using y.2)
    have hz : z.1 = 0 := sq_eq_zero_iff.mp (by simpa [hzero] using z.2)
    rw [hy, hz]⟩
  exact Nat.card_unique


end

/- 1:22 nt0179_odd_merged_squareFiber_natCard_eq_two -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_squareFiber_natCard_eq_two [Finite F]
  (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F) (x : F)
  (hzero : (nt0179_odd_merged_cubic W).eval x ≠ 0)
  (hsquare : IsSquare ((nt0179_odd_merged_cubic W).eval x)) :
  Nat.card (nt0179_odd_merged_squareFiber W x) = 2 := by
  classical
  obtain ⟨r, hr⟩ := hsquare
  have hrpow : r ^ 2 = (nt0179_odd_merged_cubic W).eval x := by
    simpa [pow_two] using hr.symm
  have hrzero : r ≠ 0 := by
    intro hr0
    apply hzero
    rw [← hrpow, hr0]
    simp
  have hneg : -r ≠ r := by
    intro h
    have htwo := nt0179_odd_merged_two_ne_zero_of_ringChar_ne_two (F := F) hchar
    have hadd : r + r = 0 := by
      calc
        r + r = -r + r := congrArg (fun z : F ↦ z + r) h.symm
        _ = 0 := neg_add_cancel r
    have hproduct : (2 : F) * r = 0 := by
      rwa [two_mul]
    exact hrzero ((mul_eq_zero.mp hproduct).resolve_left htwo)
  let e : nt0179_odd_merged_squareFiber W x ≃ Bool :=
    { toFun := fun y ↦ if y.1 = r then true else false
      invFun := fun b ↦ match b with
        | true => ⟨r, hrpow⟩
        | false => ⟨-r, by simpa using hrpow⟩
      left_inv := by
        intro y
        have hy : y.1 = r ∨ y.1 = -r :=
          (sq_eq_sq_iff_eq_or_eq_neg).mp (y.2.trans hrpow.symm)
        apply Subtype.ext
        obtain hy | hy := hy
        · simp [hy]
        · simp [hy, hneg]
      right_inv := by
        intro b
        cases b <;> simp [hneg] }
  simpa using Nat.card_congr e


end

/- 1:23 nt0179_odd_merged_squareFiber_natCard_eq_zero -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_squareFiber_natCard_eq_zero [Finite F]
  (W : WeierstrassCurve F) (x : F)
  (hsquare : ¬IsSquare ((nt0179_odd_merged_cubic W).eval x)) :
  Nat.card (nt0179_odd_merged_squareFiber W x) = 0 := by
  let _ : IsEmpty (nt0179_odd_merged_squareFiber W x) := ⟨fun y ↦ hsquare ⟨y.1, by
    simpa [pow_two] using y.2.symm⟩⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)


end

/- 1:24 nt0179_odd_merged_eval_frobeniusPolynomial -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_eval_frobeniusPolynomial [Finite F] (x : F) :
  (nt0179_odd_merged_frobeniusPolynomial : F[X]).eval x = 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  unfold nt0179_odd_merged_frobeniusPolynomial
  rw [eval_sub, eval_pow, eval_X, Nat.card_eq_fintype_card,
    FiniteField.pow_card, sub_self]


end

/- 0:66 nt0179_odd_merged_eval_derivative_minusOneNumerator_of_cubic_eq_zero -/
private lemma nt0179_odd_merged_eval_derivative_minusOneNumerator_of_cubic_eq_zero [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F) (x : F)
    (hzero : (nt0179_odd_merged_cubic W).eval x = 0) :
    (nt0179_odd_merged_minusOneNumerator W).derivative.eval x = (nt0179_odd_merged_cubic W).derivative.eval x := by
  have heuler := nt0179_odd_merged_eval_eulerPolynomial_eq_zero hchar W x hzero
  have hfrobenius := nt0179_odd_merged_eval_frobeniusPolynomial (F := F) x
  unfold nt0179_odd_merged_minusOneNumerator
  simp only [derivative_sub, derivative_mul, derivative_pow, derivative_add,
    derivative_one, eval_sub, eval_add, eval_mul, eval_pow, eval_one]
  rw [hzero, heuler, hfrobenius]
  ring


/- 0:67 nt0179_odd_merged_eval_derivative_cubic_ne_zero -/
private lemma nt0179_odd_merged_eval_derivative_cubic_ne_zero
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic]
    (x : F) (hzero : (nt0179_odd_merged_cubic W).eval x = 0) :
    (nt0179_odd_merged_cubic W).derivative.eval x ≠ 0 := by
  intro hderivative
  obtain ⟨u, v, huv⟩ :=
    (Polynomial.separable_def (nt0179_odd_merged_cubic W)).mp (nt0179_odd_merged_cubic_separable W)
  have heval := congrArg (Polynomial.eval x) huv
  simp only [eval_add, eval_mul, eval_one] at heval
  rw [hzero, hderivative] at heval
  simp at heval


/- 0:68 nt0179_odd_merged_minusOneNumerator_ne_zero -/
private lemma nt0179_odd_merged_minusOneNumerator_ne_zero [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    (hcard : Nat.card F ≠ 3) : nt0179_odd_merged_minusOneNumerator W ≠ 0 := by
  intro hzero
  have hdegree := nt0179_odd_merged_minusOneNumerator_natDegree hchar W hcard
  rw [hzero] at hdegree
  simp at hdegree


/- 1:25 nt0179_odd_merged_eval_minusOneNumerator -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_eval_minusOneNumerator [Finite F]
  (W : WeierstrassCurve F) (x : F) :
  (nt0179_odd_merged_minusOneNumerator W).eval x =
    (nt0179_odd_merged_cubic W).eval x * ((nt0179_odd_merged_eulerPolynomial W).eval x + 1) ^ 2 := by
  unfold nt0179_odd_merged_minusOneNumerator
  simp only [eval_sub, eval_mul, eval_pow, eval_add, eval_one]
  rw [nt0179_odd_merged_eval_frobeniusPolynomial]
  ring


end

/- 1:26 nt0179_odd_merged_eval_derivative_eq_zero_of_sq_dvd -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_eval_derivative_eq_zero_of_sq_dvd {p : F[X]} {x : F}
  (hdiv : (X - C x) ^ 2 ∣ p) : p.derivative.eval x = 0 := by
  obtain ⟨q, rfl⟩ := hdiv
  simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X,
    derivative_C, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  ring


end

/- 0:69 nt0179_odd_merged_rootMultiplicity_minusOneNumerator_eq_one -/
private lemma nt0179_odd_merged_rootMultiplicity_minusOneNumerator_eq_one [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] (hcard : Nat.card F ≠ 3)
    (x : F) (hzero : (nt0179_odd_merged_cubic W).eval x = 0) :
    Polynomial.rootMultiplicity x (nt0179_odd_merged_minusOneNumerator W) = 1 := by
  have hB := nt0179_odd_merged_minusOneNumerator_ne_zero hchar W hcard
  have hroot : (nt0179_odd_merged_minusOneNumerator W).IsRoot x := by
    change (nt0179_odd_merged_minusOneNumerator W).eval x = 0
    rw [nt0179_odd_merged_eval_minusOneNumerator, hzero]
    ring
  have hlower : 1 ≤ Polynomial.rootMultiplicity x (nt0179_odd_merged_minusOneNumerator W) := by
    rw [Polynomial.le_rootMultiplicity_iff hB]
    simpa using (Polynomial.dvd_iff_isRoot.mpr hroot)
  have hupper : Polynomial.rootMultiplicity x (nt0179_odd_merged_minusOneNumerator W) ≤ 1 := by
    rw [Polynomial.rootMultiplicity_le_iff hB]
    intro hsquare
    have hderivative := nt0179_odd_merged_eval_derivative_eq_zero_of_sq_dvd hsquare
    rw [nt0179_odd_merged_eval_derivative_minusOneNumerator_of_cubic_eq_zero hchar W x hzero]
      at hderivative
    exact nt0179_odd_merged_eval_derivative_cubic_ne_zero W x hzero hderivative
  omega


/- 0:70 nt0179_odd_merged_rootMultiplicity_minusOneNumerator_eq_zero -/
private lemma nt0179_odd_merged_rootMultiplicity_minusOneNumerator_eq_zero [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    (x : F) (hzero : (nt0179_odd_merged_cubic W).eval x ≠ 0)
    (hsquare : IsSquare ((nt0179_odd_merged_cubic W).eval x)) :
    Polynomial.rootMultiplicity x (nt0179_odd_merged_minusOneNumerator W) = 0 := by
  apply Polynomial.rootMultiplicity_eq_zero
  intro hroot
  have heuler := nt0179_odd_merged_eval_eulerPolynomial_eq_one hchar W x hzero hsquare
  have htwo := nt0179_odd_merged_two_ne_zero_of_ringChar_ne_two (F := F) hchar
  have hsum : (1 + 1 : F) ≠ 0 := by
    intro h
    apply htwo
    norm_num at h ⊢
    exact h
  have heval : (nt0179_odd_merged_minusOneNumerator W).eval x ≠ 0 := by
    rw [nt0179_odd_merged_eval_minusOneNumerator, heuler]
    exact mul_ne_zero hzero (pow_ne_zero 2 hsum)
  exact heval hroot


/- 0:71 nt0179_odd_merged_sq_X_sub_C_dvd_minusOneNumerator -/
private lemma nt0179_odd_merged_sq_X_sub_C_dvd_minusOneNumerator [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    (x : F) (hsquare : ¬IsSquare ((nt0179_odd_merged_cubic W).eval x)) :
    (X - C x) ^ 2 ∣ nt0179_odd_merged_minusOneNumerator W := by
  have heuler := nt0179_odd_merged_eval_eulerPolynomial_eq_neg_one hchar W x hsquare
  have heulerRoot : (nt0179_odd_merged_eulerPolynomial W + 1).IsRoot x := by
    simp only [IsRoot, eval_add, eval_one, heuler]
    ring
  have hfrobeniusRoot : (nt0179_odd_merged_frobeniusPolynomial : F[X]).IsRoot x :=
    nt0179_odd_merged_eval_frobeniusPolynomial x
  obtain ⟨u, hu⟩ := Polynomial.dvd_iff_isRoot.mpr heulerRoot
  obtain ⟨v, hv⟩ := Polynomial.dvd_iff_isRoot.mpr hfrobeniusRoot
  refine ⟨nt0179_odd_merged_cubic W * u ^ 2 - (C W.a₂ + X ^ Nat.card F + X) * v ^ 2, ?_⟩
  unfold nt0179_odd_merged_minusOneNumerator
  rw [hu, hv]
  ring


/- 0:72 nt0179_odd_merged_minusOneGCD -/
private def nt0179_odd_merged_minusOneGCD [Finite F] (W : WeierstrassCurve F) : F[X] :=
  gcd (nt0179_odd_merged_minusOneNumerator W) (nt0179_odd_merged_frobeniusPolynomial ^ 2)


/- 1:27 nt0179_odd_merged_count_roots_frobeniusPolynomial -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_count_roots_frobeniusPolynomial [Finite F] (x : F) :
  Multiset.count x (nt0179_odd_merged_frobeniusPolynomial : F[X]).roots = 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  unfold nt0179_odd_merged_frobeniusPolynomial
  rw [Nat.card_eq_fintype_card, FiniteField.roots_X_pow_card_sub_X]
  simp


end

/- 1:28 nt0179_odd_merged_count_roots_frobeniusPolynomial_sq -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_count_roots_frobeniusPolynomial_sq [Finite F] (x : F) :
  Multiset.count x ((nt0179_odd_merged_frobeniusPolynomial : F[X]) ^ 2).roots = 2 := by
  rw [Polynomial.roots_pow, Multiset.count_nsmul,
    nt0179_odd_merged_count_roots_frobeniusPolynomial]


end

/- 1:29 nt0179_odd_merged_frobeniusPolynomial_ne_zero -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_frobeniusPolynomial_ne_zero [Finite F] :
  (nt0179_odd_merged_frobeniusPolynomial : F[X]) ≠ 0 := by
  intro hzero
  have hcount := nt0179_odd_merged_count_roots_frobeniusPolynomial (F := F) 0
  rw [hzero] at hcount
  simp at hcount


end

/- 0:73 nt0179_odd_merged_count_roots_minusOneGCD -/
private lemma nt0179_odd_merged_count_roots_minusOneGCD [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] (hcard : Nat.card F ≠ 3)
    (x : F) :
    Multiset.count x (nt0179_odd_merged_minusOneGCD W).roots =
      2 - Nat.card (nt0179_odd_merged_squareFiber W x) := by
  have hB := nt0179_odd_merged_minusOneNumerator_ne_zero hchar W hcard
  have hL : (nt0179_odd_merged_frobeniusPolynomial : F[X]) ≠ 0 :=
    nt0179_odd_merged_frobeniusPolynomial_ne_zero
  have hLsq : (nt0179_odd_merged_frobeniusPolynomial : F[X]) ^ 2 ≠ 0 := pow_ne_zero 2 hL
  have hG : nt0179_odd_merged_minusOneGCD W ≠ 0 := by
    intro hzero
    unfold nt0179_odd_merged_minusOneGCD at hzero
    exact hB ((gcd_eq_zero_iff _ _).mp hzero).1
  have hGdivB : nt0179_odd_merged_minusOneGCD W ∣ nt0179_odd_merged_minusOneNumerator W := by
    unfold nt0179_odd_merged_minusOneGCD
    exact gcd_dvd_left _ _
  have hGdivL : nt0179_odd_merged_minusOneGCD W ∣ (nt0179_odd_merged_frobeniusPolynomial : F[X]) ^ 2 := by
    unfold nt0179_odd_merged_minusOneGCD
    exact gcd_dvd_right _ _
  have hlinearL : X - C x ∣ (nt0179_odd_merged_frobeniusPolynomial : F[X]) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    exact nt0179_odd_merged_eval_frobeniusPolynomial x
  have hlinearLsq : (X - C x) ^ 2 ∣ (nt0179_odd_merged_frobeniusPolynomial : F[X]) ^ 2 :=
    pow_dvd_pow_of_dvd hlinearL 2
  by_cases hzero : (nt0179_odd_merged_cubic W).eval x = 0
  · have hlinearB : X - C x ∣ nt0179_odd_merged_minusOneNumerator W := by
      apply Polynomial.dvd_iff_isRoot.mpr
      change (nt0179_odd_merged_minusOneNumerator W).eval x = 0
      rw [nt0179_odd_merged_eval_minusOneNumerator, hzero]
      ring
    have hlinearL' : X - C x ∣ (nt0179_odd_merged_frobeniusPolynomial : F[X]) ^ 2 := by
      exact hlinearL.trans ⟨nt0179_odd_merged_frobeniusPolynomial, by ring⟩
    have hcommon : X - C x ∣ nt0179_odd_merged_minusOneGCD W := by
      unfold nt0179_odd_merged_minusOneGCD
      exact dvd_gcd hlinearB hlinearL'
    have hlower : 1 ≤ Polynomial.rootMultiplicity x (nt0179_odd_merged_minusOneGCD W) := by
      rw [Polynomial.le_rootMultiplicity_iff hG]
      simpa using hcommon
    have hupper : Polynomial.rootMultiplicity x (nt0179_odd_merged_minusOneGCD W) ≤ 1 := by
      calc
        Polynomial.rootMultiplicity x (nt0179_odd_merged_minusOneGCD W) ≤
            Polynomial.rootMultiplicity x (nt0179_odd_merged_minusOneNumerator W) :=
          Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hB hGdivB x
        _ = 1 := nt0179_odd_merged_rootMultiplicity_minusOneNumerator_eq_one
          hchar W hcard x hzero
    have hroot : Polynomial.rootMultiplicity x (nt0179_odd_merged_minusOneGCD W) = 1 :=
      le_antisymm hupper hlower
    rw [Polynomial.count_roots, hroot,
      nt0179_odd_merged_squareFiber_natCard_eq_one W x hzero]
  · by_cases hsquare : IsSquare ((nt0179_odd_merged_cubic W).eval x)
    · have hupper : Polynomial.rootMultiplicity x (nt0179_odd_merged_minusOneGCD W) ≤ 0 := by
        calc
          Polynomial.rootMultiplicity x (nt0179_odd_merged_minusOneGCD W) ≤
              Polynomial.rootMultiplicity x (nt0179_odd_merged_minusOneNumerator W) :=
            Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hB hGdivB x
          _ = 0 := nt0179_odd_merged_rootMultiplicity_minusOneNumerator_eq_zero
            hchar W x hzero hsquare
      have hroot : Polynomial.rootMultiplicity x (nt0179_odd_merged_minusOneGCD W) = 0 :=
        Nat.eq_zero_of_le_zero hupper
      rw [Polynomial.count_roots, hroot,
        nt0179_odd_merged_squareFiber_natCard_eq_two hchar W x hzero hsquare]
    · have hcommon : (X - C x) ^ 2 ∣ nt0179_odd_merged_minusOneGCD W := by
        unfold nt0179_odd_merged_minusOneGCD
        exact dvd_gcd
          (nt0179_odd_merged_sq_X_sub_C_dvd_minusOneNumerator hchar W x hsquare) hlinearLsq
      have hlower : 2 ≤ Polynomial.rootMultiplicity x (nt0179_odd_merged_minusOneGCD W) :=
        (Polynomial.le_rootMultiplicity_iff hG).mpr hcommon
      have hrootL :
          Polynomial.rootMultiplicity x ((nt0179_odd_merged_frobeniusPolynomial : F[X]) ^ 2) = 2 := by
        rw [← Polynomial.count_roots]
        exact nt0179_odd_merged_count_roots_frobeniusPolynomial_sq x
      have hupper : Polynomial.rootMultiplicity x (nt0179_odd_merged_minusOneGCD W) ≤ 2 := by
        calc
          Polynomial.rootMultiplicity x (nt0179_odd_merged_minusOneGCD W) ≤
              Polynomial.rootMultiplicity x ((nt0179_odd_merged_frobeniusPolynomial : F[X]) ^ 2) :=
            Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hLsq hGdivL x
          _ = 2 := hrootL
      have hroot : Polynomial.rootMultiplicity x (nt0179_odd_merged_minusOneGCD W) = 2 :=
        le_antisymm hupper hlower
      rw [Polynomial.count_roots, hroot,
        nt0179_odd_merged_squareFiber_natCard_eq_zero W x hsquare]


/- 1:30 nt0179_odd_merged_squareFiber_natCard_le_two -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_squareFiber_natCard_le_two [Finite F]
  (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F) (x : F) :
  Nat.card (nt0179_odd_merged_squareFiber W x) ≤ 2 := by
  by_cases hzero : (nt0179_odd_merged_cubic W).eval x = 0
  · rw [nt0179_odd_merged_squareFiber_natCard_eq_one W x hzero]
    omega
  by_cases hsquare : IsSquare ((nt0179_odd_merged_cubic W).eval x)
  · rw [nt0179_odd_merged_squareFiber_natCard_eq_two hchar W x hzero hsquare]
  · rw [nt0179_odd_merged_squareFiber_natCard_eq_zero W x hsquare]
    omega


end

/- 1:31 nt0179_odd_merged_frobeniusPolynomial_splits -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_frobeniusPolynomial_splits [Finite F] :
  (nt0179_odd_merged_frobeniusPolynomial : F[X]).Splits := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [Polynomial.splits_iff_card_roots]
  unfold nt0179_odd_merged_frobeniusPolynomial
  rw [Nat.card_eq_fintype_card, FiniteField.roots_X_pow_card_sub_X,
    FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card]
  simp


end

/- 0:74 nt0179_odd_merged_minusOneGCD_natDegree -/
private lemma nt0179_odd_merged_minusOneGCD_natDegree [Fintype F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] (hcard : Nat.card F ≠ 3) :
    (nt0179_odd_merged_minusOneGCD W).natDegree =
      ∑ x : F, (2 - Nat.card (nt0179_odd_merged_squareFiber W x)) := by
  have hL : (nt0179_odd_merged_frobeniusPolynomial : F[X]) ≠ 0 :=
    nt0179_odd_merged_frobeniusPolynomial_ne_zero
  have hLsq : (nt0179_odd_merged_frobeniusPolynomial : F[X]) ^ 2 ≠ 0 := pow_ne_zero 2 hL
  have hGdivL : nt0179_odd_merged_minusOneGCD W ∣ (nt0179_odd_merged_frobeniusPolynomial : F[X]) ^ 2 := by
    unfold nt0179_odd_merged_minusOneGCD
    exact gcd_dvd_right _ _
  have hsplit : (nt0179_odd_merged_minusOneGCD W).Splits :=
    (nt0179_odd_merged_frobeniusPolynomial_splits (F := F)).pow 2 |>.of_dvd hLsq hGdivL
  have hsum :
      (∑ x : F, Multiset.count x (nt0179_odd_merged_minusOneGCD W).roots) =
        (nt0179_odd_merged_minusOneGCD W).roots.card := by
    simpa using (Multiset.sum_count_eq_card
      (s := Finset.univ) (m := (nt0179_odd_merged_minusOneGCD W).roots) (by simp))
  calc
    (nt0179_odd_merged_minusOneGCD W).natDegree = (nt0179_odd_merged_minusOneGCD W).roots.card :=
      hsplit.natDegree_eq_card_roots
    _ = ∑ x : F, Multiset.count x (nt0179_odd_merged_minusOneGCD W).roots := hsum.symm
    _ = ∑ x : F, (2 - Nat.card (nt0179_odd_merged_squareFiber W x)) := by
      apply Finset.sum_congr rfl
      intro x _
      exact nt0179_odd_merged_count_roots_minusOneGCD hchar W hcard x


/- 0:75 nt0179_odd_merged_minusOneGCD_natDegree_add_fiber_sum -/
private lemma nt0179_odd_merged_minusOneGCD_natDegree_add_fiber_sum [Fintype F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] (hcard : Nat.card F ≠ 3) :
    (nt0179_odd_merged_minusOneGCD W).natDegree + ∑ x : F, Nat.card (nt0179_odd_merged_squareFiber W x) =
      2 * Nat.card F := by
  rw [nt0179_odd_merged_minusOneGCD_natDegree hchar W hcard]
  rw [← Finset.sum_add_distrib]
  calc
    (∑ x : F, (2 - Nat.card (nt0179_odd_merged_squareFiber W x) +
        Nat.card (nt0179_odd_merged_squareFiber W x))) = ∑ _x : F, 2 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Nat.sub_add_cancel (nt0179_odd_merged_squareFiber_natCard_le_two hchar W x)]
    _ = 2 * Nat.card F := by
      simp [Nat.card_eq_fintype_card, mul_comm]


/- 0:76 nt0179_odd_merged_equation_iff_square -/
private lemma nt0179_odd_merged_equation_iff_square (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] (x y : F) :
    W.toAffine.Equation x y ↔ y ^ 2 = (nt0179_odd_merged_cubic W).eval x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.a₁_of_isCharNeTwoNF,
    WeierstrassCurve.a₃_of_isCharNeTwoNF, zero_mul]
  simp only [nt0179_odd_merged_cubic, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  simp


/- 0:77 nt0179_odd_merged_affineSolutionsEquivSquareFibers -/
private def nt0179_odd_merged_affineSolutionsEquivSquareFibers (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] :
    {xy : F × F // W.toAffine.Equation xy.1 xy.2} ≃
      Σ x : F, nt0179_odd_merged_squareFiber W x where
  toFun xy := ⟨xy.1.1, ⟨xy.1.2, (nt0179_odd_merged_equation_iff_square W _ _).mp xy.2⟩⟩
  invFun xy := ⟨(xy.1, xy.2.1), (nt0179_odd_merged_equation_iff_square W _ _).mpr xy.2.2⟩
  left_inv xy := by
    apply Subtype.ext
    rfl
  right_inv xy := by
    cases xy
    rfl


/- 0:78 nt0179_odd_merged_minusOneQuotient_natDegree -/
private lemma nt0179_odd_merged_minusOneQuotient_natDegree [Fintype F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] (hcard : Nat.card F ≠ 3) :
    (nt0179_odd_merged_minusOneNumerator W / nt0179_odd_merged_minusOneGCD W).natDegree =
      (∑ x : F, Nat.card (nt0179_odd_merged_squareFiber W x)) + 1 := by
  have hB := nt0179_odd_merged_minusOneNumerator_ne_zero hchar W hcard
  have hG : nt0179_odd_merged_minusOneGCD W ≠ 0 := by
    intro hzero
    unfold nt0179_odd_merged_minusOneGCD at hzero
    exact hB ((gcd_eq_zero_iff _ _).mp hzero).1
  have hGdivB : nt0179_odd_merged_minusOneGCD W ∣ nt0179_odd_merged_minusOneNumerator W := by
    unfold nt0179_odd_merged_minusOneGCD
    exact gcd_dvd_left _ _
  have hmulB :
      nt0179_odd_merged_minusOneGCD W * (nt0179_odd_merged_minusOneNumerator W / nt0179_odd_merged_minusOneGCD W) =
        nt0179_odd_merged_minusOneNumerator W :=
    EuclideanDomain.mul_div_cancel' hG hGdivB
  have hquotB : nt0179_odd_merged_minusOneNumerator W / nt0179_odd_merged_minusOneGCD W ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hmulB
    exact hB hmulB.symm
  have hdegreeProduct := Polynomial.natDegree_mul hG hquotB
  rw [hmulB, nt0179_odd_merged_minusOneNumerator_natDegree hchar W hcard] at hdegreeProduct
  have hdegreeG := nt0179_odd_merged_minusOneGCD_natDegree_add_fiber_sum hchar W hcard
  omega


/- 1:32 nt0179_odd_merged_pointCount_eq_fiber_sum -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_pointCount_eq_fiber_sum [Fintype F]
  (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] :
  Nat.card W.toAffine.Point =
    (∑ x : F, Nat.card (nt0179_odd_merged_squareFiber W x)) + 1 := by
  rw [W.toAffine.natCard_point_eq_natCard_affineSolutions_add_one]
  rw [Nat.card_congr (nt0179_odd_merged_affineSolutionsEquivSquareFibers W), Nat.card_sigma]


end

/- 1:33 nt0179_odd_merged_natDegree_num_div -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_natDegree_num_div (p q : F[X]) (hq : q ≠ 0) :
  (RatFunc.num
    (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q)).natDegree =
    (p / gcd p q).natDegree := by
  have hg : gcd p q ≠ 0 := by
    intro hzero
    exact hq ((gcd_eq_zero_iff _ _).mp hzero).2
  have hgdivq : gcd p q ∣ q := gcd_dvd_right _ _
  have hmul :
    gcd p q * (q / gcd p q) = q :=
    EuclideanDomain.mul_div_cancel' hg hgdivq
  have hquotient : q / gcd p q ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hmul
    exact hq hmul.symm
  rw [RatFunc.num_div, Polynomial.natDegree_C_mul]
  exact inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hquotient)


end

/- 0:79 nt0179_odd_merged_num_natDegree_minusOneRat -/
private lemma nt0179_odd_merged_num_natDegree_minusOneRat [Fintype F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] (hcard : Nat.card F ≠ 3) :
    (RatFunc.num
      (algebraMap F[X] (RatFunc F) (nt0179_odd_merged_minusOneNumerator W) /
        algebraMap F[X] (RatFunc F) (nt0179_odd_merged_frobeniusPolynomial : F[X]) ^ 2)).natDegree =
      (∑ x : F, Nat.card (nt0179_odd_merged_squareFiber W x)) + 1 := by
  rw [← map_pow (algebraMap F[X] (RatFunc F))
    (nt0179_odd_merged_frobeniusPolynomial : F[X]) 2]
  rw [nt0179_odd_merged_natDegree_num_div _ _ (pow_ne_zero 2 nt0179_odd_merged_frobeniusPolynomial_ne_zero)]
  exact nt0179_odd_merged_minusOneQuotient_natDegree hchar W hcard


/- 0:80 nt0179_odd_merged_d_neg_one -/
private lemma nt0179_odd_merged_d_neg_one [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic]
    (hcard : Nat.card F ≠ 3) :
    nt0179_odd_merged_d hchar W (-1) = Nat.card W.toAffine.Point := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨y, hxy, hpoint⟩ := nt0179_odd_merged_point_neg_one_eq_some hchar W
  unfold nt0179_odd_merged_d
  rw [hpoint]
  change
    (RatFunc.num
      (nt0179_odd_merged_paperX W
        ((nt0179_odd_merged_twist W).toAffine.addX (nt0179_odd_merged_pZeroX W) (nt0179_odd_merged_cubicRat W * RatFunc.X)
          ((nt0179_odd_merged_twist W).toAffine.slope (nt0179_odd_merged_pZeroX W) (nt0179_odd_merged_cubicRat W * RatFunc.X)
            ((nt0179_odd_merged_twist W).toAffine.negY (nt0179_odd_merged_pZeroX W) (nt0179_odd_merged_pZeroY W))
            (nt0179_odd_merged_cubicRat W ^ 2))))).natDegree = _
  rw [nt0179_odd_merged_paperX_negPZero_add_Q hchar W]
  rw [nt0179_odd_merged_num_natDegree_minusOneRat hchar W hcard]
  exact (nt0179_odd_merged_pointCount_eq_fiber_sum W).symm


/- 0:81 nt0179_odd_merged_symmetricInput -/
private def nt0179_odd_merged_symmetricInput (f g : F[X]) : Fin 3 → F[X] :=
  ![X * f, X * g + f, g]


/- 0:82 nt0179_odd_merged_symmetricOutput -/
private def nt0179_odd_merged_symmetricOutput (W : WeierstrassCurve F) (f g : F[X]) :
    Fin 3 → F[X] :=
  fun i ↦ MvPolynomial.eval (nt0179_odd_merged_symmetricInput f g) ((W.map C).addSubMap i)


/- 0:83 nt0179_odd_merged_additionCommon -/
private def nt0179_odd_merged_additionCommon (W : WeierstrassCurve F) (r : RatFunc F) : RatFunc F :=
  (RatFunc.X + r) * (RatFunc.C W.a₄ + RatFunc.X * r) +
    2 * (RatFunc.C W.a₂ * RatFunc.X * r + RatFunc.C W.a₆)


/- 0:84 nt0179_odd_merged_symmetricFirstRat -/
private def nt0179_odd_merged_symmetricFirstRat (W : WeierstrassCurve F)
    (r : RatFunc F) : RatFunc F :=
  (RatFunc.X * r - RatFunc.C W.a₄) ^ 2 -
    4 * RatFunc.C W.a₆ * (RatFunc.X + RatFunc.C W.a₂ + r)


/- 0:85 nt0179_odd_merged_symmetricSecondRat -/
private def nt0179_odd_merged_symmetricSecondRat (W : WeierstrassCurve F)
    (r : RatFunc F) : RatFunc F :=
  2 * nt0179_odd_merged_additionCommon W r


/- 0:86 nt0179_odd_merged_symmetricDenominatorRat -/
private def nt0179_odd_merged_symmetricDenominatorRat (r : RatFunc F) : RatFunc F :=
  (RatFunc.X - r) ^ 2


/- 0:87 nt0179_odd_merged_addition_product_identity -/
private lemma nt0179_odd_merged_addition_product_identity (W : WeierstrassCurve F)
    {r s : RatFunc F}
    (heq : nt0179_odd_merged_cubicRat W * s ^ 2 =
      r ^ 3 + RatFunc.C W.a₂ * r ^ 2 + RatFunc.C W.a₄ * r +
        RatFunc.C W.a₆) :
    (nt0179_odd_merged_additionCommon W r - 2 * nt0179_odd_merged_cubicRat W * s) *
        (nt0179_odd_merged_additionCommon W r + 2 * nt0179_odd_merged_cubicRat W * s) =
      nt0179_odd_merged_symmetricDenominatorRat r * nt0179_odd_merged_symmetricFirstRat W r := by
  have hsquare :
      (nt0179_odd_merged_cubicRat W * s) ^ 2 =
        nt0179_odd_merged_cubicRat W *
          (r ^ 3 + RatFunc.C W.a₂ * r ^ 2 +
            RatFunc.C W.a₄ * r + RatFunc.C W.a₆) := by
    calc
      (nt0179_odd_merged_cubicRat W * s) ^ 2 = nt0179_odd_merged_cubicRat W * (nt0179_odd_merged_cubicRat W * s ^ 2) := by ring
      _ = _ := by rw [heq]
  have hproduct := nt0179_odd_merged_product_formula
    (RatFunc.C W.a₂) (RatFunc.C W.a₄) (RatFunc.C W.a₆)
      RatFunc.X r 1
  rw [nt0179_odd_merged_cubicRat_eq] at hsquare
  dsimp only at hproduct
  unfold nt0179_odd_merged_additionCommon nt0179_odd_merged_symmetricDenominatorRat nt0179_odd_merged_symmetricFirstRat
  rw [nt0179_odd_merged_cubicRat_eq W]
  calc
    _ = ((RatFunc.X + r) * (RatFunc.C W.a₄ + RatFunc.X * r) +
          2 * (RatFunc.C W.a₂ * RatFunc.X * r + RatFunc.C W.a₆)) ^ 2 -
        4 * ((RatFunc.X ^ 3 + RatFunc.C W.a₂ * RatFunc.X ^ 2 +
          RatFunc.C W.a₄ * RatFunc.X + RatFunc.C W.a₆) * s) ^ 2 := by ring
    _ = _ := by
      rw [hsquare]
      linear_combination hproduct


/- 1:34 nt0179_odd_merged_symmetricOutput_zero -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_symmetricOutput_zero (W : WeierstrassCurve F)
  [W.IsCharNeTwoNF] (f g : F[X]) :
  nt0179_odd_merged_symmetricOutput W f g 0 =
    (X * f) ^ 2 - C (2 * W.a₄) * (X * f) * g -
      C (4 * W.a₆) * (X * g + f) * g -
        C (4 * W.a₂ * W.a₆ - W.a₄ ^ 2) * g ^ 2 := by
  simp [nt0179_odd_merged_symmetricOutput, nt0179_odd_merged_symmetricInput, WeierstrassCurve.addSubMap,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  simp only [C_ofNat]


end

/- 1:35 nt0179_odd_merged_symmetricOutput_one -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_symmetricOutput_one (W : WeierstrassCurve F)
  [W.IsCharNeTwoNF] (f g : F[X]) :
  nt0179_odd_merged_symmetricOutput W f g 1 =
    C 2 * (X * g + f) * (X * f) +
      C (4 * W.a₂) * (X * f) * g +
        C (2 * W.a₄) * (X * g + f) * g + C (4 * W.a₆) * g ^ 2 := by
  simp [nt0179_odd_merged_symmetricOutput, nt0179_odd_merged_symmetricInput, WeierstrassCurve.addSubMap,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  simp only [C_ofNat]


end

/- 1:36 nt0179_odd_merged_symmetricOutput_two -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_symmetricOutput_two (W : WeierstrassCurve F)
  (f g : F[X]) :
  nt0179_odd_merged_symmetricOutput W f g 2 = (X * g - f) ^ 2 := by
  simp [nt0179_odd_merged_symmetricOutput, nt0179_odd_merged_symmetricInput, WeierstrassCurve.addSubMap]
  ring


end

/- 1:37 nt0179_odd_merged_primitive_symmetricOutput -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_primitive_symmetricOutput (W : WeierstrassCurve F)
  [W.IsElliptic] {f g : F[X]} (hfg : IsCoprime f g)
  (hh : X * g - f ≠ 0) :
  PrimitiveTriple (nt0179_odd_merged_symmetricOutput W f g 0)
    (nt0179_odd_merged_symmetricOutput W f g 1) (nt0179_odd_merged_symmetricOutput W f g 2) := by
  apply primitiveTriple_of_no_common_irreducible
  · rw [nt0179_odd_merged_symmetricOutput_two]
    exact pow_ne_zero 2 hh
  · intro p hp hp0 hp1 hp2
    have hout : ∀ i : Fin 3, p ∣ nt0179_odd_merged_symmetricOutput W f g i := by
      intro i
      fin_cases i
      · exact hp0
      · exact hp1
      · exact hp2
    have hinPow (i : Fin 3) : p ∣ nt0179_odd_merged_symmetricInput f g i ^ 4 := by
      rw [← (W.map C).addSubMapCoeff_condition (nt0179_odd_merged_symmetricInput f g) i]
      apply Finset.dvd_sum
      intro j _
      exact (hout j).mul_left _
    have hin (i : Fin 3) : p ∣ nt0179_odd_merged_symmetricInput f g i :=
      hp.prime.dvd_of_dvd_pow (hinPow i)
    have hpg : p ∣ g := by simpa [nt0179_odd_merged_symmetricInput] using hin 2
    have hpf : p ∣ f := by
      have hdiff := (hin 1).sub (hpg.mul_left X)
      simpa [nt0179_odd_merged_symmetricInput] using hdiff
    exact hp.not_isUnit (hfg.isUnit_of_dvd' hpf hpg)


end

/- 1:38 nt0179_odd_merged_symmetricOutput_zero_natDegree -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_symmetricOutput_zero_natDegree (W : WeierstrassCurve F)
  [W.IsCharNeTwoNF] {f g : F[X]} (hf : f ≠ 0)
  (hdegree : g.natDegree < f.natDegree) :
  (nt0179_odd_merged_symmetricOutput W f g 0).natDegree = 2 * f.natDegree + 2 := by
  let t₁ := C (2 * W.a₄) * (X * f) * g
  let t₂ := C (4 * W.a₆) * (X * g + f) * g
  let t₃ := C (4 * W.a₂ * W.a₆ - W.a₄ ^ 2) * g ^ 2
  let remainder := t₁ + t₂ + t₃
  have hXf : (X * f).natDegree = f.natDegree + 1 := by
    rw [Polynomial.natDegree_mul X_ne_zero hf, Polynomial.natDegree_X]
    omega
  have hXg : (X * g).natDegree ≤ f.natDegree := by
    calc
      (X * g).natDegree ≤ X.natDegree + g.natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ f.natDegree := by rw [Polynomial.natDegree_X]; omega
  have hXgAdd : (X * g + f).natDegree ≤ f.natDegree :=
    (Polynomial.natDegree_add_le (X * g) f).trans (max_le hXg le_rfl)
  have ht₁ : t₁.natDegree ≤ 2 * f.natDegree := by
    dsimp only [t₁]
    calc
      (C (2 * W.a₄) * (X * f) * g).natDegree ≤
        (C (2 * W.a₄) * (X * f)).natDegree + g.natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ (X * f).natDegree + g.natDegree :=
        Nat.add_le_add_right
          (Polynomial.natDegree_C_mul_le (2 * W.a₄) (X * f)) g.natDegree
      _ ≤ 2 * f.natDegree := by rw [hXf]; omega
  have ht₂ : t₂.natDegree ≤ 2 * f.natDegree := by
    dsimp only [t₂]
    calc
      (C (4 * W.a₆) * (X * g + f) * g).natDegree ≤
        (C (4 * W.a₆) * (X * g + f)).natDegree + g.natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ (X * g + f).natDegree + g.natDegree :=
        Nat.add_le_add_right
          (Polynomial.natDegree_C_mul_le (4 * W.a₆) (X * g + f)) g.natDegree
      _ ≤ 2 * f.natDegree := by omega
  have ht₃ : t₃.natDegree ≤ 2 * f.natDegree := by
    dsimp only [t₃]
    calc
      (C (4 * W.a₂ * W.a₆ - W.a₄ ^ 2) * g ^ 2).natDegree ≤
        (g ^ 2).natDegree := Polynomial.natDegree_C_mul_le _ _
      _ = 2 * g.natDegree := Polynomial.natDegree_pow _ _
      _ ≤ 2 * f.natDegree := by omega
  have hremainder : remainder.natDegree ≤ 2 * f.natDegree := by
    dsimp only [remainder]
    exact (Polynomial.natDegree_add_le (t₁ + t₂) t₃).trans
      (max_le
        ((Polynomial.natDegree_add_le t₁ t₂).trans (max_le ht₁ ht₂)) ht₃)
  have hmain : ((X * f) ^ 2).natDegree = 2 * f.natDegree + 2 := by
    rw [Polynomial.natDegree_pow, hXf]
    omega
  rw [nt0179_odd_merged_symmetricOutput_zero]
  have heq :
    (X * f) ^ 2 - C (2 * W.a₄) * (X * f) * g -
      C (4 * W.a₆) * (X * g + f) * g -
        C (4 * W.a₂ * W.a₆ - W.a₄ ^ 2) * g ^ 2 =
      (X * f) ^ 2 - remainder := by
    dsimp only [remainder, t₁, t₂, t₃]
    ring
  rw [heq]
  calc
    ((X * f) ^ 2 - remainder).natDegree = ((X * f) ^ 2).natDegree := by
      apply Polynomial.natDegree_sub_eq_left_of_natDegree_lt
      rw [hmain]
      omega
    _ = 2 * f.natDegree + 2 := hmain


end

/- 1:39 nt0179_odd_merged_algebraMap_symmetricOutput_zero -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_algebraMap_symmetricOutput_zero (W : WeierstrassCurve F)
  [W.IsCharNeTwoNF] (r : RatFunc F) :
  algebraMap F[X] (RatFunc F)
    (nt0179_odd_merged_symmetricOutput W r.num r.denom 0) =
    algebraMap F[X] (RatFunc F) r.denom ^ 2 * nt0179_odd_merged_symmetricFirstRat W r := by
  have hden := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
  have hr := (div_eq_iff hden).mp (RatFunc.num_div_denom r)
  rw [nt0179_odd_merged_symmetricOutput_zero]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C]
  rw [hr]
  unfold nt0179_odd_merged_symmetricFirstRat
  ring


end

/- 1:40 nt0179_odd_merged_algebraMap_symmetricOutput_one -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_algebraMap_symmetricOutput_one (W : WeierstrassCurve F)
  [W.IsCharNeTwoNF] (r : RatFunc F) :
  algebraMap F[X] (RatFunc F)
    (nt0179_odd_merged_symmetricOutput W r.num r.denom 1) =
    algebraMap F[X] (RatFunc F) r.denom ^ 2 * nt0179_odd_merged_symmetricSecondRat W r := by
  have hden := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
  have hr := (div_eq_iff hden).mp (RatFunc.num_div_denom r)
  rw [nt0179_odd_merged_symmetricOutput_one]
  simp only [map_add, map_mul, map_pow, map_ofNat, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C]
  rw [hr]
  unfold nt0179_odd_merged_symmetricSecondRat nt0179_odd_merged_additionCommon
  ring


end

/- 1:41 nt0179_odd_merged_algebraMap_symmetricOutput_two -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_algebraMap_symmetricOutput_two (W : WeierstrassCurve F)
  (r : RatFunc F) :
  algebraMap F[X] (RatFunc F)
    (nt0179_odd_merged_symmetricOutput W r.num r.denom 2) =
    algebraMap F[X] (RatFunc F) r.denom ^ 2 * nt0179_odd_merged_symmetricDenominatorRat r := by
  have hden := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
  have hr := (div_eq_iff hden).mp (RatFunc.num_div_denom r)
  rw [nt0179_odd_merged_symmetricOutput_two]
  simp only [map_sub, map_mul, map_pow, RatFunc.algebraMap_X]
  rw [hr]
  unfold nt0179_odd_merged_symmetricDenominatorRat
  ring


end

/- 1:42 nt0179_odd_merged_symmetricOutput_zero_ratio -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_symmetricOutput_zero_ratio (W : WeierstrassCurve F)
  [W.IsCharNeTwoNF] (r : RatFunc F) :
  algebraMap F[X] (RatFunc F) (nt0179_odd_merged_symmetricOutput W r.num r.denom 0) /
    algebraMap F[X] (RatFunc F) (nt0179_odd_merged_symmetricOutput W r.num r.denom 2) =
    nt0179_odd_merged_symmetricFirstRat W r / nt0179_odd_merged_symmetricDenominatorRat r := by
  rw [nt0179_odd_merged_algebraMap_symmetricOutput_zero, nt0179_odd_merged_algebraMap_symmetricOutput_two]
  field_simp [RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)]


end

/- 0:88 nt0179_odd_merged_symmetricOutput_pair_product -/
private lemma nt0179_odd_merged_symmetricOutput_pair_product (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] {r s : RatFunc F}
    (heq : nt0179_odd_merged_cubicRat W * s ^ 2 =
      r ^ 3 + RatFunc.C W.a₂ * r ^ 2 + RatFunc.C W.a₄ * r +
        RatFunc.C W.a₆)
    (hdiff : RatFunc.X - r ≠ 0) :
    algebraMap F[X] (RatFunc F) (nt0179_odd_merged_symmetricOutput W r.num r.denom 0) /
        algebraMap F[X] (RatFunc F) (nt0179_odd_merged_symmetricOutput W r.num r.denom 2) =
      (nt0179_odd_merged_additionCommon W r - 2 * nt0179_odd_merged_cubicRat W * s) /
          (RatFunc.X - r) ^ 2 *
        ((nt0179_odd_merged_additionCommon W r + 2 * nt0179_odd_merged_cubicRat W * s) /
          (RatFunc.X - r) ^ 2) := by
  rw [nt0179_odd_merged_symmetricOutput_zero_ratio]
  unfold nt0179_odd_merged_symmetricDenominatorRat
  have hproduct := nt0179_odd_merged_addition_product_identity W heq
  unfold nt0179_odd_merged_symmetricDenominatorRat at hproduct
  field_simp [hdiff]
  linear_combination -hproduct


/- 0:89 nt0179_odd_merged_paperX_addX_Q_common -/
private lemma nt0179_odd_merged_paperX_addX_Q_common (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] {x y : RatFunc F}
    (hxy : (nt0179_odd_merged_twist W).toAffine.Nonsingular x y)
    (hx : x ≠ nt0179_odd_merged_cubicRat W * RatFunc.X) :
    nt0179_odd_merged_paperX W
        ((nt0179_odd_merged_twist W).toAffine.addX x (nt0179_odd_merged_cubicRat W * RatFunc.X)
          ((nt0179_odd_merged_twist W).toAffine.slope x (nt0179_odd_merged_cubicRat W * RatFunc.X) y
            (nt0179_odd_merged_cubicRat W ^ 2))) =
      (nt0179_odd_merged_additionCommon W (nt0179_odd_merged_paperX W x) -
          2 * nt0179_odd_merged_cubicRat W * nt0179_odd_merged_paperY W y) /
        (RatFunc.X - nt0179_odd_merged_paperX W x) ^ 2 := by
  rw [nt0179_odd_merged_paperX_addX_Q_canceled W hxy hx]
  rfl


/- 1:43 nt0179_odd_merged_symmetricOutput_one_ratio -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_symmetricOutput_one_ratio (W : WeierstrassCurve F)
  [W.IsCharNeTwoNF] (r : RatFunc F) :
  algebraMap F[X] (RatFunc F) (nt0179_odd_merged_symmetricOutput W r.num r.denom 1) /
    algebraMap F[X] (RatFunc F) (nt0179_odd_merged_symmetricOutput W r.num r.denom 2) =
    nt0179_odd_merged_symmetricSecondRat W r / nt0179_odd_merged_symmetricDenominatorRat r := by
  rw [nt0179_odd_merged_algebraMap_symmetricOutput_one, nt0179_odd_merged_algebraMap_symmetricOutput_two]
  field_simp [RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)]


end

/- 1:44 nt0179_odd_merged_symmetricOutput_pair_sum -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_symmetricOutput_pair_sum (W : WeierstrassCurve F)
  [W.IsCharNeTwoNF] (r s : RatFunc F) (hdiff : RatFunc.X - r ≠ 0) :
  algebraMap F[X] (RatFunc F) (nt0179_odd_merged_symmetricOutput W r.num r.denom 1) /
    algebraMap F[X] (RatFunc F) (nt0179_odd_merged_symmetricOutput W r.num r.denom 2) =
    (nt0179_odd_merged_additionCommon W r - 2 * nt0179_odd_merged_cubicRat W * s) /
      (RatFunc.X - r) ^ 2 +
      (nt0179_odd_merged_additionCommon W r + 2 * nt0179_odd_merged_cubicRat W * s) /
        (RatFunc.X - r) ^ 2 := by
  rw [nt0179_odd_merged_symmetricOutput_one_ratio]
  unfold nt0179_odd_merged_symmetricSecondRat nt0179_odd_merged_symmetricDenominatorRat
  field_simp [hdiff]
  unfold nt0179_odd_merged_additionCommon
  ring


end

/- 1:45 nt0179_odd_merged_paperY_negY -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_paperY_negY (W : WeierstrassCurve F)
  [W.IsCharNeTwoNF] [W.IsElliptic] (x y : RatFunc F) :
  nt0179_odd_merged_paperY W ((nt0179_odd_merged_twist W).toAffine.negY x y) = -nt0179_odd_merged_paperY W y := by
  simp only [WeierstrassCurve.Affine.negY, nt0179_odd_merged_twist, zero_mul, sub_zero]
  unfold nt0179_odd_merged_paperY
  ring


end

/- 0:90 nt0179_odd_merged_paperX_neg_addX_Q_common -/
private lemma nt0179_odd_merged_paperX_neg_addX_Q_common (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] {x y : RatFunc F}
    (hxy : (nt0179_odd_merged_twist W).toAffine.Nonsingular x y)
    (hx : x ≠ nt0179_odd_merged_cubicRat W * RatFunc.X) :
    nt0179_odd_merged_paperX W
        ((nt0179_odd_merged_twist W).toAffine.addX x (nt0179_odd_merged_cubicRat W * RatFunc.X)
          ((nt0179_odd_merged_twist W).toAffine.slope x (nt0179_odd_merged_cubicRat W * RatFunc.X)
            ((nt0179_odd_merged_twist W).toAffine.negY x y) (nt0179_odd_merged_cubicRat W ^ 2))) =
      (nt0179_odd_merged_additionCommon W (nt0179_odd_merged_paperX W x) +
          2 * nt0179_odd_merged_cubicRat W * nt0179_odd_merged_paperY W y) /
        (RatFunc.X - nt0179_odd_merged_paperX W x) ^ 2 := by
  have hneg : (nt0179_odd_merged_twist W).toAffine.Nonsingular x
      ((nt0179_odd_merged_twist W).toAffine.negY x y) :=
    ((nt0179_odd_merged_twist W).toAffine.nonsingular_neg x y).mpr hxy
  rw [nt0179_odd_merged_paperX_addX_Q_common W hneg hx]
  rw [nt0179_odd_merged_paperY_negY]
  ring


/- 0:91 nt0179_odd_merged_addQX -/
private def nt0179_odd_merged_addQX (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] (x y : RatFunc F) : RatFunc F :=
  (nt0179_odd_merged_twist W).toAffine.addX x (nt0179_odd_merged_cubicRat W * RatFunc.X)
    ((nt0179_odd_merged_twist W).toAffine.slope x (nt0179_odd_merged_cubicRat W * RatFunc.X) y
      (nt0179_odd_merged_cubicRat W ^ 2))


/- 0:92 nt0179_odd_merged_subQX -/
private def nt0179_odd_merged_subQX (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic] (x y : RatFunc F) : RatFunc F :=
  (nt0179_odd_merged_twist W).toAffine.addX x (nt0179_odd_merged_cubicRat W * RatFunc.X)
    ((nt0179_odd_merged_twist W).toAffine.slope x (nt0179_odd_merged_cubicRat W * RatFunc.X)
      ((nt0179_odd_merged_twist W).toAffine.negY x y) (nt0179_odd_merged_cubicRat W ^ 2))


/- 0:93 nt0179_odd_merged_X_sub_paperX_ne_zero -/
private lemma nt0179_odd_merged_X_sub_paperX_ne_zero (W : WeierstrassCurve F)
    {x : RatFunc F} (hx : x ≠ nt0179_odd_merged_cubicRat W * RatFunc.X) :
    RatFunc.X - nt0179_odd_merged_paperX W x ≠ 0 := by
  intro hzero
  apply hx
  have hpaper : nt0179_odd_merged_paperX W x = RatFunc.X := by
    exact (sub_eq_zero.mp hzero).symm
  unfold nt0179_odd_merged_paperX at hpaper
  calc
    x = RatFunc.X * nt0179_odd_merged_cubicRat W :=
      (div_eq_iff (nt0179_odd_merged_cubicRat_ne_zero W)).mp hpaper
    _ = nt0179_odd_merged_cubicRat W * RatFunc.X := by ring


/- 0:94 nt0179_odd_merged_Q_y_ne_negY -/
private lemma nt0179_odd_merged_Q_y_ne_negY [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] :
    nt0179_odd_merged_cubicRat W ^ 2 ≠
      (nt0179_odd_merged_twist W).toAffine.negY (nt0179_odd_merged_cubicRat W * RatFunc.X) (nt0179_odd_merged_cubicRat W ^ 2) := by
  simp only [WeierstrassCurve.Affine.negY, nt0179_odd_merged_twist, zero_mul, sub_zero]
  intro hneg
  have htwoF := nt0179_odd_merged_two_ne_zero_of_ringChar_ne_two (F := F) hchar
  have htwo : (2 : RatFunc F) ≠ 0 := by
    intro hzero
    apply htwoF
    apply RatFunc.C_injective
    simpa only [map_ofNat, map_zero] using hzero
  have hsum : (2 : RatFunc F) * nt0179_odd_merged_cubicRat W ^ 2 = 0 := by
    linear_combination hneg
  rcases mul_eq_zero.mp hsum with htwoZero | hcubicZero
  · exact htwo htwoZero
  · exact nt0179_odd_merged_cubicRat_ne_zero W (sq_eq_zero_iff.mp hcubicZero)


/- 1:46 nt0179_odd_merged_X_mul_denom_sub_num_ne_zero -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_X_mul_denom_sub_num_ne_zero {r : RatFunc F}
  (h : RatFunc.X - r ≠ 0) : X * r.denom - r.num ≠ 0 := by
  intro hzero
  apply h
  have hden := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
  have hnum := (div_eq_iff hden).mp (RatFunc.num_div_denom r)
  have hmap := congrArg (algebraMap F[X] (RatFunc F)) hzero
  simp only [map_sub, map_mul, map_zero, RatFunc.algebraMap_X] at hmap
  rw [hnum] at hmap
  apply (mul_eq_zero.mp ?_).resolve_right hden
  linear_combination hmap


end

/- 1:47 nt0179_odd_merged_ratFunc_ne_zero_of_num_degree_gt -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_ratFunc_ne_zero_of_num_degree_gt {r : RatFunc F}
  (hdegree : r.denom.natDegree < r.num.natDegree) : r ≠ 0 := by
  intro hzero
  rw [hzero] at hdegree
  simp at hdegree


end

/- 1:48 nt0179_odd_merged_four_ne_zero_of_ringChar_ne_two -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_four_ne_zero_of_ringChar_ne_two (hchar : ringChar F ≠ 2) :
  (4 : F) ≠ 0 := by
  have htwo := nt0179_odd_merged_two_ne_zero_of_ringChar_ne_two (F := F) hchar
  intro hfour
  have hmul : (2 : F) * 2 = 0 := by
    calc
      (2 : F) * 2 = 4 := by norm_num
      _ = 0 := hfour
  obtain hzero | hzero := mul_eq_zero.mp hmul
  · exact htwo hzero
  · exact htwo hzero


end

/- 0:95 nt0179_odd_merged_paperX_doubleQ -/
private lemma nt0179_odd_merged_paperX_doubleQ [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] :
    nt0179_odd_merged_paperX W
        ((nt0179_odd_merged_twist W).toAffine.addX (nt0179_odd_merged_cubicRat W * RatFunc.X)
          (nt0179_odd_merged_cubicRat W * RatFunc.X)
          ((nt0179_odd_merged_twist W).toAffine.slope (nt0179_odd_merged_cubicRat W * RatFunc.X)
            (nt0179_odd_merged_cubicRat W * RatFunc.X) (nt0179_odd_merged_cubicRat W ^ 2) (nt0179_odd_merged_cubicRat W ^ 2))) =
      algebraMap F[X] (RatFunc F) (nt0179_odd_merged_duplicationNumerator W) /
        (4 * nt0179_odd_merged_cubicRat W) := by
  have hnum :
      (nt0179_odd_merged_cubicRat W * RatFunc.X) ^ 4 -
          (nt0179_odd_merged_twist W).toAffine.b₄ * (nt0179_odd_merged_cubicRat W * RatFunc.X) ^ 2 -
          2 * (nt0179_odd_merged_twist W).toAffine.b₆ * (nt0179_odd_merged_cubicRat W * RatFunc.X) -
          (nt0179_odd_merged_twist W).toAffine.b₈ =
        nt0179_odd_merged_cubicRat W ^ 4 *
          algebraMap F[X] (RatFunc F) (nt0179_odd_merged_duplicationNumerator W) := by
    simp only [WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, nt0179_odd_merged_twist]
    simp only [nt0179_odd_merged_duplicationNumerator, map_add, map_sub, map_mul, map_pow,
      map_ofNat, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    ring
  have hden :
      4 * (nt0179_odd_merged_cubicRat W * RatFunc.X) ^ 3 +
          (nt0179_odd_merged_twist W).toAffine.b₂ * (nt0179_odd_merged_cubicRat W * RatFunc.X) ^ 2 +
          2 * (nt0179_odd_merged_twist W).toAffine.b₄ * (nt0179_odd_merged_cubicRat W * RatFunc.X) +
          (nt0179_odd_merged_twist W).toAffine.b₆ =
        4 * nt0179_odd_merged_cubicRat W ^ 4 := by
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, nt0179_odd_merged_twist]
    rw [nt0179_odd_merged_cubicRat_eq W]
    ring
  have hfourRat : (4 : RatFunc F) ≠ 0 := by
    intro hzero
    apply nt0179_odd_merged_four_ne_zero_of_ringChar_ne_two (F := F) hchar
    apply RatFunc.C_injective
    simpa only [map_ofNat, map_zero] using hzero
  rw [(nt0179_odd_merged_twist W).toAffine.addX_self_of_Y_ne (nt0179_odd_merged_q_equation W)
    (nt0179_odd_merged_Q_y_ne_negY hchar W)]
  rw [hnum, hden]
  unfold nt0179_odd_merged_paperX
  field_simp [nt0179_odd_merged_cubicRat_ne_zero W, hfourRat]


/- 1:49 nt0179_odd_merged_duplicationNumerator_natDegree -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_duplicationNumerator_natDegree (W : WeierstrassCurve F) :
  (nt0179_odd_merged_duplicationNumerator W).natDegree = 4 := by
  unfold nt0179_odd_merged_duplicationNumerator
  compute_degree <;> norm_num


end

/- 1:50 nt0179_odd_merged_natDegree_num_div_of_isCoprime -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_natDegree_num_div_of_isCoprime (p q : F[X])
  (hp : p ≠ 0) (hq : q ≠ 0) (hcop : IsCoprime p q) :
  (RatFunc.num
    (algebraMap F[X] (RatFunc F) p /
      algebraMap F[X] (RatFunc F) q)).natDegree = p.natDegree := by
  rw [nt0179_odd_merged_natDegree_num_div p q hq]
  have hgUnit : IsUnit (gcd p q) :=
    hcop.isUnit_of_dvd' (gcd_dvd_left _ _) (gcd_dvd_right _ _)
  have hg : gcd p q ≠ 0 := hgUnit.ne_zero
  have hmul : gcd p q * (p / gcd p q) = p :=
    EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _)
  have hquot : p / gcd p q ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hmul
    exact hp hmul.symm
  have hdegree := Polynomial.natDegree_mul hg hquot
  rw [hmul, Polynomial.natDegree_eq_zero_of_isUnit hgUnit, zero_add] at hdegree
  exact hdegree.symm


end

/- 0:96 nt0179_odd_merged_num_natDegree_doubleQ -/
private lemma nt0179_odd_merged_num_natDegree_doubleQ [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] :
    (RatFunc.num
      (algebraMap F[X] (RatFunc F) (nt0179_odd_merged_duplicationNumerator W) /
        (4 * nt0179_odd_merged_cubicRat W))).natDegree = 4 := by
  have hfour := nt0179_odd_merged_four_ne_zero_of_ringChar_ne_two (F := F) hchar
  have hCfour : C (4 : F) ≠ 0 := Polynomial.C_ne_zero.mpr hfour
  have hden : C (4 : F) * nt0179_odd_merged_cubic W ≠ 0 :=
    mul_ne_zero hCfour (nt0179_odd_merged_cubic_ne_zero W)
  have hcopFour : IsCoprime (nt0179_odd_merged_duplicationNumerator W) (C (4 : F)) := by
    refine ⟨0, C (4 : F)⁻¹, ?_⟩
    rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hfour, C_1]
  have hcop :
      IsCoprime (nt0179_odd_merged_duplicationNumerator W) (C (4 : F) * nt0179_odd_merged_cubic W) :=
    hcopFour.mul_right (nt0179_odd_merged_isCoprime_cubic_duplicationNumerator W).symm
  have hmapDen :
      (4 : RatFunc F) * nt0179_odd_merged_cubicRat W =
        algebraMap F[X] (RatFunc F) (C (4 : F) * nt0179_odd_merged_cubic W) := by
    rw [map_mul, RatFunc.algebraMap_C]
    change (4 : RatFunc F) * nt0179_odd_merged_cubicRat W = RatFunc.C (4 : F) * nt0179_odd_merged_cubicRat W
    congr 1
    simp only [map_ofNat]
  rw [hmapDen]
  rw [nt0179_odd_merged_natDegree_num_div_of_isCoprime _ _
    (by
      intro hzero
      have hdegree := nt0179_odd_merged_duplicationNumerator_natDegree W
      rw [hzero] at hdegree
      norm_num at hdegree)
    hden hcop]
  exact nt0179_odd_merged_duplicationNumerator_natDegree W


/- 0:97 nt0179_odd_merged_d_eq_one_of_point_eq_Q -/
private lemma nt0179_odd_merged_d_eq_one_of_point_eq_Q [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic]
    {n : ℤ} (hn : nt0179_odd_merged_point hchar W n = nt0179_odd_merged_Q W) : nt0179_odd_merged_d hchar W n = 1 := by
  have hQ : (nt0179_odd_merged_twist W).toAffine.Nonsingular
      (nt0179_odd_merged_cubicRat W * RatFunc.X) (nt0179_odd_merged_cubicRat W ^ 2) :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (nt0179_odd_merged_q_equation W)
  unfold nt0179_odd_merged_d
  rw [hn]
  change (RatFunc.num (nt0179_odd_merged_paperX W (nt0179_odd_merged_cubicRat W * RatFunc.X))).natDegree = 1
  rw [nt0179_odd_merged_paperX_Q_coordinate]
  change
    (RatFunc.num (algebraMap F[X] (RatFunc F) X)).natDegree = 1
  rw [RatFunc.num_algebraMap, Polynomial.natDegree_X]


/- 0:98 nt0179_odd_merged_d_eq_one_of_point_eq_neg_Q -/
private lemma nt0179_odd_merged_d_eq_one_of_point_eq_neg_Q [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic]
    {n : ℤ} (hn : nt0179_odd_merged_point hchar W n = -nt0179_odd_merged_Q W) : nt0179_odd_merged_d hchar W n = 1 := by
  have hQ : (nt0179_odd_merged_twist W).toAffine.Nonsingular
      (nt0179_odd_merged_cubicRat W * RatFunc.X) (nt0179_odd_merged_cubicRat W ^ 2) :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (nt0179_odd_merged_q_equation W)
  unfold nt0179_odd_merged_d
  rw [hn]
  rw [show nt0179_odd_merged_Q W = .some (nt0179_odd_merged_cubicRat W * RatFunc.X) (nt0179_odd_merged_cubicRat W ^ 2) hQ from rfl]
  rw [WeierstrassCurve.Affine.Point.neg_some]
  change (RatFunc.num (nt0179_odd_merged_paperX W (nt0179_odd_merged_cubicRat W * RatFunc.X))).natDegree = 1
  rw [nt0179_odd_merged_paperX_Q_coordinate]
  change
    (RatFunc.num (algebraMap F[X] (RatFunc F) X)).natDegree = 1
  rw [RatFunc.num_algebraMap, Polynomial.natDegree_X]


/- 0:99 nt0179_odd_merged_d_eq_four_of_point_eq_two_Q -/
private lemma nt0179_odd_merged_d_eq_four_of_point_eq_two_Q [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic]
    {n : ℤ} (hn : nt0179_odd_merged_point hchar W n = nt0179_odd_merged_Q W + nt0179_odd_merged_Q W) : nt0179_odd_merged_d hchar W n = 4 := by
  have hQ : (nt0179_odd_merged_twist W).toAffine.Nonsingular
      (nt0179_odd_merged_cubicRat W * RatFunc.X) (nt0179_odd_merged_cubicRat W ^ 2) :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (nt0179_odd_merged_q_equation W)
  unfold nt0179_odd_merged_d
  rw [hn]
  rw [show nt0179_odd_merged_Q W = .some (nt0179_odd_merged_cubicRat W * RatFunc.X) (nt0179_odd_merged_cubicRat W ^ 2) hQ from rfl]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne (nt0179_odd_merged_Q_y_ne_negY hchar W)]
  change
    (RatFunc.num
      (nt0179_odd_merged_paperX W
        ((nt0179_odd_merged_twist W).toAffine.addX (nt0179_odd_merged_cubicRat W * RatFunc.X)
          (nt0179_odd_merged_cubicRat W * RatFunc.X)
          ((nt0179_odd_merged_twist W).toAffine.slope (nt0179_odd_merged_cubicRat W * RatFunc.X)
            (nt0179_odd_merged_cubicRat W * RatFunc.X) (nt0179_odd_merged_cubicRat W ^ 2)
            (nt0179_odd_merged_cubicRat W ^ 2))))).natDegree = 4
  rw [nt0179_odd_merged_paperX_doubleQ hchar W, nt0179_odd_merged_num_natDegree_doubleQ hchar W]


/- 0:100 nt0179_odd_merged_d_eq_four_of_point_eq_neg_two_Q -/
private lemma nt0179_odd_merged_d_eq_four_of_point_eq_neg_two_Q [Finite F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic]
    {n : ℤ} (hn : nt0179_odd_merged_point hchar W n = -(nt0179_odd_merged_Q W + nt0179_odd_merged_Q W)) :
    nt0179_odd_merged_d hchar W n = 4 := by
  have hQ : (nt0179_odd_merged_twist W).toAffine.Nonsingular
      (nt0179_odd_merged_cubicRat W * RatFunc.X) (nt0179_odd_merged_cubicRat W ^ 2) :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (nt0179_odd_merged_q_equation W)
  unfold nt0179_odd_merged_d
  rw [hn]
  rw [show nt0179_odd_merged_Q W = .some (nt0179_odd_merged_cubicRat W * RatFunc.X) (nt0179_odd_merged_cubicRat W ^ 2) hQ from rfl]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne (nt0179_odd_merged_Q_y_ne_negY hchar W)]
  rw [WeierstrassCurve.Affine.Point.neg_some]
  change
    (RatFunc.num
      (nt0179_odd_merged_paperX W
        ((nt0179_odd_merged_twist W).toAffine.addX (nt0179_odd_merged_cubicRat W * RatFunc.X)
          (nt0179_odd_merged_cubicRat W * RatFunc.X)
          ((nt0179_odd_merged_twist W).toAffine.slope (nt0179_odd_merged_cubicRat W * RatFunc.X)
            (nt0179_odd_merged_cubicRat W * RatFunc.X) (nt0179_odd_merged_cubicRat W ^ 2)
            (nt0179_odd_merged_cubicRat W ^ 2))))).natDegree = 4
  rw [nt0179_odd_merged_paperX_doubleQ hchar W, nt0179_odd_merged_num_natDegree_doubleQ hchar W]


/- 0:101 nt0179_odd_merged_generic_neighbor_degree_identity -/
private lemma nt0179_odd_merged_generic_neighbor_degree_identity (W : WeierstrassCurve F)
    [W.IsCharNeTwoNF] [W.IsElliptic]
    {x y xMinus yMinus xPlus yPlus : RatFunc F}
    {hxy : (nt0179_odd_merged_twist W).toAffine.Nonsingular x y}
    {hMinus : (nt0179_odd_merged_twist W).toAffine.Nonsingular xMinus yMinus}
    {hPlus : (nt0179_odd_merged_twist W).toAffine.Nonsingular xPlus yPlus}
    (hxQ : x ≠ nt0179_odd_merged_cubicRat W * RatFunc.X)
    (hplus : .some xPlus yPlus hPlus =
      (.some x y hxy : (nt0179_odd_merged_twist W).toAffine.Point) + nt0179_odd_merged_Q W)
    (hminus : .some xMinus yMinus hMinus =
      (.some x y hxy : (nt0179_odd_merged_twist W).toAffine.Point) - nt0179_odd_merged_Q W)
    (hdegree : (nt0179_odd_merged_paperX W x).denom.natDegree <
      (nt0179_odd_merged_paperX W x).num.natDegree)
    (hdegreeMinus : (nt0179_odd_merged_paperX W xMinus).denom.natDegree <
      (nt0179_odd_merged_paperX W xMinus).num.natDegree)
    (hdegreePlus : (nt0179_odd_merged_paperX W xPlus).denom.natDegree <
      (nt0179_odd_merged_paperX W xPlus).num.natDegree) :
    (nt0179_odd_merged_paperX W xMinus).num.natDegree +
        (nt0179_odd_merged_paperX W xPlus).num.natDegree =
      2 * (nt0179_odd_merged_paperX W x).num.natDegree + 2 := by
  have hQ : (nt0179_odd_merged_twist W).toAffine.Nonsingular
      (nt0179_odd_merged_cubicRat W * RatFunc.X) (nt0179_odd_merged_cubicRat W ^ 2) :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (nt0179_odd_merged_q_equation W)
  have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne
    (W := (nt0179_odd_merged_twist W).toAffine) hxQ (h₁ := hxy) (h₂ := hQ)
  have hplusEq := hplus.trans hadd
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at hplusEq
  have hxPlus : xPlus = nt0179_odd_merged_addQX W x y := by
    exact hplusEq.1
  have hneg : (nt0179_odd_merged_twist W).toAffine.Nonsingular x
      ((nt0179_odd_merged_twist W).toAffine.negY x y) :=
    ((nt0179_odd_merged_twist W).toAffine.nonsingular_neg x y).mpr hxy
  have haddNeg := WeierstrassCurve.Affine.Point.add_of_X_ne
    (W := (nt0179_odd_merged_twist W).toAffine) hxQ (h₁ := hneg) (h₂ := hQ)
  have hminusEq := hminus
  rw [show (.some x y hxy : (nt0179_odd_merged_twist W).toAffine.Point) - nt0179_odd_merged_Q W =
    -(-(.some x y hxy : (nt0179_odd_merged_twist W).toAffine.Point) + nt0179_odd_merged_Q W) by abel] at hminusEq
  rw [show nt0179_odd_merged_Q W = .some (nt0179_odd_merged_cubicRat W * RatFunc.X) (nt0179_odd_merged_cubicRat W ^ 2) hQ from rfl]
    at hminusEq
  rw [WeierstrassCurve.Affine.Point.neg_some, haddNeg,
    WeierstrassCurve.Affine.Point.neg_some] at hminusEq
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at hminusEq
  have hxMinus : xMinus = nt0179_odd_merged_subQX W x y := by
    exact hminusEq.1
  have hrPlus :
      nt0179_odd_merged_paperX W xPlus =
        (nt0179_odd_merged_additionCommon W (nt0179_odd_merged_paperX W x) -
            2 * nt0179_odd_merged_cubicRat W * nt0179_odd_merged_paperY W y) /
          (RatFunc.X - nt0179_odd_merged_paperX W x) ^ 2 := by
    rw [hxPlus]
    exact nt0179_odd_merged_paperX_addX_Q_common W hxy hxQ
  have hrMinus :
      nt0179_odd_merged_paperX W xMinus =
        (nt0179_odd_merged_additionCommon W (nt0179_odd_merged_paperX W x) +
            2 * nt0179_odd_merged_cubicRat W * nt0179_odd_merged_paperY W y) /
          (RatFunc.X - nt0179_odd_merged_paperX W x) ^ 2 := by
    rw [hxMinus]
    exact nt0179_odd_merged_paperX_neg_addX_Q_common W hxy hxQ
  have heq := nt0179_odd_merged_paper_coordinates_equation W hxy
  have hdiff := nt0179_odd_merged_X_sub_paperX_ne_zero W hxQ
  have hprod := nt0179_odd_merged_symmetricOutput_pair_product W heq hdiff
  have hsum := nt0179_odd_merged_symmetricOutput_pair_sum W (nt0179_odd_merged_paperX W x) (nt0179_odd_merged_paperY W y) hdiff
  rw [← hrPlus, ← hrMinus] at hprod hsum
  have hprod' :
      algebraMap F[X] (RatFunc F)
          (nt0179_odd_merged_symmetricOutput W (nt0179_odd_merged_paperX W x).num (nt0179_odd_merged_paperX W x).denom 0) /
        algebraMap F[X] (RatFunc F)
          (nt0179_odd_merged_symmetricOutput W (nt0179_odd_merged_paperX W x).num (nt0179_odd_merged_paperX W x).denom 2) =
        nt0179_odd_merged_paperX W xMinus * nt0179_odd_merged_paperX W xPlus := by
    simpa only [mul_comm] using hprod
  have hsum' :
      algebraMap F[X] (RatFunc F)
          (nt0179_odd_merged_symmetricOutput W (nt0179_odd_merged_paperX W x).num (nt0179_odd_merged_paperX W x).denom 1) /
        algebraMap F[X] (RatFunc F)
          (nt0179_odd_merged_symmetricOutput W (nt0179_odd_merged_paperX W x).num (nt0179_odd_merged_paperX W x).denom 2) =
        nt0179_odd_merged_paperX W xMinus + nt0179_odd_merged_paperX W xPlus := by
    simpa only [add_comm] using hsum
  have hpoly : X * (nt0179_odd_merged_paperX W x).denom - (nt0179_odd_merged_paperX W x).num ≠ 0 :=
    nt0179_odd_merged_X_mul_denom_sub_num_ne_zero hdiff
  have hprimitive := nt0179_odd_merged_primitive_symmetricOutput W
    (RatFunc.isCoprime_num_denom (nt0179_odd_merged_paperX W x)) hpoly
  have hout2 :
      nt0179_odd_merged_symmetricOutput W (nt0179_odd_merged_paperX W x).num (nt0179_odd_merged_paperX W x).denom 2 ≠ 0 := by
    rw [nt0179_odd_merged_symmetricOutput_two]
    exact pow_ne_zero 2 hpoly
  have hprojective := projective_first_natDegree hprimitive hout2
    (nt0179_odd_merged_ratFunc_ne_zero_of_num_degree_gt hdegreeMinus)
    (nt0179_odd_merged_ratFunc_ne_zero_of_num_degree_gt hdegreePlus) hprod' hsum'
  have hcenter := nt0179_odd_merged_symmetricOutput_zero_natDegree W
    (RatFunc.num_ne_zero (nt0179_odd_merged_ratFunc_ne_zero_of_num_degree_gt hdegree)) hdegree
  omega


/- 1:51 nt0179_odd_merged_point_sub_one -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_point_sub_one [Finite F] (hchar : ringChar F ≠ 2)
  (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] (n : ℤ) :
  nt0179_odd_merged_point hchar W (n - 1) = nt0179_odd_merged_point hchar W n - nt0179_odd_merged_Q W := by
  have hstep := nt0179_odd_merged_point_add_one hchar W (n - 1)
  rw [show n - 1 + 1 = n by ring] at hstep
  rw [hstep]
  abel


end

/- 0:102 nt0179_odd_merged_d_recurrence -/
private lemma nt0179_odd_merged_d_recurrence [Finite F] (hchar : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic]
    (n : ℤ) :
    nt0179_odd_merged_d hchar W (n - 1) + nt0179_odd_merged_d hchar W (n + 1) = 2 * nt0179_odd_merged_d hchar W n + 2 := by
  cases hn : nt0179_odd_merged_point hchar W n with
  | zero =>
      have hplus := nt0179_odd_merged_point_add_one hchar W n
      have hminus := nt0179_odd_merged_point_sub_one hchar W n
      rw [hn] at hplus hminus
      have hplusQ : nt0179_odd_merged_point hchar W (n + 1) = nt0179_odd_merged_Q W := by
        simpa only [← WeierstrassCurve.Affine.Point.zero_def, zero_add] using hplus
      have hminusQ : nt0179_odd_merged_point hchar W (n - 1) = -nt0179_odd_merged_Q W := by
        simpa only [← WeierstrassCurve.Affine.Point.zero_def, zero_sub] using hminus
      have hdPlus := nt0179_odd_merged_d_eq_one_of_point_eq_Q hchar W hplusQ
      have hdMinus := nt0179_odd_merged_d_eq_one_of_point_eq_neg_Q hchar W hminusQ
      have hd : nt0179_odd_merged_d hchar W n = 0 := by simp [nt0179_odd_merged_d, hn]
      omega
  | some x y hxy =>
      cases hminusPoint : nt0179_odd_merged_point hchar W (n - 1) with
      | zero =>
          have hsub := nt0179_odd_merged_point_sub_one hchar W n
          rw [hn, hminusPoint] at hsub
          have hnQ : nt0179_odd_merged_point hchar W n = nt0179_odd_merged_Q W := by
            have hxyQ :
                (.some x y hxy : (nt0179_odd_merged_twist W).toAffine.Point) = nt0179_odd_merged_Q W :=
              sub_eq_zero.mp hsub.symm
            exact hn.trans hxyQ
          have hplus := nt0179_odd_merged_point_add_one hchar W n
          rw [hnQ] at hplus
          have hd := nt0179_odd_merged_d_eq_one_of_point_eq_Q hchar W hnQ
          have hdPlus := nt0179_odd_merged_d_eq_four_of_point_eq_two_Q hchar W hplus
          have hdMinus : nt0179_odd_merged_d hchar W (n - 1) = 0 := by
            simp [nt0179_odd_merged_d, hminusPoint]
          omega
      | some xMinus yMinus hMinus =>
          cases hplusPoint : nt0179_odd_merged_point hchar W (n + 1) with
          | zero =>
              have hadd := nt0179_odd_merged_point_add_one hchar W n
              rw [hn, hplusPoint] at hadd
              have hnNegQ : nt0179_odd_merged_point hchar W n = -nt0179_odd_merged_Q W := by
                have htranslated := congrArg
                  (fun nt0179_odd_merged_P : (nt0179_odd_merged_twist W).toAffine.Point ↦ nt0179_odd_merged_P - nt0179_odd_merged_Q W) hadd.symm
                have hxyNegQ :
                    (.some x y hxy : (nt0179_odd_merged_twist W).toAffine.Point) = -nt0179_odd_merged_Q W := by
                  simpa only [← WeierstrassCurve.Affine.Point.zero_def,
                    zero_sub, add_sub_cancel_right] using htranslated
                exact hn.trans hxyNegQ
              have hminus := nt0179_odd_merged_point_sub_one hchar W n
              rw [hnNegQ] at hminus
              have hminusNegTwo :
                  nt0179_odd_merged_point hchar W (n - 1) = -(nt0179_odd_merged_Q W + nt0179_odd_merged_Q W) := by
                calc
                  nt0179_odd_merged_point hchar W (n - 1) = -nt0179_odd_merged_Q W - nt0179_odd_merged_Q W := hminus
                  _ = -(nt0179_odd_merged_Q W + nt0179_odd_merged_Q W) := by abel
              have hd := nt0179_odd_merged_d_eq_one_of_point_eq_neg_Q hchar W hnNegQ
              have hdMinus :=
                nt0179_odd_merged_d_eq_four_of_point_eq_neg_two_Q hchar W hminusNegTwo
              have hdPlus : nt0179_odd_merged_d hchar W (n + 1) = 0 := by
                simp [nt0179_odd_merged_d, hplusPoint]
              omega
          | some xPlus yPlus hPlus =>
              have hplus := nt0179_odd_merged_point_add_one hchar W n
              have hminus := nt0179_odd_merged_point_sub_one hchar W n
              rw [hn, hplusPoint] at hplus
              rw [hn, hminusPoint] at hminus
              have hPNeQ :
                  (.some x y hxy : (nt0179_odd_merged_twist W).toAffine.Point) ≠ nt0179_odd_merged_Q W := by
                intro heq
                rw [heq] at hminus
                simp at hminus
              have hPNeNegQ :
                  (.some x y hxy : (nt0179_odd_merged_twist W).toAffine.Point) ≠ -nt0179_odd_merged_Q W := by
                intro heq
                rw [heq] at hplus
                simp at hplus
              have hQ : (nt0179_odd_merged_twist W).toAffine.Nonsingular
                  (nt0179_odd_merged_cubicRat W * RatFunc.X) (nt0179_odd_merged_cubicRat W ^ 2) :=
                WeierstrassCurve.Affine.equation_iff_nonsingular.mp
                  (nt0179_odd_merged_q_equation W)
              have hxQ : x ≠ nt0179_odd_merged_cubicRat W * RatFunc.X := by
                intro hx
                rcases (WeierstrassCurve.Affine.Point.X_eq_iff.mp hx) with
                  heq | heq
                · apply hPNeQ
                  rw [show nt0179_odd_merged_Q W = .some (nt0179_odd_merged_cubicRat W * RatFunc.X)
                    (nt0179_odd_merged_cubicRat W ^ 2) hQ from rfl]
                  exact heq
                · apply hPNeNegQ
                  rw [show nt0179_odd_merged_Q W = .some (nt0179_odd_merged_cubicRat W * RatFunc.X)
                    (nt0179_odd_merged_cubicRat W ^ 2) hQ from rfl]
                  exact heq
              have hdegree :=
                nt0179_odd_merged_num_natDegree_gt_denom_natDegree hchar W hn
              have hdegreeMinus :=
                nt0179_odd_merged_num_natDegree_gt_denom_natDegree
                  hchar W hminusPoint
              have hdegreePlus :=
                nt0179_odd_merged_num_natDegree_gt_denom_natDegree
                  hchar W hplusPoint
              have hgeneric := nt0179_odd_merged_generic_neighbor_degree_identity W hxQ
                hplus hminus hdegree hdegreeMinus hdegreePlus
              simpa [nt0179_odd_merged_d, hn, hminusPoint, hplusPoint, nt0179_odd_merged_paperX] using hgeneric




/- 1:52 nt0179_odd_merged_ringChar_ne_two -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_ringChar_ne_two (W : WeierstrassCurve F)
  [W.IsCharNeTwoNF] [W.IsElliptic] : ringChar F ≠ 2 := by
  intro hchar
  let _ : CharP F 2 := ringChar.of_eq hchar
  have htwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have h16 : (16 : F) = 0 := by
    calc
      (16 : F) = (2 : F) * 8 := by norm_num
      _ = 0 := by rw [htwo, zero_mul]
  have h64 : (64 : F) = 0 := by
    calc
      (64 : F) = (2 : F) * 32 := by norm_num
      _ = 0 := by rw [htwo, zero_mul]
  have h288 : (288 : F) = 0 := by
    calc
      (288 : F) = (2 : F) * 144 := by norm_num
      _ = 0 := by rw [htwo, zero_mul]
  have h432 : (432 : F) = 0 := by
    calc
      (432 : F) = (2 : F) * 216 := by norm_num
      _ = 0 := by rw [htwo, zero_mul]
  have hdelta : W.Δ = 0 := by
    rw [WeierstrassCurve.Δ_of_isCharNeTwoNF, h16, h64, h288, h432]
    ring
  rw [← W.coe_Δ'] at hdelta
  exact Units.ne_zero W.Δ' hdelta


end

/- 1:53 nt0179_odd_merged_degreeDataAtThree_of_pointCount_bounds -/
section

variable {F : Type u} [Field F]



private lemma nt0179_odd_merged_degreeDataAtThree_of_pointCount_bounds (N : ℕ) (hpos : 1 ≤ N) (hle : N ≤ 7) :
  Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData 3 N) := by
  let a : ℤ := 4 - N
  have hNpos : (1 : ℤ) ≤ N := by exact_mod_cast hpos
  have hNle : (N : ℤ) ≤ 7 := by exact_mod_cast hle
  have hdisc : a ^ 2 ≤ 9 := by
    dsimp only [a]
    nlinarith [mul_nonneg (sub_nonneg.mpr hNpos) (sub_nonneg.mpr hNle)]
  refine ⟨MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData.ofQuadratic
    3 N a (by simp [a]) ?_ ?_⟩
  · intro n
    norm_num
    nlinarith [sq_nonneg (2 * n + a)]
  · intro n hn _
    norm_num at hn
    nlinarith [sq_nonneg (2 * n + a)]


end

/- 1:54 manin_degree_data_of_card_eq_three -/
section




lemma manin_degree_data_of_card_eq_three
  {F : Type u} [Field F] [Finite F]
  {W : WeierstrassCurve F}

  (hF : Nat.card F = 3) :

  Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData
    (Nat.card F) (Nat.card W.toAffine.Point)) := by

  have hle := W.toAffine.natCard_point_le_two_mul_natCard_add_one
  simpa only [hF] using nt0179_odd_merged_degreeDataAtThree_of_pointCount_bounds
    (Nat.card W.toAffine.Point) Nat.card_pos (by omega)


end

/- 0:103 manin_degree_data_of_isCharNeTwoNF -/
theorem manin_degree_data_of_isCharNeTwoNF [Finite F]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharNeTwoNF] :
    Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData
      (Nat.card F) (Nat.card W.toAffine.Point)) := by
  by_cases hF : Nat.card F = 3
  · exact manin_degree_data_of_card_eq_three (W := W) hF
  · exact ⟨{
      d := nt0179_odd_merged_d (nt0179_odd_merged_ringChar_ne_two W) W
      zero := nt0179_odd_merged_d_zero (nt0179_odd_merged_ringChar_ne_two W) W
      negOne := nt0179_odd_merged_d_neg_one (nt0179_odd_merged_ringChar_ne_two W) W hF
      recurrence := nt0179_odd_merged_d_recurrence (nt0179_odd_merged_ringChar_ne_two W) W
      noAdjacentZeros := nt0179_odd_merged_noAdjacentZeros (nt0179_odd_merged_ringChar_ne_two W) W }⟩


/- 1:55 hasse_bound_of_isCharNeTwoNF -/
section




lemma hasse_bound_of_isCharNeTwoNF
  {F : Type u} [Field F] [Finite F]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharNeTwoNF] :

  (((Nat.card F : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)) ^ 2 ≤
    4 * (Nat.card F : ℤ)) :=

  (Classical.choice (manin_degree_data_of_isCharNeTwoNF W)).hasse_bound

end

end
end MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwist

/- ===== END adapted source: ../ManinTwistMerged.lean ===== -/

/- ===== BEGIN adapted source: ../ManinTwistCharTwoMerged.lean ===== -/
/- Merged from the two named ManinTwist sources; private support is restored in dependency order. -/
namespace MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwistCharTwo














noncomputable section

open Polynomial
open scoped CharTwo
open EllipticCurve.ManinProjectiveDegree

universe u

variable {F : Type u} [Field F]


/- 0:0 nt0179_char2_merged_quadraticDegree -/
private def nt0179_char2_merged_quadraticDegree (q : ℕ) (a n : ℤ) : ℤ :=
  n ^ 2 + a * n + q


/- 0:1 nt0179_char2_merged_nonnegativeQuadraticDegreeData -/
private def nt0179_char2_merged_nonnegativeQuadraticDegreeData (q N : ℕ) (a : ℤ)
    (ha : a = (q : ℤ) + 1 - (N : ℤ))
    (hnonneg : ∀ n, 0 ≤ nt0179_char2_merged_quadraticDegree q a n)
    (hnoAdjacent : ∀ n, nt0179_char2_merged_quadraticDegree q a n = 0 →
      nt0179_char2_merged_quadraticDegree q a (n + 1) = 0 → False) :
    MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData q N :=
  MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData.ofQuadratic q N a ha
    (by simpa only [nt0179_char2_merged_quadraticDegree] using hnonneg)
    (by simpa only [nt0179_char2_merged_quadraticDegree] using hnoAdjacent)


/- 0:2 nt0179_char2_merged_positiveQuadraticDegreeData -/
private def nt0179_char2_merged_positiveQuadraticDegreeData (q N : ℕ) (a : ℤ)
    (ha : a = (q : ℤ) + 1 - (N : ℤ)) (hpos : ∀ n, 0 < nt0179_char2_merged_quadraticDegree q a n) :
    MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData q N :=
  nt0179_char2_merged_nonnegativeQuadraticDegreeData q N a ha (fun n ↦ (hpos n).le)
    (fun n hn _ ↦ by nlinarith [hpos n])


/- 0:3 nt0179_char2_merged_frobeniusTail -/
private def nt0179_char2_merged_frobeniusTail (h k : F[X]) : ℕ → F[X]
  | 0 => 0
  | e + 1 => nt0179_char2_merged_frobeniusTail h k e ^ 2 + k ^ (2 ^ (e + 1) - 2) * h


/- 0:4 nt0179_char2_merged_frobeniusTail_identity -/
private lemma nt0179_char2_merged_frobeniusTail_identity [CharP F 2] (h k : F[X]) (e : ℕ) :
    nt0179_char2_merged_frobeniusTail h k e ^ 2 + k ^ (2 ^ e) * nt0179_char2_merged_frobeniusTail h k e =
      h ^ (2 ^ e) + k ^ (2 * (2 ^ e - 1)) * h := by
  induction e with
  | zero => simp [nt0179_char2_merged_frobeniusTail, CharTwo.add_self_eq_zero]
  | succ e ih =>
      let q := 2 ^ e
      have hq : 2 ^ (e + 1) = 2 * q := by simp [q, pow_succ, mul_comm]
      have hqpos : 0 < q := by simp [q]
      have hsq := congrArg (fun p : F[X] ↦ p ^ 2) ih
      dsimp only at hsq
      rw [CharTwo.add_sq, CharTwo.add_sq, mul_pow, mul_pow] at hsq
      have hB4 : (nt0179_char2_merged_frobeniusTail h k e ^ 2) ^ 2 = nt0179_char2_merged_frobeniusTail h k e ^ 4 := by
        ring
      have hk2q : (k ^ (2 ^ e)) ^ 2 = k ^ (2 * q) := by
        rw [← pow_mul]
        congr 1
      have hh2q : (h ^ (2 ^ e)) ^ 2 = h ^ (2 * q) := by
        rw [← pow_mul]
        congr 1
      have hk4q : (k ^ (2 * (2 ^ e - 1))) ^ 2 = k ^ (4 * q - 4) := by
        rw [← pow_mul]
        congr 1
        dsimp [q]
        omega
      rw [hB4, hk2q, hh2q, hk4q] at hsq
      have hsq' :
          nt0179_char2_merged_frobeniusTail h k e ^ 4 + k ^ (2 * q) * nt0179_char2_merged_frobeniusTail h k e ^ 2 =
            h ^ (2 * q) + k ^ (4 * q - 4) * h ^ 2 := hsq
      rw [nt0179_char2_merged_frobeniusTail, hq, CharTwo.add_sq]
      rw [show (k ^ (2 * q - 2) * h) ^ 2 =
        k ^ (4 * q - 4) * h ^ 2 by
          rw [mul_pow, ← pow_mul]
          congr 2
          omega]
      rw [mul_add]
      rw [show k ^ (2 * q) * (k ^ (2 * q - 2) * h) =
        k ^ (4 * q - 2) * h by
          rw [← mul_assoc, ← pow_add]
          congr 2
          omega]
      rw [show h ^ (2 * q) = (h ^ q) ^ 2 by
        rw [← pow_mul]
        congr 1
        omega]
      rw [show k ^ (2 * (2 * q - 1)) = k ^ (4 * q - 2) by
        congr 1
        omega]
      have hcancel :
          k ^ (4 * q - 4) * h ^ 2 + k ^ (4 * q - 4) * h ^ 2 = 0 :=
        CharTwo.add_self_eq_zero _
      linear_combination hsq' + hcancel


/- 0:5 nt0179_char2_merged_charTwoExponent -/
private def nt0179_char2_merged_charTwoExponent [Finite F] : ℕ := Nat.log 2 (Nat.card F)


/- 0:6 nt0179_char2_merged_card_eq_two_pow -/
private lemma nt0179_char2_merged_card_eq_two_pow [Finite F] [CharP F 2] :
    Nat.card F = 2 ^ nt0179_char2_merged_charTwoExponent (F := F) := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  obtain ⟨e, _, he⟩ := @FiniteField.card F _ fintypeF 2 _
  unfold nt0179_char2_merged_charTwoExponent
  rw [@Nat.card_eq_fintype_card F fintypeF, he, Nat.log_pow (by norm_num)]


/- 0:7 nt0179_char2_merged_charTwoFiber -/
private def nt0179_char2_merged_charTwoFiber (b c : F) :=
  {y : F // y ^ 2 + b * y = c}


/- 0:8 charTwoFiberFinite -/
private instance charTwoFiberFinite [Finite F] (b c : F) :
    Finite (nt0179_char2_merged_charTwoFiber b c) := by
  unfold nt0179_char2_merged_charTwoFiber
  infer_instance


/- 0:9 nt0179_char2_merged_frobeniusValue -/
private def nt0179_char2_merged_frobeniusValue (c b : F) : ℕ → F
  | 0 => 0
  | e + 1 => nt0179_char2_merged_frobeniusValue c b e ^ 2 + b ^ (2 ^ (e + 1) - 2) * c


/- 1:0 nt0179_char2_merged_ratFunc_ne_zero_of_num_degree_gt -/
section
variable {F : Type u} [Field F]



variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ratFunc_ne_zero_of_num_degree_gt {r : RatFunc F}
  (hdegree : r.denom.natDegree < r.num.natDegree) : r ≠ 0 := by
  intro hzero
  rw [hzero] at hdegree
  simp at hdegree




end

/- 1:1 nt0179_char2_merged_intDegree_pow -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_intDegree_pow {x : RatFunc F} (hx : x ≠ 0) (n : ℕ) :
  (x ^ n).intDegree = (n : ℤ) * x.intDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero n hx) hx, ih]
    push_cast
    ring




end

/- 1:2 nt0179_char2_merged_intDegree_pow_le_zero -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_intDegree_pow_le_zero {x : RatFunc F} (hx : x.intDegree ≤ 0)
  (n : ℕ) : (x ^ n).intDegree ≤ 0 := by
  by_cases hx0 : x = 0
  · cases n <;> simp [hx0]
  rw [nt0179_char2_merged_intDegree_pow hx0]
  exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) hx




end

/- 1:3 nt0179_char2_merged_intDegree_add_le_of_le -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_intDegree_add_le_of_le {x y : RatFunc F} {m : ℤ}
  (hm : 0 ≤ m) (hx : x.intDegree ≤ m) (hy : y.intDegree ≤ m) :
  (x + y).intDegree ≤ m := by
  by_cases hxy : x + y = 0
  · simp [hxy, hm]
  by_cases hy0 : y = 0
  · simpa [hy0] using hx
  exact (RatFunc.intDegree_add_le hy0 hxy).trans (max_le hx hy)




end

/- 1:4 nt0179_char2_merged_intDegree_mul_le_of_le -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_intDegree_mul_le_of_le {x y : RatFunc F} {m n : ℤ}
  (hmn : 0 ≤ m + n) (hx : x.intDegree ≤ m) (hy : y.intDegree ≤ n) :
  (x * y).intDegree ≤ m + n := by
  by_cases hx0 : x = 0
  · simp [hx0, hmn]
  by_cases hy0 : y = 0
  · simp [hy0, hmn]
  rw [RatFunc.intDegree_mul hx0 hy0]
  exact add_le_add hx hy




end

/- 1:5 nt0179_char2_merged_intDegree_add_eq_left_of_lt -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_intDegree_add_eq_left_of_lt {x y : RatFunc F}
  (hx0 : x ≠ 0) (hdegree : y.intDegree < x.intDegree) :
  (x + y).intDegree = x.intDegree := by
  by_cases hy0 : y = 0
  · simp [hy0]
  have hsum0 : x + y ≠ 0 := by
    intro hzero
    have hxy : x = -y := by linear_combination hzero
    have hdegrees := congrArg RatFunc.intDegree hxy
    rw [RatFunc.intDegree_neg] at hdegrees
    omega
  apply le_antisymm
  · exact (RatFunc.intDegree_add_le hy0 hsum0).trans (max_le le_rfl hdegree.le)
  · have hneg : -y ≠ 0 := neg_ne_zero.mpr hy0
    have hrecover : (x + y) + -y = x := by ring
    have hrecover0 : (x + y) + -y ≠ 0 := by rw [hrecover]; exact hx0
    have hbound := RatFunc.intDegree_add_le hneg hrecover0
    rw [hrecover, RatFunc.intDegree_neg] at hbound
    by_contra hnot
    have hlt : (x + y).intDegree < x.intDegree := lt_of_not_ge hnot
    omega




end

/- 1:6 nt0179_char2_merged_degreeDataAtTwo_of_pointCount_bounds -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_degreeDataAtTwo_of_pointCount_bounds (N : ℕ) (hpos : 1 ≤ N) (hle : N ≤ 5) :
  Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData 2 N) := by
  have hcases : N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 := by omega
  obtain rfl | rfl | rfl | rfl | rfl := hcases
  · exact ⟨nt0179_char2_merged_positiveQuadraticDegreeData 2 1 2 (by norm_num) (by
    intro n
    norm_num [nt0179_char2_merged_quadraticDegree]
    nlinarith [sq_nonneg (n + 1)])⟩
  · exact ⟨nt0179_char2_merged_positiveQuadraticDegreeData 2 2 1 (by norm_num) (by
    intro n
    norm_num [nt0179_char2_merged_quadraticDegree]
    nlinarith [sq_nonneg (2 * n + 1)])⟩
  · exact ⟨nt0179_char2_merged_positiveQuadraticDegreeData 2 3 0 (by norm_num) (by
    intro n
    norm_num [nt0179_char2_merged_quadraticDegree]
    nlinarith [sq_nonneg n])⟩
  · exact ⟨nt0179_char2_merged_positiveQuadraticDegreeData 2 4 (-1) (by norm_num) (by
    intro n
    norm_num [nt0179_char2_merged_quadraticDegree]
    nlinarith [sq_nonneg (2 * n - 1)])⟩
  · exact ⟨nt0179_char2_merged_positiveQuadraticDegreeData 2 5 (-2) (by norm_num) (by
    intro n
    norm_num [nt0179_char2_merged_quadraticDegree]
    nlinarith [sq_nonneg (n - 1)])⟩




end

/- 1:7 nt0179_char2_merged_degreeDataAtFour_of_pointCount_bounds -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_degreeDataAtFour_of_pointCount_bounds (N : ℕ) (hpos : 1 ≤ N) (hle : N ≤ 9) :
  Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData 4 N) := by
  let a : ℤ := 5 - N
  have hNpos : (1 : ℤ) ≤ N := by exact_mod_cast hpos
  have hNle : (N : ℤ) ≤ 9 := by exact_mod_cast hle
  have hdisc : a ^ 2 ≤ 16 := by
    dsimp only [a]
    nlinarith [mul_nonneg (sub_nonneg.mpr hNpos) (sub_nonneg.mpr hNle)]
  refine ⟨nt0179_char2_merged_nonnegativeQuadraticDegreeData 4 N a (by simp [a]) ?_ ?_⟩
  · intro n
    norm_num [nt0179_char2_merged_quadraticDegree]
    nlinarith [sq_nonneg (2 * n + a)]
  · intro n hn hn1
    norm_num [nt0179_char2_merged_quadraticDegree] at hn hn1
    nlinarith [sq_nonneg (2 * n + a)]







end

/- 1:8 manin_degree_data_of_card_eq_two -/
section
lemma manin_degree_data_of_card_eq_two
  {F : Type u} [Field F] [Finite F]
  {W : WeierstrassCurve F}

  (hF : Nat.card F = 2) :

  Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData
    (Nat.card F) (Nat.card W.toAffine.Point)) := by

  have hle := W.toAffine.natCard_point_le_two_mul_natCard_add_one
  simpa only [hF] using nt0179_char2_merged_degreeDataAtTwo_of_pointCount_bounds
    (Nat.card W.toAffine.Point) Nat.card_pos (by omega)







end

/- 1:9 manin_degree_data_of_card_eq_four -/
section
lemma manin_degree_data_of_card_eq_four
  {F : Type u} [Field F] [Finite F]
  {W : WeierstrassCurve F}

  (hF : Nat.card F = 4) :

  Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData
    (Nat.card F) (Nat.card W.toAffine.Point)) := by

  have hle := W.toAffine.natCard_point_le_two_mul_natCard_add_one
  simpa only [hF] using nt0179_char2_merged_degreeDataAtFour_of_pointCount_bounds
    (Nat.card W.toAffine.Point) Nat.card_pos (by omega)




end

/- 1:10 nt0179_char2_merged_charTwoFiber_card_eq_one -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_charTwoFiber_card_eq_one [Finite F] [CharP F 2] (c : F) :
  Nat.card (nt0179_char2_merged_charTwoFiber 0 c) = 1 := by
  have hsquareInjective : Function.Injective (fun y : F ↦ y ^ 2) := by
    intro y z hyz
    obtain hyz | hyz := (sq_eq_sq_iff_eq_or_eq_neg.mp hyz)
    · exact hyz
    · simpa only [CharTwo.neg_eq] using hyz
  obtain ⟨r, hr⟩ := Finite.surjective_of_injective hsquareInjective c
  let _ : Nonempty (nt0179_char2_merged_charTwoFiber 0 c) := ⟨⟨r, by simpa using hr⟩⟩
  let _ : Subsingleton (nt0179_char2_merged_charTwoFiber 0 c) := ⟨by
    intro y z
    apply Subtype.ext
    apply hsquareInjective
    simpa using y.property.trans z.property.symm⟩
  exact Nat.card_unique




end

/- 1:11 nt0179_char2_merged_charTwoFiber_card_eq_two -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_charTwoFiber_card_eq_two [Finite F] [CharP F 2]
  {b c r : F} (hb : b ≠ 0) (hr : r ^ 2 + b * r = c) :
  Nat.card (nt0179_char2_merged_charTwoFiber b c) = 2 := by
  classical
  have htwo : (2 : F) = 0 := CharTwo.two_eq_zero
  have hrb : (r + b) ^ 2 + b * (r + b) = c := by
    linear_combination hr + (r * b + b ^ 2) * htwo
  have hbr : r + b ≠ r := by
    intro h
    apply hb
    linear_combination h
  let e : nt0179_char2_merged_charTwoFiber b c ≃ Bool :=
    { toFun := fun y ↦ if y.1 = r then true else false
      invFun := fun value ↦ match value with
        | true => ⟨r, hr⟩
        | false => ⟨r + b, hrb⟩
      left_inv := by
        intro y
        have hfactor : (y.1 + r) * (y.1 + r + b) = 0 := by
          linear_combination y.property + hr + (y.1 * r + c) * htwo
        have hy : y.1 = r ∨ y.1 = r + b := by
          obtain h | h := mul_eq_zero.mp hfactor
          · left
            simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left h
          · right
            have hyr : y.1 + r = b := by
              simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left h
            calc
              y.1 = (y.1 + r) + r := by
                rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
              _ = b + r := by rw [hyr]
              _ = r + b := add_comm _ _
        apply Subtype.ext
        obtain hy | hy := hy
        · simp [hy]
        · simp [hy, hbr]
      right_inv := by
        intro value
        cases value <;> simp [hbr] }
  simpa using Nat.card_congr e




end

/- 1:12 nt0179_char2_merged_charTwoFiber_card_eq_zero -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_charTwoFiber_card_eq_zero [Finite F] (b c : F)
  (hempty : ¬∃ y, y ^ 2 + b * y = c) :
  Nat.card (nt0179_char2_merged_charTwoFiber b c) = 0 := by
  let _ : IsEmpty (nt0179_char2_merged_charTwoFiber b c) := ⟨fun y ↦ hempty ⟨y.1, y.property⟩⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)




end

/- 1:13 nt0179_char2_merged_charTwoFiber_card_le_two -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_charTwoFiber_card_le_two [Finite F] [CharP F 2]
  (b c : F) : Nat.card (nt0179_char2_merged_charTwoFiber b c) ≤ 2 := by
  by_cases hb : b = 0
  · subst b
    rw [nt0179_char2_merged_charTwoFiber_card_eq_one]
    omega
  by_cases hexists : ∃ y, y ^ 2 + b * y = c
  · obtain ⟨r, hr⟩ := hexists
    rw [nt0179_char2_merged_charTwoFiber_card_eq_two hb hr]
  · rw [nt0179_char2_merged_charTwoFiber_card_eq_zero b c hexists]
    omega




end

/- 1:14 nt0179_char2_merged_eval_frobeniusTail -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_eval_frobeniusTail (h k : F[X]) (x : F) (e : ℕ) :
  (nt0179_char2_merged_frobeniusTail h k e).eval x =
    nt0179_char2_merged_frobeniusValue (h.eval x) (k.eval x) e := by
  induction e with
  | zero => simp [nt0179_char2_merged_frobeniusTail, nt0179_char2_merged_frobeniusValue]
  | succ e ih => simp [nt0179_char2_merged_frobeniusTail, nt0179_char2_merged_frobeniusValue, ih]




end

/- 1:15 nt0179_char2_merged_frobenius_pow_eq_linear_add_value -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_frobenius_pow_eq_linear_add_value [CharP F 2]
  {b c y : F} (hy : y ^ 2 + b * y = c) (e : ℕ) :
  y ^ (2 ^ e) = b ^ (2 ^ e - 1) * y + nt0179_char2_merged_frobeniusValue c b e := by
  induction e with
  | zero => simp [nt0179_char2_merged_frobeniusValue]
  | succ e ih =>
    let q := 2 ^ e
    have hq : 2 ^ (e + 1) = 2 * q := by simp [q, pow_succ, mul_comm]
    have hqpos : 0 < q := by simp [q]
    have hy' : y ^ 2 = b * y + c := by
      calc
        y ^ 2 = c - b * y := eq_sub_of_add_eq hy
        _ = c + b * y := by
          simp only [sub_eq_add_neg, CharTwo.neg_eq]
        _ = b * y + c := add_comm _ _
    have hbpow : (b ^ (q - 1)) ^ 2 = b ^ (2 * q - 2) := by
      rw [← pow_mul]
      congr 1
      omega
    have hbnext : b ^ (2 * q - 2) * (b * y) = b ^ (2 * q - 1) * y := by
      calc
        b ^ (2 * q - 2) * (b * y) =
          (b ^ (2 * q - 2) * b) * y := by ring
        _ = b ^ (2 * q - 2 + 1) * y := by rw [pow_succ]
        _ = b ^ (2 * q - 1) * y := by congr 2; omega
    rw [hq]
    calc
      y ^ (2 * q) = (y ^ q) ^ 2 := by
        rw [← pow_mul]
        congr 1
        omega
      _ = (b ^ (q - 1) * y + nt0179_char2_merged_frobeniusValue c b e) ^ 2 := by
        rw [show q = 2 ^ e by rfl, ih]
      _ = b ^ (2 * q - 2) * y ^ 2 + nt0179_char2_merged_frobeniusValue c b e ^ 2 := by
        rw [CharTwo.add_sq, mul_pow, hbpow]
      _ = b ^ (2 * q - 2) * (b * y + c) +
        nt0179_char2_merged_frobeniusValue c b e ^ 2 := by rw [hy']
      _ = b ^ (2 * q - 1) * y +
        (nt0179_char2_merged_frobeniusValue c b e ^ 2 + b ^ (2 * q - 2) * c) := by
        rw [mul_add, hbnext]
        ring
      _ = b ^ (2 * q - 1) * y + nt0179_char2_merged_frobeniusValue c b (e + 1) := by
        rw [nt0179_char2_merged_frobeniusValue, hq]




end

/- 0:10 nt0179_char2_merged_frobeniusValue_eq_zero_of_mem_fiber -/
private lemma nt0179_char2_merged_frobeniusValue_eq_zero_of_mem_fiber [Finite F] [CharP F 2]
    {b c y : F} (hb : b ≠ 0) (hy : y ^ 2 + b * y = c) :
    nt0179_char2_merged_frobeniusValue c b (nt0179_char2_merged_charTwoExponent (F := F)) = 0 := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  have hyq : y ^ Nat.card F = y := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card y
  have hbq1 : b ^ (Nat.card F - 1) = 1 := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card_sub_one_eq_one b hb
  have h := nt0179_char2_merged_frobenius_pow_eq_linear_add_value hy
    (nt0179_char2_merged_charTwoExponent (F := F))
  rw [← nt0179_char2_merged_card_eq_two_pow (F := F), hyq, hbq1, one_mul] at h
  have hzero : (0 : F) = nt0179_char2_merged_frobeniusValue c b (nt0179_char2_merged_charTwoExponent (F := F)) :=
    add_left_cancel (by simpa only [add_zero] using h)
  exact hzero.symm


/- 0:11 nt0179_char2_merged_frobeniusValue_eq_zero_or_eq -/
private lemma nt0179_char2_merged_frobeniusValue_eq_zero_or_eq [Finite F] [CharP F 2]
    {b c : F} (hb : b ≠ 0) :
    nt0179_char2_merged_frobeniusValue c b (nt0179_char2_merged_charTwoExponent (F := F)) = 0 ∨
      nt0179_char2_merged_frobeniusValue c b (nt0179_char2_merged_charTwoExponent (F := F)) = b := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  have hbq : b ^ Nat.card F = b := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card b
  have hbq1 : b ^ (Nat.card F - 1) = 1 := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card_sub_one_eq_one b hb
  have hcq : c ^ Nat.card F = c := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card c
  have htail := congrArg (Polynomial.eval (0 : F))
    (nt0179_char2_merged_frobeniusTail_identity (C c) (C b) (nt0179_char2_merged_charTwoExponent (F := F)))
  simp only [eval_add, eval_mul, eval_pow, eval_C] at htail
  rw [nt0179_char2_merged_eval_frobeniusTail, eval_C, eval_C,
    ← nt0179_char2_merged_card_eq_two_pow (F := F), hbq, hcq] at htail
  rw [show b ^ (2 * (Nat.card F - 1)) = 1 by
    rw [mul_comm, pow_mul, hbq1, one_pow], one_mul] at htail
  rw [CharTwo.add_self_eq_zero] at htail
  have hfactor :
      nt0179_char2_merged_frobeniusValue c b (nt0179_char2_merged_charTwoExponent (F := F)) *
        (nt0179_char2_merged_frobeniusValue c b (nt0179_char2_merged_charTwoExponent (F := F)) + b) = 0 := by
    calc
      _ = nt0179_char2_merged_frobeniusValue c b (nt0179_char2_merged_charTwoExponent (F := F)) ^ 2 +
          b * nt0179_char2_merged_frobeniusValue c b (nt0179_char2_merged_charTwoExponent (F := F)) := by ring
      _ = 0 := htail
  rcases mul_eq_zero.mp hfactor with hzero | heq
  · exact Or.inl hzero
  · exact Or.inr (by
      simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left heq)


/- 0:12 nt0179_char2_merged_charTwoQuadratic -/
private def nt0179_char2_merged_charTwoQuadratic (b c : F) : F[X] :=
  X ^ 2 + C b * X + C c


/- 0:13 nt0179_char2_merged_frobeniusQuotient -/
private def nt0179_char2_merged_frobeniusQuotient (b c : F) : ℕ → F[X]
  | 0 => 0
  | e + 1 =>
      nt0179_char2_merged_charTwoQuadratic b c * nt0179_char2_merged_frobeniusQuotient b c e ^ 2 +
        C (b ^ (2 ^ (e + 1) - 2))


/- 0:14 nt0179_char2_merged_charTwoFrobeniusPolynomial -/
private def nt0179_char2_merged_charTwoFrobeniusPolynomial [Finite F] : F[X] :=
  X ^ Nat.card F - X


/- 1:16 nt0179_char2_merged_frobenius_polynomial_mod_quadratic -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_frobenius_polynomial_mod_quadratic [CharP F 2]
  (b c : F) (e : ℕ) :
  X ^ (2 ^ e) + C (b ^ (2 ^ e - 1)) * X + C (nt0179_char2_merged_frobeniusValue c b e) =
    nt0179_char2_merged_charTwoQuadratic b c * nt0179_char2_merged_frobeniusQuotient b c e := by
  induction e with
  | zero => simp [nt0179_char2_merged_frobeniusValue, nt0179_char2_merged_frobeniusQuotient,
    CharTwo.add_self_eq_zero]
  | succ e ih =>
    let q := 2 ^ e
    have hq : 2 ^ (e + 1) = 2 * q := by simp [q, pow_succ, mul_comm]
    have hqpos : 0 < q := by simp [q]
    have hbpow : (b ^ (q - 1)) ^ 2 = b ^ (2 * q - 2) := by
      rw [← pow_mul]
      congr 1
      omega
    have hbnext : b ^ (2 * q - 2) * b = b ^ (2 * q - 1) := by
      calc
        b ^ (2 * q - 2) * b = b ^ (2 * q - 2 + 1) := (pow_succ _ _).symm
        _ = b ^ (2 * q - 1) := by congr 1; omega
    rw [nt0179_char2_merged_frobeniusValue, nt0179_char2_merged_frobeniusQuotient, hq]
    rw [show X ^ (2 * q) = (X ^ q) ^ 2 by
      rw [← pow_mul]
      congr 1
      omega]
    rw [show C (b ^ (2 * q - 1)) * X =
      C (b ^ (2 * q - 2)) * (C b * X) by
        calc
          C (b ^ (2 * q - 1)) * X =
            C (b ^ (2 * q - 2) * b) * X := by rw [hbnext]
          _ = (C (b ^ (2 * q - 2)) * C b) * X := by rw [map_mul]
          _ = C (b ^ (2 * q - 2)) * (C b * X) := by ring]
    rw [show C (nt0179_char2_merged_frobeniusValue c b e ^ 2 + b ^ (2 * q - 2) * c) =
      C (nt0179_char2_merged_frobeniusValue c b e) ^ 2 +
        C (b ^ (2 * q - 2)) * C c by simp]
    rw [show C (b ^ (2 * q - 2)) = C (b ^ (q - 1)) ^ 2 by
      rw [← map_pow, hbpow]]
    calc
      (X ^ q) ^ 2 + C (b ^ (q - 1)) ^ 2 * (C b * X) +
        (C (nt0179_char2_merged_frobeniusValue c b e) ^ 2 +
          C (b ^ (q - 1)) ^ 2 * C c) =
        (X ^ q + C (b ^ (q - 1)) * X +
          C (nt0179_char2_merged_frobeniusValue c b e)) ^ 2 +
            C (b ^ (q - 1)) ^ 2 * nt0179_char2_merged_charTwoQuadratic b c := by
        rw [CharTwo.add_sq, CharTwo.add_sq]
        unfold nt0179_char2_merged_charTwoQuadratic
        have htwo : (2 : F[X]) = 0 := CharTwo.two_eq_zero
        linear_combination
          -(X ^ 2 * C (b ^ (q - 1)) ^ 2) * htwo
      _ = (nt0179_char2_merged_charTwoQuadratic b c * nt0179_char2_merged_frobeniusQuotient b c e) ^ 2 +
        C (b ^ (q - 1)) ^ 2 * nt0179_char2_merged_charTwoQuadratic b c := by
        rw [show X ^ q + C (b ^ (q - 1)) * X +
          C (nt0179_char2_merged_frobeniusValue c b e) =
            nt0179_char2_merged_charTwoQuadratic b c * nt0179_char2_merged_frobeniusQuotient b c e by
              simpa only [q] using ih]
      _ = nt0179_char2_merged_charTwoQuadratic b c *
        (nt0179_char2_merged_charTwoQuadratic b c * nt0179_char2_merged_frobeniusQuotient b c e ^ 2 +
          C (b ^ (q - 1)) ^ 2) := by ring




end

/- 1:17 nt0179_char2_merged_eval_charTwoFrobeniusPolynomial -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_eval_charTwoFrobeniusPolynomial [Finite F] (x : F) :
  (nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]).eval x = 0 := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  unfold nt0179_char2_merged_charTwoFrobeniusPolynomial
  rw [eval_sub, eval_pow, eval_X, @Nat.card_eq_fintype_card F fintypeF,
    FiniteField.pow_card, sub_self]




end

/- 1:18 nt0179_char2_merged_charTwoFrobeniusPolynomial_ne_zero -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_charTwoFrobeniusPolynomial_ne_zero [Finite F] :
  (nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]) ≠ 0 := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  have hdegree := FiniteField.X_pow_card_sub_X_natDegree_eq F
    (@Fintype.one_lt_card F fintypeF _)
  intro hzero
  unfold nt0179_char2_merged_charTwoFrobeniusPolynomial at hzero
  rw [@Nat.card_eq_fintype_card F fintypeF] at hzero
  rw [hzero] at hdegree
  simp only [natDegree_zero] at hdegree
  have hpos : 0 < Fintype.card F := Fintype.card_pos
  omega




end

/- 1:19 nt0179_char2_merged_charTwoFrobeniusPolynomial_splits -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_charTwoFrobeniusPolynomial_splits [Finite F] :
  (nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]).Splits := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  rw [Polynomial.splits_iff_card_roots]
  unfold nt0179_char2_merged_charTwoFrobeniusPolynomial
  rw [@Nat.card_eq_fintype_card F fintypeF,
    FiniteField.roots_X_pow_card_sub_X,
    FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card]
  simp




end

/- 0:15 nt0179_char2_merged_exists_mem_charTwoFiber_of_value_eq_zero -/
private lemma nt0179_char2_merged_exists_mem_charTwoFiber_of_value_eq_zero [Finite F] [CharP F 2]
    {b c : F} (hb : b ≠ 0)
    (hvalue : nt0179_char2_merged_frobeniusValue c b (nt0179_char2_merged_charTwoExponent (F := F)) = 0) :
    ∃ y, y ^ 2 + b * y = c := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  have hbq1 : b ^ (Nat.card F - 1) = 1 := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card_sub_one_eq_one b hb
  have hmod := nt0179_char2_merged_frobenius_polynomial_mod_quadratic b c
    (nt0179_char2_merged_charTwoExponent (F := F))
  rw [← nt0179_char2_merged_card_eq_two_pow (F := F), hbq1, hvalue] at hmod
  simp only [map_one, one_mul, map_zero, add_zero] at hmod
  have hmod' :
      nt0179_char2_merged_charTwoFrobeniusPolynomial =
        nt0179_char2_merged_charTwoQuadratic b c *
          nt0179_char2_merged_frobeniusQuotient b c (nt0179_char2_merged_charTwoExponent (F := F)) := by
    unfold nt0179_char2_merged_charTwoFrobeniusPolynomial
    simpa only [sub_eq_add_neg, CharTwo.neg_eq] using hmod
  have hdiv : nt0179_char2_merged_charTwoQuadratic b c ∣
      (nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]) :=
    ⟨nt0179_char2_merged_frobeniusQuotient b c (nt0179_char2_merged_charTwoExponent (F := F)), hmod'⟩
  have hsplit : (nt0179_char2_merged_charTwoQuadratic b c).Splits :=
    nt0179_char2_merged_charTwoFrobeniusPolynomial_splits.of_dvd
      nt0179_char2_merged_charTwoFrobeniusPolynomial_ne_zero hdiv
  have hnatDegree : (nt0179_char2_merged_charTwoQuadratic b c).natDegree = 2 := by
    exact (Polynomial.isMonicOfDegree_add_add_two b c).natDegree_eq
  have hdegree : (nt0179_char2_merged_charTwoQuadratic b c).degree ≠ 0 := by
    apply Polynomial.degree_ne_of_natDegree_ne
    rw [hnatDegree]
    norm_num
  obtain ⟨y, hy⟩ := hsplit.exists_eval_eq_zero hdegree
  refine ⟨y, ?_⟩
  unfold nt0179_char2_merged_charTwoQuadratic at hy
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hy
  have hy' : y ^ 2 + b * y = -c := eq_neg_of_add_eq_zero_left hy
  simpa only [CharTwo.neg_eq] using hy'


/- 0:16 nt0179_char2_merged_charTwoFiber_card_eq_two_of_value_eq_zero -/
private lemma nt0179_char2_merged_charTwoFiber_card_eq_two_of_value_eq_zero [Finite F] [CharP F 2]
    {b c : F} (hb : b ≠ 0)
    (hvalue : nt0179_char2_merged_frobeniusValue c b (nt0179_char2_merged_charTwoExponent (F := F)) = 0) :
    Nat.card (nt0179_char2_merged_charTwoFiber b c) = 2 := by
  obtain ⟨y, hy⟩ := nt0179_char2_merged_exists_mem_charTwoFiber_of_value_eq_zero hb hvalue
  exact nt0179_char2_merged_charTwoFiber_card_eq_two hb hy


/- 0:17 nt0179_char2_merged_charTwoFiber_card_eq_zero_of_value_eq -/
private lemma nt0179_char2_merged_charTwoFiber_card_eq_zero_of_value_eq [Finite F] [CharP F 2]
    {b c : F} (hb : b ≠ 0)
    (hvalue : nt0179_char2_merged_frobeniusValue c b (nt0179_char2_merged_charTwoExponent (F := F)) = b) :
    Nat.card (nt0179_char2_merged_charTwoFiber b c) = 0 := by
  apply nt0179_char2_merged_charTwoFiber_card_eq_zero
  rintro ⟨y, hy⟩
  have hzero := nt0179_char2_merged_frobeniusValue_eq_zero_of_mem_fiber hb hy
  exact hb (hvalue ▸ hzero)


/- 0:18 nt0179_char2_merged_ordinaryH -/
private def nt0179_char2_merged_ordinaryH (W : WeierstrassCurve F) : F[X] :=
  X ^ 3 + C W.a₂ * X ^ 2 + C W.a₆


/- 0:19 nt0179_char2_merged_ordinaryU -/
private def nt0179_char2_merged_ordinaryU [Finite F] (W : WeierstrassCurve F) : F[X] :=
  X * nt0179_char2_merged_frobeniusTail (nt0179_char2_merged_ordinaryH W) X (nt0179_char2_merged_charTwoExponent (F := F))


/- 0:20 nt0179_char2_merged_ordinaryH_pow_card -/
private lemma nt0179_char2_merged_ordinaryH_pow_card [Finite F] (W : WeierstrassCurve F) :
    nt0179_char2_merged_ordinaryH W ^ Nat.card F =
      X ^ (3 * Nat.card F) + C W.a₂ * X ^ (2 * Nat.card F) + C W.a₆ := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  rw [@Nat.card_eq_fintype_card F fintypeF]
  rw [← @FiniteField.expand_card F _ fintypeF]
  simp only [nt0179_char2_merged_ordinaryH, map_add, map_mul, map_pow, Polynomial.expand_X,
    Polynomial.expand_C]
  ring


/- 0:21 nt0179_char2_merged_ordinaryU_identity -/
private lemma nt0179_char2_merged_ordinaryU_identity [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    nt0179_char2_merged_ordinaryU W ^ 2 + X ^ (Nat.card F + 1) * nt0179_char2_merged_ordinaryU W =
      X ^ 2 * nt0179_char2_merged_ordinaryH W ^ Nat.card F + X ^ (2 * Nat.card F) * nt0179_char2_merged_ordinaryH W := by
  have htail := nt0179_char2_merged_frobeniusTail_identity (nt0179_char2_merged_ordinaryH W) X
    (nt0179_char2_merged_charTwoExponent (F := F))
  rw [← nt0179_char2_merged_card_eq_two_pow (F := F)] at htail
  have hcard : 1 < Nat.card F := Finite.one_lt_card
  have hterm :
      X ^ 2 * (X ^ (2 * (Nat.card F - 1)) * nt0179_char2_merged_ordinaryH W) =
        X ^ (2 * Nat.card F) * nt0179_char2_merged_ordinaryH W := by
    rw [← mul_assoc, ← pow_add]
    congr 2
    omega
  unfold nt0179_char2_merged_ordinaryU
  calc
    (X * nt0179_char2_merged_frobeniusTail (nt0179_char2_merged_ordinaryH W) X nt0179_char2_merged_charTwoExponent) ^ 2 +
        X ^ (Nat.card F + 1) *
          (X * nt0179_char2_merged_frobeniusTail (nt0179_char2_merged_ordinaryH W) X nt0179_char2_merged_charTwoExponent) =
      X ^ 2 * (nt0179_char2_merged_frobeniusTail (nt0179_char2_merged_ordinaryH W) X nt0179_char2_merged_charTwoExponent ^ 2 +
        X ^ Nat.card F * nt0179_char2_merged_frobeniusTail (nt0179_char2_merged_ordinaryH W) X nt0179_char2_merged_charTwoExponent) := by
          ring
    _ = X ^ 2 * (nt0179_char2_merged_ordinaryH W ^ Nat.card F +
        X ^ (2 * (Nat.card F - 1)) * nt0179_char2_merged_ordinaryH W) := by rw [htail]
    _ = _ := by rw [mul_add, hterm]


/- 0:22 nt0179_char2_merged_ordinaryTwist -/
private def nt0179_char2_merged_ordinaryTwist (W : WeierstrassCurve F) :
    WeierstrassCurve (RatFunc F) :=
  ⟨RatFunc.X, RatFunc.X ^ 3 + RatFunc.C W.a₆, 0, 0,
    RatFunc.C W.a₆ * RatFunc.X ^ 6⟩


/- 0:23 nt0179_char2_merged_ordinaryTwist_discriminant -/
private lemma nt0179_char2_merged_ordinaryTwist_discriminant [CharP F 2]
    (W : WeierstrassCurve F) :
    (nt0179_char2_merged_ordinaryTwist W).Δ = RatFunc.C W.a₆ * RatFunc.X ^ 12 := by
  simp only [nt0179_char2_merged_ordinaryTwist, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero, Nat.cast_one,
    zero_mul, one_mul, add_zero, zero_add, sub_zero, CharTwo.neg_eq]
  ring_nf

private instance [CharP F 2] (W : WeierstrassCurve F) [W.IsElliptic]
    [W.IsCharTwoJNeZeroNF] : (nt0179_char2_merged_ordinaryTwist W).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, nt0179_char2_merged_ordinaryTwist_discriminant,
    isUnit_iff_ne_zero]
  apply mul_ne_zero
  · have hb : W.a₆ ≠ 0 := by
      have h := W.Δ'.ne_zero
      rw [W.coe_Δ', WeierstrassCurve.Δ_of_isCharTwoJNeZeroNF_of_char_two] at h
      exact h
    intro hC
    apply hb
    apply RatFunc.C_injective
    simpa using hC
  · exact pow_ne_zero 12 RatFunc.X_ne_zero


/- 0:24 nt0179_char2_merged_ordinaryQ_equation -/
private lemma nt0179_char2_merged_ordinaryQ_equation [CharP F 2] (W : WeierstrassCurve F) :
    (nt0179_char2_merged_ordinaryTwist W).toAffine.Equation (RatFunc.X ^ 3) 0 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [nt0179_char2_merged_ordinaryTwist]
  ring_nf
  rw [CharTwo.two_eq_zero]
  simp


/- 0:25 nt0179_char2_merged_ordinaryQ -/
private def nt0179_char2_merged_ordinaryQ [CharP F 2] (W : WeierstrassCurve F) [W.IsElliptic]
    [W.IsCharTwoJNeZeroNF] : (nt0179_char2_merged_ordinaryTwist W).toAffine.Point :=
  WeierstrassCurve.Affine.Point.mk (nt0179_char2_merged_ordinaryQ_equation W)


/- 0:26 nt0179_char2_merged_ordinaryPZeroX -/
private def nt0179_char2_merged_ordinaryPZeroX [Finite F] : RatFunc F :=
  RatFunc.X ^ (Nat.card F + 2)


/- 0:27 nt0179_char2_merged_ordinaryPZeroY -/
private def nt0179_char2_merged_ordinaryPZeroY [Finite F] (W : WeierstrassCurve F) : RatFunc F :=
  algebraMap F[X] (RatFunc F) (X ^ 2 * nt0179_char2_merged_ordinaryU W)


/- 0:28 nt0179_char2_merged_ordinary_pZero_polynomial_equation -/
private lemma nt0179_char2_merged_ordinary_pZero_polynomial_equation [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    (X ^ 2 * nt0179_char2_merged_ordinaryU W) ^ 2 +
        X * X ^ (Nat.card F + 2) * (X ^ 2 * nt0179_char2_merged_ordinaryU W) =
      (X ^ (Nat.card F + 2)) ^ 3 +
        (X ^ 3 + C W.a₆) * (X ^ (Nat.card F + 2)) ^ 2 +
        C W.a₆ * X ^ 6 := by
  have hu := nt0179_char2_merged_ordinaryU_identity W
  have hh := nt0179_char2_merged_ordinaryH_pow_card W
  rw [hh] at hu
  unfold nt0179_char2_merged_ordinaryH at hu
  have hcancel :
      C W.a₂ * X ^ (2 * Nat.card F + 6) +
        C W.a₂ * X ^ (2 * Nat.card F + 6) = 0 :=
    CharTwo.add_self_eq_zero _
  linear_combination X ^ 4 * hu + hcancel


/- 0:29 nt0179_char2_merged_ordinaryPZero_equation -/
private lemma nt0179_char2_merged_ordinaryPZero_equation [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    (nt0179_char2_merged_ordinaryTwist W).toAffine.Equation (nt0179_char2_merged_ordinaryPZeroX (F := F))
      (nt0179_char2_merged_ordinaryPZeroY W) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  have h := congrArg (algebraMap F[X] (RatFunc F))
    (nt0179_char2_merged_ordinary_pZero_polynomial_equation W)
  simpa only [nt0179_char2_merged_ordinaryTwist, nt0179_char2_merged_ordinaryPZeroX, nt0179_char2_merged_ordinaryPZeroY, map_add, map_mul,
    map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, zero_mul, add_zero] using h


/- 0:30 nt0179_char2_merged_ordinaryPZero -/
private def nt0179_char2_merged_ordinaryPZero [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    (nt0179_char2_merged_ordinaryTwist W).toAffine.Point :=
  WeierstrassCurve.Affine.Point.mk (nt0179_char2_merged_ordinaryPZero_equation W)

private local instance : DecidableEq F := Classical.decEq F


/- 0:31 nt0179_char2_merged_ordinaryPoint -/
private def nt0179_char2_merged_ordinaryPoint [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] (n : ℤ) :
    (nt0179_char2_merged_ordinaryTwist W).toAffine.Point := nt0179_char2_merged_ordinaryPZero W + n • nt0179_char2_merged_ordinaryQ W


/- 0:32 nt0179_char2_merged_ordinaryPaperX -/
private def nt0179_char2_merged_ordinaryPaperX (x : RatFunc F) : RatFunc F := x / RatFunc.X ^ 2


/- 0:33 nt0179_char2_merged_ordinaryPaperY -/
private def nt0179_char2_merged_ordinaryPaperY (y : RatFunc F) : RatFunc F := y / RatFunc.X ^ 3


/- 0:34 nt0179_char2_merged_ordinaryBadAtInfinity -/
private def nt0179_char2_merged_ordinaryBadAtInfinity [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    (nt0179_char2_merged_ordinaryTwist W).toAffine.Point → Prop
  | 0 => False
  | .some x _ _ => (nt0179_char2_merged_ordinaryPaperX x).intDegree ≤ 0


/- 0:35 nt0179_char2_merged_ordinaryD -/
private def nt0179_char2_merged_ordinaryD [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    (n : ℤ) : ℕ :=
  match nt0179_char2_merged_ordinaryPoint W n with
  | 0 => 0
  | .some x _ _ => (RatFunc.num (nt0179_char2_merged_ordinaryPaperX x)).natDegree


/- 0:36 nt0179_char2_merged_ordinaryMinusOneNumerator -/
private def nt0179_char2_merged_ordinaryMinusOneNumerator [Finite F]
    (W : WeierstrassCurve F) : F[X] :=
  X ^ (2 * Nat.card F + 1) + X ^ (Nat.card F + 2) +
    X ^ (Nat.card F + 1) + nt0179_char2_merged_ordinaryU W


/- 1:20 nt0179_char2_merged_ordinaryPoint_add_one -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryPoint_add_one [Finite F] [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] (n : ℤ) :
  nt0179_char2_merged_ordinaryPoint W (n + 1) = nt0179_char2_merged_ordinaryPoint W n + nt0179_char2_merged_ordinaryQ W := by
  rw [nt0179_char2_merged_ordinaryPoint, nt0179_char2_merged_ordinaryPoint, add_one_zsmul]
  abel




end

/- 1:21 nt0179_char2_merged_ordinary_paper_coordinates_equation -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinary_paper_coordinates_equation [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
  {x y : RatFunc F} (hxy : (nt0179_char2_merged_ordinaryTwist W).toAffine.Nonsingular x y) :
  nt0179_char2_merged_ordinaryPaperY y ^ 2 + nt0179_char2_merged_ordinaryPaperX x * nt0179_char2_merged_ordinaryPaperY y =
    nt0179_char2_merged_ordinaryPaperX x ^ 3 +
      (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * nt0179_char2_merged_ordinaryPaperX x ^ 2 +
        RatFunc.C W.a₆ := by
  have heq := hxy.1
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [nt0179_char2_merged_ordinaryTwist] at heq
  unfold nt0179_char2_merged_ordinaryPaperX nt0179_char2_merged_ordinaryPaperY
  field_simp [RatFunc.X_ne_zero]
  linear_combination heq




end

/- 1:22 nt0179_char2_merged_intDegree_C_div_X_sq_le_zero -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_intDegree_C_div_X_sq_le_zero (b : F) :
  (RatFunc.C b / RatFunc.X ^ 2).intDegree ≤ 0 := by
  by_cases hb : b = 0
  · simp [hb]
  have hCb : RatFunc.C b ≠ 0 := by
    intro hzero
    apply hb
    apply RatFunc.C_injective
    simpa using hzero
  rw [RatFunc.intDegree_div hCb (pow_ne_zero 2 RatFunc.X_ne_zero)]
  rw [nt0179_char2_merged_intDegree_pow RatFunc.X_ne_zero]
  simp




end

/- 1:23 nt0179_char2_merged_ordinary_coefficient_intDegree_le_one -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinary_coefficient_intDegree_le_one (W : WeierstrassCurve F) :
  (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2).intDegree ≤ 1 := by
  exact nt0179_char2_merged_intDegree_add_le_of_le (m := 1) (by norm_num) (by simp)
    ((nt0179_char2_merged_intDegree_C_div_X_sq_le_zero W.a₆).trans (by norm_num))




end

/- 1:24 nt0179_char2_merged_ordinaryPaperY_intDegree_le_zero -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryPaperY_intDegree_le_zero [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
  {x y : RatFunc F} (hxy : (nt0179_char2_merged_ordinaryTwist W).toAffine.Nonsingular x y)
  (hx : (nt0179_char2_merged_ordinaryPaperX x).intDegree ≤ 0) :
  (nt0179_char2_merged_ordinaryPaperY y).intDegree ≤ 0 := by
  let r := nt0179_char2_merged_ordinaryPaperX x
  let s := nt0179_char2_merged_ordinaryPaperY y
  by_contra hsnot
  have hspos : 0 < s.intDegree := lt_of_not_ge hsnot
  have hs0 : s ≠ 0 := by
    intro hs
    rw [hs] at hspos
    simp at hspos
  have hs2 : (s ^ 2).intDegree = 2 * s.intDegree := by
    rw [nt0179_char2_merged_intDegree_pow hs0]
    norm_num
  have hrs : (r * s).intDegree ≤ s.intDegree := by
    simpa using nt0179_char2_merged_intDegree_mul_le_of_le (x := r) (y := s)
      (m := 0) (n := s.intDegree) (by simpa using hspos.le) hx le_rfl
  have hlhs : (s ^ 2 + r * s).intDegree = 2 * s.intDegree := by
    rw [nt0179_char2_merged_intDegree_add_eq_left_of_lt (pow_ne_zero 2 hs0), hs2]
    omega
  have hr3 : (r ^ 3).intDegree ≤ 0 := nt0179_char2_merged_intDegree_pow_le_zero hx 3
  have hr2 : (r ^ 2).intDegree ≤ 0 := nt0179_char2_merged_intDegree_pow_le_zero hx 2
  have hmiddle :
    ((RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2).intDegree ≤ 1 :=
    nt0179_char2_merged_intDegree_mul_le_of_le (m := 1) (n := 0) (by norm_num)
      (nt0179_char2_merged_ordinary_coefficient_intDegree_le_one W) hr2
  have hrhs :
    (r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
      RatFunc.C W.a₆).intDegree ≤ 1 := by
    have hfirst := nt0179_char2_merged_intDegree_add_le_of_le (m := 1) (by norm_num)
      (hr3.trans (by norm_num)) hmiddle
    exact nt0179_char2_merged_intDegree_add_le_of_le (m := 1) (by norm_num) hfirst (by simp)
  have heq := nt0179_char2_merged_ordinary_paper_coordinates_equation W hxy
  change s ^ 2 + r * s =
    r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
      RatFunc.C W.a₆ at heq
  have hlhsLe : (s ^ 2 + r * s).intDegree ≤ 1 := by rw [heq]; exact hrhs
  rw [hlhs] at hlhsLe
  omega




end

/- 1:25 nt0179_char2_merged_ordinaryPaperX_addX_Q_eq -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryPaperX_addX_Q_eq [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
  {x y : RatFunc F} (hx : x ≠ RatFunc.X ^ 3) :
  nt0179_char2_merged_ordinaryPaperX
    ((nt0179_char2_merged_ordinaryTwist W).toAffine.addX x (RatFunc.X ^ 3)
      ((nt0179_char2_merged_ordinaryTwist W).toAffine.slope x (RatFunc.X ^ 3) y 0)) =
    (nt0179_char2_merged_ordinaryPaperY y /
      (nt0179_char2_merged_ordinaryPaperX x - RatFunc.X)) ^ 2 +
      nt0179_char2_merged_ordinaryPaperY y / (nt0179_char2_merged_ordinaryPaperX x - RatFunc.X) +
        RatFunc.C W.a₆ / RatFunc.X ^ 2 + nt0179_char2_merged_ordinaryPaperX x := by
  rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
  simp only [WeierstrassCurve.Affine.addX, nt0179_char2_merged_ordinaryTwist, sub_zero]
  unfold nt0179_char2_merged_ordinaryPaperX nt0179_char2_merged_ordinaryPaperY
  field_simp [RatFunc.X_ne_zero, hx]
  have htwo : (2 : RatFunc F) = 0 := CharTwo.two_eq_zero
  simp only [sub_eq_add_neg, CharTwo.neg_eq]
  have hXX : (RatFunc.X ^ 3 : RatFunc F) + RatFunc.X ^ 3 = 0 :=
    CharTwo.add_self_eq_zero _
  linear_combination hXX




end

/- 1:26 nt0179_char2_merged_ordinaryPaperX_addX_Q_intDegree_le_zero -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryPaperX_addX_Q_intDegree_le_zero [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
  {x y : RatFunc F} (hxy : (nt0179_char2_merged_ordinaryTwist W).toAffine.Nonsingular x y)
  (hxQ : x ≠ RatFunc.X ^ 3)
  (hx : (nt0179_char2_merged_ordinaryPaperX x).intDegree ≤ 0) :
  (nt0179_char2_merged_ordinaryPaperX
    ((nt0179_char2_merged_ordinaryTwist W).toAffine.addX x (RatFunc.X ^ 3)
      ((nt0179_char2_merged_ordinaryTwist W).toAffine.slope x (RatFunc.X ^ 3) y 0))).intDegree ≤ 0 := by
  let r := nt0179_char2_merged_ordinaryPaperX x
  let s := nt0179_char2_merged_ordinaryPaperY y
  change r.intDegree ≤ 0 at hx
  have hs : s.intDegree ≤ 0 := nt0179_char2_merged_ordinaryPaperY_intDegree_le_zero W hxy hx
  have hdiff : r - RatFunc.X ≠ 0 := by
    intro hzero
    have hr : r = RatFunc.X := sub_eq_zero.mp hzero
    apply hxQ
    unfold r nt0179_char2_merged_ordinaryPaperX at hr
    calc
      x = RatFunc.X * RatFunc.X ^ 2 :=
        (div_eq_iff (pow_ne_zero 2 RatFunc.X_ne_zero)).mp hr
      _ = RatFunc.X ^ 3 := by ring
  have hdiffDegree : (r - RatFunc.X).intDegree = 1 := by
    rw [show r - RatFunc.X = -RatFunc.X + r by ring]
    rw [nt0179_char2_merged_intDegree_add_eq_left_of_lt (neg_ne_zero.mpr RatFunc.X_ne_zero)]
    · simp
    · rw [RatFunc.intDegree_neg]
      norm_num
      omega
  have hslope : (s / (r - RatFunc.X)).intDegree ≤ 0 := by
    by_cases hs0 : s = 0
    · simp [hs0]
    rw [RatFunc.intDegree_div hs0 hdiff, hdiffDegree]
    omega
  have hslope2 : ((s / (r - RatFunc.X)) ^ 2).intDegree ≤ 0 :=
    nt0179_char2_merged_intDegree_pow_le_zero hslope 2
  rw [nt0179_char2_merged_ordinaryPaperX_addX_Q_eq W hxQ]
  change ((s / (r - RatFunc.X)) ^ 2 + s / (r - RatFunc.X) +
    RatFunc.C W.a₆ / RatFunc.X ^ 2 + r).intDegree ≤ 0
  have hfirst := nt0179_char2_merged_intDegree_add_le_of_le (m := 0) (by norm_num) hslope2 hslope
  have hsecond := nt0179_char2_merged_intDegree_add_le_of_le (m := 0) (by norm_num) hfirst
    (nt0179_char2_merged_intDegree_C_div_X_sq_le_zero W.a₆)
  exact nt0179_char2_merged_intDegree_add_le_of_le (m := 0) (by norm_num) hsecond hx




end

/- 1:27 nt0179_char2_merged_ordinaryPaperX_Q_coordinate -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryPaperX_Q_coordinate :
  nt0179_char2_merged_ordinaryPaperX (RatFunc.X ^ 3 : RatFunc F) = RatFunc.X := by
  unfold nt0179_char2_merged_ordinaryPaperX
  field_simp [RatFunc.X_ne_zero]




end

/- 1:28 nt0179_char2_merged_ordinaryBadAtInfinity_neg -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryBadAtInfinity_neg [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
  (P : (nt0179_char2_merged_ordinaryTwist W).toAffine.Point) :
  nt0179_char2_merged_ordinaryBadAtInfinity W (-P) ↔ nt0179_char2_merged_ordinaryBadAtInfinity W P := by
  cases P with
  | zero => rfl
  | some x y hxy =>
    rw [WeierstrassCurve.Affine.Point.neg_some]
    rfl




end

/- 1:29 nt0179_char2_merged_ordinaryBadAtInfinity_add_Q -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryBadAtInfinity_add_Q [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
  {P : (nt0179_char2_merged_ordinaryTwist W).toAffine.Point}
  (hP : nt0179_char2_merged_ordinaryBadAtInfinity W P) :
  nt0179_char2_merged_ordinaryBadAtInfinity W (P + nt0179_char2_merged_ordinaryQ W) := by
  cases P with
  | zero => simp [nt0179_char2_merged_ordinaryBadAtInfinity] at hP
  | some x y hxy =>
    change (nt0179_char2_merged_ordinaryPaperX x).intDegree ≤ 0 at hP
    have hx : x ≠ RatFunc.X ^ 3 := by
      intro hx
      have hpaper : nt0179_char2_merged_ordinaryPaperX x = RatFunc.X := by
        rw [hx, nt0179_char2_merged_ordinaryPaperX_Q_coordinate]
      rw [hpaper] at hP
      norm_num at hP
    have hvertical :
      ¬(x = RatFunc.X ^ 3 ∧
        y = (nt0179_char2_merged_ordinaryTwist W).toAffine.negY (RatFunc.X ^ 3) 0) :=
      fun h ↦ hx h.1
    rw [show nt0179_char2_merged_ordinaryQ W = .some (RatFunc.X ^ 3) 0 _ from rfl]
    rw [WeierstrassCurve.Affine.Point.add_some hvertical]
    exact nt0179_char2_merged_ordinaryPaperX_addX_Q_intDegree_le_zero W hxy hx hP




end

/- 1:30 nt0179_char2_merged_ordinaryBadAtInfinity_sub_Q -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryBadAtInfinity_sub_Q [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
  {P : (nt0179_char2_merged_ordinaryTwist W).toAffine.Point}
  (hP : nt0179_char2_merged_ordinaryBadAtInfinity W P) :
  nt0179_char2_merged_ordinaryBadAtInfinity W (P - nt0179_char2_merged_ordinaryQ W) := by
  have hnegP : nt0179_char2_merged_ordinaryBadAtInfinity W (-P) :=
    (nt0179_char2_merged_ordinaryBadAtInfinity_neg W P).mpr hP
  have hadd := nt0179_char2_merged_ordinaryBadAtInfinity_add_Q W hnegP
  rw [show P - nt0179_char2_merged_ordinaryQ W = -(-P + nt0179_char2_merged_ordinaryQ W) by abel]
  exact (nt0179_char2_merged_ordinaryBadAtInfinity_neg W (-P + nt0179_char2_merged_ordinaryQ W)).mpr hadd




end

/- 1:31 nt0179_char2_merged_ordinaryBadAtInfinity_add_Q_iff -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryBadAtInfinity_add_Q_iff [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
  (P : (nt0179_char2_merged_ordinaryTwist W).toAffine.Point) :
  nt0179_char2_merged_ordinaryBadAtInfinity W (P + nt0179_char2_merged_ordinaryQ W) ↔ nt0179_char2_merged_ordinaryBadAtInfinity W P := by
  refine ⟨fun h ↦ ?_, nt0179_char2_merged_ordinaryBadAtInfinity_add_Q W⟩
  have hsub := nt0179_char2_merged_ordinaryBadAtInfinity_sub_Q W h
  simpa using hsub




end

/- 1:32 nt0179_char2_merged_ordinaryPaperX_pZeroX -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryPaperX_pZeroX [Finite F] :
  nt0179_char2_merged_ordinaryPaperX (nt0179_char2_merged_ordinaryPZeroX (F := F)) = RatFunc.X ^ Nat.card F := by
  unfold nt0179_char2_merged_ordinaryPaperX nt0179_char2_merged_ordinaryPZeroX
  rw [show Nat.card F + 2 = 2 + Nat.card F by omega, pow_add]
  field_simp [RatFunc.X_ne_zero]




end

/- 1:33 nt0179_char2_merged_ordinaryPZero_not_badAtInfinity -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryPZero_not_badAtInfinity [Finite F] [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
  ¬nt0179_char2_merged_ordinaryBadAtInfinity W (nt0179_char2_merged_ordinaryPZero W) := by
  intro hbad
  change (nt0179_char2_merged_ordinaryPaperX (nt0179_char2_merged_ordinaryPZeroX (F := F))).intDegree ≤ 0 at hbad
  rw [nt0179_char2_merged_ordinaryPaperX_pZeroX, nt0179_char2_merged_intDegree_pow RatFunc.X_ne_zero] at hbad
  simp only [RatFunc.intDegree_X, mul_one] at hbad
  have hcard : (0 : ℤ) < Nat.card F := by exact_mod_cast Nat.card_pos
  omega




end

/- 1:34 nt0179_char2_merged_ordinaryPoint_not_badAtInfinity -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryPoint_not_badAtInfinity [Finite F] [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] (n : ℤ) :
  ¬nt0179_char2_merged_ordinaryBadAtInfinity W (nt0179_char2_merged_ordinaryPoint W n) := by
  refine Int.inductionOn' n 0 ?_ ?_ ?_
  · simpa [nt0179_char2_merged_ordinaryPoint] using nt0179_char2_merged_ordinaryPZero_not_badAtInfinity W
  · intro k _ hk hbad
    apply hk
    apply (nt0179_char2_merged_ordinaryBadAtInfinity_add_Q_iff W (nt0179_char2_merged_ordinaryPoint W k)).mp
    rwa [← nt0179_char2_merged_ordinaryPoint_add_one W k]
  · intro k _ hk hbad
    apply hk
    have hstep := nt0179_char2_merged_ordinaryPoint_add_one W (k - 1)
    rw [show k - 1 + 1 = k by ring] at hstep
    rw [hstep]
    exact (nt0179_char2_merged_ordinaryBadAtInfinity_add_Q_iff W (nt0179_char2_merged_ordinaryPoint W (k - 1))).mpr hbad




end

/- 1:35 nt0179_char2_merged_ordinaryQ_ne_zero -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryQ_ne_zero [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
  nt0179_char2_merged_ordinaryQ W ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero _




end

/- 1:36 nt0179_char2_merged_ordinaryD_zero -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryD_zero [Finite F] [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
  nt0179_char2_merged_ordinaryD W 0 = Nat.card F := by
  rw [nt0179_char2_merged_ordinaryD, nt0179_char2_merged_ordinaryPoint]
  simp only [zero_zsmul, add_zero, nt0179_char2_merged_ordinaryPZero,
    WeierstrassCurve.Affine.Point.mk]
  have hx : nt0179_char2_merged_ordinaryPaperX (nt0179_char2_merged_ordinaryPZeroX (F := F)) =
    RatFunc.X ^ Nat.card F := by
    unfold nt0179_char2_merged_ordinaryPaperX nt0179_char2_merged_ordinaryPZeroX
    rw [show Nat.card F + 2 = 2 + Nat.card F by omega, pow_add]
    field_simp [RatFunc.X_ne_zero]
  rw [hx]
  change (RatFunc.num ((algebraMap F[X] (RatFunc F) X) ^ Nat.card F)).natDegree =
    Nat.card F
  rw [← map_pow, RatFunc.num_algebraMap, Polynomial.natDegree_X_pow]




end

/- 1:37 nt0179_char2_merged_ordinary_num_degree -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinary_num_degree [Finite F] [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
  {n : ℤ} {x y : RatFunc F}
  {hxy : (nt0179_char2_merged_ordinaryTwist W).toAffine.Nonsingular x y}
  (hn : nt0179_char2_merged_ordinaryPoint W n = .some x y hxy) :
  (RatFunc.denom (nt0179_char2_merged_ordinaryPaperX x)).natDegree <
    (RatFunc.num (nt0179_char2_merged_ordinaryPaperX x)).natDegree := by
  have hnotBad := nt0179_char2_merged_ordinaryPoint_not_badAtInfinity W n
  have hnotLe : ¬(nt0179_char2_merged_ordinaryPaperX x).intDegree ≤ 0 := by
    intro hdegree
    apply hnotBad
    rwa [hn]
  have hpos : 0 < (nt0179_char2_merged_ordinaryPaperX x).intDegree := lt_of_not_ge hnotLe
  unfold RatFunc.intDegree at hpos
  omega




end

/- 1:38 nt0179_char2_merged_ordinaryD_eq_zero_iff -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryD_eq_zero_iff [Finite F] [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
  (n : ℤ) :
  nt0179_char2_merged_ordinaryD W n = 0 ↔ nt0179_char2_merged_ordinaryPoint W n = 0 := by
  cases hp : nt0179_char2_merged_ordinaryPoint W n with
  | zero =>
    constructor
    · exact fun _ ↦ WeierstrassCurve.Affine.Point.zero_def.symm
    · intro _
      simp [nt0179_char2_merged_ordinaryD, hp]
  | some x y hxy =>
    have hdeg := nt0179_char2_merged_ordinary_num_degree W hp
    constructor
    · intro hd
      simp only [nt0179_char2_merged_ordinaryD, hp] at hd
      omega
    · exact fun hpzero ↦ (WeierstrassCurve.Affine.Point.some_ne_zero hxy hpzero).elim




end

/- 1:39 nt0179_char2_merged_ordinaryNoAdjacentZeros -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryNoAdjacentZeros [Finite F] [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
  : ∀ n, nt0179_char2_merged_ordinaryD W n = 0 → nt0179_char2_merged_ordinaryD W (n + 1) = 0 → False := by
  intro n hn hn1
  have hp := (nt0179_char2_merged_ordinaryD_eq_zero_iff W n).mp hn
  have hp1 := (nt0179_char2_merged_ordinaryD_eq_zero_iff W (n + 1)).mp hn1
  apply nt0179_char2_merged_ordinaryQ_ne_zero W
  have hs := nt0179_char2_merged_ordinaryPoint_add_one W n
  rw [hp, hp1] at hs
  simpa using hs.symm




end

/- 1:40 nt0179_char2_merged_ordinaryH_derivative -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryH_derivative [CharP F 2] (W : WeierstrassCurve F) :
  (nt0179_char2_merged_ordinaryH W).derivative = X ^ 2 := by
  unfold nt0179_char2_merged_ordinaryH
  simp only [derivative_add, derivative_mul, derivative_pow, derivative_X,
    derivative_C]
  have htwo : ((2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
  have hthree : ((3 : ℕ) : F) = 1 := by
    rw [show (3 : ℕ) = 2 + 1 by norm_num, Nat.cast_add, htwo,
      Nat.cast_one, zero_add]
  rw [htwo, hthree, map_zero, map_one]
  norm_num




end

/- 1:41 nt0179_char2_merged_derivative_frobeniusTail_ordinary -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_derivative_frobeniusTail_ordinary [CharP F 2]
  (W : WeierstrassCurve F) (e : ℕ) (he : 0 < e) :
  (nt0179_char2_merged_frobeniusTail (nt0179_char2_merged_ordinaryH W) X e).derivative = X ^ (2 ^ e) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  rw [nt0179_char2_merged_frobeniusTail]
  have hexponent : 2 ^ (e + 1) - 2 = 2 * (2 ^ e - 1) := by
    rw [pow_succ]
    omega
  rw [hexponent, show X ^ (2 * (2 ^ e - 1)) =
    (X ^ (2 ^ e - 1)) ^ 2 by
      rw [← pow_mul]
      congr 1
      omega]
  rw [derivative_add, derivative_pow, derivative_mul, derivative_pow,
    nt0179_char2_merged_ordinaryH_derivative]
  have htwo : ((2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
  rw [htwo, map_zero]
  norm_num
  rw [← pow_mul, ← pow_add]
  congr 1
  rw [pow_succ]
  have hpowpos : 0 < 2 ^ e := pow_pos (by norm_num) e
  omega




end

/- 0:37 nt0179_char2_merged_ordinaryU_derivative -/
private lemma nt0179_char2_merged_ordinaryU_derivative [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    (nt0179_char2_merged_ordinaryU W).derivative =
      nt0179_char2_merged_frobeniusTail (nt0179_char2_merged_ordinaryH W) X (nt0179_char2_merged_charTwoExponent (F := F)) +
        X ^ (Nat.card F + 1) := by
  have hexponent : 0 < nt0179_char2_merged_charTwoExponent (F := F) := by
    have hcard : 1 < Nat.card F := Finite.one_lt_card
    rw [nt0179_char2_merged_card_eq_two_pow (F := F)] at hcard
    exact Nat.pos_of_ne_zero fun h ↦ by simp [h] at hcard
  unfold nt0179_char2_merged_ordinaryU
  rw [derivative_mul, derivative_X,
    nt0179_char2_merged_derivative_frobeniusTail_ordinary W _ hexponent]
  rw [← nt0179_char2_merged_card_eq_two_pow (F := F)]
  simp only [one_mul]
  rw [mul_comm, ← pow_succ]


/- 0:38 nt0179_char2_merged_charTwoExponent_pos -/
private lemma nt0179_char2_merged_charTwoExponent_pos [Finite F] [CharP F 2] :
    0 < nt0179_char2_merged_charTwoExponent (F := F) := by
  have hcard : 1 < Nat.card F := Finite.one_lt_card
  rw [nt0179_char2_merged_card_eq_two_pow (F := F)] at hcard
  exact Nat.pos_of_ne_zero fun h ↦ by simp [h] at hcard


/- 1:42 nt0179_char2_merged_ordinaryH_natDegree -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryH_natDegree (W : WeierstrassCurve F) :
  (nt0179_char2_merged_ordinaryH W).natDegree = 3 := by
  unfold nt0179_char2_merged_ordinaryH
  compute_degree <;> norm_num




end

/- 1:43 nt0179_char2_merged_frobeniusTail_ordinary_natDegree -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_frobeniusTail_ordinary_natDegree
  (W : WeierstrassCurve F) (e : ℕ) (he : 0 < e) :
  (nt0179_char2_merged_frobeniusTail (nt0179_char2_merged_ordinaryH W) X e).natDegree = 3 * 2 ^ (e - 1) := by
  induction e using Nat.twoStepInduction with
  | zero => omega
  | one => simp [nt0179_char2_merged_frobeniusTail, nt0179_char2_merged_ordinaryH_natDegree]
  | more e ih ih1 =>
    rw [nt0179_char2_merged_frobeniusTail]
    have htail : nt0179_char2_merged_frobeniusTail (nt0179_char2_merged_ordinaryH W) X (e + 1) ≠ 0 := by
      intro hzero
      have hdegree := ih1 (by omega)
      rw [hzero] at hdegree
      simp at hdegree
    have hxpow : X ^ (2 ^ (e + 2) - 2) ≠ (0 : F[X]) :=
      pow_ne_zero _ X_ne_zero
    have hH : nt0179_char2_merged_ordinaryH W ≠ 0 := by
      intro hzero
      have hdegree := nt0179_char2_merged_ordinaryH_natDegree W
      rw [hzero] at hdegree
      simp at hdegree
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_pow, ih1 (by omega)]
      simp [pow_succ]
      ring
    · rw [natDegree_mul hxpow hH, natDegree_pow, natDegree_X,
      nt0179_char2_merged_ordinaryH_natDegree, natDegree_pow, ih1 (by omega)]
      norm_num
      have hpow : 2 ≤ 2 ^ (e + 1) := by
        rw [pow_succ]
        have hpos : 0 < 2 ^ e := pow_pos (by norm_num) e
        omega
      rw [pow_succ]
      omega




end

/- 0:39 nt0179_char2_merged_ordinaryU_natDegree -/
private lemma nt0179_char2_merged_ordinaryU_natDegree [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    (nt0179_char2_merged_ordinaryU W).natDegree =
      1 + 3 * 2 ^ (nt0179_char2_merged_charTwoExponent (F := F) - 1) := by
  unfold nt0179_char2_merged_ordinaryU
  have htailDegree := nt0179_char2_merged_frobeniusTail_ordinary_natDegree W
    (nt0179_char2_merged_charTwoExponent (F := F)) (nt0179_char2_merged_charTwoExponent_pos (F := F))
  have htail : nt0179_char2_merged_frobeniusTail (nt0179_char2_merged_ordinaryH W) X
      (nt0179_char2_merged_charTwoExponent (F := F)) ≠ 0 := by
    intro hzero
    rw [hzero] at htailDegree
    simp at htailDegree
  rw [natDegree_mul X_ne_zero htail, natDegree_X, htailDegree]


/- 0:40 nt0179_char2_merged_ordinaryMinusOneNumerator_natDegree -/
private lemma nt0179_char2_merged_ordinaryMinusOneNumerator_natDegree [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    (nt0179_char2_merged_ordinaryMinusOneNumerator W).natDegree = 2 * Nat.card F + 1 := by
  let e := nt0179_char2_merged_charTwoExponent (F := F)
  let half := 2 ^ (e - 1)
  have he : 0 < e := nt0179_char2_merged_charTwoExponent_pos (F := F)
  have hcard : Nat.card F = 2 * half := by
    rw [nt0179_char2_merged_card_eq_two_pow (F := F)]
    change 2 ^ e = 2 * half
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    dsimp only [half]
    rw [hk]
    rw [pow_succ, Nat.succ_sub_one]
    omega
  have hhalf : 1 ≤ half := by
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  have hU : (nt0179_char2_merged_ordinaryU W).natDegree ≤ 2 * Nat.card F := by
    rw [nt0179_char2_merged_ordinaryU_natDegree W]
    change 1 + 3 * half ≤ 2 * Nat.card F
    rw [hcard]
    omega
  let remainder := X ^ (Nat.card F + 2) +
    X ^ (Nat.card F + 1) + nt0179_char2_merged_ordinaryU W
  have hremainder : remainder.natDegree ≤ 2 * Nat.card F := by
    dsimp only [remainder]
    have hq : 2 ≤ Nat.card F := Finite.one_lt_card
    have hfirst : (X ^ (Nat.card F + 2) : F[X]).natDegree ≤
        2 * Nat.card F := by
      rw [natDegree_X_pow]
      omega
    have hsecond : (X ^ (Nat.card F + 1) : F[X]).natDegree ≤
        2 * Nat.card F := by
      rw [natDegree_X_pow]
      omega
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le hfirst hsecond)) hU)
  have heq : nt0179_char2_merged_ordinaryMinusOneNumerator W =
      X ^ (2 * Nat.card F + 1) + remainder := by
    unfold nt0179_char2_merged_ordinaryMinusOneNumerator remainder
    ring
  rw [heq, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow _
  · rw [natDegree_X_pow]
    omega


/- 0:41 nt0179_char2_merged_eval_derivative_ordinaryMinusOneNumerator -/
private lemma nt0179_char2_merged_eval_derivative_ordinaryMinusOneNumerator [Finite F]
    [CharP F 2] (W : WeierstrassCurve F) (x : F) :
    (nt0179_char2_merged_ordinaryMinusOneNumerator W).derivative.eval x =
      x + nt0179_char2_merged_frobeniusValue ((nt0179_char2_merged_ordinaryH W).eval x) x
        (nt0179_char2_merged_charTwoExponent (F := F)) := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  have hqcast : ((Nat.card F : ℕ) : F) = 0 := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact Nat.cast_card_eq_zero F
  have hcoeff1 : (((2 * Nat.card F + 1 : ℕ) : F)) = 1 := by
    push_cast
    rw [hqcast]
    ring
  have hcoeff2 : (((Nat.card F + 2 : ℕ) : F)) = 0 := by
    push_cast
    rw [hqcast, zero_add]
    exact CharTwo.two_eq_zero
  have hcoeff3 : (((Nat.card F + 1 : ℕ) : F)) = 1 := by
    push_cast
    rw [hqcast]
    ring
  have hxq : x ^ Nat.card F = x := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card x
  have hx2q : x ^ (2 * Nat.card F) = x ^ 2 := by
    rw [show 2 * Nat.card F = Nat.card F * 2 by omega, pow_mul, hxq]
  have hxq1 : x ^ (Nat.card F + 1) = x ^ 2 := by
    rw [pow_add, hxq]
    ring
  have hexponent1 : 2 * Nat.card F + 1 - 1 = 2 * Nat.card F := by omega
  have hexponent3 : Nat.card F + 1 - 1 = Nat.card F := by omega
  unfold nt0179_char2_merged_ordinaryMinusOneNumerator
  simp only [derivative_add, derivative_pow, derivative_X,
    nt0179_char2_merged_ordinaryU_derivative, eval_add, eval_mul, eval_pow, eval_X, eval_C,
    eval_one, nt0179_char2_merged_eval_frobeniusTail, hcoeff1, hcoeff2, hcoeff3, one_mul,
    zero_mul, hexponent1, hexponent3, hx2q, hxq, hxq1]
  have hcancel : x ^ 2 + x ^ 2 = 0 := CharTwo.add_self_eq_zero _
  linear_combination hcancel


/- 1:44 nt0179_char2_merged_eval_ordinaryU -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_eval_ordinaryU [Finite F] (W : WeierstrassCurve F) (x : F) :
  (nt0179_char2_merged_ordinaryU W).eval x =
    x * nt0179_char2_merged_frobeniusValue ((nt0179_char2_merged_ordinaryH W).eval x) x
      (nt0179_char2_merged_charTwoExponent (F := F)) := by
  simp only [nt0179_char2_merged_ordinaryU, eval_mul, eval_X, nt0179_char2_merged_eval_frobeniusTail]




end

/- 1:45 nt0179_char2_merged_eval_ordinaryMinusOneNumerator -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_eval_ordinaryMinusOneNumerator [Finite F] [CharP F 2]
  (W : WeierstrassCurve F) (x : F) :
  (nt0179_char2_merged_ordinaryMinusOneNumerator W).eval x =
    x ^ 2 + x * nt0179_char2_merged_frobeniusValue ((nt0179_char2_merged_ordinaryH W).eval x) x
      (nt0179_char2_merged_charTwoExponent (F := F)) := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  have hxq : x ^ Nat.card F = x := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card x
  have hx2q1 : x ^ (2 * Nat.card F + 1) = x ^ 3 := by
    calc
      x ^ (2 * Nat.card F + 1) = x ^ (2 * Nat.card F) * x := pow_succ _ _
      _ = (x ^ Nat.card F) ^ 2 * x := by
        rw [show 2 * Nat.card F = Nat.card F * 2 by omega, pow_mul]
      _ = x ^ 3 := by rw [hxq]; ring
  have hxq2 : x ^ (Nat.card F + 2) = x ^ 3 := by
    rw [pow_add, hxq]
    ring
  have hxq1 : x ^ (Nat.card F + 1) = x ^ 2 := by
    rw [pow_add, hxq]
    ring
  simp only [nt0179_char2_merged_ordinaryMinusOneNumerator, eval_add, eval_pow, eval_X,
    nt0179_char2_merged_eval_ordinaryU, hx2q1, hxq2, hxq1]
  have hcancel : x ^ 3 + x ^ 3 = 0 := CharTwo.add_self_eq_zero _
  linear_combination hcancel




end

/- 1:46 nt0179_char2_merged_frobeniusValue_zero_coefficient -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_frobeniusValue_zero_coefficient (c : F) (e : ℕ) (he : 0 < e) :
  nt0179_char2_merged_frobeniusValue c 0 e = c ^ (2 ^ (e - 1)) := by
  induction e using Nat.twoStepInduction with
  | zero => omega
  | one => simp [nt0179_char2_merged_frobeniusValue]
  | more e ih ih1 =>
    rw [nt0179_char2_merged_frobeniusValue, ih1 (by omega)]
    have hexponent : 0 < 2 ^ (e + 2) - 2 := by
      have hpowpos : 0 < 2 ^ e := pow_pos (by norm_num) e
      rw [show e + 2 = (e + 1) + 1 by omega, pow_succ, pow_succ]
      omega
    rw [zero_pow (Nat.ne_of_gt hexponent), zero_mul, add_zero, ← pow_mul]
    congr 1




end

/- 1:48 nt0179_char2_merged_rootMultiplicity_ordinaryNumerator_eq_zero -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_rootMultiplicity_ordinaryNumerator_eq_zero [Finite F]
  [CharP F 2] (W : WeierstrassCurve F) (x : F) (hx : x ≠ 0)
  (hvalue : nt0179_char2_merged_frobeniusValue ((nt0179_char2_merged_ordinaryH W).eval x) x
    (nt0179_char2_merged_charTwoExponent (F := F)) = 0) :
  Polynomial.rootMultiplicity x (nt0179_char2_merged_ordinaryMinusOneNumerator W) = 0 := by
  apply Polynomial.rootMultiplicity_eq_zero
  intro hroot
  have heval := nt0179_char2_merged_eval_ordinaryMinusOneNumerator W x
  rw [hvalue, mul_zero, add_zero] at heval
  exact (pow_ne_zero 2 hx) (heval.symm.trans hroot)




end

/- 1:49 nt0179_char2_merged_count_roots_charTwoFrobeniusPolynomial -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_count_roots_charTwoFrobeniusPolynomial [Finite F] (x : F) :
  Multiset.count x (nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]).roots = 1 := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  unfold nt0179_char2_merged_charTwoFrobeniusPolynomial
  rw [@Nat.card_eq_fintype_card F fintypeF,
    FiniteField.roots_X_pow_card_sub_X]
  simp




end

/- 1:50 nt0179_char2_merged_count_roots_charTwoFrobeniusPolynomial_sq -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_count_roots_charTwoFrobeniusPolynomial_sq [Finite F] (x : F) :
  Multiset.count x ((nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]) ^ 2).roots = 2 := by
  rw [Polynomial.roots_pow, Multiset.count_nsmul,
    nt0179_char2_merged_count_roots_charTwoFrobeniusPolynomial]




end

/- 1:51 nt0179_char2_merged_charTwo_natDegree_num_div -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_charTwo_natDegree_num_div (p q : F[X]) (hq : q ≠ 0) :
  (RatFunc.num
    (algebraMap F[X] (RatFunc F) p /
      algebraMap F[X] (RatFunc F) q)).natDegree =
    (p / gcd p q).natDegree := by
  have hg : gcd p q ≠ 0 := by
    intro hzero
    exact hq ((gcd_eq_zero_iff _ _).mp hzero).2
  have hgdivq : gcd p q ∣ q := gcd_dvd_right _ _
  have hmul : gcd p q * (q / gcd p q) = q :=
    EuclideanDomain.mul_div_cancel' hg hgdivq
  have hquotient : q / gcd p q ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hmul
    exact hq hmul.symm
  rw [RatFunc.num_div, Polynomial.natDegree_C_mul]
  exact inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hquotient)




end

/- 1:52 nt0179_char2_merged_ordinaryPZeroX_ne_QX -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryPZeroX_ne_QX [Finite F] :
  nt0179_char2_merged_ordinaryPZeroX (F := F) ≠ RatFunc.X ^ 3 := by
  intro heq
  have hdegree := congrArg RatFunc.intDegree heq
  simp only [nt0179_char2_merged_ordinaryPZeroX] at hdegree
  rw [nt0179_char2_merged_intDegree_pow RatFunc.X_ne_zero,
    nt0179_char2_merged_intDegree_pow RatFunc.X_ne_zero] at hdegree
  simp only [RatFunc.intDegree_X, mul_one] at hdegree
  have hcard : 1 < Nat.card F := Finite.one_lt_card
  omega




end

/- 1:53 nt0179_char2_merged_ordinaryPaperY_neg_pZeroY -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryPaperY_neg_pZeroY [Finite F] [CharP F 2]
  (W : WeierstrassCurve F) :
  nt0179_char2_merged_ordinaryPaperY
    ((nt0179_char2_merged_ordinaryTwist W).toAffine.negY (nt0179_char2_merged_ordinaryPZeroX (F := F))
      (nt0179_char2_merged_ordinaryPZeroY W)) =
    algebraMap F[X] (RatFunc F) (nt0179_char2_merged_ordinaryU W) / RatFunc.X +
      RatFunc.X ^ Nat.card F := by
  simp only [WeierstrassCurve.Affine.negY, nt0179_char2_merged_ordinaryTwist,
    nt0179_char2_merged_ordinaryPZeroX, nt0179_char2_merged_ordinaryPZeroY, sub_eq_add_neg, CharTwo.neg_eq]
  unfold nt0179_char2_merged_ordinaryPaperY
  rw [map_mul, map_pow, RatFunc.algebraMap_X]
  field_simp [RatFunc.X_ne_zero]
  ring




end

/- 1:54 nt0179_char2_merged_algebraMap_charTwoFrobeniusPolynomial -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_algebraMap_charTwoFrobeniusPolynomial [Finite F] [CharP F 2] :
  algebraMap F[X] (RatFunc F) nt0179_char2_merged_charTwoFrobeniusPolynomial =
    RatFunc.X ^ Nat.card F + RatFunc.X := by
  simp only [nt0179_char2_merged_charTwoFrobeniusPolynomial, sub_eq_add_neg, CharTwo.neg_eq,
    map_add, map_pow, RatFunc.algebraMap_X]




end

/- 1:55 nt0179_char2_merged_ordinary_product_formula -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinary_product_formula {R : Type*} [CommRing R] [CharP R 2]
  (t f g b z : R)
  (curve : z ^ 2 + t * f * g * z + t ^ 2 * f ^ 3 * g +
    b * t ^ 2 * g ^ 4 + t ^ 3 * f ^ 2 * g ^ 2 + b * f ^ 2 * g ^ 2 = 0) :
  (t * f * (t * g + f) + t * f * g + z) *
    (t * f * (t * g + f) + z) =
    (t ^ 2 * f ^ 2 + b * g ^ 2) * (t * g + f) ^ 2 := by
  have htwo : (2 : R) = 0 := CharTwo.two_eq_zero
  linear_combination curve +
    (-t * f * g ^ 3 * b + t * f ^ 2 * z + t ^ 2 * f * g * z -
      t ^ 2 * g ^ 4 * b - f ^ 2 * g ^ 2 * b) * htwo




end

/- 1:60 nt0179_char2_merged_ordinary_neighbor_plus -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinary_neighbor_plus [CharP F 2]
  (W : WeierstrassCurve F) {r s : RatFunc F}
  (heq : s ^ 2 + r * s =
    r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
      RatFunc.C W.a₆)
  (hdiff : RatFunc.X + r ≠ 0) :
  (s / (r - RatFunc.X)) ^ 2 + s / (r - RatFunc.X) +
    RatFunc.C W.a₆ / RatFunc.X ^ 2 + r =
    (RatFunc.X * r * (RatFunc.X + r) + RatFunc.X * s) /
      (RatFunc.X + r) ^ 2 := by
  have hdiffEq : r - RatFunc.X = RatFunc.X + r := by
    simp only [sub_eq_add_neg, CharTwo.neg_eq, add_comm]
  have hs2 : s ^ 2 =
    r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
      RatFunc.C W.a₆ + r * s := by
    calc
      s ^ 2 = (s ^ 2 + r * s) + r * s := by
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = _ := by rw [heq]
  rw [div_pow, hs2, hdiffEq]
  field_simp [hdiff, RatFunc.X_ne_zero]
  ring_nf
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero,
    Nat.cast_one, mul_zero, zero_add, add_zero]
  ring




end

/- 1:61 nt0179_char2_merged_ordinary_neighbor_minus -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinary_neighbor_minus [CharP F 2]
  (W : WeierstrassCurve F) {r s : RatFunc F}
  (heq : s ^ 2 + r * s =
    r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
      RatFunc.C W.a₆)
  (hdiff : RatFunc.X + r ≠ 0) :
  ((s + r) / (r - RatFunc.X)) ^ 2 +
    (s + r) / (r - RatFunc.X) +
      RatFunc.C W.a₆ / RatFunc.X ^ 2 + r =
    (RatFunc.X * r * (RatFunc.X + r) + RatFunc.X * r + RatFunc.X * s) /
      (RatFunc.X + r) ^ 2 := by
  have hdiffEq : r - RatFunc.X = RatFunc.X + r := by
    simp only [sub_eq_add_neg, CharTwo.neg_eq, add_comm]
  have hs2 : s ^ 2 =
    r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
      RatFunc.C W.a₆ + r * s := by
    calc
      s ^ 2 = (s ^ 2 + r * s) + r * s := by
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = _ := by rw [heq]
  have hsr2 : (s + r) ^ 2 =
    r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
      RatFunc.C W.a₆ + r * s + r ^ 2 := by
    calc
      (s + r) ^ 2 = s ^ 2 + r ^ 2 := by
        rw [add_sq, show (2 : RatFunc F) = 0 from CharTwo.two_eq_zero]
        ring
      _ = _ := by rw [hs2]
  rw [div_pow, hsr2, hdiffEq]
  field_simp [hdiff, RatFunc.X_ne_zero]
  ring_nf
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero,
    Nat.cast_one, mul_zero, zero_add, add_zero]
  ring




end

/- 1:62 nt0179_char2_merged_ordinary_neighbor_pair_product -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinary_neighbor_pair_product [CharP F 2]
  (W : WeierstrassCurve F) {r s : RatFunc F}
  (heq : s ^ 2 + r * s =
    r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
      RatFunc.C W.a₆)
  (hdiff : RatFunc.X + r ≠ 0) :
  ((s / (r - RatFunc.X)) ^ 2 + s / (r - RatFunc.X) +
    RatFunc.C W.a₆ / RatFunc.X ^ 2 + r) *
    (((s + r) / (r - RatFunc.X)) ^ 2 +
      (s + r) / (r - RatFunc.X) +
        RatFunc.C W.a₆ / RatFunc.X ^ 2 + r) =
    (RatFunc.X ^ 2 * r ^ 2 + RatFunc.C W.a₆) /
      (RatFunc.X + r) ^ 2 := by
  rw [nt0179_char2_merged_ordinary_neighbor_plus W heq hdiff,
    nt0179_char2_merged_ordinary_neighbor_minus W heq hdiff]
  have heq' := heq
  field_simp [RatFunc.X_ne_zero] at heq'
  have heq'' :
    s * r * RatFunc.X ^ 2 + s ^ 2 * RatFunc.X ^ 2 =
      r ^ 2 * RatFunc.X ^ 3 + r ^ 2 * RatFunc.C W.a₆ +
        r ^ 3 * RatFunc.X ^ 2 + RatFunc.X ^ 2 * RatFunc.C W.a₆ := by
    calc
      _ = s * (s + r) * RatFunc.X ^ 2 := by ring
      _ = r ^ 2 *
        (r * RatFunc.X ^ 2 + (RatFunc.X ^ 3 + RatFunc.C W.a₆)) +
          RatFunc.X ^ 2 * RatFunc.C W.a₆ := heq'
      _ = _ := by ring
  have hcurve :
    (RatFunc.X * s) ^ 2 + RatFunc.X * r * (RatFunc.X * s) +
      RatFunc.X ^ 2 * r ^ 3 + RatFunc.C W.a₆ * RatFunc.X ^ 2 +
        RatFunc.X ^ 3 * r ^ 2 + RatFunc.C W.a₆ * r ^ 2 = 0 := by
    calc
      _ = (s * r * RatFunc.X ^ 2 + s ^ 2 * RatFunc.X ^ 2) +
        (r ^ 2 * RatFunc.X ^ 3 + r ^ 2 * RatFunc.C W.a₆ +
          r ^ 3 * RatFunc.X ^ 2 + RatFunc.X ^ 2 * RatFunc.C W.a₆) := by
          ring
      _ = (r ^ 2 * RatFunc.X ^ 3 + r ^ 2 * RatFunc.C W.a₆ +
        r ^ 3 * RatFunc.X ^ 2 + RatFunc.X ^ 2 * RatFunc.C W.a₆) +
        (r ^ 2 * RatFunc.X ^ 3 + r ^ 2 * RatFunc.C W.a₆ +
          r ^ 3 * RatFunc.X ^ 2 + RatFunc.X ^ 2 * RatFunc.C W.a₆) := by
            rw [heq'']
      _ = 0 := CharTwo.add_self_eq_zero _
  have hcurve' :
    (RatFunc.X * s) ^ 2 + RatFunc.X * r * 1 * (RatFunc.X * s) +
      RatFunc.X ^ 2 * r ^ 3 * 1 +
        RatFunc.C W.a₆ * RatFunc.X ^ 2 * 1 ^ 4 +
          RatFunc.X ^ 3 * r ^ 2 * 1 ^ 2 +
            RatFunc.C W.a₆ * r ^ 2 * 1 ^ 2 = 0 := by
    simpa using hcurve
  have hformula := nt0179_char2_merged_ordinary_product_formula RatFunc.X r 1
    (RatFunc.C W.a₆) (RatFunc.X * s) hcurve'
  field_simp [hdiff]
  linear_combination hformula




end

/- 1:63 nt0179_char2_merged_ordinary_neighbor_pair_sum -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinary_neighbor_pair_sum [CharP F 2]
  (W : WeierstrassCurve F) {r s : RatFunc F}
  (hdiff : RatFunc.X + r ≠ 0) :
  ((s / (r - RatFunc.X)) ^ 2 + s / (r - RatFunc.X) +
    RatFunc.C W.a₆ / RatFunc.X ^ 2 + r) +
    (((s + r) / (r - RatFunc.X)) ^ 2 +
      (s + r) / (r - RatFunc.X) +
        RatFunc.C W.a₆ / RatFunc.X ^ 2 + r) =
    RatFunc.X * r / (RatFunc.X + r) ^ 2 := by
  have hdiff' : r - RatFunc.X ≠ 0 := by
    simpa only [sub_eq_add_neg, CharTwo.neg_eq, add_comm] using hdiff
  field_simp [hdiff, hdiff', RatFunc.X_ne_zero]
  ring_nf
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero,
    Nat.cast_one, CharTwo.neg_eq, sub_eq_add_neg, mul_zero, zero_add, add_zero]
  ring




end

/- 1:64 nt0179_char2_merged_ordinaryPaperY_negY -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryPaperY_negY [CharP F 2]
  (W : WeierstrassCurve F) (x y : RatFunc F) :
  nt0179_char2_merged_ordinaryPaperY ((nt0179_char2_merged_ordinaryTwist W).toAffine.negY x y) =
    nt0179_char2_merged_ordinaryPaperY y + nt0179_char2_merged_ordinaryPaperX x := by
  simp only [WeierstrassCurve.Affine.negY, nt0179_char2_merged_ordinaryTwist,
    sub_eq_add_neg, CharTwo.neg_eq]
  unfold nt0179_char2_merged_ordinaryPaperY nt0179_char2_merged_ordinaryPaperX
  field_simp [RatFunc.X_ne_zero]
  ring




end

/- 1:65 nt0179_char2_merged_neighborPolynomial_ne_zero -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_neighborPolynomial_ne_zero (r : RatFunc F)
  (hdiff : RatFunc.X + r ≠ 0) : X * r.denom + r.num ≠ 0 := by
  intro hzero
  have hden : algebraMap F[X] (RatFunc F) r.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
  have hnum : algebraMap F[X] (RatFunc F) r.num =
    r * algebraMap F[X] (RatFunc F) r.denom :=
    (div_eq_iff hden).mp (RatFunc.num_div_denom r)
  have hmap := congrArg (algebraMap F[X] (RatFunc F)) hzero
  simp only [map_add, map_mul, RatFunc.algebraMap_X, map_zero] at hmap
  rw [hnum] at hmap
  apply hdiff
  exact (mul_eq_zero.mp (show
    (RatFunc.X + r) * algebraMap F[X] (RatFunc F) r.denom = 0 by
      linear_combination hmap)).resolve_right hden




end

/- 1:66 nt0179_char2_merged_num_natDegree_div_of_isCoprime -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_num_natDegree_div_of_isCoprime (p q : F[X])
  (hp : p ≠ 0) (hq : q ≠ 0) (hcop : IsCoprime p q) :
  (RatFunc.num
    (algebraMap F[X] (RatFunc F) p /
      algebraMap F[X] (RatFunc F) q)).natDegree = p.natDegree := by
  rw [nt0179_char2_merged_charTwo_natDegree_num_div p q hq]
  have hgUnit : IsUnit (gcd p q) :=
    hcop.isUnit_of_dvd' (gcd_dvd_left _ _) (gcd_dvd_right _ _)
  have hg : gcd p q ≠ 0 := hgUnit.ne_zero
  have hmul : gcd p q * (p / gcd p q) = p :=
    EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _)
  have hquot : p / gcd p q ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hmul
    exact hp hmul.symm
  have hdegree := Polynomial.natDegree_mul hg hquot
  rw [hmul, Polynomial.natDegree_eq_zero_of_isUnit hgUnit, zero_add] at hdegree
  exact hdegree.symm




end

/- 1:67 nt0179_char2_merged_ordinaryPoint_sub_one -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryPoint_sub_one [Finite F] [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] (n : ℤ) :
  nt0179_char2_merged_ordinaryPoint W (n - 1) = nt0179_char2_merged_ordinaryPoint W n - nt0179_char2_merged_ordinaryQ W := by
  have hstep := nt0179_char2_merged_ordinaryPoint_add_one W (n - 1)
  rw [show n - 1 + 1 = n by ring] at hstep
  rw [hstep]
  abel




end

/- 1:68 nt0179_char2_merged_ordinaryQ_y_ne_negY -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryQ_y_ne_negY [CharP F 2]
  (W : WeierstrassCurve F) :
  (0 : RatFunc F) ≠
    (nt0179_char2_merged_ordinaryTwist W).toAffine.negY (RatFunc.X ^ 3) 0 := by
  simp only [WeierstrassCurve.Affine.negY, nt0179_char2_merged_ordinaryTwist, zero_add,
    sub_eq_add_neg, CharTwo.neg_eq]
  simpa only [add_zero] using
    (mul_ne_zero (RatFunc.X_ne_zero (K := F))
      (pow_ne_zero 3 (RatFunc.X_ne_zero (K := F)))).symm




end

/- 1:88 nt0179_char2_merged_super_product_formula -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_super_product_formula {R : Type*} [CommRing R] [CharP R 2]
  (t f g a b z : R)
  (curve : z ^ 2 + a * g ^ 2 * z + f ^ 3 * g + b * f * g ^ 3 +
    t ^ 3 * g ^ 4 + b * t * g ^ 4 = 0) :
  ((t * f + b * g) * (t * g + f) + a * z + a ^ 2 * g ^ 2) *
    ((t * f + b * g) * (t * g + f) + a * z) =
    (t ^ 2 * f ^ 2 + b ^ 2 * g ^ 2 + a ^ 2 * g * (t * g + f)) *
      (t * g + f) ^ 2 := by
  have htwo : (2 : R) = 0 := CharTwo.two_eq_zero
  linear_combination a ^ 2 * curve +
    (-t * f ^ 2 * g ^ 2 * a ^ 2 + t * f ^ 2 * a * z +
      t * f ^ 3 * b * g + t * b * g ^ 2 * a * z + t ^ 2 * f * g * a * z -
      t ^ 2 * f * g ^ 3 * a ^ 2 + 2 * t ^ 2 * f ^ 2 * b * g ^ 2 +
      t ^ 3 * f * b * g ^ 3 - t ^ 3 * g ^ 4 * a ^ 2 +
      f * b * g * a * z - f ^ 3 * g * a ^ 2) * htwo




end

/- 1:93 nt0179_char2_merged_super_neighbor_plus -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_super_neighbor_plus [CharP F 2]
  (W : WeierstrassCurve F) {r s : RatFunc F}
  (heq : s ^ 2 + RatFunc.C W.a₃ * s =
    r ^ 3 + RatFunc.C W.a₄ * r +
      RatFunc.X ^ 3 + RatFunc.C W.a₄ * RatFunc.X)
  (hdiff : RatFunc.X + r ≠ 0) :
  (s / (r - RatFunc.X)) ^ 2 + r + RatFunc.X =
    ((RatFunc.X * r + RatFunc.C W.a₄) * (RatFunc.X + r) +
      RatFunc.C W.a₃ * s) / (RatFunc.X + r) ^ 2 := by
  have hdiffEq : r - RatFunc.X = RatFunc.X + r := by
    simp only [sub_eq_add_neg, CharTwo.neg_eq, add_comm]
  have hs2 : s ^ 2 =
    r ^ 3 + RatFunc.C W.a₄ * r +
      RatFunc.X ^ 3 + RatFunc.C W.a₄ * RatFunc.X +
        RatFunc.C W.a₃ * s := by
    calc
      s ^ 2 = (s ^ 2 + RatFunc.C W.a₃ * s) +
        RatFunc.C W.a₃ * s := by
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = _ := by rw [heq]
  rw [div_pow, hs2, hdiffEq]
  field_simp [hdiff]
  ring_nf
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero,
    Nat.cast_one, mul_zero, add_zero]
  ring




end

/- 1:94 nt0179_char2_merged_super_neighbor_minus -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_super_neighbor_minus [CharP F 2]
  (W : WeierstrassCurve F) {r s : RatFunc F}
  (heq : s ^ 2 + RatFunc.C W.a₃ * s =
    r ^ 3 + RatFunc.C W.a₄ * r +
      RatFunc.X ^ 3 + RatFunc.C W.a₄ * RatFunc.X)
  (hdiff : RatFunc.X + r ≠ 0) :
  ((s + RatFunc.C W.a₃) / (r - RatFunc.X)) ^ 2 + r + RatFunc.X =
    ((RatFunc.X * r + RatFunc.C W.a₄) * (RatFunc.X + r) +
      RatFunc.C W.a₃ * s + RatFunc.C (W.a₃ ^ 2)) /
        (RatFunc.X + r) ^ 2 := by
  have hdiffEq : r - RatFunc.X = RatFunc.X + r := by
    simp only [sub_eq_add_neg, CharTwo.neg_eq, add_comm]
  have hs2 : s ^ 2 =
    r ^ 3 + RatFunc.C W.a₄ * r +
      RatFunc.X ^ 3 + RatFunc.C W.a₄ * RatFunc.X +
        RatFunc.C W.a₃ * s := by
    calc
      s ^ 2 = (s ^ 2 + RatFunc.C W.a₃ * s) +
        RatFunc.C W.a₃ * s := by
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = _ := by rw [heq]
  have hsum2 : (s + RatFunc.C W.a₃) ^ 2 =
    r ^ 3 + RatFunc.C W.a₄ * r +
      RatFunc.X ^ 3 + RatFunc.C W.a₄ * RatFunc.X +
        RatFunc.C W.a₃ * s + RatFunc.C (W.a₃ ^ 2) := by
    calc
      (s + RatFunc.C W.a₃) ^ 2 = s ^ 2 + RatFunc.C (W.a₃ ^ 2) := by
        rw [add_sq, show (2 : RatFunc F) = 0 from CharTwo.two_eq_zero]
        simp only [zero_mul, add_zero, ← map_pow]
      _ = _ := by rw [hs2]
  rw [div_pow, hsum2, hdiffEq]
  field_simp [hdiff]
  ring_nf
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero,
    Nat.cast_one, mul_zero, add_zero]
  ring




end

/- 1:95 nt0179_char2_merged_super_neighbor_pair_product -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_super_neighbor_pair_product [CharP F 2]
  (W : WeierstrassCurve F) {r s : RatFunc F}
  (heq : s ^ 2 + RatFunc.C W.a₃ * s =
    r ^ 3 + RatFunc.C W.a₄ * r +
      RatFunc.X ^ 3 + RatFunc.C W.a₄ * RatFunc.X)
  (hdiff : RatFunc.X + r ≠ 0) :
  ((s / (r - RatFunc.X)) ^ 2 + r + RatFunc.X) *
    (((s + RatFunc.C W.a₃) / (r - RatFunc.X)) ^ 2 + r + RatFunc.X) =
    (RatFunc.X ^ 2 * r ^ 2 + RatFunc.C (W.a₄ ^ 2) +
      RatFunc.C (W.a₃ ^ 2) * (RatFunc.X + r)) /
        (RatFunc.X + r) ^ 2 := by
  rw [nt0179_char2_merged_super_neighbor_plus W heq hdiff, nt0179_char2_merged_super_neighbor_minus W heq hdiff]
  have hcurve :
    s ^ 2 + RatFunc.C W.a₃ * s + r ^ 3 +
      RatFunc.C W.a₄ * r + RatFunc.X ^ 3 +
        RatFunc.C W.a₄ * RatFunc.X = 0 := by
    calc
      _ = (s ^ 2 + RatFunc.C W.a₃ * s) +
        (r ^ 3 + RatFunc.C W.a₄ * r + RatFunc.X ^ 3 +
          RatFunc.C W.a₄ * RatFunc.X) := by ring
      _ = (r ^ 3 + RatFunc.C W.a₄ * r + RatFunc.X ^ 3 +
        RatFunc.C W.a₄ * RatFunc.X) +
        (r ^ 3 + RatFunc.C W.a₄ * r + RatFunc.X ^ 3 +
          RatFunc.C W.a₄ * RatFunc.X) := by rw [heq]
      _ = 0 := CharTwo.add_self_eq_zero _
  have hformula := nt0179_char2_merged_super_product_formula RatFunc.X r 1
    (RatFunc.C W.a₃) (RatFunc.C W.a₄) s (by simpa using hcurve)
  simp only [map_pow] at ⊢
  simp only [mul_one, one_pow] at hformula
  field_simp [hdiff]
  linear_combination hformula




end

/- 1:96 nt0179_char2_merged_super_neighbor_pair_sum -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_super_neighbor_pair_sum [CharP F 2]
  (W : WeierstrassCurve F) {r s : RatFunc F}
  (hdiff : RatFunc.X + r ≠ 0) :
  ((s / (r - RatFunc.X)) ^ 2 + r + RatFunc.X) +
    (((s + RatFunc.C W.a₃) / (r - RatFunc.X)) ^ 2 + r + RatFunc.X) =
    RatFunc.C (W.a₃ ^ 2) / (RatFunc.X + r) ^ 2 := by
  have hdiff' : r - RatFunc.X ≠ 0 := by
    simpa only [sub_eq_add_neg, CharTwo.neg_eq, add_comm] using hdiff
  field_simp [hdiff, hdiff']
  ring_nf
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero,
    CharTwo.neg_eq, sub_eq_add_neg, mul_zero, zero_add, add_zero,
    ← map_pow]




end

/- 1:108 nt0179_char2_merged_ordinary_a₆_ne_zero -/
section
private lemma nt0179_char2_merged_ordinary_a₆_ne_zero [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
  W.a₆ ≠ 0 := by
  have h := W.Δ'.ne_zero
  rwa [W.coe_Δ', WeierstrassCurve.Δ_of_isCharTwoJNeZeroNF_of_char_two] at h




end

/- 0:42 nt0179_char2_merged_ordinaryTailValue_zero_ne_zero -/
private lemma nt0179_char2_merged_ordinaryTailValue_zero_ne_zero [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    nt0179_char2_merged_frobeniusValue ((nt0179_char2_merged_ordinaryH W).eval 0) 0
      (nt0179_char2_merged_charTwoExponent (F := F)) ≠ 0 := by
  rw [nt0179_char2_merged_frobeniusValue_zero_coefficient _ _ (nt0179_char2_merged_charTwoExponent_pos (F := F))]
  simp only [nt0179_char2_merged_ordinaryH, eval_add, eval_pow, eval_X, eval_mul, eval_C,
    zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
    mul_zero, zero_add]
  exact pow_ne_zero _ (nt0179_char2_merged_ordinary_a₆_ne_zero W)


/- 0:43 nt0179_char2_merged_ordinaryEquation_iff_fiber -/
private lemma nt0179_char2_merged_ordinaryEquation_iff_fiber [CharP F 2]
    (W : WeierstrassCurve F) [W.IsCharTwoJNeZeroNF] (x y : F) :
    W.toAffine.Equation x y ↔ y ^ 2 + x * y = (nt0179_char2_merged_ordinaryH W).eval x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.a₁_of_isCharTwoJNeZeroNF,
    WeierstrassCurve.a₃_of_isCharTwoJNeZeroNF,
    WeierstrassCurve.a₄_of_isCharTwoJNeZeroNF, one_mul, zero_mul,
    add_zero, nt0179_char2_merged_ordinaryH, eval_add, eval_pow, eval_X, eval_mul, eval_C]


/- 0:44 nt0179_char2_merged_affineSolutionsEquivOrdinaryFibers -/
private def nt0179_char2_merged_affineSolutionsEquivOrdinaryFibers [CharP F 2]
    (W : WeierstrassCurve F) [W.IsCharTwoJNeZeroNF] :
    {xy : F × F // W.toAffine.Equation xy.1 xy.2} ≃
      Σ x : F, nt0179_char2_merged_charTwoFiber x ((nt0179_char2_merged_ordinaryH W).eval x) where
  toFun xy := ⟨xy.1.1, ⟨xy.1.2, (nt0179_char2_merged_ordinaryEquation_iff_fiber W _ _).mp xy.2⟩⟩
  invFun xy := ⟨(xy.1, xy.2.1), (nt0179_char2_merged_ordinaryEquation_iff_fiber W _ _).mpr xy.2.2⟩
  left_inv xy := by
    apply Subtype.ext
    rfl
  right_inv xy := by
    cases xy
    rfl


/- 0:45 nt0179_char2_merged_ordinaryMinusOneNumerator_ne_zero -/
private lemma nt0179_char2_merged_ordinaryMinusOneNumerator_ne_zero [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) : nt0179_char2_merged_ordinaryMinusOneNumerator W ≠ 0 := by
  intro hzero
  have hdegree := nt0179_char2_merged_ordinaryMinusOneNumerator_natDegree W
  rw [hzero] at hdegree
  have hcard : 0 < Nat.card F := Nat.card_pos
  simp at hdegree


/- 0:46 nt0179_char2_merged_rootMultiplicity_ordinaryNumerator_zero -/
private lemma nt0179_char2_merged_rootMultiplicity_ordinaryNumerator_zero [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    Polynomial.rootMultiplicity 0 (nt0179_char2_merged_ordinaryMinusOneNumerator W) = 1 := by
  have hN := nt0179_char2_merged_ordinaryMinusOneNumerator_ne_zero W
  have hroot : (nt0179_char2_merged_ordinaryMinusOneNumerator W).IsRoot 0 := by
    change (nt0179_char2_merged_ordinaryMinusOneNumerator W).eval 0 = 0
    rw [nt0179_char2_merged_eval_ordinaryMinusOneNumerator]
    simp
  have hpositive : 0 <
      Polynomial.rootMultiplicity 0 (nt0179_char2_merged_ordinaryMinusOneNumerator W) :=
    (Polynomial.rootMultiplicity_pos hN).mpr hroot
  have hnotTwo : ¬1 <
      Polynomial.rootMultiplicity 0 (nt0179_char2_merged_ordinaryMinusOneNumerator W) := by
    intro htwo
    have hderivativeRoot :=
      (Polynomial.one_lt_rootMultiplicity_iff_isRoot hN).mp htwo |>.2
    have hderivative := nt0179_char2_merged_eval_derivative_ordinaryMinusOneNumerator W 0
    rw [show (nt0179_char2_merged_ordinaryMinusOneNumerator W).derivative.eval 0 = 0 from
      hderivativeRoot] at hderivative
    simp only [zero_add] at hderivative
    exact nt0179_char2_merged_ordinaryTailValue_zero_ne_zero W hderivative.symm
  omega


/- 0:47 nt0179_char2_merged_ordinaryNumerator_sq_dvd_of_value_eq -/
private lemma nt0179_char2_merged_ordinaryNumerator_sq_dvd_of_value_eq [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) (x : F)
    (hvalue : nt0179_char2_merged_frobeniusValue ((nt0179_char2_merged_ordinaryH W).eval x) x
      (nt0179_char2_merged_charTwoExponent (F := F)) = x) :
    (X - C x) ^ 2 ∣ nt0179_char2_merged_ordinaryMinusOneNumerator W := by
  have hN := nt0179_char2_merged_ordinaryMinusOneNumerator_ne_zero W
  have hroot : (nt0179_char2_merged_ordinaryMinusOneNumerator W).IsRoot x := by
    change (nt0179_char2_merged_ordinaryMinusOneNumerator W).eval x = 0
    rw [nt0179_char2_merged_eval_ordinaryMinusOneNumerator, hvalue]
    simpa only [pow_two] using CharTwo.add_self_eq_zero (x * x)
  have hderivativeRoot : (nt0179_char2_merged_ordinaryMinusOneNumerator W).derivative.IsRoot x := by
    change (nt0179_char2_merged_ordinaryMinusOneNumerator W).derivative.eval x = 0
    rw [nt0179_char2_merged_eval_derivative_ordinaryMinusOneNumerator, hvalue]
    exact CharTwo.add_self_eq_zero x
  have hmult : 1 <
      Polynomial.rootMultiplicity x (nt0179_char2_merged_ordinaryMinusOneNumerator W) :=
    (Polynomial.one_lt_rootMultiplicity_iff_isRoot hN).mpr
      ⟨hroot, hderivativeRoot⟩
  rw [← Polynomial.le_rootMultiplicity_iff hN]
  omega


/- 0:48 nt0179_char2_merged_ordinaryMinusOneGCD -/
private def nt0179_char2_merged_ordinaryMinusOneGCD [Finite F]
    (W : WeierstrassCurve F) : F[X] :=
  gcd (nt0179_char2_merged_ordinaryMinusOneNumerator W) (nt0179_char2_merged_charTwoFrobeniusPolynomial ^ 2)


/- 0:49 nt0179_char2_merged_count_roots_ordinaryMinusOneGCD -/
private lemma nt0179_char2_merged_count_roots_ordinaryMinusOneGCD [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    (x : F) :
    Multiset.count x (nt0179_char2_merged_ordinaryMinusOneGCD W).roots =
      2 - Nat.card (nt0179_char2_merged_charTwoFiber x ((nt0179_char2_merged_ordinaryH W).eval x)) := by
  have hN := nt0179_char2_merged_ordinaryMinusOneNumerator_ne_zero W
  have hL : (nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]) ≠ 0 :=
    nt0179_char2_merged_charTwoFrobeniusPolynomial_ne_zero
  have hLsq : (nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hL
  have hG : nt0179_char2_merged_ordinaryMinusOneGCD W ≠ 0 := by
    intro hzero
    unfold nt0179_char2_merged_ordinaryMinusOneGCD at hzero
    exact hN ((gcd_eq_zero_iff _ _).mp hzero).1
  have hGdivN : nt0179_char2_merged_ordinaryMinusOneGCD W ∣ nt0179_char2_merged_ordinaryMinusOneNumerator W := by
    unfold nt0179_char2_merged_ordinaryMinusOneGCD
    exact gcd_dvd_left _ _
  have hGdivL : nt0179_char2_merged_ordinaryMinusOneGCD W ∣
      (nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]) ^ 2 := by
    unfold nt0179_char2_merged_ordinaryMinusOneGCD
    exact gcd_dvd_right _ _
  have hlinearL : X - C x ∣ (nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    exact nt0179_char2_merged_eval_charTwoFrobeniusPolynomial x
  have hlinearLsq : (X - C x) ^ 2 ∣
      (nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]) ^ 2 :=
    pow_dvd_pow_of_dvd hlinearL 2
  by_cases hx : x = 0
  · subst x
    have hlinearN : X - C 0 ∣ nt0179_char2_merged_ordinaryMinusOneNumerator W := by
      apply Polynomial.dvd_iff_isRoot.mpr
      change (nt0179_char2_merged_ordinaryMinusOneNumerator W).eval 0 = 0
      rw [nt0179_char2_merged_eval_ordinaryMinusOneNumerator]
      simp
    have hlinearL' : X - C 0 ∣
        (nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]) ^ 2 :=
      hlinearL.trans ⟨nt0179_char2_merged_charTwoFrobeniusPolynomial, by ring⟩
    have hcommon : X - C 0 ∣ nt0179_char2_merged_ordinaryMinusOneGCD W := by
      unfold nt0179_char2_merged_ordinaryMinusOneGCD
      exact dvd_gcd hlinearN hlinearL'
    have hlower : 1 ≤
        Polynomial.rootMultiplicity 0 (nt0179_char2_merged_ordinaryMinusOneGCD W) := by
      rw [Polynomial.le_rootMultiplicity_iff hG]
      simpa using hcommon
    have hupper :
        Polynomial.rootMultiplicity 0 (nt0179_char2_merged_ordinaryMinusOneGCD W) ≤ 1 := by
      calc
        Polynomial.rootMultiplicity 0 (nt0179_char2_merged_ordinaryMinusOneGCD W) ≤
            Polynomial.rootMultiplicity 0 (nt0179_char2_merged_ordinaryMinusOneNumerator W) :=
          Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hN hGdivN 0
        _ = 1 := nt0179_char2_merged_rootMultiplicity_ordinaryNumerator_zero W
    have hroot : Polynomial.rootMultiplicity 0 (nt0179_char2_merged_ordinaryMinusOneGCD W) = 1 :=
      le_antisymm hupper hlower
    rw [Polynomial.count_roots, hroot, nt0179_char2_merged_charTwoFiber_card_eq_one]
  · rcases nt0179_char2_merged_frobeniusValue_eq_zero_or_eq
        (c := (nt0179_char2_merged_ordinaryH W).eval x) hx with hvalue | hvalue
    · have hupper :
          Polynomial.rootMultiplicity x (nt0179_char2_merged_ordinaryMinusOneGCD W) ≤ 0 := by
        calc
          Polynomial.rootMultiplicity x (nt0179_char2_merged_ordinaryMinusOneGCD W) ≤
              Polynomial.rootMultiplicity x (nt0179_char2_merged_ordinaryMinusOneNumerator W) :=
            Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hN hGdivN x
          _ = 0 := nt0179_char2_merged_rootMultiplicity_ordinaryNumerator_eq_zero W x hx hvalue
      have hroot : Polynomial.rootMultiplicity x (nt0179_char2_merged_ordinaryMinusOneGCD W) = 0 :=
        Nat.eq_zero_of_le_zero hupper
      rw [Polynomial.count_roots, hroot,
        nt0179_char2_merged_charTwoFiber_card_eq_two_of_value_eq_zero hx hvalue]
    · have hcommon : (X - C x) ^ 2 ∣ nt0179_char2_merged_ordinaryMinusOneGCD W := by
        unfold nt0179_char2_merged_ordinaryMinusOneGCD
        exact dvd_gcd (nt0179_char2_merged_ordinaryNumerator_sq_dvd_of_value_eq W x hvalue)
          hlinearLsq
      have hlower : 2 ≤
          Polynomial.rootMultiplicity x (nt0179_char2_merged_ordinaryMinusOneGCD W) :=
        (Polynomial.le_rootMultiplicity_iff hG).mpr hcommon
      have hrootL : Polynomial.rootMultiplicity x
          ((nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]) ^ 2) = 2 := by
        rw [← Polynomial.count_roots]
        exact nt0179_char2_merged_count_roots_charTwoFrobeniusPolynomial_sq x
      have hupper : Polynomial.rootMultiplicity x (nt0179_char2_merged_ordinaryMinusOneGCD W) ≤ 2 :=
        calc
          Polynomial.rootMultiplicity x (nt0179_char2_merged_ordinaryMinusOneGCD W) ≤
              Polynomial.rootMultiplicity x
                ((nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]) ^ 2) :=
            Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hLsq hGdivL x
          _ = 2 := hrootL
      have hroot : Polynomial.rootMultiplicity x (nt0179_char2_merged_ordinaryMinusOneGCD W) = 2 :=
        le_antisymm hupper hlower
      rw [Polynomial.count_roots, hroot,
        nt0179_char2_merged_charTwoFiber_card_eq_zero_of_value_eq hx hvalue]


/- 0:50 nt0179_char2_merged_ordinaryMinusOneGCD_natDegree -/
private lemma nt0179_char2_merged_ordinaryMinusOneGCD_natDegree [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    (nt0179_char2_merged_ordinaryMinusOneGCD W).natDegree =
      ∑ x : F, (2 - Nat.card (nt0179_char2_merged_charTwoFiber x ((nt0179_char2_merged_ordinaryH W).eval x))) := by
  have hL : (nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]) ≠ 0 :=
    nt0179_char2_merged_charTwoFrobeniusPolynomial_ne_zero
  have hLsq : (nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hL
  have hGdivL : nt0179_char2_merged_ordinaryMinusOneGCD W ∣
      (nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]) ^ 2 := by
    unfold nt0179_char2_merged_ordinaryMinusOneGCD
    exact gcd_dvd_right _ _
  have hsplit : (nt0179_char2_merged_ordinaryMinusOneGCD W).Splits :=
    (nt0179_char2_merged_charTwoFrobeniusPolynomial_splits (F := F)).pow 2 |>.of_dvd
      hLsq hGdivL
  have hsum :
      (∑ x : F, Multiset.count x (nt0179_char2_merged_ordinaryMinusOneGCD W).roots) =
        (nt0179_char2_merged_ordinaryMinusOneGCD W).roots.card := by
    simpa using (Multiset.sum_count_eq_card
      (s := Finset.univ) (m := (nt0179_char2_merged_ordinaryMinusOneGCD W).roots) (by simp))
  calc
    (nt0179_char2_merged_ordinaryMinusOneGCD W).natDegree =
        (nt0179_char2_merged_ordinaryMinusOneGCD W).roots.card := hsplit.natDegree_eq_card_roots
    _ = ∑ x : F, Multiset.count x (nt0179_char2_merged_ordinaryMinusOneGCD W).roots := hsum.symm
    _ = ∑ x : F,
        (2 - Nat.card (nt0179_char2_merged_charTwoFiber x ((nt0179_char2_merged_ordinaryH W).eval x))) := by
      apply Finset.sum_congr rfl
      intro x _
      exact nt0179_char2_merged_count_roots_ordinaryMinusOneGCD W x


/- 0:51 nt0179_char2_merged_ordinaryMinusOneGCD_natDegree_add_fiber_sum -/
private lemma nt0179_char2_merged_ordinaryMinusOneGCD_natDegree_add_fiber_sum
    [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    (nt0179_char2_merged_ordinaryMinusOneGCD W).natDegree +
        ∑ x : F, Nat.card (nt0179_char2_merged_charTwoFiber x ((nt0179_char2_merged_ordinaryH W).eval x)) =
      2 * Nat.card F := by
  rw [nt0179_char2_merged_ordinaryMinusOneGCD_natDegree W, ← Finset.sum_add_distrib]
  calc
    (∑ x : F, (2 - Nat.card (nt0179_char2_merged_charTwoFiber x ((nt0179_char2_merged_ordinaryH W).eval x)) +
        Nat.card (nt0179_char2_merged_charTwoFiber x ((nt0179_char2_merged_ordinaryH W).eval x)))) =
        ∑ _x : F, 2 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Nat.sub_add_cancel (nt0179_char2_merged_charTwoFiber_card_le_two x _)]
    _ = 2 * Nat.card F := by
      simp [Nat.card_eq_fintype_card, mul_comm]


/- 0:52 nt0179_char2_merged_ordinaryMinusOneQuotient_natDegree -/
private lemma nt0179_char2_merged_ordinaryMinusOneQuotient_natDegree [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    (nt0179_char2_merged_ordinaryMinusOneNumerator W / nt0179_char2_merged_ordinaryMinusOneGCD W).natDegree =
      (∑ x : F, Nat.card (nt0179_char2_merged_charTwoFiber x ((nt0179_char2_merged_ordinaryH W).eval x))) + 1 := by
  have hN := nt0179_char2_merged_ordinaryMinusOneNumerator_ne_zero W
  have hG : nt0179_char2_merged_ordinaryMinusOneGCD W ≠ 0 := by
    intro hzero
    unfold nt0179_char2_merged_ordinaryMinusOneGCD at hzero
    exact hN ((gcd_eq_zero_iff _ _).mp hzero).1
  have hGdivN : nt0179_char2_merged_ordinaryMinusOneGCD W ∣ nt0179_char2_merged_ordinaryMinusOneNumerator W := by
    unfold nt0179_char2_merged_ordinaryMinusOneGCD
    exact gcd_dvd_left _ _
  have hmulN : nt0179_char2_merged_ordinaryMinusOneGCD W *
      (nt0179_char2_merged_ordinaryMinusOneNumerator W / nt0179_char2_merged_ordinaryMinusOneGCD W) =
        nt0179_char2_merged_ordinaryMinusOneNumerator W :=
    EuclideanDomain.mul_div_cancel' hG hGdivN
  have hquotN : nt0179_char2_merged_ordinaryMinusOneNumerator W / nt0179_char2_merged_ordinaryMinusOneGCD W ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hmulN
    exact hN hmulN.symm
  have hdegreeProduct := Polynomial.natDegree_mul hG hquotN
  rw [hmulN, nt0179_char2_merged_ordinaryMinusOneNumerator_natDegree W] at hdegreeProduct
  have hdegreeG := nt0179_char2_merged_ordinaryMinusOneGCD_natDegree_add_fiber_sum W
  omega


/- 0:53 nt0179_char2_merged_num_natDegree_ordinaryMinusOneRat -/
private lemma nt0179_char2_merged_num_natDegree_ordinaryMinusOneRat [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    (RatFunc.num
      (algebraMap F[X] (RatFunc F) (nt0179_char2_merged_ordinaryMinusOneNumerator W) /
        algebraMap F[X] (RatFunc F) nt0179_char2_merged_charTwoFrobeniusPolynomial ^ 2)).natDegree =
      (∑ x : F, Nat.card (nt0179_char2_merged_charTwoFiber x ((nt0179_char2_merged_ordinaryH W).eval x))) + 1 := by
  rw [← map_pow (algebraMap F[X] (RatFunc F))
    (nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]) 2]
  rw [nt0179_char2_merged_charTwo_natDegree_num_div _ _
    (pow_ne_zero 2 nt0179_char2_merged_charTwoFrobeniusPolynomial_ne_zero)]
  exact nt0179_char2_merged_ordinaryMinusOneQuotient_natDegree W


/- 0:54 nt0179_char2_merged_ordinaryPaperX_negPZero_add_Q -/
private lemma nt0179_char2_merged_ordinaryPaperX_negPZero_add_Q [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    nt0179_char2_merged_ordinaryPaperX
        ((nt0179_char2_merged_ordinaryTwist W).toAffine.addX (nt0179_char2_merged_ordinaryPZeroX (F := F))
          (RatFunc.X ^ 3)
          ((nt0179_char2_merged_ordinaryTwist W).toAffine.slope (nt0179_char2_merged_ordinaryPZeroX (F := F))
            (RatFunc.X ^ 3)
            ((nt0179_char2_merged_ordinaryTwist W).toAffine.negY (nt0179_char2_merged_ordinaryPZeroX (F := F))
              (nt0179_char2_merged_ordinaryPZeroY W)) 0)) =
      algebraMap F[X] (RatFunc F) (nt0179_char2_merged_ordinaryMinusOneNumerator W) /
        algebraMap F[X] (RatFunc F) nt0179_char2_merged_charTwoFrobeniusPolynomial ^ 2 := by
  rw [nt0179_char2_merged_ordinaryPaperX_addX_Q_eq W nt0179_char2_merged_ordinaryPZeroX_ne_QX]
  rw [nt0179_char2_merged_ordinaryPaperX_pZeroX, nt0179_char2_merged_ordinaryPaperY_neg_pZeroY W]
  rw [nt0179_char2_merged_algebraMap_charTwoFrobeniusPolynomial]
  simp only [nt0179_char2_merged_ordinaryMinusOneNumerator, map_add, map_pow,
    RatFunc.algebraMap_X, sub_eq_add_neg, CharTwo.neg_eq]
  let q := Nat.card F
  let t : RatFunc F := RatFunc.X
  let r := t ^ q
  let u := algebraMap F[X] (RatFunc F) (nt0179_char2_merged_ordinaryU W)
  let a := RatFunc.C W.a₂
  let b := RatFunc.C W.a₆
  let s := u / t + r
  let L := r + t
  let n := t ^ (2 * q + 1) + t ^ (q + 2) + t ^ (q + 1) + u
  change (s / L) ^ 2 + s / L + b / t ^ 2 + r = n / L ^ 2
  have ht : t ≠ 0 := RatFunc.X_ne_zero
  have hL : L ≠ 0 := by
    dsimp only [L, r, t, q]
    rw [← nt0179_char2_merged_algebraMap_charTwoFrobeniusPolynomial (F := F)]
    exact RatFunc.algebraMap_ne_zero
      (nt0179_char2_merged_charTwoFrobeniusPolynomial_ne_zero (F := F))
  have hu := congrArg (algebraMap F[X] (RatFunc F)) (nt0179_char2_merged_ordinaryU_identity W)
  rw [nt0179_char2_merged_ordinaryH_pow_card W] at hu
  simp only [nt0179_char2_merged_ordinaryH, map_add, map_mul, map_pow, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C] at hu
  change u ^ 2 + t ^ (q + 1) * u =
    t ^ 2 * (t ^ (3 * q) + a * t ^ (2 * q) + b) +
      t ^ (2 * q) * (t ^ 3 + a * t ^ 2 + b) at hu
  have htq1 : t ^ (q + 1) = t * r := by
    dsimp only [r]
    rw [pow_succ]
    ring
  have ht2q : t ^ (2 * q) = r ^ 2 := by
    dsimp only [r]
    calc
      t ^ (2 * q) = t ^ (q * 2) := by congr 1; omega
      _ = (t ^ q) ^ 2 := pow_mul t q 2
  have ht3q : t ^ (3 * q) = r ^ 3 := by
    dsimp only [r]
    calc
      t ^ (3 * q) = t ^ (q * 3) := by congr 1; omega
      _ = (t ^ q) ^ 3 := pow_mul t q 3
  rw [htq1, ht2q, ht3q] at hu
  have hu' : u ^ 2 + t * r * u =
      t ^ 2 * r ^ 3 + b * t ^ 2 + t ^ 3 * r ^ 2 + b * r ^ 2 := by
    have hcancel : a * t ^ 2 * r ^ 2 + a * t ^ 2 * r ^ 2 = 0 :=
      CharTwo.add_self_eq_zero _
    linear_combination hu + hcancel
  dsimp only [s, n]
  field_simp [ht, hL]
  have htwo : (2 : RatFunc F) = 0 := CharTwo.two_eq_zero
  linear_combination hu' +
    (u * t * t ^ q + t * t ^ q * b + t ^ 2 * t ^ (q * 2) +
      t ^ 2 * t ^ (q * 3) + t ^ 2 * b + t ^ 3 * t ^ (q * 2) +
        t ^ (q * 2) * b) * htwo


/- 0:55 nt0179_char2_merged_ordinaryPoint_neg_one_eq_some -/
private lemma nt0179_char2_merged_ordinaryPoint_neg_one_eq_some [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    ∃ y hxy, nt0179_char2_merged_ordinaryPoint W (-1) =
      .some
        ((nt0179_char2_merged_ordinaryTwist W).toAffine.addX (nt0179_char2_merged_ordinaryPZeroX (F := F))
          (RatFunc.X ^ 3)
          ((nt0179_char2_merged_ordinaryTwist W).toAffine.slope (nt0179_char2_merged_ordinaryPZeroX (F := F))
            (RatFunc.X ^ 3)
            ((nt0179_char2_merged_ordinaryTwist W).toAffine.negY (nt0179_char2_merged_ordinaryPZeroX (F := F))
              (nt0179_char2_merged_ordinaryPZeroY W)) 0)) y hxy := by
  have hp : (nt0179_char2_merged_ordinaryTwist W).toAffine.Nonsingular
      (nt0179_char2_merged_ordinaryPZeroX (F := F)) (nt0179_char2_merged_ordinaryPZeroY W) :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      (nt0179_char2_merged_ordinaryPZero_equation W)
  have hneg : (nt0179_char2_merged_ordinaryTwist W).toAffine.Nonsingular
      (nt0179_char2_merged_ordinaryPZeroX (F := F))
      ((nt0179_char2_merged_ordinaryTwist W).toAffine.negY (nt0179_char2_merged_ordinaryPZeroX (F := F))
        (nt0179_char2_merged_ordinaryPZeroY W)) :=
    ((nt0179_char2_merged_ordinaryTwist W).toAffine.nonsingular_neg _ _).mpr hp
  have hnegP :
      -nt0179_char2_merged_ordinaryPZero W = .some (nt0179_char2_merged_ordinaryPZeroX (F := F))
        ((nt0179_char2_merged_ordinaryTwist W).toAffine.negY (nt0179_char2_merged_ordinaryPZeroX (F := F))
          (nt0179_char2_merged_ordinaryPZeroY W)) hneg := by
    rw [show nt0179_char2_merged_ordinaryPZero W =
      .some (nt0179_char2_merged_ordinaryPZeroX (F := F)) (nt0179_char2_merged_ordinaryPZeroY W) hp from rfl]
    rw [WeierstrassCurve.Affine.Point.neg_some]
  have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne
    (W := (nt0179_char2_merged_ordinaryTwist W).toAffine) nt0179_char2_merged_ordinaryPZeroX_ne_QX
    (h₁ := hneg)
    (h₂ := WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      (nt0179_char2_merged_ordinaryQ_equation W))
  rw [← hnegP, ← show nt0179_char2_merged_ordinaryQ W = .some (RatFunc.X ^ 3) 0 _ from rfl]
    at hadd
  have hpoint : nt0179_char2_merged_ordinaryPoint W (-1) =
      -(-nt0179_char2_merged_ordinaryPZero W + nt0179_char2_merged_ordinaryQ W) := by
    unfold nt0179_char2_merged_ordinaryPoint
    simp only [neg_one_zsmul]
    abel
  rw [hpoint, hadd, WeierstrassCurve.Affine.Point.neg_some]
  exact ⟨_, _, rfl⟩


/- 1:47 nt0179_char2_merged_ordinaryPointCount_eq_fiber_sum -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryPointCount_eq_fiber_sum [Fintype F] [CharP F 2]
  (W : WeierstrassCurve F) [W.IsCharTwoJNeZeroNF] [W.IsElliptic] :
  Nat.card W.toAffine.Point =
    (∑ x : F, Nat.card (nt0179_char2_merged_charTwoFiber x ((nt0179_char2_merged_ordinaryH W).eval x))) + 1 := by
  rw [W.toAffine.natCard_point_eq_natCard_affineSolutions_add_one]
  rw [Nat.card_congr (nt0179_char2_merged_affineSolutionsEquivOrdinaryFibers W), Nat.card_sigma]




end

/- 0:56 nt0179_char2_merged_ordinaryD_neg_one -/
private lemma nt0179_char2_merged_ordinaryD_neg_one [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    nt0179_char2_merged_ordinaryD W (-1) = Nat.card W.toAffine.Point := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨y, hxy, hpoint⟩ := nt0179_char2_merged_ordinaryPoint_neg_one_eq_some W
  unfold nt0179_char2_merged_ordinaryD
  rw [hpoint]
  change
    (RatFunc.num
      (nt0179_char2_merged_ordinaryPaperX
        ((nt0179_char2_merged_ordinaryTwist W).toAffine.addX (nt0179_char2_merged_ordinaryPZeroX (F := F))
          (RatFunc.X ^ 3)
          ((nt0179_char2_merged_ordinaryTwist W).toAffine.slope (nt0179_char2_merged_ordinaryPZeroX (F := F))
            (RatFunc.X ^ 3)
            ((nt0179_char2_merged_ordinaryTwist W).toAffine.negY (nt0179_char2_merged_ordinaryPZeroX (F := F))
              (nt0179_char2_merged_ordinaryPZeroY W)) 0)))).natDegree = _
  rw [nt0179_char2_merged_ordinaryPaperX_negPZero_add_Q W]
  rw [nt0179_char2_merged_num_natDegree_ordinaryMinusOneRat W]
  exact (nt0179_char2_merged_ordinaryPointCount_eq_fiber_sum W).symm


/- 0:57 nt0179_char2_merged_ordinaryNeighborFirst -/
private def nt0179_char2_merged_ordinaryNeighborFirst (W : WeierstrassCurve F) (f g : F[X]) : F[X] :=
  (X * f) ^ 2 + C W.a₆ * g ^ 2


/- 0:58 nt0179_char2_merged_ordinaryNeighborSecond -/
private def nt0179_char2_merged_ordinaryNeighborSecond (f g : F[X]) : F[X] :=
  X * f * g


/- 0:59 nt0179_char2_merged_neighborDenominator -/
private def nt0179_char2_merged_neighborDenominator (f g : F[X]) : F[X] :=
  (X * g + f) ^ 2


/- 1:56 nt0179_char2_merged_ordinaryNeighborFirst_natDegree -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryNeighborFirst_natDegree
  (W : WeierstrassCurve F) {f g : F[X]} (hf : f ≠ 0)
  (hdegree : g.natDegree < f.natDegree) :
  (nt0179_char2_merged_ordinaryNeighborFirst W f g).natDegree = 2 * f.natDegree + 2 := by
  have hXf : (X * f).natDegree = f.natDegree + 1 := by
    rw [Polynomial.natDegree_mul X_ne_zero hf, Polynomial.natDegree_X]
    omega
  have hmain : ((X * f) ^ 2).natDegree = 2 * f.natDegree + 2 := by
    rw [Polynomial.natDegree_pow, hXf]
    omega
  have hremainder : (C W.a₆ * g ^ 2).natDegree < 2 * f.natDegree + 2 := by
    calc
      (C W.a₆ * g ^ 2).natDegree ≤ (g ^ 2).natDegree :=
        Polynomial.natDegree_C_mul_le _ _
      _ = 2 * g.natDegree := Polynomial.natDegree_pow _ _
      _ < 2 * f.natDegree + 2 := by omega
  unfold nt0179_char2_merged_ordinaryNeighborFirst
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact hmain
  · rwa [hmain]




end

/- 1:57 nt0179_char2_merged_ordinaryNeighbor_primitive -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryNeighbor_primitive [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
  {f g : F[X]} (hfg : IsCoprime f g) (hden : X * g + f ≠ 0) :
  PrimitiveTriple (nt0179_char2_merged_ordinaryNeighborFirst W f g)
    (nt0179_char2_merged_ordinaryNeighborSecond f g) (nt0179_char2_merged_neighborDenominator f g) := by
  have hb : W.a₆ ≠ 0 := by
    have h := W.Δ'.ne_zero
    rwa [W.coe_Δ', WeierstrassCurve.Δ_of_isCharTwoJNeZeroNF_of_char_two] at h
  apply primitiveTriple_of_no_common_irreducible
    (pow_ne_zero 2 hden)
  intro p hp hpFirst hpSecond hpDen
  have hprime := hp.prime
  have hpD : p ∣ X * g + f := hprime.dvd_of_dvd_pow hpDen
  have forceG (hpMain : p ∣ (X * f) ^ 2) : p ∣ g := by
    have hpRest : p ∣ C W.a₆ * g ^ 2 := by
      have hdifference := hpFirst.sub hpMain
      convert hdifference using 1
      unfold nt0179_char2_merged_ordinaryNeighborFirst
      ring
    obtain hpC | hpg := hprime.dvd_mul.mp hpRest
    · have hCunit : IsUnit (C W.a₆) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb)
      exact (hprime.not_dvd_one
        (hpC.trans (isUnit_iff_dvd_one.mp hCunit))).elim
    · exact hprime.dvd_of_dvd_pow hpg
  have commonDvd (hpf : p ∣ f) (hpg : p ∣ g) : False :=
    hp.not_isUnit (hfg.isUnit_of_dvd' hpf hpg)
  obtain hpXf | hpg := hprime.dvd_mul.mp hpSecond
  · rcases hprime.dvd_mul.mp hpXf with hpX | hpf
    · have hpMain : p ∣ (X * f) ^ 2 := by
        simpa [pow_two] using (hpX.mul_right f).mul_right (X * f)
      have hpg := forceG hpMain
      have hpf : p ∣ f := by
        have hdifference := hpD.sub (hpX.mul_right g)
        convert hdifference using 1
        ring
      exact commonDvd hpf hpg
    · have hpMain : p ∣ (X * f) ^ 2 := by
        simpa [pow_two] using hpXf.mul_right (X * f)
      exact commonDvd hpf (forceG hpMain)
  · have hpf : p ∣ f := by
      have hdifference := hpD.sub (hpg.mul_left X)
      convert hdifference using 1
      ring
    exact commonDvd hpf hpg




end

/- 1:58 nt0179_char2_merged_ordinaryNeighborFirst_ratio -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryNeighborFirst_ratio (W : WeierstrassCurve F)
  (r : RatFunc F) :
  algebraMap F[X] (RatFunc F) (nt0179_char2_merged_ordinaryNeighborFirst W r.num r.denom) /
    algebraMap F[X] (RatFunc F) (nt0179_char2_merged_neighborDenominator r.num r.denom) =
    (RatFunc.X ^ 2 * r ^ 2 + RatFunc.C W.a₆) /
      (RatFunc.X + r) ^ 2 := by
  simp only [nt0179_char2_merged_ordinaryNeighborFirst, nt0179_char2_merged_neighborDenominator, map_add, map_mul,
    map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  let d := algebraMap F[X] (RatFunc F) r.denom
  have hd : d ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
  have hnum : algebraMap F[X] (RatFunc F) r.num = r * d := by
    exact (div_eq_iff hd).mp (RatFunc.num_div_denom r)
  change
    ((RatFunc.X * algebraMap F[X] (RatFunc F) r.num) ^ 2 +
      RatFunc.C W.a₆ * d ^ 2) /
      (RatFunc.X * d + algebraMap F[X] (RatFunc F) r.num) ^ 2 = _
  rw [hnum]
  rw [show (RatFunc.X * (r * d)) ^ 2 + RatFunc.C W.a₆ * d ^ 2 =
    d ^ 2 * (RatFunc.X ^ 2 * r ^ 2 + RatFunc.C W.a₆) by ring]
  rw [show (RatFunc.X * d + r * d) ^ 2 =
    d ^ 2 * (RatFunc.X + r) ^ 2 by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hd)




end

/- 1:59 nt0179_char2_merged_ordinaryNeighborSecond_ratio -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryNeighborSecond_ratio (r : RatFunc F) :
  algebraMap F[X] (RatFunc F) (nt0179_char2_merged_ordinaryNeighborSecond r.num r.denom) /
    algebraMap F[X] (RatFunc F) (nt0179_char2_merged_neighborDenominator r.num r.denom) =
    RatFunc.X * r / (RatFunc.X + r) ^ 2 := by
  simp only [nt0179_char2_merged_ordinaryNeighborSecond, nt0179_char2_merged_neighborDenominator, map_add, map_mul,
    map_pow, RatFunc.algebraMap_X]
  let d := algebraMap F[X] (RatFunc F) r.denom
  have hd : d ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
  have hnum : algebraMap F[X] (RatFunc F) r.num = r * d := by
    exact (div_eq_iff hd).mp (RatFunc.num_div_denom r)
  change
    RatFunc.X * algebraMap F[X] (RatFunc F) r.num * d /
      (RatFunc.X * d + algebraMap F[X] (RatFunc F) r.num) ^ 2 = _
  rw [hnum]
  rw [show RatFunc.X * (r * d) * d = d ^ 2 * (RatFunc.X * r) by ring]
  rw [show (RatFunc.X * d + r * d) ^ 2 =
    d ^ 2 * (RatFunc.X + r) ^ 2 by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hd)




end

/- 0:60 nt0179_char2_merged_ordinary_generic_neighbor_degree_identity -/
private lemma nt0179_char2_merged_ordinary_generic_neighbor_degree_identity [CharP F 2]
    (W : WeierstrassCurve F) [W.IsCharTwoJNeZeroNF] [W.IsElliptic]
    {x y xMinus yMinus xPlus yPlus : RatFunc F}
    {hxy : (nt0179_char2_merged_ordinaryTwist W).toAffine.Nonsingular x y}
    {hMinus : (nt0179_char2_merged_ordinaryTwist W).toAffine.Nonsingular xMinus yMinus}
    {hPlus : (nt0179_char2_merged_ordinaryTwist W).toAffine.Nonsingular xPlus yPlus}
    (hxQ : x ≠ RatFunc.X ^ 3)
    (hplus : .some xPlus yPlus hPlus =
      (.some x y hxy : (nt0179_char2_merged_ordinaryTwist W).toAffine.Point) + nt0179_char2_merged_ordinaryQ W)
    (hminus : .some xMinus yMinus hMinus =
      (.some x y hxy : (nt0179_char2_merged_ordinaryTwist W).toAffine.Point) - nt0179_char2_merged_ordinaryQ W)
    (hdegree : (nt0179_char2_merged_ordinaryPaperX x).denom.natDegree <
      (nt0179_char2_merged_ordinaryPaperX x).num.natDegree)
    (hdegreeMinus : (nt0179_char2_merged_ordinaryPaperX xMinus).denom.natDegree <
      (nt0179_char2_merged_ordinaryPaperX xMinus).num.natDegree)
    (hdegreePlus : (nt0179_char2_merged_ordinaryPaperX xPlus).denom.natDegree <
      (nt0179_char2_merged_ordinaryPaperX xPlus).num.natDegree) :
    (nt0179_char2_merged_ordinaryPaperX xMinus).num.natDegree +
        (nt0179_char2_merged_ordinaryPaperX xPlus).num.natDegree =
      2 * (nt0179_char2_merged_ordinaryPaperX x).num.natDegree + 2 := by
  have hQ : (nt0179_char2_merged_ordinaryTwist W).toAffine.Nonsingular (RatFunc.X ^ 3) 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (nt0179_char2_merged_ordinaryQ_equation W)
  have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne
    (W := (nt0179_char2_merged_ordinaryTwist W).toAffine) hxQ (h₁ := hxy) (h₂ := hQ)
  have hplusEq := hplus.trans hadd
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at hplusEq
  have hxPlus : xPlus =
      (nt0179_char2_merged_ordinaryTwist W).toAffine.addX x (RatFunc.X ^ 3)
        ((nt0179_char2_merged_ordinaryTwist W).toAffine.slope x (RatFunc.X ^ 3) y 0) :=
    hplusEq.1
  have hneg : (nt0179_char2_merged_ordinaryTwist W).toAffine.Nonsingular x
      ((nt0179_char2_merged_ordinaryTwist W).toAffine.negY x y) :=
    ((nt0179_char2_merged_ordinaryTwist W).toAffine.nonsingular_neg x y).mpr hxy
  have haddNeg := WeierstrassCurve.Affine.Point.add_of_X_ne
    (W := (nt0179_char2_merged_ordinaryTwist W).toAffine) hxQ (h₁ := hneg) (h₂ := hQ)
  have hminusEq := hminus
  rw [show (.some x y hxy : (nt0179_char2_merged_ordinaryTwist W).toAffine.Point) - nt0179_char2_merged_ordinaryQ W =
    -(-(.some x y hxy : (nt0179_char2_merged_ordinaryTwist W).toAffine.Point) + nt0179_char2_merged_ordinaryQ W) by
      abel] at hminusEq
  rw [show nt0179_char2_merged_ordinaryQ W = .some (RatFunc.X ^ 3) 0 hQ from rfl] at hminusEq
  rw [WeierstrassCurve.Affine.Point.neg_some, haddNeg,
    WeierstrassCurve.Affine.Point.neg_some] at hminusEq
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at hminusEq
  have hxMinus : xMinus =
      (nt0179_char2_merged_ordinaryTwist W).toAffine.addX x (RatFunc.X ^ 3)
        ((nt0179_char2_merged_ordinaryTwist W).toAffine.slope x (RatFunc.X ^ 3)
          ((nt0179_char2_merged_ordinaryTwist W).toAffine.negY x y) 0) := hminusEq.1
  have hrPlus : nt0179_char2_merged_ordinaryPaperX xPlus =
      (nt0179_char2_merged_ordinaryPaperY y / (nt0179_char2_merged_ordinaryPaperX x - RatFunc.X)) ^ 2 +
        nt0179_char2_merged_ordinaryPaperY y / (nt0179_char2_merged_ordinaryPaperX x - RatFunc.X) +
          RatFunc.C W.a₆ / RatFunc.X ^ 2 + nt0179_char2_merged_ordinaryPaperX x := by
    rw [hxPlus]
    exact nt0179_char2_merged_ordinaryPaperX_addX_Q_eq W hxQ
  have hrMinus : nt0179_char2_merged_ordinaryPaperX xMinus =
      ((nt0179_char2_merged_ordinaryPaperY y + nt0179_char2_merged_ordinaryPaperX x) /
          (nt0179_char2_merged_ordinaryPaperX x - RatFunc.X)) ^ 2 +
        (nt0179_char2_merged_ordinaryPaperY y + nt0179_char2_merged_ordinaryPaperX x) /
          (nt0179_char2_merged_ordinaryPaperX x - RatFunc.X) +
            RatFunc.C W.a₆ / RatFunc.X ^ 2 + nt0179_char2_merged_ordinaryPaperX x := by
    rw [hxMinus, nt0179_char2_merged_ordinaryPaperX_addX_Q_eq W hxQ,
      nt0179_char2_merged_ordinaryPaperY_negY W]
  have heq := nt0179_char2_merged_ordinary_paper_coordinates_equation W hxy
  have hdiff : RatFunc.X + nt0179_char2_merged_ordinaryPaperX x ≠ 0 := by
    intro hzero
    apply hxQ
    have hr : nt0179_char2_merged_ordinaryPaperX x = RatFunc.X := by
      simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_right hzero
    unfold nt0179_char2_merged_ordinaryPaperX at hr
    calc
      x = RatFunc.X * RatFunc.X ^ 2 :=
        (div_eq_iff (pow_ne_zero 2 RatFunc.X_ne_zero)).mp hr
      _ = RatFunc.X ^ 3 := by ring
  have hpairProd := nt0179_char2_merged_ordinary_neighbor_pair_product W heq hdiff
  have hpairSum := nt0179_char2_merged_ordinary_neighbor_pair_sum W
    (s := nt0179_char2_merged_ordinaryPaperY y) hdiff
  rw [← hrPlus, ← hrMinus] at hpairProd hpairSum
  have hprod :
      algebraMap F[X] (RatFunc F)
          (nt0179_char2_merged_ordinaryNeighborFirst W (nt0179_char2_merged_ordinaryPaperX x).num
            (nt0179_char2_merged_ordinaryPaperX x).denom) /
        algebraMap F[X] (RatFunc F)
          (nt0179_char2_merged_neighborDenominator (nt0179_char2_merged_ordinaryPaperX x).num
            (nt0179_char2_merged_ordinaryPaperX x).denom) =
        nt0179_char2_merged_ordinaryPaperX xMinus * nt0179_char2_merged_ordinaryPaperX xPlus := by
    rw [nt0179_char2_merged_ordinaryNeighborFirst_ratio]
    calc
      _ = nt0179_char2_merged_ordinaryPaperX xPlus * nt0179_char2_merged_ordinaryPaperX xMinus := hpairProd.symm
      _ = nt0179_char2_merged_ordinaryPaperX xMinus * nt0179_char2_merged_ordinaryPaperX xPlus := by ring
  have hsum :
      algebraMap F[X] (RatFunc F)
          (nt0179_char2_merged_ordinaryNeighborSecond (nt0179_char2_merged_ordinaryPaperX x).num
            (nt0179_char2_merged_ordinaryPaperX x).denom) /
        algebraMap F[X] (RatFunc F)
          (nt0179_char2_merged_neighborDenominator (nt0179_char2_merged_ordinaryPaperX x).num
            (nt0179_char2_merged_ordinaryPaperX x).denom) =
        nt0179_char2_merged_ordinaryPaperX xMinus + nt0179_char2_merged_ordinaryPaperX xPlus := by
    rw [nt0179_char2_merged_ordinaryNeighborSecond_ratio]
    calc
      _ = nt0179_char2_merged_ordinaryPaperX xPlus + nt0179_char2_merged_ordinaryPaperX xMinus := hpairSum.symm
      _ = nt0179_char2_merged_ordinaryPaperX xMinus + nt0179_char2_merged_ordinaryPaperX xPlus := by ring
  have hpoly : X * (nt0179_char2_merged_ordinaryPaperX x).denom + (nt0179_char2_merged_ordinaryPaperX x).num ≠ 0 :=
    nt0179_char2_merged_neighborPolynomial_ne_zero _ hdiff
  have hprimitive := nt0179_char2_merged_ordinaryNeighbor_primitive W
    (RatFunc.isCoprime_num_denom (nt0179_char2_merged_ordinaryPaperX x)) hpoly
  have hout : nt0179_char2_merged_neighborDenominator (nt0179_char2_merged_ordinaryPaperX x).num
      (nt0179_char2_merged_ordinaryPaperX x).denom ≠ 0 := pow_ne_zero 2 hpoly
  have hprojective := projective_first_natDegree hprimitive hout
    (nt0179_char2_merged_ratFunc_ne_zero_of_num_degree_gt hdegreeMinus)
    (nt0179_char2_merged_ratFunc_ne_zero_of_num_degree_gt hdegreePlus) hprod hsum
  have hcenter := nt0179_char2_merged_ordinaryNeighborFirst_natDegree W
    (RatFunc.num_ne_zero (nt0179_char2_merged_ratFunc_ne_zero_of_num_degree_gt hdegree)) hdegree
  omega


/- 0:61 nt0179_char2_merged_ordinaryD_eq_one_of_point_eq_Q -/
private lemma nt0179_char2_merged_ordinaryD_eq_one_of_point_eq_Q [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {n : ℤ} (hn : nt0179_char2_merged_ordinaryPoint W n = nt0179_char2_merged_ordinaryQ W) : nt0179_char2_merged_ordinaryD W n = 1 := by
  have hQ : (nt0179_char2_merged_ordinaryTwist W).toAffine.Nonsingular (RatFunc.X ^ 3) 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (nt0179_char2_merged_ordinaryQ_equation W)
  unfold nt0179_char2_merged_ordinaryD
  rw [hn]
  change (RatFunc.num (nt0179_char2_merged_ordinaryPaperX (RatFunc.X ^ 3))).natDegree = 1
  rw [nt0179_char2_merged_ordinaryPaperX_Q_coordinate]
  change (RatFunc.num (algebraMap F[X] (RatFunc F) X)).natDegree = 1
  rw [RatFunc.num_algebraMap, Polynomial.natDegree_X]


/- 0:62 nt0179_char2_merged_ordinaryD_eq_one_of_point_eq_neg_Q -/
private lemma nt0179_char2_merged_ordinaryD_eq_one_of_point_eq_neg_Q [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {n : ℤ} (hn : nt0179_char2_merged_ordinaryPoint W n = -nt0179_char2_merged_ordinaryQ W) : nt0179_char2_merged_ordinaryD W n = 1 := by
  have hQ : (nt0179_char2_merged_ordinaryTwist W).toAffine.Nonsingular (RatFunc.X ^ 3) 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (nt0179_char2_merged_ordinaryQ_equation W)
  unfold nt0179_char2_merged_ordinaryD
  rw [hn]
  rw [show nt0179_char2_merged_ordinaryQ W = .some (RatFunc.X ^ 3) 0 hQ from rfl]
  rw [WeierstrassCurve.Affine.Point.neg_some]
  change (RatFunc.num (nt0179_char2_merged_ordinaryPaperX (RatFunc.X ^ 3))).natDegree = 1
  rw [nt0179_char2_merged_ordinaryPaperX_Q_coordinate]
  change (RatFunc.num (algebraMap F[X] (RatFunc F) X)).natDegree = 1
  rw [RatFunc.num_algebraMap, Polynomial.natDegree_X]


/- 0:63 nt0179_char2_merged_ordinaryDoubleNumerator -/
private def nt0179_char2_merged_ordinaryDoubleNumerator (W : WeierstrassCurve F) : F[X] :=
  X ^ 4 + C W.a₆


/- 1:69 nt0179_char2_merged_ordinaryPaperX_doubleQ -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryPaperX_doubleQ [CharP F 2]
  (W : WeierstrassCurve F) :
  nt0179_char2_merged_ordinaryPaperX
    ((nt0179_char2_merged_ordinaryTwist W).toAffine.addX (RatFunc.X ^ 3) (RatFunc.X ^ 3)
      ((nt0179_char2_merged_ordinaryTwist W).toAffine.slope (RatFunc.X ^ 3)
        (RatFunc.X ^ 3) 0 0)) =
    algebraMap F[X] (RatFunc F) (nt0179_char2_merged_ordinaryDoubleNumerator W) /
      algebraMap F[X] (RatFunc F) (X ^ 2) := by
  rw [(nt0179_char2_merged_ordinaryTwist W).toAffine.slope_of_Y_ne rfl
    (nt0179_char2_merged_ordinaryQ_y_ne_negY W)]
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
    nt0179_char2_merged_ordinaryTwist, nt0179_char2_merged_ordinaryPaperX, map_add, map_pow, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C, nt0179_char2_merged_ordinaryDoubleNumerator, zero_add,
    sub_eq_add_neg, CharTwo.neg_eq]
  field_simp [RatFunc.X_ne_zero]
  ring_nf
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero,
    Nat.cast_one, mul_zero, zero_add, add_zero]
  ring




end

/- 1:70 nt0179_char2_merged_ordinaryDoubleNumerator_natDegree -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryDoubleNumerator_natDegree (W : WeierstrassCurve F) :
  (nt0179_char2_merged_ordinaryDoubleNumerator W).natDegree = 4 := by
  unfold nt0179_char2_merged_ordinaryDoubleNumerator
  compute_degree
  norm_num




end

/- 1:71 nt0179_char2_merged_ordinaryDoubleNumerator_coprime -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinaryDoubleNumerator_coprime [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
  IsCoprime (nt0179_char2_merged_ordinaryDoubleNumerator W) (X ^ 2) := by
  have hb : W.a₆ ≠ 0 := by
    have h := W.Δ'.ne_zero
    rwa [W.coe_Δ', WeierstrassCurve.Δ_of_isCharTwoJNeZeroNF_of_char_two] at h
  refine ⟨C W.a₆⁻¹, C W.a₆⁻¹ * X ^ 2, ?_⟩
  unfold nt0179_char2_merged_ordinaryDoubleNumerator
  have hinv : C W.a₆⁻¹ * C W.a₆ = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hb, C_1]
  have htwo : (2 : F[X]) = 0 := CharTwo.two_eq_zero
  linear_combination hinv + X ^ 4 * C W.a₆⁻¹ * htwo




end

/- 1:72 nt0179_char2_merged_ordinary_num_natDegree_doubleQ -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_ordinary_num_natDegree_doubleQ [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
  (RatFunc.num
    (algebraMap F[X] (RatFunc F) (nt0179_char2_merged_ordinaryDoubleNumerator W) /
      algebraMap F[X] (RatFunc F) (X ^ 2))).natDegree = 4 := by
  rw [nt0179_char2_merged_num_natDegree_div_of_isCoprime _ _
    (by
      intro hzero
      have hdegree := nt0179_char2_merged_ordinaryDoubleNumerator_natDegree W
      rw [hzero] at hdegree
      norm_num at hdegree)
    (pow_ne_zero 2 X_ne_zero) (nt0179_char2_merged_ordinaryDoubleNumerator_coprime W)]
  exact nt0179_char2_merged_ordinaryDoubleNumerator_natDegree W




end

/- 0:64 nt0179_char2_merged_ordinaryD_eq_four_of_point_eq_two_Q -/
private lemma nt0179_char2_merged_ordinaryD_eq_four_of_point_eq_two_Q [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {n : ℤ} (hn : nt0179_char2_merged_ordinaryPoint W n = nt0179_char2_merged_ordinaryQ W + nt0179_char2_merged_ordinaryQ W) :
    nt0179_char2_merged_ordinaryD W n = 4 := by
  have hQ : (nt0179_char2_merged_ordinaryTwist W).toAffine.Nonsingular (RatFunc.X ^ 3) 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (nt0179_char2_merged_ordinaryQ_equation W)
  unfold nt0179_char2_merged_ordinaryD
  rw [hn]
  rw [show nt0179_char2_merged_ordinaryQ W = .some (RatFunc.X ^ 3) 0 hQ from rfl]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne
    (nt0179_char2_merged_ordinaryQ_y_ne_negY W)]
  change
    (RatFunc.num
      (nt0179_char2_merged_ordinaryPaperX
        ((nt0179_char2_merged_ordinaryTwist W).toAffine.addX (RatFunc.X ^ 3) (RatFunc.X ^ 3)
          ((nt0179_char2_merged_ordinaryTwist W).toAffine.slope (RatFunc.X ^ 3)
            (RatFunc.X ^ 3) 0 0)))).natDegree = 4
  rw [nt0179_char2_merged_ordinaryPaperX_doubleQ W, nt0179_char2_merged_ordinary_num_natDegree_doubleQ W]


/- 0:65 nt0179_char2_merged_ordinaryD_eq_four_of_point_eq_neg_two_Q -/
private lemma nt0179_char2_merged_ordinaryD_eq_four_of_point_eq_neg_two_Q [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {n : ℤ} (hn : nt0179_char2_merged_ordinaryPoint W n = -(nt0179_char2_merged_ordinaryQ W + nt0179_char2_merged_ordinaryQ W)) :
    nt0179_char2_merged_ordinaryD W n = 4 := by
  have hQ : (nt0179_char2_merged_ordinaryTwist W).toAffine.Nonsingular (RatFunc.X ^ 3) 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (nt0179_char2_merged_ordinaryQ_equation W)
  unfold nt0179_char2_merged_ordinaryD
  rw [hn]
  rw [show nt0179_char2_merged_ordinaryQ W = .some (RatFunc.X ^ 3) 0 hQ from rfl]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne
    (nt0179_char2_merged_ordinaryQ_y_ne_negY W)]
  rw [WeierstrassCurve.Affine.Point.neg_some]
  change
    (RatFunc.num
      (nt0179_char2_merged_ordinaryPaperX
        ((nt0179_char2_merged_ordinaryTwist W).toAffine.addX (RatFunc.X ^ 3) (RatFunc.X ^ 3)
          ((nt0179_char2_merged_ordinaryTwist W).toAffine.slope (RatFunc.X ^ 3)
            (RatFunc.X ^ 3) 0 0)))).natDegree = 4
  rw [nt0179_char2_merged_ordinaryPaperX_doubleQ W, nt0179_char2_merged_ordinary_num_natDegree_doubleQ W]


/- 0:66 nt0179_char2_merged_ordinaryD_recurrence -/
private lemma nt0179_char2_merged_ordinaryD_recurrence [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    ∀ n, nt0179_char2_merged_ordinaryD W (n - 1) + nt0179_char2_merged_ordinaryD W (n + 1) = 2 * nt0179_char2_merged_ordinaryD W n + 2 := by
  intro n
  cases hn : nt0179_char2_merged_ordinaryPoint W n with
  | zero =>
      have hplus := nt0179_char2_merged_ordinaryPoint_add_one W n
      have hminus := nt0179_char2_merged_ordinaryPoint_sub_one W n
      rw [hn] at hplus hminus
      have hplusQ : nt0179_char2_merged_ordinaryPoint W (n + 1) = nt0179_char2_merged_ordinaryQ W := by
        simpa only [← WeierstrassCurve.Affine.Point.zero_def, zero_add] using hplus
      have hminusQ : nt0179_char2_merged_ordinaryPoint W (n - 1) = -nt0179_char2_merged_ordinaryQ W := by
        simpa only [← WeierstrassCurve.Affine.Point.zero_def, zero_sub] using hminus
      have hdPlus := nt0179_char2_merged_ordinaryD_eq_one_of_point_eq_Q W hplusQ
      have hdMinus := nt0179_char2_merged_ordinaryD_eq_one_of_point_eq_neg_Q W hminusQ
      have hd : nt0179_char2_merged_ordinaryD W n = 0 := by simp [nt0179_char2_merged_ordinaryD, hn]
      omega
  | some x y hxy =>
      cases hminusPoint : nt0179_char2_merged_ordinaryPoint W (n - 1) with
      | zero =>
          have hsub := nt0179_char2_merged_ordinaryPoint_sub_one W n
          rw [hn, hminusPoint] at hsub
          have hnQ : nt0179_char2_merged_ordinaryPoint W n = nt0179_char2_merged_ordinaryQ W := by
            have hxyQ :
                (.some x y hxy : (nt0179_char2_merged_ordinaryTwist W).toAffine.Point) =
                  nt0179_char2_merged_ordinaryQ W := sub_eq_zero.mp hsub.symm
            exact hn.trans hxyQ
          have hplus := nt0179_char2_merged_ordinaryPoint_add_one W n
          rw [hnQ] at hplus
          have hd := nt0179_char2_merged_ordinaryD_eq_one_of_point_eq_Q W hnQ
          have hdPlus := nt0179_char2_merged_ordinaryD_eq_four_of_point_eq_two_Q W hplus
          have hdMinus : nt0179_char2_merged_ordinaryD W (n - 1) = 0 := by
            simp [nt0179_char2_merged_ordinaryD, hminusPoint]
          omega
      | some xMinus yMinus hMinus =>
          cases hplusPoint : nt0179_char2_merged_ordinaryPoint W (n + 1) with
          | zero =>
              have hadd := nt0179_char2_merged_ordinaryPoint_add_one W n
              rw [hn, hplusPoint] at hadd
              have hnNegQ : nt0179_char2_merged_ordinaryPoint W n = -nt0179_char2_merged_ordinaryQ W := by
                have htranslated := congrArg
                  (fun P : (nt0179_char2_merged_ordinaryTwist W).toAffine.Point ↦ P - nt0179_char2_merged_ordinaryQ W)
                  hadd.symm
                have hxyNegQ :
                    (.some x y hxy : (nt0179_char2_merged_ordinaryTwist W).toAffine.Point) =
                      -nt0179_char2_merged_ordinaryQ W := by
                  simpa only [← WeierstrassCurve.Affine.Point.zero_def,
                    zero_sub, add_sub_cancel_right] using htranslated
                exact hn.trans hxyNegQ
              have hminus := nt0179_char2_merged_ordinaryPoint_sub_one W n
              rw [hnNegQ] at hminus
              have hminusNegTwo :
                  nt0179_char2_merged_ordinaryPoint W (n - 1) =
                    -(nt0179_char2_merged_ordinaryQ W + nt0179_char2_merged_ordinaryQ W) := by
                calc
                  nt0179_char2_merged_ordinaryPoint W (n - 1) = -nt0179_char2_merged_ordinaryQ W - nt0179_char2_merged_ordinaryQ W :=
                    hminus
                  _ = -(nt0179_char2_merged_ordinaryQ W + nt0179_char2_merged_ordinaryQ W) := by abel
              have hd := nt0179_char2_merged_ordinaryD_eq_one_of_point_eq_neg_Q W hnNegQ
              have hdMinus :=
                nt0179_char2_merged_ordinaryD_eq_four_of_point_eq_neg_two_Q W hminusNegTwo
              have hdPlus : nt0179_char2_merged_ordinaryD W (n + 1) = 0 := by
                simp [nt0179_char2_merged_ordinaryD, hplusPoint]
              omega
          | some xPlus yPlus hPlus =>
              have hplus := nt0179_char2_merged_ordinaryPoint_add_one W n
              have hminus := nt0179_char2_merged_ordinaryPoint_sub_one W n
              rw [hn, hplusPoint] at hplus
              rw [hn, hminusPoint] at hminus
              have hPNeQ :
                  (.some x y hxy : (nt0179_char2_merged_ordinaryTwist W).toAffine.Point) ≠
                    nt0179_char2_merged_ordinaryQ W := by
                intro heq
                rw [heq] at hminus
                simp at hminus
              have hPNeNegQ :
                  (.some x y hxy : (nt0179_char2_merged_ordinaryTwist W).toAffine.Point) ≠
                    -nt0179_char2_merged_ordinaryQ W := by
                intro heq
                rw [heq] at hplus
                simp at hplus
              have hQ : (nt0179_char2_merged_ordinaryTwist W).toAffine.Nonsingular
                  (RatFunc.X ^ 3) 0 :=
                WeierstrassCurve.Affine.equation_iff_nonsingular.mp
                  (nt0179_char2_merged_ordinaryQ_equation W)
              have hxQ : x ≠ RatFunc.X ^ 3 := by
                intro hx
                rcases (WeierstrassCurve.Affine.Point.X_eq_iff.mp hx) with
                  heq | heq
                · apply hPNeQ
                  rw [show nt0179_char2_merged_ordinaryQ W = .some (RatFunc.X ^ 3) 0 hQ from rfl]
                  exact heq
                · apply hPNeNegQ
                  rw [show nt0179_char2_merged_ordinaryQ W = .some (RatFunc.X ^ 3) 0 hQ from rfl]
                  exact heq
              have hdegree := nt0179_char2_merged_ordinary_num_degree W hn
              have hdegreeMinus := nt0179_char2_merged_ordinary_num_degree W hminusPoint
              have hdegreePlus := nt0179_char2_merged_ordinary_num_degree W hplusPoint
              have hgeneric := nt0179_char2_merged_ordinary_generic_neighbor_degree_identity W hxQ
                hplus hminus hdegree hdegreeMinus hdegreePlus
              simpa [nt0179_char2_merged_ordinaryD, hn, hminusPoint, hplusPoint] using hgeneric


/- 0:67 nt0179_char2_merged_ordinary_degree_computation -/
private lemma nt0179_char2_merged_ordinary_degree_computation [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData
      (Nat.card F) (Nat.card W.toAffine.Point)) := by
  exact ⟨{
    d := nt0179_char2_merged_ordinaryD W
    zero := nt0179_char2_merged_ordinaryD_zero W
    negOne := nt0179_char2_merged_ordinaryD_neg_one W
    recurrence := nt0179_char2_merged_ordinaryD_recurrence W
    noAdjacentZeros := nt0179_char2_merged_ordinaryNoAdjacentZeros W }⟩


/- 0:68 nt0179_char2_merged_superH -/
private def nt0179_char2_merged_superH (W : WeierstrassCurve F) : F[X] :=
  X ^ 3 + C W.a₄ * X + C W.a₆


/- 0:69 nt0179_char2_merged_superV -/
private def nt0179_char2_merged_superV [Finite F] (W : WeierstrassCurve F) : F[X] :=
  nt0179_char2_merged_frobeniusTail (nt0179_char2_merged_superH W) (C W.a₃) (nt0179_char2_merged_charTwoExponent (F := F))


/- 0:70 nt0179_char2_merged_superH_pow_card -/
private lemma nt0179_char2_merged_superH_pow_card [Finite F] (W : WeierstrassCurve F) :
    nt0179_char2_merged_superH W ^ Nat.card F =
      X ^ (3 * Nat.card F) + C W.a₄ * X ^ Nat.card F + C W.a₆ := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  rw [@Nat.card_eq_fintype_card F fintypeF]
  rw [← @FiniteField.expand_card F _ fintypeF]
  simp only [nt0179_char2_merged_superH, map_add, map_mul, map_pow, Polynomial.expand_X,
    Polynomial.expand_C]
  ring


/- 0:71 nt0179_char2_merged_superV_identity -/
private lemma nt0179_char2_merged_superV_identity [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    nt0179_char2_merged_superV W ^ 2 + C W.a₃ * nt0179_char2_merged_superV W =
      nt0179_char2_merged_superH W ^ Nat.card F + nt0179_char2_merged_superH W := by
  have ha : W.a₃ ≠ 0 := by
    have h := W.Δ'.ne_zero
    rw [W.coe_Δ', WeierstrassCurve.Δ_of_isCharTwoJEqZeroNF_of_char_two] at h
    intro ha
    apply h
    simp [ha]
  let fintypeF : Fintype F := Fintype.ofFinite F
  have haq : W.a₃ ^ Nat.card F = W.a₃ := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact @FiniteField.pow_card F _ fintypeF W.a₃
  have haq1 : W.a₃ ^ (Nat.card F - 1) = 1 := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact @FiniteField.pow_card_sub_one_eq_one F _ fintypeF W.a₃ ha
  have htail := nt0179_char2_merged_frobeniusTail_identity (nt0179_char2_merged_superH W) (C W.a₃)
    (nt0179_char2_merged_charTwoExponent (F := F))
  rw [← nt0179_char2_merged_card_eq_two_pow (F := F)] at htail
  have hCq : C W.a₃ ^ Nat.card F = C W.a₃ := by rw [← map_pow, haq]
  have hCq1 : C W.a₃ ^ (2 * (Nat.card F - 1)) = 1 := by
    rw [show 2 * (Nat.card F - 1) = (Nat.card F - 1) * 2 by omega,
      pow_mul, ← map_pow, haq1, map_one, one_pow]
  rw [hCq, hCq1, one_mul] at htail
  exact htail


/- 0:72 nt0179_char2_merged_superTwist -/
private def nt0179_char2_merged_superTwist (W : WeierstrassCurve F) : WeierstrassCurve (RatFunc F) :=
  ⟨0, 0, RatFunc.C W.a₃, RatFunc.C W.a₄,
    RatFunc.X ^ 3 + RatFunc.C W.a₄ * RatFunc.X⟩


/- 0:73 nt0179_char2_merged_superTwist_discriminant -/
private lemma nt0179_char2_merged_superTwist_discriminant [CharP F 2]
    (W : WeierstrassCurve F) : (nt0179_char2_merged_superTwist W).Δ = RatFunc.C W.a₃ ^ 4 := by
  simp only [nt0179_char2_merged_superTwist, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero, Nat.cast_one,
    zero_mul, one_mul, add_zero, sub_zero, CharTwo.neg_eq]
  ring_nf
  rw [CharTwo.neg_eq]

private instance [CharP F 2] (W : WeierstrassCurve F) [W.IsElliptic]
    [W.IsCharTwoJEqZeroNF] : (nt0179_char2_merged_superTwist W).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, nt0179_char2_merged_superTwist_discriminant,
    isUnit_iff_ne_zero]
  apply pow_ne_zero
  have ha : W.a₃ ≠ 0 := by
    have h := W.Δ'.ne_zero
    rw [W.coe_Δ', WeierstrassCurve.Δ_of_isCharTwoJEqZeroNF_of_char_two] at h
    intro ha
    apply h
    simp [ha]
  intro hC
  apply ha
  apply RatFunc.C_injective
  simpa using hC


/- 0:74 nt0179_char2_merged_superQ_equation -/
private lemma nt0179_char2_merged_superQ_equation [CharP F 2] (W : WeierstrassCurve F) :
    (nt0179_char2_merged_superTwist W).toAffine.Equation RatFunc.X 0 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [nt0179_char2_merged_superTwist]


/- 0:75 nt0179_char2_merged_superQ -/
private def nt0179_char2_merged_superQ [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (nt0179_char2_merged_superTwist W).toAffine.Point :=
  WeierstrassCurve.Affine.Point.mk (nt0179_char2_merged_superQ_equation W)


/- 0:76 nt0179_char2_merged_superPZeroX -/
private def nt0179_char2_merged_superPZeroX [Finite F] : RatFunc F := RatFunc.X ^ Nat.card F


/- 0:77 nt0179_char2_merged_superPZeroY -/
private def nt0179_char2_merged_superPZeroY [Finite F] (W : WeierstrassCurve F) : RatFunc F :=
  algebraMap F[X] (RatFunc F) (nt0179_char2_merged_superV W)


/- 0:78 nt0179_char2_merged_super_pZero_polynomial_equation -/
private lemma nt0179_char2_merged_super_pZero_polynomial_equation [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    nt0179_char2_merged_superV W ^ 2 + C W.a₃ * nt0179_char2_merged_superV W =
      (X ^ Nat.card F) ^ 3 + C W.a₄ * X ^ Nat.card F +
        (X ^ 3 + C W.a₄ * X) := by
  rw [nt0179_char2_merged_superV_identity W, nt0179_char2_merged_superH_pow_card W]
  unfold nt0179_char2_merged_superH
  ring_nf
  have htwo : (2 : F[X]) = 0 := CharTwo.two_eq_zero
  linear_combination C W.a₆ * htwo


/- 0:79 nt0179_char2_merged_superPZero_equation -/
private lemma nt0179_char2_merged_superPZero_equation [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (nt0179_char2_merged_superTwist W).toAffine.Equation (nt0179_char2_merged_superPZeroX (F := F))
      (nt0179_char2_merged_superPZeroY W) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  have h := congrArg (algebraMap F[X] (RatFunc F))
    (nt0179_char2_merged_super_pZero_polynomial_equation W)
  simpa only [nt0179_char2_merged_superTwist, nt0179_char2_merged_superPZeroX, nt0179_char2_merged_superPZeroY, map_add, map_mul, map_pow,
    RatFunc.algebraMap_X, RatFunc.algebraMap_C, zero_mul, add_zero] using h


/- 0:80 nt0179_char2_merged_superPZero -/
private def nt0179_char2_merged_superPZero [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (nt0179_char2_merged_superTwist W).toAffine.Point :=
  WeierstrassCurve.Affine.Point.mk (nt0179_char2_merged_superPZero_equation W)


/- 0:81 nt0179_char2_merged_superPoint -/
private def nt0179_char2_merged_superPoint [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] (n : ℤ) :
    (nt0179_char2_merged_superTwist W).toAffine.Point := nt0179_char2_merged_superPZero W + n • nt0179_char2_merged_superQ W


/- 0:82 nt0179_char2_merged_superD -/
private def nt0179_char2_merged_superD [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF]
    (n : ℤ) : ℕ :=
  match nt0179_char2_merged_superPoint W n with
  | 0 => 0
  | .some x _ _ => (RatFunc.num x).natDegree


/- 0:83 nt0179_char2_merged_superMinusOneNumerator -/
private def nt0179_char2_merged_superMinusOneNumerator [Finite F]
    (W : WeierstrassCurve F) : F[X] :=
  X ^ (2 * Nat.card F + 1) + X ^ (Nat.card F + 2) +
    C W.a₄ * (X ^ Nat.card F + X) + C W.a₃ * nt0179_char2_merged_superV W + C (W.a₃ ^ 2)


/- 1:73 nt0179_char2_merged_superPoint_add_one -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_superPoint_add_one [Finite F] [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] (n : ℤ) :
  nt0179_char2_merged_superPoint W (n + 1) = nt0179_char2_merged_superPoint W n + nt0179_char2_merged_superQ W := by
  rw [nt0179_char2_merged_superPoint, nt0179_char2_merged_superPoint, add_one_zsmul]
  abel




end

/- 1:74 nt0179_char2_merged_superQ_ne_zero -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_superQ_ne_zero [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
  nt0179_char2_merged_superQ W ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero _




end

/- 1:75 nt0179_char2_merged_superD_zero -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_superD_zero [Finite F] [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
  nt0179_char2_merged_superD W 0 = Nat.card F := by
  rw [nt0179_char2_merged_superD, nt0179_char2_merged_superPoint]
  simp only [zero_zsmul, add_zero, nt0179_char2_merged_superPZero, WeierstrassCurve.Affine.Point.mk,
    nt0179_char2_merged_superPZeroX]
  change (RatFunc.num ((algebraMap F[X] (RatFunc F) X) ^ Nat.card F)).natDegree =
    Nat.card F
  rw [← map_pow, RatFunc.num_algebraMap, Polynomial.natDegree_X_pow]




end

/- 1:76 nt0179_char2_merged_super_num_degree -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_super_num_degree [Finite F] [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF]
  {x y : RatFunc F} (hxy : (nt0179_char2_merged_superTwist W).toAffine.Nonsingular x y) :
  (RatFunc.denom x).natDegree < (RatFunc.num x).natDegree := by
  have ha : W.a₃ ≠ 0 := by
    have h := W.Δ'.ne_zero
    rw [W.coe_Δ', WeierstrassCurve.Δ_of_isCharTwoJEqZeroNF_of_char_two] at h
    intro ha
    apply h
    simp [ha]
  have hCa : RatFunc.C W.a₃ ≠ 0 := by
    intro hzero
    apply ha
    apply RatFunc.C_injective
    simpa using hzero
  have heq :
    y ^ 2 + RatFunc.C W.a₃ * y =
      x ^ 3 + RatFunc.C W.a₄ * x +
        RatFunc.X ^ 3 + RatFunc.C W.a₄ * RatFunc.X := by
    have heq' := hxy.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq'
    simp only [nt0179_char2_merged_superTwist, zero_mul, add_zero] at heq'
    linear_combination heq'
  have hxpos : 0 < x.intDegree := by
    by_contra hxnot
    have hx : x.intDegree ≤ 0 := le_of_not_gt hxnot
    let lower := x ^ 3 + RatFunc.C W.a₄ * x + RatFunc.C W.a₄ * RatFunc.X
    have hx3 : (x ^ 3).intDegree ≤ 0 := nt0179_char2_merged_intDegree_pow_le_zero hx 3
    have hbx : (RatFunc.C W.a₄ * x).intDegree ≤ 0 := by
      simpa using nt0179_char2_merged_intDegree_mul_le_of_le (x := RatFunc.C W.a₄) (y := x)
        (m := 0) (n := 0) (by norm_num) (by simp) hx
    have hbX : (RatFunc.C W.a₄ * RatFunc.X).intDegree ≤ 1 := by
      simpa using nt0179_char2_merged_intDegree_mul_le_of_le
        (x := RatFunc.C W.a₄) (y := RatFunc.X)
        (m := 0) (n := 1) (by norm_num) (by simp) (by simp)
    have hlower : lower.intDegree ≤ 1 := by
      dsimp only [lower]
      have hfirst := nt0179_char2_merged_intDegree_add_le_of_le (m := 1) (by norm_num)
        (hx3.trans (by norm_num)) (hbx.trans (by norm_num))
      exact nt0179_char2_merged_intDegree_add_le_of_le (m := 1) (by norm_num) hfirst hbX
    have hX3 : (RatFunc.X ^ 3 : RatFunc F).intDegree = 3 := by
      rw [nt0179_char2_merged_intDegree_pow RatFunc.X_ne_zero]
      norm_num
    have hrhs : (RatFunc.X ^ 3 + lower).intDegree = 3 := by
      rw [nt0179_char2_merged_intDegree_add_eq_left_of_lt (pow_ne_zero 3 RatFunc.X_ne_zero)]
      · exact hX3
      · rw [hX3]
        omega
    have heq' :
      y ^ 2 + RatFunc.C W.a₃ * y = RatFunc.X ^ 3 + lower := by
      dsimp only [lower]
      linear_combination heq
    by_cases hy0 : y = 0
    · subst y
      have hrhs0 : RatFunc.X ^ 3 + lower = 0 := by
        simpa using heq'.symm
      rw [hrhs0] at hrhs
      norm_num at hrhs
    by_cases hy : y.intDegree ≤ 0
    · have hy2 : (y ^ 2).intDegree ≤ 0 := nt0179_char2_merged_intDegree_pow_le_zero hy 2
      have hay : (RatFunc.C W.a₃ * y).intDegree ≤ 0 := by
        simpa using nt0179_char2_merged_intDegree_mul_le_of_le (x := RatFunc.C W.a₃) (y := y)
          (m := 0) (n := 0) (by norm_num) (by simp) hy
      have hlhs : (y ^ 2 + RatFunc.C W.a₃ * y).intDegree ≤ 0 :=
        nt0179_char2_merged_intDegree_add_le_of_le (m := 0) (by norm_num) hy2 hay
      have hdegrees := congrArg RatFunc.intDegree heq'
      rw [hrhs] at hdegrees
      omega
    · have hypos : 0 < y.intDegree := lt_of_not_ge hy
      have hy2 : (y ^ 2).intDegree = 2 * y.intDegree := by
        rw [nt0179_char2_merged_intDegree_pow hy0]
        norm_num
      have hay : (RatFunc.C W.a₃ * y).intDegree = y.intDegree := by
        rw [RatFunc.intDegree_mul hCa hy0]
        simp
      have hlhs :
        (y ^ 2 + RatFunc.C W.a₃ * y).intDegree = 2 * y.intDegree := by
        rw [nt0179_char2_merged_intDegree_add_eq_left_of_lt (pow_ne_zero 2 hy0), hy2]
        rw [hay]
        omega
      have hdegrees := congrArg RatFunc.intDegree heq'
      rw [hlhs, hrhs] at hdegrees
      omega
  unfold RatFunc.intDegree at hxpos
  omega




end

/- 1:77 nt0179_char2_merged_superD_eq_zero_iff -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_superD_eq_zero_iff [Finite F] [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF]
  (n : ℤ) :
  nt0179_char2_merged_superD W n = 0 ↔ nt0179_char2_merged_superPoint W n = 0 := by
  cases hp : nt0179_char2_merged_superPoint W n with
  | zero =>
    constructor
    · exact fun _ ↦ WeierstrassCurve.Affine.Point.zero_def.symm
    · intro _
      simp [nt0179_char2_merged_superD, hp]
  | some x y hxy =>
    have hdeg := nt0179_char2_merged_super_num_degree W hxy
    constructor
    · intro hd
      simp only [nt0179_char2_merged_superD, hp] at hd
      omega
    · exact fun hpzero ↦ (WeierstrassCurve.Affine.Point.some_ne_zero hxy hpzero).elim




end

/- 1:78 nt0179_char2_merged_superNoAdjacentZeros -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_superNoAdjacentZeros [Finite F] [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF]
  : ∀ n, nt0179_char2_merged_superD W n = 0 → nt0179_char2_merged_superD W (n + 1) = 0 → False := by
  intro n hn hn1
  have hp := (nt0179_char2_merged_superD_eq_zero_iff W n).mp hn
  have hp1 := (nt0179_char2_merged_superD_eq_zero_iff W (n + 1)).mp hn1
  apply nt0179_char2_merged_superQ_ne_zero W
  have hs := nt0179_char2_merged_superPoint_add_one W n
  rw [hp, hp1] at hs
  simpa using hs.symm




end

/- 1:79 nt0179_char2_merged_superH_natDegree -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_superH_natDegree (W : WeierstrassCurve F) :
  (nt0179_char2_merged_superH W).natDegree = 3 := by
  unfold nt0179_char2_merged_superH
  compute_degree <;> norm_num




end

/- 1:80 nt0179_char2_merged_frobeniusTail_super_natDegree -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_frobeniusTail_super_natDegree
  (W : WeierstrassCurve F) (e : ℕ) (he : 0 < e) :
  (nt0179_char2_merged_frobeniusTail (nt0179_char2_merged_superH W) (C W.a₃) e).natDegree =
    3 * 2 ^ (e - 1) := by
  induction e using Nat.twoStepInduction with
  | zero => omega
  | one => simp [nt0179_char2_merged_frobeniusTail, nt0179_char2_merged_superH_natDegree]
  | more e ih ih1 =>
    rw [nt0179_char2_merged_frobeniusTail]
    have htail : nt0179_char2_merged_frobeniusTail (nt0179_char2_merged_superH W) (C W.a₃) (e + 1) ≠ 0 := by
      intro hzero
      have hdegree := ih1 (by omega)
      rw [hzero] at hdegree
      simp at hdegree
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_pow, ih1 (by omega)]
      simp [pow_succ]
      ring
    · calc
      (C W.a₃ ^ (2 ^ (e + 2) - 2) * nt0179_char2_merged_superH W).natDegree =
        (C (W.a₃ ^ (2 ^ (e + 2) - 2)) * nt0179_char2_merged_superH W).natDegree := by
          rw [map_pow]
      _ ≤ (nt0179_char2_merged_superH W).natDegree := Polynomial.natDegree_C_mul_le _ _
      _ = 3 := nt0179_char2_merged_superH_natDegree W
      _ < (nt0179_char2_merged_frobeniusTail (nt0179_char2_merged_superH W) (C W.a₃) (e + 1) ^ 2).natDegree := by
        rw [natDegree_pow, ih1 (by omega)]
        rw [show e + 1 - 1 = e by omega]
        have hpow : 0 < 2 ^ e := pow_pos (by norm_num) e
        nlinarith




end

/- 0:84 nt0179_char2_merged_superV_natDegree -/
private lemma nt0179_char2_merged_superV_natDegree [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    (nt0179_char2_merged_superV W).natDegree = 3 * 2 ^ (nt0179_char2_merged_charTwoExponent (F := F) - 1) :=
  nt0179_char2_merged_frobeniusTail_super_natDegree W _ (nt0179_char2_merged_charTwoExponent_pos (F := F))


/- 0:85 nt0179_char2_merged_superMinusOneNumerator_natDegree -/
private lemma nt0179_char2_merged_superMinusOneNumerator_natDegree [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    (nt0179_char2_merged_superMinusOneNumerator W).natDegree = 2 * Nat.card F + 1 := by
  let e := nt0179_char2_merged_charTwoExponent (F := F)
  let half := 2 ^ (e - 1)
  have he : 0 < e := nt0179_char2_merged_charTwoExponent_pos (F := F)
  have hcard : Nat.card F = 2 * half := by
    rw [nt0179_char2_merged_card_eq_two_pow (F := F)]
    change 2 ^ e = 2 * half
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    dsimp only [half]
    rw [hk, pow_succ, Nat.succ_sub_one]
    omega
  have hhalf : 1 ≤ half := by
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  have hV : (nt0179_char2_merged_superV W).natDegree ≤ 2 * Nat.card F := by
    rw [nt0179_char2_merged_superV_natDegree W]
    change 3 * half ≤ 2 * Nat.card F
    rw [hcard]
    omega
  let remainder := X ^ (Nat.card F + 2) +
    C W.a₄ * (X ^ Nat.card F + X) + C W.a₃ * nt0179_char2_merged_superV W + C (W.a₃ ^ 2)
  have hremainder : remainder.natDegree ≤ 2 * Nat.card F := by
    have hq : 2 ≤ Nat.card F := Finite.one_lt_card
    have h₁ : (X ^ (Nat.card F + 2) : F[X]).natDegree ≤
        2 * Nat.card F := by rw [natDegree_X_pow]; omega
    have h₂ : (C W.a₄ * (X ^ Nat.card F + X)).natDegree ≤
        2 * Nat.card F := by
      calc
        _ ≤ (X ^ Nat.card F + X : F[X]).natDegree :=
          Polynomial.natDegree_C_mul_le _ _
        _ ≤ max (Nat.card F) 1 := by
          exact (natDegree_add_le _ _).trans (max_le
            (by rw [natDegree_X_pow]; exact le_max_left _ _)
            (by rw [natDegree_X]; exact le_max_right _ _))
        _ ≤ 2 * Nat.card F := by omega
    have h₃ : (C W.a₃ * nt0179_char2_merged_superV W).natDegree ≤ 2 * Nat.card F :=
      (Polynomial.natDegree_C_mul_le _ _).trans hV
    have h₄ : (C (W.a₃ ^ 2) : F[X]).natDegree ≤ 2 * Nat.card F := by
      rw [natDegree_C]
      omega
    dsimp only [remainder]
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le
        ((natDegree_add_le _ _).trans (max_le h₁ h₂)) h₃)) h₄)
  have heq : nt0179_char2_merged_superMinusOneNumerator W =
      X ^ (2 * Nat.card F + 1) + remainder := by
    unfold nt0179_char2_merged_superMinusOneNumerator remainder
    ring
  rw [heq, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow _
  · rw [natDegree_X_pow]
    omega


/- 0:86 nt0179_char2_merged_superEquation_iff_fiber -/
private lemma nt0179_char2_merged_superEquation_iff_fiber [CharP F 2]
    (W : WeierstrassCurve F) [W.IsCharTwoJEqZeroNF] (x y : F) :
    W.toAffine.Equation x y ↔
      y ^ 2 + W.a₃ * y = (nt0179_char2_merged_superH W).eval x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.a₁_of_isCharTwoJEqZeroNF,
    WeierstrassCurve.a₂_of_isCharTwoJEqZeroNF, zero_mul, add_zero,
    nt0179_char2_merged_superH, eval_add, eval_pow, eval_X, eval_mul, eval_C]


/- 0:87 nt0179_char2_merged_affineSolutionsEquivSuperFibers -/
private def nt0179_char2_merged_affineSolutionsEquivSuperFibers [CharP F 2]
    (W : WeierstrassCurve F) [W.IsCharTwoJEqZeroNF] :
    {xy : F × F // W.toAffine.Equation xy.1 xy.2} ≃
      Σ x : F, nt0179_char2_merged_charTwoFiber W.a₃ ((nt0179_char2_merged_superH W).eval x) where
  toFun xy := ⟨xy.1.1, ⟨xy.1.2, (nt0179_char2_merged_superEquation_iff_fiber W _ _).mp xy.2⟩⟩
  invFun xy := ⟨(xy.1, xy.2.1), (nt0179_char2_merged_superEquation_iff_fiber W _ _).mpr xy.2.2⟩
  left_inv xy := by
    apply Subtype.ext
    rfl
  right_inv xy := by
    cases xy
    rfl


/- 1:81 nt0179_char2_merged_eval_superV -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_eval_superV [Finite F] (W : WeierstrassCurve F) (x : F) :
  (nt0179_char2_merged_superV W).eval x =
    nt0179_char2_merged_frobeniusValue ((nt0179_char2_merged_superH W).eval x) W.a₃
      (nt0179_char2_merged_charTwoExponent (F := F)) := by
  simp only [nt0179_char2_merged_superV, nt0179_char2_merged_eval_frobeniusTail, eval_C]




end

/- 1:82 nt0179_char2_merged_eval_superMinusOneNumerator -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_eval_superMinusOneNumerator [Finite F] [CharP F 2]
  (W : WeierstrassCurve F) (x : F) :
  (nt0179_char2_merged_superMinusOneNumerator W).eval x =
    W.a₃ * nt0179_char2_merged_frobeniusValue ((nt0179_char2_merged_superH W).eval x) W.a₃
      (nt0179_char2_merged_charTwoExponent (F := F)) + W.a₃ ^ 2 := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  have hxq : x ^ Nat.card F = x := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card x
  have hx2q1 : x ^ (2 * Nat.card F + 1) = x ^ 3 := by
    calc
      x ^ (2 * Nat.card F + 1) = x ^ (2 * Nat.card F) * x := pow_succ _ _
      _ = (x ^ Nat.card F) ^ 2 * x := by
        rw [show 2 * Nat.card F = Nat.card F * 2 by omega, pow_mul]
      _ = x ^ 3 := by rw [hxq]; ring
  have hxq2 : x ^ (Nat.card F + 2) = x ^ 3 := by
    rw [pow_add, hxq]
    ring
  simp only [nt0179_char2_merged_superMinusOneNumerator, eval_add, eval_mul, eval_pow, eval_X,
    eval_C, nt0179_char2_merged_eval_superV, hx2q1, hxq2, hxq]
  have hcancel₁ : x ^ 3 + x ^ 3 = 0 := CharTwo.add_self_eq_zero _
  have hcancel₂ : W.a₄ * (x + x) = 0 := by rw [CharTwo.add_self_eq_zero, mul_zero]
  linear_combination hcancel₁ + hcancel₂




end

/- 1:83 nt0179_char2_merged_superPointCount_eq_fiber_sum -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_superPointCount_eq_fiber_sum [Fintype F] [CharP F 2]
  (W : WeierstrassCurve F) [W.IsCharTwoJEqZeroNF] [W.IsElliptic] :
  Nat.card W.toAffine.Point =
    (∑ x : F, Nat.card (nt0179_char2_merged_charTwoFiber W.a₃ ((nt0179_char2_merged_superH W).eval x))) + 1 := by
  rw [W.toAffine.natCard_point_eq_natCard_affineSolutions_add_one]
  rw [Nat.card_congr (nt0179_char2_merged_affineSolutionsEquivSuperFibers W), Nat.card_sigma]




end

/- 1:84 nt0179_char2_merged_superPZeroX_ne_QX -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_superPZeroX_ne_QX [Finite F] :
  nt0179_char2_merged_superPZeroX (F := F) ≠ RatFunc.X := by
  intro heq
  have hdegree := congrArg RatFunc.intDegree heq
  simp only [nt0179_char2_merged_superPZeroX] at hdegree
  rw [nt0179_char2_merged_intDegree_pow RatFunc.X_ne_zero] at hdegree
  simp only [RatFunc.intDegree_X, mul_one] at hdegree
  have hcard : 1 < Nat.card F := Finite.one_lt_card
  omega




end

/- 0:88 nt0179_char2_merged_superX_negPZero_add_Q -/
private lemma nt0179_char2_merged_superX_negPZero_add_Q [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (nt0179_char2_merged_superTwist W).toAffine.addX (nt0179_char2_merged_superPZeroX (F := F)) RatFunc.X
        ((nt0179_char2_merged_superTwist W).toAffine.slope (nt0179_char2_merged_superPZeroX (F := F)) RatFunc.X
          ((nt0179_char2_merged_superTwist W).toAffine.negY (nt0179_char2_merged_superPZeroX (F := F))
            (nt0179_char2_merged_superPZeroY W)) 0) =
      algebraMap F[X] (RatFunc F) (nt0179_char2_merged_superMinusOneNumerator W) /
        algebraMap F[X] (RatFunc F) nt0179_char2_merged_charTwoFrobeniusPolynomial ^ 2 := by
  rw [WeierstrassCurve.Affine.slope_of_X_ne nt0179_char2_merged_superPZeroX_ne_QX]
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
    nt0179_char2_merged_superTwist, nt0179_char2_merged_superPZeroX, nt0179_char2_merged_superPZeroY, zero_mul, add_zero,
    sub_eq_add_neg, CharTwo.neg_eq]
  rw [nt0179_char2_merged_algebraMap_charTwoFrobeniusPolynomial]
  simp only [nt0179_char2_merged_superMinusOneNumerator, map_add, map_mul, map_pow,
    RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  have hL : (RatFunc.X ^ Nat.card F + RatFunc.X : RatFunc F) ≠ 0 := by
    rw [← nt0179_char2_merged_algebraMap_charTwoFrobeniusPolynomial (F := F)]
    exact RatFunc.algebraMap_ne_zero
      (nt0179_char2_merged_charTwoFrobeniusPolynomial_ne_zero (F := F))
  have hv := congrArg (algebraMap F[X] (RatFunc F)) (nt0179_char2_merged_superV_identity W)
  rw [nt0179_char2_merged_superH_pow_card W] at hv
  simp only [nt0179_char2_merged_superH, map_add, map_mul, map_pow, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C] at hv
  field_simp [hL]
  have htwo : (2 : RatFunc F) = 0 := CharTwo.two_eq_zero
  linear_combination hv +
    ((algebraMap F[X] (RatFunc F)) (nt0179_char2_merged_superV W) * RatFunc.C W.a₃ +
      RatFunc.X ^ (Nat.card F * 3) + RatFunc.C W.a₄ *
        RatFunc.X ^ Nat.card F + RatFunc.C W.a₆ + RatFunc.X ^ 3 +
      RatFunc.C W.a₄ * RatFunc.X + RatFunc.C W.a₆) * htwo +
    (-((algebraMap F[X] (RatFunc F)) (nt0179_char2_merged_superV W) * RatFunc.C W.a₃) +
      RatFunc.X * RatFunc.X ^ (Nat.card F * 2) -
      RatFunc.X * RatFunc.C W.a₄ +
      RatFunc.X ^ 2 * RatFunc.X ^ Nat.card F -
      RatFunc.X ^ Nat.card F * RatFunc.C W.a₄ - RatFunc.C W.a₆) * htwo


/- 0:89 nt0179_char2_merged_superPoint_neg_one_eq_some -/
private lemma nt0179_char2_merged_superPoint_neg_one_eq_some [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    ∃ y hxy, nt0179_char2_merged_superPoint W (-1) =
      .some
        ((nt0179_char2_merged_superTwist W).toAffine.addX (nt0179_char2_merged_superPZeroX (F := F)) RatFunc.X
          ((nt0179_char2_merged_superTwist W).toAffine.slope (nt0179_char2_merged_superPZeroX (F := F)) RatFunc.X
            ((nt0179_char2_merged_superTwist W).toAffine.negY (nt0179_char2_merged_superPZeroX (F := F))
              (nt0179_char2_merged_superPZeroY W)) 0)) y hxy := by
  have hp : (nt0179_char2_merged_superTwist W).toAffine.Nonsingular
      (nt0179_char2_merged_superPZeroX (F := F)) (nt0179_char2_merged_superPZeroY W) :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      (nt0179_char2_merged_superPZero_equation W)
  have hneg : (nt0179_char2_merged_superTwist W).toAffine.Nonsingular
      (nt0179_char2_merged_superPZeroX (F := F))
      ((nt0179_char2_merged_superTwist W).toAffine.negY (nt0179_char2_merged_superPZeroX (F := F))
        (nt0179_char2_merged_superPZeroY W)) :=
    ((nt0179_char2_merged_superTwist W).toAffine.nonsingular_neg _ _).mpr hp
  have hnegP :
      -nt0179_char2_merged_superPZero W = .some (nt0179_char2_merged_superPZeroX (F := F))
        ((nt0179_char2_merged_superTwist W).toAffine.negY (nt0179_char2_merged_superPZeroX (F := F))
          (nt0179_char2_merged_superPZeroY W)) hneg := by
    rw [show nt0179_char2_merged_superPZero W =
      .some (nt0179_char2_merged_superPZeroX (F := F)) (nt0179_char2_merged_superPZeroY W) hp from rfl]
    rw [WeierstrassCurve.Affine.Point.neg_some]
  have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne
    (W := (nt0179_char2_merged_superTwist W).toAffine) nt0179_char2_merged_superPZeroX_ne_QX
    (h₁ := hneg)
    (h₂ := WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      (nt0179_char2_merged_superQ_equation W))
  rw [← hnegP, ← show nt0179_char2_merged_superQ W = .some RatFunc.X 0 _ from rfl] at hadd
  have hpoint : nt0179_char2_merged_superPoint W (-1) = -(-nt0179_char2_merged_superPZero W + nt0179_char2_merged_superQ W) := by
    unfold nt0179_char2_merged_superPoint
    simp only [neg_one_zsmul]
    abel
  rw [hpoint, hadd, WeierstrassCurve.Affine.Point.neg_some]
  exact ⟨_, _, rfl⟩


/- 1:85 nt0179_char2_merged_superH_derivative -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_superH_derivative [CharP F 2] (W : WeierstrassCurve F) :
  (nt0179_char2_merged_superH W).derivative = X ^ 2 + C W.a₄ := by
  unfold nt0179_char2_merged_superH
  simp only [derivative_add, derivative_mul, derivative_pow, derivative_X,
    derivative_C]
  have htwo : ((2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
  have hthree : ((3 : ℕ) : F) = 1 := by
    rw [show (3 : ℕ) = 2 + 1 by norm_num, Nat.cast_add, htwo,
      Nat.cast_one, zero_add]
  rw [hthree, map_one]
  norm_num




end

/- 1:86 nt0179_char2_merged_derivative_frobeniusTail_super -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_derivative_frobeniusTail_super [CharP F 2]
  (W : WeierstrassCurve F) (e : ℕ) (he : 0 < e) :
  (nt0179_char2_merged_frobeniusTail (nt0179_char2_merged_superH W) (C W.a₃) e).derivative =
    C (W.a₃ ^ (2 ^ e - 2)) * (X ^ 2 + C W.a₄) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  rw [nt0179_char2_merged_frobeniusTail, derivative_add, derivative_pow, derivative_mul,
    derivative_pow, derivative_C, nt0179_char2_merged_superH_derivative]
  have htwo : ((2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
  rw [htwo, map_zero]
  norm_num




end

/- 1:97 nt0179_char2_merged_super_coordinates_equation -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_super_coordinates_equation [CharP F 2]
  (W : WeierstrassCurve F) [W.IsCharTwoJEqZeroNF]
  {x y : RatFunc F} (hxy : (nt0179_char2_merged_superTwist W).toAffine.Nonsingular x y) :
  y ^ 2 + RatFunc.C W.a₃ * y =
    x ^ 3 + RatFunc.C W.a₄ * x +
      RatFunc.X ^ 3 + RatFunc.C W.a₄ * RatFunc.X := by
  have heq := hxy.1
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [nt0179_char2_merged_superTwist, zero_mul, add_zero] at heq
  linear_combination heq




end

/- 1:98 nt0179_char2_merged_superPoint_sub_one -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_superPoint_sub_one [Finite F] [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] (n : ℤ) :
  nt0179_char2_merged_superPoint W (n - 1) = nt0179_char2_merged_superPoint W n - nt0179_char2_merged_superQ W := by
  have hstep := nt0179_char2_merged_superPoint_add_one W (n - 1)
  rw [show n - 1 + 1 = n by ring] at hstep
  rw [hstep]
  abel




end

/- 1:109 nt0179_char2_merged_super_a₃_ne_zero -/
section
variable {F : Type u} [Field F]




private lemma nt0179_char2_merged_super_a₃_ne_zero [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
  W.a₃ ≠ 0 := by
  have h := W.Δ'.ne_zero
  rw [W.coe_Δ', WeierstrassCurve.Δ_of_isCharTwoJEqZeroNF_of_char_two] at h
  intro ha
  apply h
  simp [ha]






end

/- 0:90 nt0179_char2_merged_eval_derivative_superMinusOneNumerator -/
private lemma nt0179_char2_merged_eval_derivative_superMinusOneNumerator [Finite F]
    [CharP F 2] (W : WeierstrassCurve F) [W.IsElliptic]
    [W.IsCharTwoJEqZeroNF] (x : F) :
    (nt0179_char2_merged_superMinusOneNumerator W).derivative.eval x = 0 := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  have hqcast : ((Nat.card F : ℕ) : F) = 0 := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact Nat.cast_card_eq_zero F
  have hcoeff1 : (((2 * Nat.card F + 1 : ℕ) : F)) = 1 := by
    push_cast
    rw [hqcast]
    ring
  have hcoeff2 : (((Nat.card F + 2 : ℕ) : F)) = 0 := by
    push_cast
    rw [hqcast, zero_add]
    exact CharTwo.two_eq_zero
  have hxq : x ^ Nat.card F = x := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card x
  have hx2q : x ^ (2 * Nat.card F) = x ^ 2 := by
    rw [show 2 * Nat.card F = Nat.card F * 2 by omega, pow_mul, hxq]
  have ha : W.a₃ ≠ 0 := nt0179_char2_merged_super_a₃_ne_zero W
  have haq1 : W.a₃ ^ (Nat.card F - 1) = 1 := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact FiniteField.pow_card_sub_one_eq_one W.a₃ ha
  have hcard : 2 ≤ Nat.card F := Finite.one_lt_card
  have hamul : W.a₃ * W.a₃ ^ (Nat.card F - 2) = 1 := by
    calc
      W.a₃ * W.a₃ ^ (Nat.card F - 2) =
          W.a₃ ^ (Nat.card F - 2 + 1) := (pow_succ' _ _).symm
      _ = W.a₃ ^ (Nat.card F - 1) := by congr 1; omega
      _ = 1 := haq1
  have hexponent1 : 2 * Nat.card F + 1 - 1 = 2 * Nat.card F := by omega
  unfold nt0179_char2_merged_superMinusOneNumerator nt0179_char2_merged_superV
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add]
  rw [nt0179_char2_merged_derivative_frobeniusTail_super W _ (nt0179_char2_merged_charTwoExponent_pos (F := F))]
  rw [← nt0179_char2_merged_card_eq_two_pow (F := F)]
  simp only [derivative_pow, derivative_X, eval_add, eval_mul, eval_pow,
    eval_X, eval_C, eval_one, hcoeff1, hcoeff2, one_mul, zero_mul,
    hexponent1, hx2q, hqcast, add_zero]
  rw [← mul_assoc, hamul, one_mul]
  simp only [mul_one, zero_add]
  exact CharTwo.add_self_eq_zero (x ^ 2 + W.a₄)


/- 0:91 nt0179_char2_merged_superMinusOneNumerator_ne_zero -/
private lemma nt0179_char2_merged_superMinusOneNumerator_ne_zero [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) : nt0179_char2_merged_superMinusOneNumerator W ≠ 0 := by
  intro hzero
  have hdegree := nt0179_char2_merged_superMinusOneNumerator_natDegree W
  rw [hzero] at hdegree
  have hcard : 0 < Nat.card F := Nat.card_pos
  simp at hdegree


/- 0:92 nt0179_char2_merged_superNumerator_sq_dvd_of_value_eq -/
private lemma nt0179_char2_merged_superNumerator_sq_dvd_of_value_eq [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF]
    (x : F)
    (hvalue : nt0179_char2_merged_frobeniusValue ((nt0179_char2_merged_superH W).eval x) W.a₃
      (nt0179_char2_merged_charTwoExponent (F := F)) = W.a₃) :
    (X - C x) ^ 2 ∣ nt0179_char2_merged_superMinusOneNumerator W := by
  have hN := nt0179_char2_merged_superMinusOneNumerator_ne_zero W
  have hroot : (nt0179_char2_merged_superMinusOneNumerator W).IsRoot x := by
    change (nt0179_char2_merged_superMinusOneNumerator W).eval x = 0
    rw [nt0179_char2_merged_eval_superMinusOneNumerator, hvalue]
    simpa only [pow_two] using
      CharTwo.add_self_eq_zero (W.a₃ * W.a₃)
  have hderivativeRoot : (nt0179_char2_merged_superMinusOneNumerator W).derivative.IsRoot x := by
    exact nt0179_char2_merged_eval_derivative_superMinusOneNumerator W x
  have hmult : 1 <
      Polynomial.rootMultiplicity x (nt0179_char2_merged_superMinusOneNumerator W) :=
    (Polynomial.one_lt_rootMultiplicity_iff_isRoot hN).mpr
      ⟨hroot, hderivativeRoot⟩
  rw [← Polynomial.le_rootMultiplicity_iff hN]
  omega


/- 0:93 nt0179_char2_merged_superMinusOneGCD -/
private def nt0179_char2_merged_superMinusOneGCD [Finite F]
    (W : WeierstrassCurve F) : F[X] :=
  gcd (nt0179_char2_merged_superMinusOneNumerator W) (nt0179_char2_merged_charTwoFrobeniusPolynomial ^ 2)


/- 1:87 nt0179_char2_merged_rootMultiplicity_superNumerator_eq_zero -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_rootMultiplicity_superNumerator_eq_zero [Finite F]
  [CharP F 2] (W : WeierstrassCurve F) [W.IsElliptic]
  [W.IsCharTwoJEqZeroNF] (x : F)
  (hvalue : nt0179_char2_merged_frobeniusValue ((nt0179_char2_merged_superH W).eval x) W.a₃
    (nt0179_char2_merged_charTwoExponent (F := F)) = 0) :
  Polynomial.rootMultiplicity x (nt0179_char2_merged_superMinusOneNumerator W) = 0 := by
  apply Polynomial.rootMultiplicity_eq_zero
  intro hroot
  have heval := nt0179_char2_merged_eval_superMinusOneNumerator W x
  rw [hvalue, mul_zero, zero_add] at heval
  exact (pow_ne_zero 2 (nt0179_char2_merged_super_a₃_ne_zero W)) (heval.symm.trans hroot)




end

/- 0:94 nt0179_char2_merged_count_roots_superMinusOneGCD -/
private lemma nt0179_char2_merged_count_roots_superMinusOneGCD [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF]
    (x : F) :
    Multiset.count x (nt0179_char2_merged_superMinusOneGCD W).roots =
      2 - Nat.card (nt0179_char2_merged_charTwoFiber W.a₃ ((nt0179_char2_merged_superH W).eval x)) := by
  have hN := nt0179_char2_merged_superMinusOneNumerator_ne_zero W
  have hL : (nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]) ≠ 0 :=
    nt0179_char2_merged_charTwoFrobeniusPolynomial_ne_zero
  have hLsq : (nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hL
  have hG : nt0179_char2_merged_superMinusOneGCD W ≠ 0 := by
    intro hzero
    unfold nt0179_char2_merged_superMinusOneGCD at hzero
    exact hN ((gcd_eq_zero_iff _ _).mp hzero).1
  have hGdivN : nt0179_char2_merged_superMinusOneGCD W ∣ nt0179_char2_merged_superMinusOneNumerator W := by
    unfold nt0179_char2_merged_superMinusOneGCD
    exact gcd_dvd_left _ _
  have hGdivL : nt0179_char2_merged_superMinusOneGCD W ∣
      (nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]) ^ 2 := by
    unfold nt0179_char2_merged_superMinusOneGCD
    exact gcd_dvd_right _ _
  have hlinearL : X - C x ∣ (nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    exact nt0179_char2_merged_eval_charTwoFrobeniusPolynomial x
  have hlinearLsq : (X - C x) ^ 2 ∣
      (nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]) ^ 2 :=
    pow_dvd_pow_of_dvd hlinearL 2
  have ha : W.a₃ ≠ 0 := nt0179_char2_merged_super_a₃_ne_zero W
  rcases nt0179_char2_merged_frobeniusValue_eq_zero_or_eq
      (c := (nt0179_char2_merged_superH W).eval x) ha with hvalue | hvalue
  · have hupper : Polynomial.rootMultiplicity x (nt0179_char2_merged_superMinusOneGCD W) ≤ 0 := by
      calc
        Polynomial.rootMultiplicity x (nt0179_char2_merged_superMinusOneGCD W) ≤
            Polynomial.rootMultiplicity x (nt0179_char2_merged_superMinusOneNumerator W) :=
          Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hN hGdivN x
        _ = 0 := nt0179_char2_merged_rootMultiplicity_superNumerator_eq_zero W x hvalue
    have hroot : Polynomial.rootMultiplicity x (nt0179_char2_merged_superMinusOneGCD W) = 0 :=
      Nat.eq_zero_of_le_zero hupper
    rw [Polynomial.count_roots, hroot,
      nt0179_char2_merged_charTwoFiber_card_eq_two_of_value_eq_zero ha hvalue]
  · have hcommon : (X - C x) ^ 2 ∣ nt0179_char2_merged_superMinusOneGCD W := by
      unfold nt0179_char2_merged_superMinusOneGCD
      exact dvd_gcd (nt0179_char2_merged_superNumerator_sq_dvd_of_value_eq W x hvalue)
        hlinearLsq
    have hlower : 2 ≤ Polynomial.rootMultiplicity x (nt0179_char2_merged_superMinusOneGCD W) :=
      (Polynomial.le_rootMultiplicity_iff hG).mpr hcommon
    have hrootL : Polynomial.rootMultiplicity x
        ((nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]) ^ 2) = 2 := by
      rw [← Polynomial.count_roots]
      exact nt0179_char2_merged_count_roots_charTwoFrobeniusPolynomial_sq x
    have hupper : Polynomial.rootMultiplicity x (nt0179_char2_merged_superMinusOneGCD W) ≤ 2 := by
      calc
        Polynomial.rootMultiplicity x (nt0179_char2_merged_superMinusOneGCD W) ≤
            Polynomial.rootMultiplicity x
              ((nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]) ^ 2) :=
          Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hLsq hGdivL x
        _ = 2 := hrootL
    have hroot : Polynomial.rootMultiplicity x (nt0179_char2_merged_superMinusOneGCD W) = 2 :=
      le_antisymm hupper hlower
    rw [Polynomial.count_roots, hroot,
      nt0179_char2_merged_charTwoFiber_card_eq_zero_of_value_eq ha hvalue]


/- 0:95 nt0179_char2_merged_superMinusOneGCD_natDegree -/
private lemma nt0179_char2_merged_superMinusOneGCD_natDegree [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (nt0179_char2_merged_superMinusOneGCD W).natDegree =
      ∑ x : F, (2 - Nat.card (nt0179_char2_merged_charTwoFiber W.a₃ ((nt0179_char2_merged_superH W).eval x))) := by
  have hL : (nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]) ≠ 0 :=
    nt0179_char2_merged_charTwoFrobeniusPolynomial_ne_zero
  have hLsq : (nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hL
  have hGdivL : nt0179_char2_merged_superMinusOneGCD W ∣
      (nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]) ^ 2 := by
    unfold nt0179_char2_merged_superMinusOneGCD
    exact gcd_dvd_right _ _
  have hsplit : (nt0179_char2_merged_superMinusOneGCD W).Splits :=
    (nt0179_char2_merged_charTwoFrobeniusPolynomial_splits (F := F)).pow 2 |>.of_dvd
      hLsq hGdivL
  have hsum :
      (∑ x : F, Multiset.count x (nt0179_char2_merged_superMinusOneGCD W).roots) =
        (nt0179_char2_merged_superMinusOneGCD W).roots.card := by
    simpa using (Multiset.sum_count_eq_card
      (s := Finset.univ) (m := (nt0179_char2_merged_superMinusOneGCD W).roots) (by simp))
  calc
    (nt0179_char2_merged_superMinusOneGCD W).natDegree =
        (nt0179_char2_merged_superMinusOneGCD W).roots.card := hsplit.natDegree_eq_card_roots
    _ = ∑ x : F, Multiset.count x (nt0179_char2_merged_superMinusOneGCD W).roots := hsum.symm
    _ = ∑ x : F,
        (2 - Nat.card (nt0179_char2_merged_charTwoFiber W.a₃ ((nt0179_char2_merged_superH W).eval x))) := by
      apply Finset.sum_congr rfl
      intro x _
      exact nt0179_char2_merged_count_roots_superMinusOneGCD W x


/- 0:96 nt0179_char2_merged_superMinusOneGCD_natDegree_add_fiber_sum -/
private lemma nt0179_char2_merged_superMinusOneGCD_natDegree_add_fiber_sum
    [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (nt0179_char2_merged_superMinusOneGCD W).natDegree +
        ∑ x : F, Nat.card (nt0179_char2_merged_charTwoFiber W.a₃ ((nt0179_char2_merged_superH W).eval x)) =
      2 * Nat.card F := by
  rw [nt0179_char2_merged_superMinusOneGCD_natDegree W, ← Finset.sum_add_distrib]
  calc
    (∑ x : F, (2 - Nat.card (nt0179_char2_merged_charTwoFiber W.a₃ ((nt0179_char2_merged_superH W).eval x)) +
        Nat.card (nt0179_char2_merged_charTwoFiber W.a₃ ((nt0179_char2_merged_superH W).eval x)))) =
        ∑ _x : F, 2 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Nat.sub_add_cancel (nt0179_char2_merged_charTwoFiber_card_le_two W.a₃ _)]
    _ = 2 * Nat.card F := by
      simp [Nat.card_eq_fintype_card, mul_comm]


/- 0:97 nt0179_char2_merged_superMinusOneQuotient_natDegree -/
private lemma nt0179_char2_merged_superMinusOneQuotient_natDegree [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (nt0179_char2_merged_superMinusOneNumerator W / nt0179_char2_merged_superMinusOneGCD W).natDegree =
      (∑ x : F, Nat.card (nt0179_char2_merged_charTwoFiber W.a₃ ((nt0179_char2_merged_superH W).eval x))) + 1 := by
  have hN := nt0179_char2_merged_superMinusOneNumerator_ne_zero W
  have hG : nt0179_char2_merged_superMinusOneGCD W ≠ 0 := by
    intro hzero
    unfold nt0179_char2_merged_superMinusOneGCD at hzero
    exact hN ((gcd_eq_zero_iff _ _).mp hzero).1
  have hGdivN : nt0179_char2_merged_superMinusOneGCD W ∣ nt0179_char2_merged_superMinusOneNumerator W := by
    unfold nt0179_char2_merged_superMinusOneGCD
    exact gcd_dvd_left _ _
  have hmulN : nt0179_char2_merged_superMinusOneGCD W *
      (nt0179_char2_merged_superMinusOneNumerator W / nt0179_char2_merged_superMinusOneGCD W) =
        nt0179_char2_merged_superMinusOneNumerator W :=
    EuclideanDomain.mul_div_cancel' hG hGdivN
  have hquotN : nt0179_char2_merged_superMinusOneNumerator W / nt0179_char2_merged_superMinusOneGCD W ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hmulN
    exact hN hmulN.symm
  have hdegreeProduct := Polynomial.natDegree_mul hG hquotN
  rw [hmulN, nt0179_char2_merged_superMinusOneNumerator_natDegree W] at hdegreeProduct
  have hdegreeG := nt0179_char2_merged_superMinusOneGCD_natDegree_add_fiber_sum W
  omega


/- 0:98 nt0179_char2_merged_num_natDegree_superMinusOneRat -/
private lemma nt0179_char2_merged_num_natDegree_superMinusOneRat [Fintype F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (RatFunc.num
      (algebraMap F[X] (RatFunc F) (nt0179_char2_merged_superMinusOneNumerator W) /
        algebraMap F[X] (RatFunc F) nt0179_char2_merged_charTwoFrobeniusPolynomial ^ 2)).natDegree =
      (∑ x : F, Nat.card (nt0179_char2_merged_charTwoFiber W.a₃ ((nt0179_char2_merged_superH W).eval x))) + 1 := by
  rw [← map_pow (algebraMap F[X] (RatFunc F))
    (nt0179_char2_merged_charTwoFrobeniusPolynomial : F[X]) 2]
  rw [nt0179_char2_merged_charTwo_natDegree_num_div _ _
    (pow_ne_zero 2 nt0179_char2_merged_charTwoFrobeniusPolynomial_ne_zero)]
  exact nt0179_char2_merged_superMinusOneQuotient_natDegree W


/- 0:99 nt0179_char2_merged_superD_neg_one -/
private lemma nt0179_char2_merged_superD_neg_one [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    nt0179_char2_merged_superD W (-1) = Nat.card W.toAffine.Point := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨y, hxy, hpoint⟩ := nt0179_char2_merged_superPoint_neg_one_eq_some W
  unfold nt0179_char2_merged_superD
  rw [hpoint]
  change
    (RatFunc.num
      ((nt0179_char2_merged_superTwist W).toAffine.addX (nt0179_char2_merged_superPZeroX (F := F)) RatFunc.X
        ((nt0179_char2_merged_superTwist W).toAffine.slope (nt0179_char2_merged_superPZeroX (F := F)) RatFunc.X
          ((nt0179_char2_merged_superTwist W).toAffine.negY (nt0179_char2_merged_superPZeroX (F := F))
            (nt0179_char2_merged_superPZeroY W)) 0))).natDegree = _
  rw [nt0179_char2_merged_superX_negPZero_add_Q W]
  rw [nt0179_char2_merged_num_natDegree_superMinusOneRat W]
  exact (nt0179_char2_merged_superPointCount_eq_fiber_sum W).symm


/- 0:100 nt0179_char2_merged_superNeighborFirst -/
private def nt0179_char2_merged_superNeighborFirst (W : WeierstrassCurve F) (f g : F[X]) : F[X] :=
  (X * f) ^ 2 + (C (W.a₄ ^ 2) * g ^ 2 +
    C (W.a₃ ^ 2) * g * (X * g + f))


/- 0:101 nt0179_char2_merged_superNeighborSecond -/
private def nt0179_char2_merged_superNeighborSecond (W : WeierstrassCurve F) (g : F[X]) : F[X] :=
  C (W.a₃ ^ 2) * g ^ 2


/- 1:89 nt0179_char2_merged_superNeighborFirst_natDegree -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_superNeighborFirst_natDegree
  (W : WeierstrassCurve F) {f g : F[X]} (hf : f ≠ 0)
  (hdegree : g.natDegree < f.natDegree) :
  (nt0179_char2_merged_superNeighborFirst W f g).natDegree = 2 * f.natDegree + 2 := by
  have hXf : (X * f).natDegree = f.natDegree + 1 := by
    rw [Polynomial.natDegree_mul X_ne_zero hf, Polynomial.natDegree_X]
    omega
  have hmain : ((X * f) ^ 2).natDegree = 2 * f.natDegree + 2 := by
    rw [Polynomial.natDegree_pow, hXf]
    omega
  have hfirst : (C (W.a₄ ^ 2) * g ^ 2).natDegree ≤ 2 * g.natDegree := by
    calc
      (C (W.a₄ ^ 2) * g ^ 2).natDegree ≤ (g ^ 2).natDegree :=
        Polynomial.natDegree_C_mul_le _ _
      _ = 2 * g.natDegree := Polynomial.natDegree_pow _ _
  have hXg : (X * g).natDegree ≤ f.natDegree := by
    calc
      (X * g).natDegree ≤ X.natDegree + g.natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ f.natDegree := by rw [Polynomial.natDegree_X]; omega
  have hD : (X * g + f).natDegree ≤ f.natDegree :=
    (Polynomial.natDegree_add_le _ _).trans (max_le hXg le_rfl)
  have hsecond :
    (C (W.a₃ ^ 2) * g * (X * g + f)).natDegree ≤
      g.natDegree + f.natDegree := by
    calc
      (C (W.a₃ ^ 2) * g * (X * g + f)).natDegree ≤
        (C (W.a₃ ^ 2) * g).natDegree + (X * g + f).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ g.natDegree + f.natDegree :=
        Nat.add_le_add (Polynomial.natDegree_C_mul_le _ _) hD
  have hremainder :
    (C (W.a₄ ^ 2) * g ^ 2 +
      C (W.a₃ ^ 2) * g * (X * g + f)).natDegree <
        2 * f.natDegree + 2 := by
    apply (Polynomial.natDegree_add_le _ _).trans_lt
    rw [max_lt_iff]
    constructor <;> omega
  unfold nt0179_char2_merged_superNeighborFirst
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact hmain
  · rwa [hmain]




end

/- 1:90 nt0179_char2_merged_superNeighbor_primitive -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_superNeighbor_primitive [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF]
  {f g : F[X]} (hfg : IsCoprime f g) (hden : X * g + f ≠ 0) :
  PrimitiveTriple (nt0179_char2_merged_superNeighborFirst W f g) (nt0179_char2_merged_superNeighborSecond W g)
    (nt0179_char2_merged_neighborDenominator f g) := by
  have ha := nt0179_char2_merged_super_a₃_ne_zero W
  apply primitiveTriple_of_no_common_irreducible (pow_ne_zero 2 hden)
  intro p hp _hpFirst hpSecond hpDen
  have hprime := hp.prime
  have hpD : p ∣ X * g + f := hprime.dvd_of_dvd_pow hpDen
  have hpG : p ∣ g := by
    have hpProduct : p ∣ C (W.a₃ ^ 2) * g ^ 2 := hpSecond
    obtain hpC | hpg := hprime.dvd_mul.mp hpProduct
    · have hCunit : IsUnit (C (W.a₃ ^ 2)) :=
      Polynomial.isUnit_C.mpr
        (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 ha))
      exact (hprime.not_dvd_one
        (hpC.trans (isUnit_iff_dvd_one.mp hCunit))).elim
    · exact hprime.dvd_of_dvd_pow hpg
  have hpF : p ∣ f := by
    have hdifference := hpD.sub (hpG.mul_left X)
    convert hdifference using 1
    ring
  exact hp.not_isUnit (hfg.isUnit_of_dvd' hpF hpG)




end

/- 1:91 nt0179_char2_merged_superNeighborFirst_ratio -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_superNeighborFirst_ratio (W : WeierstrassCurve F)
  (r : RatFunc F) :
  algebraMap F[X] (RatFunc F) (nt0179_char2_merged_superNeighborFirst W r.num r.denom) /
    algebraMap F[X] (RatFunc F) (nt0179_char2_merged_neighborDenominator r.num r.denom) =
    (RatFunc.X ^ 2 * r ^ 2 + RatFunc.C (W.a₄ ^ 2) +
      RatFunc.C (W.a₃ ^ 2) * (RatFunc.X + r)) /
        (RatFunc.X + r) ^ 2 := by
  simp only [nt0179_char2_merged_superNeighborFirst, nt0179_char2_merged_neighborDenominator, map_add, map_mul,
    map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  let d := algebraMap F[X] (RatFunc F) r.denom
  have hd : d ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
  have hnum : algebraMap F[X] (RatFunc F) r.num = r * d :=
    (div_eq_iff hd).mp (RatFunc.num_div_denom r)
  change
    ((RatFunc.X * algebraMap F[X] (RatFunc F) r.num) ^ 2 +
      (RatFunc.C W.a₄ ^ 2 * d ^ 2 +
        RatFunc.C W.a₃ ^ 2 * d *
          (RatFunc.X * d + algebraMap F[X] (RatFunc F) r.num))) /
      (RatFunc.X * d + algebraMap F[X] (RatFunc F) r.num) ^ 2 = _
  rw [hnum]
  rw [show
    (RatFunc.X * (r * d)) ^ 2 + (RatFunc.C W.a₄ ^ 2 * d ^ 2 +
      RatFunc.C W.a₃ ^ 2 * d * (RatFunc.X * d + r * d)) =
      d ^ 2 * (RatFunc.X ^ 2 * r ^ 2 + RatFunc.C W.a₄ ^ 2 +
        RatFunc.C W.a₃ ^ 2 * (RatFunc.X + r)) by ring]
  rw [show (RatFunc.X * d + r * d) ^ 2 =
    d ^ 2 * (RatFunc.X + r) ^ 2 by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hd)




end

/- 1:92 nt0179_char2_merged_superNeighborSecond_ratio -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_superNeighborSecond_ratio (W : WeierstrassCurve F)
  (r : RatFunc F) :
  algebraMap F[X] (RatFunc F) (nt0179_char2_merged_superNeighborSecond W r.denom) /
    algebraMap F[X] (RatFunc F) (nt0179_char2_merged_neighborDenominator r.num r.denom) =
    RatFunc.C (W.a₃ ^ 2) / (RatFunc.X + r) ^ 2 := by
  simp only [nt0179_char2_merged_superNeighborSecond, nt0179_char2_merged_neighborDenominator, map_add, map_mul,
    map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  let d := algebraMap F[X] (RatFunc F) r.denom
  have hd : d ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
  have hnum : algebraMap F[X] (RatFunc F) r.num = r * d :=
    (div_eq_iff hd).mp (RatFunc.num_div_denom r)
  change
    RatFunc.C W.a₃ ^ 2 * d ^ 2 /
      (RatFunc.X * d + algebraMap F[X] (RatFunc F) r.num) ^ 2 = _
  rw [hnum]
  rw [show (RatFunc.X * d + r * d) ^ 2 =
    d ^ 2 * (RatFunc.X + r) ^ 2 by ring]
  rw [show RatFunc.C W.a₃ ^ 2 * d ^ 2 =
    d ^ 2 * RatFunc.C W.a₃ ^ 2 by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hd)




end

/- 0:102 nt0179_char2_merged_super_generic_neighbor_degree_identity -/
private lemma nt0179_char2_merged_super_generic_neighbor_degree_identity [CharP F 2]
    (W : WeierstrassCurve F) [W.IsCharTwoJEqZeroNF] [W.IsElliptic]
    {x y xMinus yMinus xPlus yPlus : RatFunc F}
    {hxy : (nt0179_char2_merged_superTwist W).toAffine.Nonsingular x y}
    {hMinus : (nt0179_char2_merged_superTwist W).toAffine.Nonsingular xMinus yMinus}
    {hPlus : (nt0179_char2_merged_superTwist W).toAffine.Nonsingular xPlus yPlus}
    (hxQ : x ≠ RatFunc.X)
    (hplus : .some xPlus yPlus hPlus =
      (.some x y hxy : (nt0179_char2_merged_superTwist W).toAffine.Point) + nt0179_char2_merged_superQ W)
    (hminus : .some xMinus yMinus hMinus =
      (.some x y hxy : (nt0179_char2_merged_superTwist W).toAffine.Point) - nt0179_char2_merged_superQ W)
    (hdegree : x.denom.natDegree < x.num.natDegree)
    (hdegreeMinus : xMinus.denom.natDegree < xMinus.num.natDegree)
    (hdegreePlus : xPlus.denom.natDegree < xPlus.num.natDegree) :
    xMinus.num.natDegree + xPlus.num.natDegree =
      2 * x.num.natDegree + 2 := by
  have hQ : (nt0179_char2_merged_superTwist W).toAffine.Nonsingular RatFunc.X 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (nt0179_char2_merged_superQ_equation W)
  have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne
    (W := (nt0179_char2_merged_superTwist W).toAffine) hxQ (h₁ := hxy) (h₂ := hQ)
  have hplusEq := hplus.trans hadd
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at hplusEq
  have hxPlus : xPlus =
      (nt0179_char2_merged_superTwist W).toAffine.addX x RatFunc.X
        ((nt0179_char2_merged_superTwist W).toAffine.slope x RatFunc.X y 0) := hplusEq.1
  have hneg : (nt0179_char2_merged_superTwist W).toAffine.Nonsingular x
      ((nt0179_char2_merged_superTwist W).toAffine.negY x y) :=
    ((nt0179_char2_merged_superTwist W).toAffine.nonsingular_neg x y).mpr hxy
  have haddNeg := WeierstrassCurve.Affine.Point.add_of_X_ne
    (W := (nt0179_char2_merged_superTwist W).toAffine) hxQ (h₁ := hneg) (h₂ := hQ)
  have hminusEq := hminus
  rw [show (.some x y hxy : (nt0179_char2_merged_superTwist W).toAffine.Point) - nt0179_char2_merged_superQ W =
    -(-(.some x y hxy : (nt0179_char2_merged_superTwist W).toAffine.Point) + nt0179_char2_merged_superQ W) by
      abel] at hminusEq
  rw [show nt0179_char2_merged_superQ W = .some RatFunc.X 0 hQ from rfl] at hminusEq
  rw [WeierstrassCurve.Affine.Point.neg_some, haddNeg,
    WeierstrassCurve.Affine.Point.neg_some] at hminusEq
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at hminusEq
  have hxMinus : xMinus =
      (nt0179_char2_merged_superTwist W).toAffine.addX x RatFunc.X
        ((nt0179_char2_merged_superTwist W).toAffine.slope x RatFunc.X
          ((nt0179_char2_merged_superTwist W).toAffine.negY x y) 0) := hminusEq.1
  have hrPlus : xPlus = (y / (x - RatFunc.X)) ^ 2 + x + RatFunc.X := by
    rw [hxPlus, (nt0179_char2_merged_superTwist W).toAffine.slope_of_X_ne hxQ]
    simp only [WeierstrassCurve.Affine.addX, nt0179_char2_merged_superTwist, zero_mul,
      add_zero, sub_eq_add_neg, CharTwo.neg_eq]
  have hrMinus : xMinus =
      ((y + RatFunc.C W.a₃) / (x - RatFunc.X)) ^ 2 + x + RatFunc.X := by
    rw [hxMinus, (nt0179_char2_merged_superTwist W).toAffine.slope_of_X_ne hxQ]
    simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
      nt0179_char2_merged_superTwist, zero_mul, add_zero, sub_eq_add_neg,
      CharTwo.neg_eq]
  have heq := nt0179_char2_merged_super_coordinates_equation W hxy
  have hdiff : RatFunc.X + x ≠ 0 := by
    intro hzero
    apply hxQ
    simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_right hzero
  have hpairProd := nt0179_char2_merged_super_neighbor_pair_product W heq hdiff
  have hpairSum := nt0179_char2_merged_super_neighbor_pair_sum W (s := y) hdiff
  rw [← hrPlus, ← hrMinus] at hpairProd hpairSum
  have hprod :
      algebraMap F[X] (RatFunc F)
          (nt0179_char2_merged_superNeighborFirst W x.num x.denom) /
        algebraMap F[X] (RatFunc F) (nt0179_char2_merged_neighborDenominator x.num x.denom) =
          xMinus * xPlus := by
    rw [nt0179_char2_merged_superNeighborFirst_ratio]
    calc
      _ = xPlus * xMinus := hpairProd.symm
      _ = xMinus * xPlus := by ring
  have hsum :
      algebraMap F[X] (RatFunc F) (nt0179_char2_merged_superNeighborSecond W x.denom) /
        algebraMap F[X] (RatFunc F) (nt0179_char2_merged_neighborDenominator x.num x.denom) =
          xMinus + xPlus := by
    rw [nt0179_char2_merged_superNeighborSecond_ratio]
    calc
      _ = xPlus + xMinus := hpairSum.symm
      _ = xMinus + xPlus := by ring
  have hpoly : X * x.denom + x.num ≠ 0 :=
    nt0179_char2_merged_neighborPolynomial_ne_zero _ hdiff
  have hprimitive := nt0179_char2_merged_superNeighbor_primitive W
    (RatFunc.isCoprime_num_denom x) hpoly
  have hout : nt0179_char2_merged_neighborDenominator x.num x.denom ≠ 0 := pow_ne_zero 2 hpoly
  have hprojective := projective_first_natDegree hprimitive hout
    (nt0179_char2_merged_ratFunc_ne_zero_of_num_degree_gt hdegreeMinus)
    (nt0179_char2_merged_ratFunc_ne_zero_of_num_degree_gt hdegreePlus) hprod hsum
  have hcenter := nt0179_char2_merged_superNeighborFirst_natDegree W
    (RatFunc.num_ne_zero (nt0179_char2_merged_ratFunc_ne_zero_of_num_degree_gt hdegree)) hdegree
  omega


/- 0:103 nt0179_char2_merged_superD_eq_one_of_point_eq_Q -/
private lemma nt0179_char2_merged_superD_eq_one_of_point_eq_Q [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF]
    {n : ℤ} (hn : nt0179_char2_merged_superPoint W n = nt0179_char2_merged_superQ W) : nt0179_char2_merged_superD W n = 1 := by
  have hQ : (nt0179_char2_merged_superTwist W).toAffine.Nonsingular RatFunc.X 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (nt0179_char2_merged_superQ_equation W)
  unfold nt0179_char2_merged_superD
  rw [hn]
  change (RatFunc.num RatFunc.X).natDegree = 1
  change (RatFunc.num (algebraMap F[X] (RatFunc F) X)).natDegree = 1
  rw [RatFunc.num_algebraMap, Polynomial.natDegree_X]


/- 0:104 nt0179_char2_merged_superD_eq_one_of_point_eq_neg_Q -/
private lemma nt0179_char2_merged_superD_eq_one_of_point_eq_neg_Q [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF]
    {n : ℤ} (hn : nt0179_char2_merged_superPoint W n = -nt0179_char2_merged_superQ W) : nt0179_char2_merged_superD W n = 1 := by
  have hQ : (nt0179_char2_merged_superTwist W).toAffine.Nonsingular RatFunc.X 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (nt0179_char2_merged_superQ_equation W)
  unfold nt0179_char2_merged_superD
  rw [hn]
  rw [show nt0179_char2_merged_superQ W = .some RatFunc.X 0 hQ from rfl]
  rw [WeierstrassCurve.Affine.Point.neg_some]
  change (RatFunc.num RatFunc.X).natDegree = 1
  change (RatFunc.num (algebraMap F[X] (RatFunc F) X)).natDegree = 1
  rw [RatFunc.num_algebraMap, Polynomial.natDegree_X]


/- 0:105 nt0179_char2_merged_superDoubleNumerator -/
private def nt0179_char2_merged_superDoubleNumerator (W : WeierstrassCurve F) : F[X] :=
  X ^ 4 + C (W.a₄ ^ 2)


/- 0:106 nt0179_char2_merged_superDoubleDenominator -/
private def nt0179_char2_merged_superDoubleDenominator (W : WeierstrassCurve F) : F[X] :=
  C (W.a₃ ^ 2)


/- 1:99 nt0179_char2_merged_superQ_y_ne_negY -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_superQ_y_ne_negY [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
  (0 : RatFunc F) ≠ (nt0179_char2_merged_superTwist W).toAffine.negY RatFunc.X 0 := by
  simp only [WeierstrassCurve.Affine.negY, nt0179_char2_merged_superTwist, zero_mul, zero_add,
    sub_eq_add_neg, CharTwo.neg_eq]
  intro hzero
  apply nt0179_char2_merged_super_a₃_ne_zero W
  apply RatFunc.C_injective
  simpa using hzero.symm




end

/- 1:100 nt0179_char2_merged_superX_doubleQ -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_superX_doubleQ [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
  (nt0179_char2_merged_superTwist W).toAffine.addX RatFunc.X RatFunc.X
    ((nt0179_char2_merged_superTwist W).toAffine.slope RatFunc.X RatFunc.X 0 0) =
    algebraMap F[X] (RatFunc F) (nt0179_char2_merged_superDoubleNumerator W) /
      algebraMap F[X] (RatFunc F) (nt0179_char2_merged_superDoubleDenominator W) := by
  rw [(nt0179_char2_merged_superTwist W).toAffine.slope_of_Y_ne rfl (nt0179_char2_merged_superQ_y_ne_negY W)]
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
    nt0179_char2_merged_superTwist, nt0179_char2_merged_superDoubleNumerator, nt0179_char2_merged_superDoubleDenominator, map_add,
    map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, zero_mul, zero_add,
    sub_eq_add_neg, CharTwo.neg_eq]
  have haC : RatFunc.C W.a₃ ≠ 0 := by
    intro hzero
    apply nt0179_char2_merged_super_a₃_ne_zero W
    apply RatFunc.C_injective
    simpa using hzero
  field_simp [haC]
  ring_nf
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero,
    Nat.cast_one, mul_zero, zero_add, add_zero]
  ring




end

/- 1:101 nt0179_char2_merged_superDoubleNumerator_natDegree -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_superDoubleNumerator_natDegree (W : WeierstrassCurve F) :
  (nt0179_char2_merged_superDoubleNumerator W).natDegree = 4 := by
  unfold nt0179_char2_merged_superDoubleNumerator
  compute_degree
  norm_num




end

/- 1:102 nt0179_char2_merged_superDoubleDenominator_ne_zero -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_superDoubleDenominator_ne_zero [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
  nt0179_char2_merged_superDoubleDenominator W ≠ 0 :=
Polynomial.C_ne_zero.mpr (pow_ne_zero 2 (nt0179_char2_merged_super_a₃_ne_zero W))




end

/- 1:103 nt0179_char2_merged_superDouble_coprime -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_superDouble_coprime [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
  IsCoprime (nt0179_char2_merged_superDoubleNumerator W) (nt0179_char2_merged_superDoubleDenominator W) := by
  have ha2 : W.a₃ ^ 2 ≠ 0 := pow_ne_zero 2 (nt0179_char2_merged_super_a₃_ne_zero W)
  refine ⟨0, C (W.a₃ ^ 2)⁻¹, ?_⟩
  simp only [zero_mul, zero_add, nt0179_char2_merged_superDoubleDenominator]
  rw [← C_mul, inv_mul_cancel₀ ha2, C_1]




end

/- 1:104 nt0179_char2_merged_super_num_natDegree_doubleQ -/
section
variable {F : Type u} [Field F]



private lemma nt0179_char2_merged_super_num_natDegree_doubleQ [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
  (RatFunc.num
    (algebraMap F[X] (RatFunc F) (nt0179_char2_merged_superDoubleNumerator W) /
      algebraMap F[X] (RatFunc F) (nt0179_char2_merged_superDoubleDenominator W))).natDegree = 4 := by
  rw [nt0179_char2_merged_num_natDegree_div_of_isCoprime _ _
    (by
      intro hzero
      have hdegree := nt0179_char2_merged_superDoubleNumerator_natDegree W
      rw [hzero] at hdegree
      norm_num at hdegree)
    (nt0179_char2_merged_superDoubleDenominator_ne_zero W) (nt0179_char2_merged_superDouble_coprime W)]
  exact nt0179_char2_merged_superDoubleNumerator_natDegree W







end

/- 0:107 nt0179_char2_merged_superD_eq_four_of_point_eq_two_Q -/
private lemma nt0179_char2_merged_superD_eq_four_of_point_eq_two_Q [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF]
    {n : ℤ} (hn : nt0179_char2_merged_superPoint W n = nt0179_char2_merged_superQ W + nt0179_char2_merged_superQ W) :
    nt0179_char2_merged_superD W n = 4 := by
  have hQ : (nt0179_char2_merged_superTwist W).toAffine.Nonsingular RatFunc.X 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (nt0179_char2_merged_superQ_equation W)
  unfold nt0179_char2_merged_superD
  rw [hn]
  rw [show nt0179_char2_merged_superQ W = .some RatFunc.X 0 hQ from rfl]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne (nt0179_char2_merged_superQ_y_ne_negY W)]
  change
    (RatFunc.num
      ((nt0179_char2_merged_superTwist W).toAffine.addX RatFunc.X RatFunc.X
        ((nt0179_char2_merged_superTwist W).toAffine.slope RatFunc.X RatFunc.X 0 0))).natDegree = 4
  rw [nt0179_char2_merged_superX_doubleQ W, nt0179_char2_merged_super_num_natDegree_doubleQ W]


/- 0:108 nt0179_char2_merged_superD_eq_four_of_point_eq_neg_two_Q -/
private lemma nt0179_char2_merged_superD_eq_four_of_point_eq_neg_two_Q [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF]
    {n : ℤ} (hn : nt0179_char2_merged_superPoint W n = -(nt0179_char2_merged_superQ W + nt0179_char2_merged_superQ W)) :
    nt0179_char2_merged_superD W n = 4 := by
  have hQ : (nt0179_char2_merged_superTwist W).toAffine.Nonsingular RatFunc.X 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (nt0179_char2_merged_superQ_equation W)
  unfold nt0179_char2_merged_superD
  rw [hn]
  rw [show nt0179_char2_merged_superQ W = .some RatFunc.X 0 hQ from rfl]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne (nt0179_char2_merged_superQ_y_ne_negY W)]
  rw [WeierstrassCurve.Affine.Point.neg_some]
  change
    (RatFunc.num
      ((nt0179_char2_merged_superTwist W).toAffine.addX RatFunc.X RatFunc.X
        ((nt0179_char2_merged_superTwist W).toAffine.slope RatFunc.X RatFunc.X 0 0))).natDegree = 4
  rw [nt0179_char2_merged_superX_doubleQ W, nt0179_char2_merged_super_num_natDegree_doubleQ W]


/- 0:109 nt0179_char2_merged_superD_recurrence -/
private lemma nt0179_char2_merged_superD_recurrence [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    ∀ n, nt0179_char2_merged_superD W (n - 1) + nt0179_char2_merged_superD W (n + 1) = 2 * nt0179_char2_merged_superD W n + 2 := by
  intro n
  cases hn : nt0179_char2_merged_superPoint W n with
  | zero =>
      have hplus := nt0179_char2_merged_superPoint_add_one W n
      have hminus := nt0179_char2_merged_superPoint_sub_one W n
      rw [hn] at hplus hminus
      have hplusQ : nt0179_char2_merged_superPoint W (n + 1) = nt0179_char2_merged_superQ W := by
        simpa only [← WeierstrassCurve.Affine.Point.zero_def, zero_add] using hplus
      have hminusQ : nt0179_char2_merged_superPoint W (n - 1) = -nt0179_char2_merged_superQ W := by
        simpa only [← WeierstrassCurve.Affine.Point.zero_def, zero_sub] using hminus
      have hdPlus := nt0179_char2_merged_superD_eq_one_of_point_eq_Q W hplusQ
      have hdMinus := nt0179_char2_merged_superD_eq_one_of_point_eq_neg_Q W hminusQ
      have hd : nt0179_char2_merged_superD W n = 0 := by simp [nt0179_char2_merged_superD, hn]
      omega
  | some x y hxy =>
      cases hminusPoint : nt0179_char2_merged_superPoint W (n - 1) with
      | zero =>
          have hsub := nt0179_char2_merged_superPoint_sub_one W n
          rw [hn, hminusPoint] at hsub
          have hnQ : nt0179_char2_merged_superPoint W n = nt0179_char2_merged_superQ W := by
            have hxyQ :
                (.some x y hxy : (nt0179_char2_merged_superTwist W).toAffine.Point) = nt0179_char2_merged_superQ W :=
              sub_eq_zero.mp hsub.symm
            exact hn.trans hxyQ
          have hplus := nt0179_char2_merged_superPoint_add_one W n
          rw [hnQ] at hplus
          have hd := nt0179_char2_merged_superD_eq_one_of_point_eq_Q W hnQ
          have hdPlus := nt0179_char2_merged_superD_eq_four_of_point_eq_two_Q W hplus
          have hdMinus : nt0179_char2_merged_superD W (n - 1) = 0 := by
            simp [nt0179_char2_merged_superD, hminusPoint]
          omega
      | some xMinus yMinus hMinus =>
          cases hplusPoint : nt0179_char2_merged_superPoint W (n + 1) with
          | zero =>
              have hadd := nt0179_char2_merged_superPoint_add_one W n
              rw [hn, hplusPoint] at hadd
              have hnNegQ : nt0179_char2_merged_superPoint W n = -nt0179_char2_merged_superQ W := by
                have htranslated := congrArg
                  (fun P : (nt0179_char2_merged_superTwist W).toAffine.Point ↦ P - nt0179_char2_merged_superQ W)
                  hadd.symm
                have hxyNegQ :
                    (.some x y hxy : (nt0179_char2_merged_superTwist W).toAffine.Point) =
                      -nt0179_char2_merged_superQ W := by
                  simpa only [← WeierstrassCurve.Affine.Point.zero_def,
                    zero_sub, add_sub_cancel_right] using htranslated
                exact hn.trans hxyNegQ
              have hminus := nt0179_char2_merged_superPoint_sub_one W n
              rw [hnNegQ] at hminus
              have hminusNegTwo :
                  nt0179_char2_merged_superPoint W (n - 1) = -(nt0179_char2_merged_superQ W + nt0179_char2_merged_superQ W) := by
                calc
                  nt0179_char2_merged_superPoint W (n - 1) = -nt0179_char2_merged_superQ W - nt0179_char2_merged_superQ W := hminus
                  _ = -(nt0179_char2_merged_superQ W + nt0179_char2_merged_superQ W) := by abel
              have hd := nt0179_char2_merged_superD_eq_one_of_point_eq_neg_Q W hnNegQ
              have hdMinus :=
                nt0179_char2_merged_superD_eq_four_of_point_eq_neg_two_Q W hminusNegTwo
              have hdPlus : nt0179_char2_merged_superD W (n + 1) = 0 := by
                simp [nt0179_char2_merged_superD, hplusPoint]
              omega
          | some xPlus yPlus hPlus =>
              have hplus := nt0179_char2_merged_superPoint_add_one W n
              have hminus := nt0179_char2_merged_superPoint_sub_one W n
              rw [hn, hplusPoint] at hplus
              rw [hn, hminusPoint] at hminus
              have hPNeQ :
                  (.some x y hxy : (nt0179_char2_merged_superTwist W).toAffine.Point) ≠ nt0179_char2_merged_superQ W := by
                intro heq
                rw [heq] at hminus
                simp at hminus
              have hPNeNegQ :
                  (.some x y hxy : (nt0179_char2_merged_superTwist W).toAffine.Point) ≠
                    -nt0179_char2_merged_superQ W := by
                intro heq
                rw [heq] at hplus
                simp at hplus
              have hQ : (nt0179_char2_merged_superTwist W).toAffine.Nonsingular RatFunc.X 0 :=
                WeierstrassCurve.Affine.equation_iff_nonsingular.mp
                  (nt0179_char2_merged_superQ_equation W)
              have hxQ : x ≠ RatFunc.X := by
                intro hx
                rcases (WeierstrassCurve.Affine.Point.X_eq_iff.mp hx) with
                  heq | heq
                · apply hPNeQ
                  rw [show nt0179_char2_merged_superQ W = .some RatFunc.X 0 hQ from rfl]
                  exact heq
                · apply hPNeNegQ
                  rw [show nt0179_char2_merged_superQ W = .some RatFunc.X 0 hQ from rfl]
                  exact heq
              have hdegree := nt0179_char2_merged_super_num_degree W hxy
              have hdegreeMinus := nt0179_char2_merged_super_num_degree W hMinus
              have hdegreePlus := nt0179_char2_merged_super_num_degree W hPlus
              have hgeneric := nt0179_char2_merged_super_generic_neighbor_degree_identity W hxQ
                hplus hminus hdegree hdegreeMinus hdegreePlus
              simpa [nt0179_char2_merged_superD, hn, hminusPoint, hplusPoint] using hgeneric


/- 0:110 nt0179_char2_merged_supersingular_degree_computation -/
private lemma nt0179_char2_merged_supersingular_degree_computation [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData
      (Nat.card F) (Nat.card W.toAffine.Point)) := by
  exact ⟨{
    d := nt0179_char2_merged_superD W
    zero := nt0179_char2_merged_superD_zero W
    negOne := nt0179_char2_merged_superD_neg_one W
    recurrence := nt0179_char2_merged_superD_recurrence W
    noAdjacentZeros := nt0179_char2_merged_superNoAdjacentZeros W }⟩



/- 0:111 manin_degree_data_of_isCharTwoNF -/
theorem manin_degree_data_of_isCharTwoNF [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoNF] :
    Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData
      (Nat.card F) (Nat.card W.toAffine.Point)) := by
  by_cases hF : Nat.card F = 2
  · exact manin_degree_data_of_card_eq_two (W := W) hF
  · by_cases hF' : Nat.card F = 4
    · exact manin_degree_data_of_card_eq_four (W := W) hF'
    · cases ‹W.IsCharTwoNF› with
      | of_j_ne_zero => exact nt0179_char2_merged_ordinary_degree_computation W
      | of_j_eq_zero => exact nt0179_char2_merged_supersingular_degree_computation W


/- 1:105 hasse_bound_of_isCharTwoNF -/
section
lemma hasse_bound_of_isCharTwoNF
  {F : Type u} [Field F] [Finite F] [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoNF] :

  (((Nat.card F : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)) ^ 2 ≤
    4 * (Nat.card F : ℤ)) :=

  (Classical.choice (manin_degree_data_of_isCharTwoNF W)).hasse_bound







end

/- 1:106 hasse_bound_of_isCharTwoJNeZeroNF -/
section
lemma hasse_bound_of_isCharTwoJNeZeroNF
  {F : Type u} [Field F] [Finite F] [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :

  (((Nat.card F : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)) ^ 2 ≤
    4 * (Nat.card F : ℤ)) := by

  let _ : W.IsCharTwoNF := .of_j_ne_zero
  exact hasse_bound_of_isCharTwoNF W







end

/- 1:107 hasse_bound_of_isCharTwoJEqZeroNF -/
section
lemma hasse_bound_of_isCharTwoJEqZeroNF
  {F : Type u} [Field F] [Finite F] [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :

  (((Nat.card F : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)) ^ 2 ≤
    4 * (Nat.card F : ℤ)) := by

  let _ : W.IsCharTwoNF := .of_j_eq_zero
  exact hasse_bound_of_isCharTwoNF W






end

/- 1:110 nt0179_char2_merged_manin_degree_data_of_isCharTwoNF_eq -/
section
private lemma nt0179_char2_merged_manin_degree_data_of_isCharTwoNF_eq
  {F : Type u} [Field F] [Finite F] [CharP F 2]
  (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoNF] :

  Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData
    (Nat.card F) (Nat.card W.toAffine.Point)) := by

  apply MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwistCharTwo.manin_degree_data_of_isCharTwoNF W





end

end
end MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwistCharTwo

/- ===== END adapted source: ../ManinTwistCharTwoMerged.lean ===== -/

namespace GTM106Arith_Ch5_P138a.GTM106.NumberTheoryBenchmark.Ch5

open scoped Classical
open WeierstrassCurve PowerSeries

/-- The integer squared form of Hasse's bound, before passage to real absolute values. -/
private lemma hasse_sq (F : Type*) [Field F] [Fintype F] (W : WeierstrassCurve F)
    [W.IsElliptic] :
    ((Nat.card F : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)) ^ 2 ≤
      4 * (Nat.card F : ℤ) := by
  classical
  by_cases hchar : ringChar F = 2
  · let _ : CharP F 2 := ringChar.of_eq hchar
    obtain ⟨C, hC⟩ := W.exists_variableChange_isCharTwoNF
    let _ : (C • W).IsCharTwoNF := hC
    have hbound := MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwistCharTwo.hasse_bound_of_isCharTwoNF (C • W)
    simpa only [WeierstrassCurve.VariableChange.natCard_point_eq (C := C) (W := W)] using hbound
  · let _ : Invertible (2 : F) := invertibleOfNonzero (Ring.two_ne_zero hchar)
    obtain ⟨C, hC⟩ := W.exists_variableChange_isCharNeTwoNF
    let _ : (C • W).IsCharNeTwoNF := hC
    have hbound := MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwist.hasse_bound_of_isCharNeTwoNF (C • W)
    simpa only [WeierstrassCurve.VariableChange.natCard_point_eq (C := C) (W := W)] using hbound

/-! ## V.1  Number of Rational Points -/

/-- **(V.1.1) Theorem (Hasse).** Let `E/𝔽_q` be an elliptic curve defined over a
finite field. Then
`|#E(𝔽_q) - q - 1| ≤ 2√q`. -/
theorem thm_1_1 (F : Type*) [Field F] [Fintype F] (W : WeierstrassCurve F)
    [W.IsElliptic] :
    |(Nat.card W.toAffine.Point : ℤ) - Fintype.card F - 1|
      ≤ 2 * Real.sqrt (Fintype.card F) := by
  have hsq := hasse_sq F W
  rw [Nat.card_eq_fintype_card] at hsq
  have hsq' : ((((Nat.card W.toAffine.Point : ℤ) - Fintype.card F - 1 : ℤ) : ℝ)) ^ 2 ≤
      4 * (Fintype.card F : ℝ) := by
    exact_mod_cast (show ((Nat.card W.toAffine.Point : ℤ) - Fintype.card F - 1) ^ 2 ≤
      4 * (Fintype.card F : ℤ) by nlinarith [hsq])
  have hsq_real : ((((Nat.card W.toAffine.Point : ℤ) - Fintype.card F - 1 : ℤ) : ℝ)) ^ 2 ≤
      (2 * Real.sqrt (Fintype.card F)) ^ 2 := by
    calc
      _ ≤ 4 * (Fintype.card F : ℝ) := hsq'
      _ = (2 * Real.sqrt (Fintype.card F)) ^ 2 := by
        nlinarith [Real.sq_sqrt (show 0 ≤ (Fintype.card F : ℝ) by positivity)]
  have habs := abs_le_of_sq_le_sq hsq_real (by positivity :
    0 ≤ 2 * Real.sqrt (Fintype.card F))
  simpa only [Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_one] using habs

#print axioms thm_1_1

end GTM106Arith_Ch5_P138a.GTM106.NumberTheoryBenchmark.Ch5
