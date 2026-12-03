/- @problem
id:          NT-9035
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 7.6.23
difficulty:  unrated
origin:      LeanANT@043bb01:LeanANT/AlgNTex_7_6_23.lean
status:      accepted
targets:     instance#1, algNTex_7_6_23
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/38 https://github.com/ahhwuhu/LeanANT/pull/141
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace NT9035ProofSupport

open QuadraticAlgebra

abbrev R := QuadraticAlgebra ℤ (-3) 1
abbrev F := QuadraticAlgebra ℚ (-3) 1

private instance : Fact (∀ r : ℚ, r ^ 2 ≠ -3 + 1 * r) :=
  ⟨fun r h => by nlinarith [sq_nonneg (r - 1 / 2)]⟩

/-- Coordinate inclusion of the ring of integers of `ℚ(√-11)` into its fraction field. -/
def toF : R →+* F where
  toFun z := ⟨z.re, z.im⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

@[simp] theorem toF_re (z : R) : (toF z).re = z.re := rfl
@[simp] theorem toF_im (z : R) : (toF z).im = z.im := rfl

theorem toF_injective : Function.Injective toF := by
  intro x y h
  ext
  · have hr := congrArg QuadraticAlgebra.re h
    change (x.re : ℚ) = y.re at hr
    exact_mod_cast hr
  · have hi := congrArg QuadraticAlgebra.im h
    change (x.im : ℚ) = y.im at hi
    exact_mod_cast hi

@[simp] theorem toF_eq_zero {z : R} : toF z = 0 ↔ z = 0 := by
  rw [← map_zero toF, toF_injective.eq_iff]

def N (z : R) : ℤ := QuadraticAlgebra.norm z

@[simp] theorem N_zero : N 0 = 0 := QuadraticAlgebra.norm_zero
@[simp] theorem N_one : N 1 = 1 := QuadraticAlgebra.norm_one
@[simp] theorem N_mul (x y : R) : N (x * y) = N x * N y := map_mul _ _ _

theorem N_def (z : R) : N z = z.re ^ 2 + z.re * z.im + 3 * z.im ^ 2 := by
  simp [N, QuadraticAlgebra.norm_def]
  ring

theorem N_nonneg (z : R) : 0 ≤ N z := by
  rw [N_def]
  nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]

theorem N_eq_zero_iff {z : R} : N z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    have h : (2 * z.re + z.im) ^ 2 + 11 * z.im ^ 2 = 0 := by
      rw [N_def] at hz
      nlinarith
    have him : z.im = 0 := by nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]
    have hre : z.re = 0 := by nlinarith [sq_nonneg z.re]
    exact QuadraticAlgebra.ext hre him
  · rintro rfl
    exact N_zero

theorem N_pos {z : R} (hz : z ≠ 0) : 0 < N z :=
  lt_of_le_of_ne (N_nonneg z) (Ne.symm (mt N_eq_zero_iff.mp hz))

theorem norm_toF (z : R) : (QuadraticAlgebra.norm (toF z) : ℚ) = N z := by
  simp [N, QuadraticAlgebra.norm_def]

/-- Round in the integral basis `1, (1+√-11)/2`, using the nearest offset row. -/
def nearest (z : F) : R :=
  let v := round z.im
  ⟨round (z.re + (z.im - v) / 2), v⟩

theorem norm_nearest_error_lt_one (z : F) :
    QuadraticAlgebra.norm (z - toF (nearest z)) < 1 := by
  let v : ℤ := round z.im
  let t : ℚ := z.im - v
  let s : ℚ := z.re + t / 2 - (round (z.re + t / 2) : ℚ)
  have ht : |t| ≤ (1 / 2 : ℚ) := by
    exact abs_sub_round z.im
  have hs : |s| ≤ (1 / 2 : ℚ) := by
    exact abs_sub_round (z.re + t / 2)
  have ht' := abs_le.mp ht
  have hs' := abs_le.mp hs
  have htsq : t ^ 2 ≤ (1 / 4 : ℚ) := by
    nlinarith [mul_nonneg (show 0 ≤ 1 / 2 - t by linarith)
      (show 0 ≤ 1 / 2 + t by linarith)]
  have hssq : s ^ 2 ≤ (1 / 4 : ℚ) := by
    nlinarith [mul_nonneg (show 0 ≤ 1 / 2 - s by linarith)
      (show 0 ≤ 1 / 2 + s by linarith)]
  have hid : QuadraticAlgebra.norm (z - toF (nearest z)) = s ^ 2 + 11 / 4 * t ^ 2 := by
    simp only [QuadraticAlgebra.norm_def, QuadraticAlgebra.re_sub,
      QuadraticAlgebra.im_sub, toF_re, toF_im]
    dsimp [nearest, v, t, s]
    ring
  rw [hid]
  nlinarith

instance : Div R := ⟨fun x y => nearest (toF x / toF y)⟩
instance : Mod R := ⟨fun x y => x - y * (x / y)⟩

theorem mod_def (x y : R) : x % y = x - y * (x / y) := rfl

theorem N_mod_lt (x : R) {y : R} (hy : y ≠ 0) : N (x % y) < N y := by
  have hyF : toF y ≠ 0 := by simpa using hy
  have hypos : (0 : ℚ) < QuadraticAlgebra.norm (toF y) := by
    rw [norm_toF]
    exact_mod_cast N_pos hy
  have hfactor : toF (x % y) = toF y * (toF x / toF y - toF (x / y)) := by
    rw [mod_def, map_sub, map_mul, mul_sub, mul_div_cancel₀ _ hyF]
  have hnorm : (N (x % y) : ℚ) = (N y : ℚ) *
      QuadraticAlgebra.norm (toF x / toF y - toF (x / y)) := by
    rw [← norm_toF, hfactor, map_mul, norm_toF]
  have hlt : (N (x % y) : ℚ) < N y := by
    rw [hnorm]
    rw [← norm_toF y]
    simpa only [mul_one] using
      mul_lt_mul_of_pos_left (norm_nearest_error_lt_one (toF x / toF y)) hypos
  exact_mod_cast hlt

theorem natAbs_N_mod_lt (x : R) {y : R} (hy : y ≠ 0) :
    (N (x % y)).natAbs < (N y).natAbs := by
  apply Int.ofNat_lt.mp
  simpa only [Int.natAbs_of_nonneg (N_nonneg _)] using N_mod_lt x hy

theorem natAbs_N_le_mul (x : R) {y : R} (hy : y ≠ 0) :
    (N x).natAbs ≤ (N (x * y)).natAbs := by
  have h_int : N x ≤ N (x * y) := by
    rw [N_mul]
    have := N_pos hy
    have hpos : 1 ≤ N y := by omega
    have hx := N_nonneg x
    nlinarith
  apply Int.ofNat_le.mp
  simpa only [Int.natAbs_of_nonneg (N_nonneg _)] using h_int

instance : EuclideanDomain R :=
  { (inferInstance : CommRing R), (inferInstance : Nontrivial R) with
    quotient := (· / ·)
    remainder := (· % ·)
    quotient_zero := by
      intro x
      change nearest (toF x / toF 0) = 0
      rw [map_zero, div_zero]
      simp [nearest]
      rfl
    quotient_mul_add_remainder_eq := fun x y => by simp [mod_def]
    r := _
    r_wellFounded := (measure (Int.natAbs ∘ N)).wf
    remainder_lt := natAbs_N_mod_lt
    mul_left_not_lt := fun x _ hy => not_lt_of_ge (natAbs_N_le_mul x hy) }

end NT9035ProofSupport

set_option backward.isDefEq.respectTransparency false
namespace NT9035Bridge
open QuadraticAlgebra
abbrev R := QuadraticAlgebra ℤ (-3) 1
abbrev F := QuadraticAlgebra ℚ (-3) 1
local instance : Algebra ℤ F := Ring.toIntAlgebra F
instance noRoot : Fact (∀ r : ℚ, r ^ 2 ≠ -3 + 1 * r) := ⟨by
  intro r h
  nlinarith [sq_nonneg (r - 1/2)]⟩
noncomputable instance : NumberField F where
  to_charZero := inferInstance
  to_finiteDimensional := by
    convert Module.Finite.of_basis (QuadraticAlgebra.basis (-3 : ℚ) 1) using 1
    subsingleton

def cast : R →+* F where
  toFun x := ⟨x.re, x.im⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

instance : Algebra R F := cast.toAlgebra
lemma cast_apply (x : R) : algebraMap R F x = ⟨x.re, x.im⟩ := rfl
instance : FaithfulSMul R F := (faithfulSMul_iff_algebraMap_injective R F).mpr (by
  intro x y h
  have h1 := congrArg QuadraticAlgebra.re h
  have h2 := congrArg QuadraticAlgebra.im h
  change (x.re : ℚ) = y.re at h1
  change (x.im : ℚ) = y.im at h2
  apply QuadraticAlgebra.ext
  · exact_mod_cast h1
  · exact_mod_cast h2)

instance : IsScalarTower ℤ R F := IsScalarTower.of_algebraMap_eq (by
  intro z
  change (z : F) = cast (z : R)
  ext <;> simp [cast])

instance : IsFractionRing R F := IsFractionRing.of_field R F (by
  intro z
  let d : ℤ := z.re.den * z.im.den
  let x : R := ⟨z.re.num * z.im.den, z.im.num * z.re.den⟩
  have hd : (d : ℚ) ≠ 0 := by dsimp [d]; positivity
  refine ⟨x, (d : R), ?_⟩
  have he : algebraMap R F (d : R) = algebraMap ℚ F (d : ℚ) := by
    ext <;> simp
  rw [he]
  apply (eq_div_iff (by simpa using hd)).mpr
  ext <;> simp [cast_apply, x, d]
  · rw [← mul_assoc, Rat.mul_den_eq_num]
  · rw [mul_left_comm, Rat.mul_den_eq_num, mul_comm]
  )

instance : IsDomain R := (FaithfulSMul.algebraMap_injective R F).isDomain (algebraMap R F)

theorem integers_pid [IsPrincipalIdealRing R] :
    IsPrincipalIdealRing (NumberField.RingOfIntegers F) := by
  letI : IsIntegralClosure R ℤ F := IsIntegralClosure.of_isIntegrallyClosed R ℤ F
  exact IsPrincipalIdealRing.of_surjective
    (IsIntegralClosure.equiv ℤ R F (NumberField.RingOfIntegers F)).toRingEquiv
    (IsIntegralClosure.equiv ℤ R F (NumberField.RingOfIntegers F)).surjective

open Polynomial
noncomputable abbrev f : ℚ[X] := X ^ 2 + 11
instance : Fact (Irreducible f) := ⟨by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have hd : f.natDegree = 2 := by
      rw [f, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by norm_num)]
      simp
    simp [hd]
  · intro x hx
    simp [f, Polynomial.IsRoot.def] at hx
    nlinarith [sq_nonneg x]⟩

lemma rat_map (q : ℚ) : algebraMap ℚ F q = ⟨q, 0⟩ := by
  have he : (inferInstance : Algebra ℚ F) =
      QuadraticAlgebra.instAlgebra := Subsingleton.elim _ _
  exact congrArg (fun a : Algebra ℚ F => @algebraMap ℚ F _ _ a q) he

noncomputable def fromRoot : AdjoinRoot f →ₐ[ℚ] F :=
  AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ F) ⟨-1, 2⟩ (by
    simp [f]
    ext <;> norm_num [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul])

lemma fromRoot_surjective : Function.Surjective fromRoot := by
  intro z
  refine ⟨algebraMap ℚ (AdjoinRoot f) (z.re + z.im / 2) +
    algebraMap ℚ (AdjoinRoot f) (z.im / 2) * AdjoinRoot.root f, ?_⟩
  simp only [map_add, map_mul, AlgHom.commutes]
  have hr : fromRoot (AdjoinRoot.root f) = ⟨-1, 2⟩ := by
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  rw [hr, rat_map, rat_map]
  ext <;> simp

noncomputable def rootEquiv : AdjoinRoot f ≃ₐ[ℚ] F :=
  AlgEquiv.ofBijective fromRoot ⟨fromRoot.injective, fromRoot_surjective⟩

theorem root_classNumber [IsPrincipalIdealRing R] :
    NumberField.classNumber (AdjoinRoot f) = 1 := by
  apply NumberField.classNumber_eq_one_iff.mpr
  letI : IsPrincipalIdealRing (integralClosure ℤ F) := integers_pid
  let eInt : F ≃ₐ[ℤ] AdjoinRoot f := AlgEquiv.ofRingEquiv
    (f := rootEquiv.symm.toRingEquiv) (by intro z; simp)
  let e := eInt.mapIntegralClosure
  exact IsPrincipalIdealRing.of_surjective e.toRingEquiv e.surjective
end NT9035Bridge

namespace AlgNTex_7_6_23

open NumberField Polynomial

/-- The minimal polynomial of $\sqrt{-11}$ we are studying in this problem. -/
noncomputable abbrev f : ℚ[X] := X ^ 2 + 11

/-- The polynomial f is irreducible. -/
instance : Fact (Irreducible f) where
  out := by
    change Irreducible NT9035Bridge.f
    exact Fact.out

/-- Show that $\mathbb{Q}(\sqrt{-11})$ has class number 1. -/
theorem algNTex_7_6_23 : classNumber (AdjoinRoot f) = 1 := by
  exact NT9035Bridge.root_classNumber

end AlgNTex_7_6_23
