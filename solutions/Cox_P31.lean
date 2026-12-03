/- @problem
id:          NT-0172
book:        Cox
source:      Cox, Primes of the Form x^2+ny^2, P31
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Cox_P31.lean
status:      in-review
targets:     statement_i, statement_ii, statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/182
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Cox_P31


/- ═══════════════ Shared shell: integral binary quadratic forms (Cox, Chapter 1 §2) ═══════════════ -/

namespace Cox_BQF

/- FIDELITY: Mathlib (as of this Lean/Mathlib version) has no theory of integral
binary quadratic forms up to SL₂(ℤ)-equivalence (no discriminant-D form classes,
reduction theory, or form class number); `QuadraticForm R M` is the general
module-valued notion and carries none of this API. The following shell carries
the genuine defining data of Cox §2: forms `ax² + bxy + cy²` with `a b c : ℤ`,
evaluation, discriminant, primitivity, positive definiteness, the substitution
action of `SL₂(ℤ)` (proper equivalence), (proper) representation, reduced forms,
the set of classes of primitive positive definite forms of discriminant `D`, the
class number `h(D)`, and the principal form. -/

/-- An integral binary quadratic form `f(x, y) = a·x² + b·xy + c·y²`. -/
structure BQF where
  /-- coefficient of `x²` -/
  a : ℤ
  /-- coefficient of `xy` -/
  b : ℤ
  /-- coefficient of `y²` -/
  c : ℤ

/-- Evaluation: `f(x, y) = a·x² + b·xy + c·y²`. -/
def BQF.eval (f : BQF) (x y : ℤ) : ℤ :=
  f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2

/-- The discriminant `D = b² - 4ac` of a binary quadratic form. -/
def BQF.disc (f : BQF) : ℤ :=
  f.b ^ 2 - 4 * f.a * f.c

/-- A form is primitive when its coefficients are coprime, `gcd(a, b, c) = 1`. -/
def BQF.IsPrimitive (f : BQF) : Prop :=
  Nat.gcd f.a.natAbs (Nat.gcd f.b.natAbs f.c.natAbs) = 1

/-- A form is positive definite when it takes positive values at every
`(x, y) ≠ (0, 0)` (equivalently, `a > 0` and `disc f < 0`). -/
def BQF.IsPosDef (f : BQF) : Prop :=
  ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → 0 < f.eval x y

/-- The substitution action of `SL₂(ℤ)`: for `M = (α β; γ δ)` with `det M = 1`,
`(f.transform M)(x, y) = f(αx + βy, γx + δy)`, written out coefficientwise. -/
def BQF.transform (f : BQF) (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) : BQF where
  a := f.eval (M.1 0 0) (M.1 1 0)
  b := 2 * f.a * (M.1 0 0) * (M.1 0 1) +
        f.b * ((M.1 0 0) * (M.1 1 1) + (M.1 0 1) * (M.1 1 0)) +
        2 * f.c * (M.1 1 0) * (M.1 1 1)
  c := f.eval (M.1 0 1) (M.1 1 1)

/-- `f` represents `m`: `f(x, y) = m` for some integers `x, y`. -/
def BQF.Represents (f : BQF) (m : ℤ) : Prop :=
  ∃ x y : ℤ, f.eval x y = m

/-- `f` properly represents `m`: `f(x, y) = m` for some coprime integers `x, y`
(`gcd(x, y) = 1`). -/
def BQF.ProperlyRepresents (f : BQF) (m : ℤ) : Prop :=
  ∃ x y : ℤ, IsCoprime x y ∧ f.eval x y = m

/-- A (primitive positive definite) form is reduced (Cox, Definition 2.7) when
`|b| ≤ a ≤ c`, and `b ≥ 0` if `|b| = a` or `a = c`. -/
def BQF.IsReduced (f : BQF) : Prop :=
  |f.b| ≤ f.a ∧ f.a ≤ f.c ∧ ((|f.b| = f.a ∨ f.a = f.c) → 0 ≤ f.b)

/-- The principal form of discriminant `D ≡ 0, 1 (mod 4)`:
`x² - (D/4)·y²` when `D ≡ 0 (mod 4)`, and `x² + xy + ((1-D)/4)·y²` when
`D ≡ 1 (mod 4)`; in both cases its discriminant is `D`. -/
def principalForm (D : ℤ) : BQF :=
  if D % 4 = 0 then ⟨1, 0, -(D / 4)⟩ else ⟨1, 1, (1 - D) / 4⟩

end Cox_BQF

/- ═══════════════ [P31] Lemma 2.24 — genus theory: values of forms in (ℤ/Dℤ)*, ker χ, cosets of H ═══════════════ -/

namespace Cox_P31

open Cox_BQF

/-- The values in `(ℤ/Dℤ)*` represented by the form `f`: the units of `ℤ/Dℤ`
which are the residue class of some integer `m` represented by `f` with
`gcd(m, D) = 1`. (We realize `ℤ/Dℤ` as `ZMod D.natAbs`, which for `D ≠ 0` is the
same ring.) -/
def repValues (D : ℤ) (f : BQF) : Set (ZMod D.natAbs)ˣ :=
  {u | ∃ m : ℤ, f.Represents m ∧ IsCoprime m D ∧
        ((m : ZMod D.natAbs) = (u : ZMod D.natAbs))}

/- FIDELITY (Cox, Lemma 2.24):
* `χ : (ℤ/Dℤ)* → {±1}`, `χ([m]) = (D/m)` (Jacobi symbol), is taken as a
  hypothesized monoid homomorphism into `ℤˣ ≃ {±1}`, pinned down uniquely by the
  requirement `hχ` that on the class of any positive odd `m` coprime to `D` its
  value is the Jacobi symbol `(D/m) = jacobiSym D m`. (That such a well-defined
  homomorphism exists is Cox's preceding discussion (Lemma 1.14), not part of
  Lemma 2.24 itself; every unit class mod `D` contains a positive odd
  representative, so `hχ` determines `χ` completely.)
* Per Cox's standing convention in §2, the "form of discriminant D" in part (b)
  is a primitive positive definite form (without primitivity the set of
  represented values in `(ℤ/Dℤ)*` can be empty and the coset claim fails). -/

/-- The defining property of `χ : (ℤ/Dℤ)* → {±1}`, `χ([m]) = (D/m)`: on the class
of any positive odd `m` coprime to `D` its value is the Jacobi symbol
`(D/m) = jacobiSym D m`. Every unit class mod `D` has such a representative, so
this pins `χ` down uniquely. -/
def IsJacobiChar (D : ℤ) (χ : (ZMod D.natAbs)ˣ →* ℤˣ) : Prop :=
  ∀ m : ℕ, Odd m → IsCoprime (m : ℤ) D →
    ∀ u : (ZMod D.natAbs)ˣ, (u : ZMod D.natAbs) = (m : ZMod D.natAbs) →
      (χ u : ℤ) = jacobiSym D m

/-- Multiplication in the quadratic order preserves its norm form. -/
private theorem normForm_mul (b c x y z w : ℤ) :
    (x ^ 2 + b * x * y + c * y ^ 2) *
      (z ^ 2 + b * z * w + c * w ^ 2) =
    (x * z - c * y * w) ^ 2 +
      b * (x * z - c * y * w) * (x * w + y * z + b * y * w) +
      c * (x * w + y * z + b * y * w) ^ 2 := by
  ring

/-- The unit class of one is represented by the principal form. -/
theorem one_mem_principal_repValues (D : ℤ) :
    (1 : (ZMod D.natAbs)ˣ) ∈ repValues D (principalForm D) := by
  refine ⟨1, ⟨1, 0, ?_⟩, ?_, by simp⟩
  · simp [BQF.eval, principalForm]; split_ifs <;> simp
  · exact isCoprime_one_left

/-- The principal form is closed under products of represented integers. -/
theorem principal_represents_mul (D m n : ℤ)
    (hm : (principalForm D).Represents m)
    (hn : (principalForm D).Represents n) :
    (principalForm D).Represents (m * n) := by
  rcases hm with ⟨x, y, rfl⟩
  rcases hn with ⟨z, w, rfl⟩
  unfold principalForm
  split_ifs with h
  · refine ⟨x * z + (D / 4) * y * w, x * w + y * z, ?_⟩
    simp only [BQF.eval]
    convert normForm_mul 0 (-(D / 4)) x y z w using 1 <;> ring
  · refine ⟨x * z - ((1 - D) / 4) * y * w,
        x * w + y * z + y * w, ?_⟩
    simp only [BQF.eval]
    convert normForm_mul 1 ((1 - D) / 4) x y z w using 1 <;> ring

/-- Product closure of represented principal values. -/
theorem principal_repValues_mul (D : ℤ) {u v : (ZMod D.natAbs)ˣ}
    (hu : u ∈ repValues D (principalForm D))
    (hv : v ∈ repValues D (principalForm D)) :
    u * v ∈ repValues D (principalForm D) := by
  rcases hu with ⟨m, hm, hmc, hmu⟩
  rcases hv with ⟨n, hn, hnc, hnu⟩
  refine ⟨m * n, principal_represents_mul D m n hm hn, ?_, ?_⟩
  · exact hmc.mul_left hnc
  · simpa only [Int.cast_mul, Units.val_mul] using congrArg₂ (· * ·) hmu hnu

/-- The principal norm form is unchanged by quadratic conjugation. -/
theorem principal_conjugate (D x y : ℤ) :
    (principalForm D).eval (x + (principalForm D).b * y) (-y) =
      (principalForm D).eval x y := by
  simp only [BQF.eval, principalForm]
  split_ifs <;> ring

/-- A multiplicatively closed set in a finite group is inverse closed. -/
private theorem inverse_closed_finite_group {G : Type*} [Group G] [Finite G]
    (S : Set G) (h1 : (1 : G) ∈ S)
    (hmul : ∀ ⦃a b : G⦄, a ∈ S → b ∈ S → a * b ∈ S)
    {u : G} (hu : u ∈ S) : u⁻¹ ∈ S := by
  have hpow : ∀ n : ℕ, u ^ n ∈ S := by
    intro n
    induction n with
    | zero => simpa using h1
    | succ n ih => simpa only [pow_succ] using hmul ih hu
  have hpow' := hpow (orderOf u - 1)
  have hfin : IsOfFinOrder u := isOfFinOrder_of_finite u
  have heq : u ^ (orderOf u - 1) = u⁻¹ := by
    apply mul_right_cancel (b := u)
    rw [← pow_succ, Nat.sub_add_cancel hfin.orderOf_pos, pow_orderOf_eq_one, inv_mul_cancel]
  rwa [heq] at hpow'

/-- Principal represented unit residues form a subgroup. -/
noncomputable def principalRepSubgroup (D : ℤ) : Subgroup (ZMod D.natAbs)ˣ where
  carrier := repValues D (principalForm D)
  one_mem' := one_mem_principal_repValues D
  mul_mem' := fun hu hv => principal_repValues_mul D hu hv
  inv_mem' := by
    intro u hu
    exact inverse_closed_finite_group (repValues D (principalForm D))
      (one_mem_principal_repValues D)
      (fun _ _ => principal_repValues_mul D) hu

/-- A group underlies the principal represented-value set. -/
theorem principalRepSubgroup_carrier (D : ℤ) :
    ((principalRepSubgroup D : Subgroup (ZMod D.natAbs)ˣ) : Set _) =
      repValues D (principalForm D) := rfl

/-- Every invertible residue has a coprime integer representative. -/
private theorem unit_has_coprime_int_rep (D : ℤ) (u : (ZMod D.natAbs)ˣ) :
    ∃ m : ℤ, IsCoprime m D ∧ (m : ZMod D.natAbs) = (u : ZMod D.natAbs) := by
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective (u : ZMod D.natAbs)
  refine ⟨m, ?_, hm⟩
  have hu : IsUnit (m : ZMod D.natAbs) := by rw [hm]; exact Units.isUnit u
  have hcop : IsCoprime (D.natAbs : ℤ) m :=
    (ZMod.coe_int_isUnit_iff_isCoprime m D.natAbs).mp hu
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  have h := Int.isCoprime_iff_gcd_eq_one.mp hcop
  simpa only [Int.gcd_def, Int.natAbs_natCast, Nat.gcd_comm] using h

/-- The principal form represents every square unit residue. -/
theorem principal_square_mem (D : ℤ) (u : (ZMod D.natAbs)ˣ) :
    u ^ 2 ∈ principalRepSubgroup D := by
  obtain ⟨m, hmc, hmu⟩ := unit_has_coprime_int_rep D u
  change u ^ 2 ∈ repValues D (principalForm D)
  refine ⟨m ^ 2, ⟨m, 0, ?_⟩, hmc.pow_left, ?_⟩
  · simp [BQF.eval, principalForm]; split_ifs <;> ring
  · simpa only [Int.cast_pow, Units.val_pow_eq_pow_val] using congrArg (· ^ 2) hmu

/-- Completing the square connects a form value with its discriminant. -/
theorem four_a_mul_eval (f : BQF) (x y : ℤ) :
    4 * f.a * f.eval x y =
      (2 * f.a * x + f.b * y) ^ 2 - f.disc * y ^ 2 := by
  simp only [BQF.eval, BQF.disc]
  ring

/-- The squared product of coefficients controls the discriminant. -/
theorem principal_four_eval (D x y : ℤ) :
    4 * (principalForm D).eval x y =
      (2 * x + (principalForm D).b * y) ^ 2 -
        (principalForm D).disc * y ^ 2 := by
  have h := four_a_mul_eval (principalForm D) x y
  have ha : (principalForm D).a = 1 := by
    simp [principalForm]; split_ifs <;> rfl
  simpa [ha] using h

/-- The principal form has the intended discriminant. -/
theorem principal_disc (D : ℤ) (hD4 : D % 4 = 0 ∨ D % 4 = 1) :
    (principalForm D).disc = D := by
  rcases hD4 with h | h
  · simp [principalForm, h, BQF.disc]
    omega
  · have hne : D % 4 ≠ 0 := by omega
    simp [principalForm, hne, BQF.disc]
    omega

/-- The principal form is primitive for every integer parameter. -/
theorem principal_primitive (D : ℤ) : (principalForm D).IsPrimitive := by
  simp [BQF.IsPrimitive, principalForm]
  split_ifs <;> simp

/-- Two is a unit modulo an odd discriminant. -/
private theorem two_isUnit_of_odd_natAbs (D : ℤ) (hodd : Odd D.natAbs) :
    IsUnit (2 : ZMod D.natAbs) := by
  exact (ZMod.isUnit_iff_coprime 2 D.natAbs).2 hodd.coprime_two_left

/-- Four times a principal norm is square modulo an odd discriminant. -/
theorem principal_four_square_mod (D x y : ℤ) (hD4 : D % 4 = 1) :
    (4 * (principalForm D).eval x y : ZMod D.natAbs) =
      ((2 * x + (principalForm D).b * y : ℤ) : ZMod D.natAbs) ^ 2 := by
  have hfour := principal_four_eval D x y
  rw [principal_disc D (Or.inr hD4)] at hfour
  have h := congrArg (fun n : ℤ => (n : ZMod D.natAbs)) hfour
  have hDzero : (D : ZMod D.natAbs) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd D D.natAbs).2
    rw [Int.natCast_natAbs]
    exact abs_dvd_self D
  simpa [Int.cast_sub, Int.cast_mul, Int.cast_pow,
    hDzero] using h

/-- Lifting equality of unit residues after multiplying by a square. -/
private theorem unit_square_cancel {R : Type*} [CommRing R]
    (u v w : Rˣ) (h : u * w ^ 2 = v ^ 2) :
    u = (v * w⁻¹) ^ 2 := by
  calc
    u = v ^ 2 * (w ^ 2)⁻¹ := by
      apply (eq_mul_inv_iff_mul_eq).2
      simpa [mul_comm] using h
    _ = (v * w⁻¹) ^ 2 := by simp [mul_pow]

/-- A product square in the residue ring lifts to a square of units. -/
private theorem unit_square_from_ring_square (D : ℤ)
    (u v w : (ZMod D.natAbs)ˣ)
    (h : (u : ZMod D.natAbs) * (w : ZMod D.natAbs) ^ 2 =
      (v : ZMod D.natAbs) ^ 2) :
    u = (v * w⁻¹) ^ 2 := by
  apply unit_square_cancel u v w
  apply Units.ext
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val] using h

/-- Odd-discriminant principal values are exactly unit squares. -/
private theorem principal_mem_square_of_one_mod_four (D : ℤ)
    (hD4 : D % 4 = 1) {u : (ZMod D.natAbs)ˣ}
    (hu : u ∈ repValues D (principalForm D)) :
    ∃ v : (ZMod D.natAbs)ˣ, u = v ^ 2 := by
  rcases hu with ⟨m, ⟨x, y, rfl⟩, hmc, hmu⟩
  have hoddD : Odd D := by
    rw [Int.odd_iff]
    omega
  have h2unit : IsUnit (2 : ZMod D.natAbs) :=
    two_isUnit_of_odd_natAbs D hoddD.natAbs
  let t : ZMod D.natAbs := (2 * x + (principalForm D).b * y : ℤ)
  have hsquare : (4 : ZMod D.natAbs) * (u : ZMod D.natAbs) = t ^ 2 := by
    have h := principal_four_square_mod D x y hD4
    rw [hmu] at h
    simpa [t] using h
  have htunit : IsUnit t := by
    apply (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    rw [← hsquare]
    have h4unit : IsUnit (4 : ZMod D.natAbs) := by
      convert h2unit.pow 2 using 1 <;> norm_num
    exact h4unit.mul (Units.isUnit u)
  let v : (ZMod D.natAbs)ˣ := htunit.unit * h2unit.unit⁻¹
  refine ⟨v, ?_⟩
  apply unit_square_from_ring_square D u htunit.unit h2unit.unit
  simpa [htunit.unit_spec, h2unit.unit_spec, pow_two, mul_comm, show (2 : ZMod D.natAbs) * 2 = 4 by norm_num] using hsquare

/-- Unit squares are killed by every character into integer units. -/
private theorem char_square_eq_one {G : Type*} [Group G]
    (χ : G →* ℤˣ) (u : G) : χ (u ^ 2) = 1 := by
  rw [map_pow]
  exact Int.units_sq _

/-- For odd discriminant, the principal-value subgroup lies in any such character kernel. -/
private theorem principal_le_ker_of_one_mod_four (D : ℤ)
    (hD4 : D % 4 = 1) (χ : (ZMod D.natAbs)ˣ →* ℤˣ) :
    principalRepSubgroup D ≤ χ.ker := by
  intro u hu
  obtain ⟨v, hv⟩ := principal_mem_square_of_one_mod_four D hD4 hu
  change χ u = 1
  rw [hv]
  exact char_square_eq_one χ v

/-- In the even-discriminant branch the principal norm has diagonal form. -/
theorem principal_eval_zero_mod_four (D x y : ℤ) (hD4 : D % 4 = 0) :
    (principalForm D).eval x y = x ^ 2 - (D / 4) * y ^ 2 := by
  simp [BQF.eval, principalForm, hD4]
  ring

/-! Reused and inlined from coordinator scratch `NT0172PrimitiveNormJacobi.lean`. -/
private theorem jacobi_eq_one_of_primitive_norm_divisibility
    (D x y : ℤ) (m : ℕ)
    (hxy : IsCoprime x y) (hDm : Int.gcd D (m : ℤ) = 1)
    (hdiv : (m : ℤ) ∣ x ^ 2 - D * y ^ 2) :
    jacobiSym D m = 1 := by
  rcases jacobiSym.eq_one_or_neg_one hDm with h | h
  · exact h
  · obtain ⟨p, hp, hpm, hbad⟩ :=
      jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one h
    letI : Fact p.Prime := ⟨hp⟩
    have hpdiv : (p : ℤ) ∣ x ^ 2 - D * y ^ 2 :=
      (Int.natCast_dvd_natCast.mpr hpm).trans hdiv
    obtain ⟨hpx, hpy⟩ := jacobiSym.prime_dvd_of_eq_neg_one hbad hpdiv
    obtain ⟨a, b, hab⟩ := hxy
    have hpone : (p : ℤ) ∣ 1 := by
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right hpx a) (dvd_mul_of_dvd_right hpy b)
    exact False.elim (hp.not_dvd_one (Int.natCast_dvd_natCast.mp hpone))


/-! Reused and inlined from coordinator scratch `NT0172GeneralNormJacobi.lean`. -/
/-- A positive (not necessarily primitive) quadratic norm coprime to its parameter
has Jacobi symbol one. -/
private theorem jacobi_eq_one_of_norm (d x y : ℤ)
    (hm : 0 < x^2-d*y^2) (hcop : IsCoprime d (x^2-d*y^2)) :
    jacobiSym d (x^2-d*y^2).natAbs = 1 := by
  have hg : 0 < Int.gcd x y := by
    by_contra hn
    have hz : Int.gcd x y = 0 := by omega
    rcases Int.gcd_eq_zero_iff.mp hz with ⟨rfl,rfl⟩
    norm_num at hm
  obtain ⟨g,u,v,hgpos,huv,hx,hy⟩ := Int.exists_gcd_one' hg
  have hid : x^2-d*y^2 = (u^2-d*v^2)*(g:ℤ)^2 := by
    rw [hx,hy]
    ring
  have hcp : IsCoprime d (u^2-d*v^2) := by
    rw [hid] at hcop
    exact hcop.of_mul_right_left
  have hcg : IsCoprime d (g:ℤ) := by
    rw [hid] at hcop
    have h := hcop.of_mul_right_right
    rw [pow_two] at h
    exact h.of_mul_right_left
  have hgn : Int.gcd d (g:ℤ) = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcg
  have hun : Int.gcd d ((u^2-d*v^2).natAbs : ℤ) = 1 := by
    simpa only [Int.gcd_def, Int.natAbs_natCast] using Int.isCoprime_iff_gcd_eq_one.mp hcp
  have hprimitive := jacobi_eq_one_of_primitive_norm_divisibility d u v
    (u^2-d*v^2).natAbs (Int.isCoprime_iff_gcd_eq_one.mpr huv) hun
    (by exact Int.natAbs_dvd.mpr (dvd_refl _))
  have hupos : 0 < u^2-d*v^2 := by
    have hs : 0 < (g:ℤ)^2 := sq_pos_of_pos (by exact_mod_cast hgpos)
    rw [hid] at hm
    exact (mul_pos_iff_of_pos_right hs).mp hm
  rw [hid, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
    jacobiSym.mul_right' d (Int.natAbs_ne_zero.mpr (ne_of_gt hupos))
      (pow_ne_zero _ (ne_of_gt hgpos)), jacobiSym.pow_right,
    jacobiSym.sq_one hgn, hprimitive]
  norm_num

/-- For any integral form with leading coefficient prime to its discriminant,
the discriminant has Jacobi symbol one modulo that leading coefficient. -/
private theorem jacobi_leading_eq_one (a b c D : ℤ)
    (hdisc : b^2 - 4*a*c = D) (ha : IsCoprime a D) :
    jacobiSym D a.natAbs = 1 := by
  apply jacobi_eq_one_of_primitive_norm_divisibility D b 1 a.natAbs
    isCoprime_one_right
  · simpa only [Int.gcd_def, Int.natAbs_natCast, Nat.gcd_comm] using
      Int.isCoprime_iff_gcd_eq_one.mp ha
  · apply Int.natAbs_dvd.mpr
    have heq : b^2 - D*1^2 = a*(4*c) := by nlinarith only [hdisc]
    rw [heq]
    exact dvd_mul_right _ _

/-- The even-discriminant principal norm has the required Jacobi value. -/
private theorem jacobi_even_principal_eq_one (D x y : ℤ) (hD : D % 4 = 0)
    (hpos : 0 < x^2 - (D/4)*y^2)
    (hcop : IsCoprime (x^2-(D/4)*y^2) D)
    (hodd : Odd (x^2-(D/4)*y^2).natAbs) :
    jacobiSym D (x^2-(D/4)*y^2).natAbs = 1 := by
  have hdiv : D/4 ∣ D := by
    refine ⟨4, ?_⟩
    have hd : 4 ∣ D := Int.dvd_of_emod_eq_zero hD
    exact (Int.ediv_mul_cancel hd).symm
  have hdcp : IsCoprime (D/4) (x^2-(D/4)*y^2) :=
    hcop.symm.of_isCoprime_of_dvd_left hdiv
  rw [← jacobiSym.div_four_left hD (Nat.odd_iff.mp hodd)]
  exact jacobi_eq_one_of_norm (D/4) x y hpos hdcp


/-! Reused and inlined from coordinator scratch `NT0172FormNormIdentity.lean`. -/
private theorem leading_mul_form_eq_norm
    (a b c b0 c0 t : ℤ)
    (hb : b = 2 * t + b0) (hac : a * c = t ^ 2 + b0 * t + c0)
    (x y : ℤ) :
    a * (a * x ^ 2 + b * x * y + c * y ^ 2) =
      (a * x + t * y) ^ 2 + b0 * (a * x + t * y) * y + c0 * y ^ 2 := by
  rw [hb]
  nlinarith only [hac]

/-- A unit leading coefficient makes the shear onto in the residue ring. -/
private theorem norm_shear_surjective {R : Type*} [CommRing R] (a : Rˣ) (t : R) :
    Function.Surjective (fun xy : R × R =>
      ((a : R) * xy.1 + t * xy.2, xy.2)) := by
  rintro ⟨z,w⟩
  refine ⟨(((a⁻¹ : Rˣ) : R) * (z - t * w), w), ?_⟩
  simp [← mul_assoc]


/-- A form and principal form with equal discriminant have matching middle parity. -/
private theorem middle_parity_eq (D : ℤ) (hD4 : D % 4 = 0 ∨ D % 4 = 1)
    (f : BQF) (hfD : f.disc = D) :
    f.b % 2 = (principalForm D).b % 2 := by
  have hdisc : f.b ^ 2 - 4 * f.a * f.c = D := hfD
  have hrange := Int.emod_nonneg f.b (by norm_num : (2 : ℤ) ≠ 0)
  have hlt := Int.emod_lt_of_pos f.b (by norm_num : (0 : ℤ) < 2)
  have hb0 : f.b % 2 = 0 ∨ f.b % 2 = 1 := by omega
  rcases hb0 with hb0 | hb1
  · have hD0 : D % 4 = 0 := by
      have hb_even : 2 ∣ f.b := Int.dvd_of_emod_eq_zero hb0
      rcases hb_even with ⟨k, hk⟩
      rw [hk] at hdisc
      have heq : D = 4 * (k ^ 2 - f.a * f.c) := by nlinarith [hdisc]
      omega
    simp [principalForm, hD0, hb0]
  · have hD1 : D % 4 = 1 := by
      have hbodd : f.b = 2 * (f.b / 2) + 1 := by omega
      rw [hbodd] at hdisc
      have heq : D = 4 * ((f.b / 2) ^ 2 + (f.b / 2) - f.a * f.c) + 1 := by
        nlinarith [hdisc]
      omega
    have hne : D % 4 ≠ 0 := by omega
    simp [principalForm, hne, hb1]

/-- The parity agreement yields an integral shear parameter. -/
private theorem exists_shear_param (D : ℤ) (hD4 : D % 4 = 0 ∨ D % 4 = 1)
    (f : BQF) (hfD : f.disc = D) :
    ∃ t : ℤ, f.b = 2 * t + (principalForm D).b := by
  have hp := middle_parity_eq D hD4 f hfD
  refine ⟨(f.b - (principalForm D).b) / 2, ?_⟩
  omega

/-- The discriminant equality supplies the quadratic norm coefficient identity. -/
private theorem shear_coeff_identity (D : ℤ) (hD4 : D % 4 = 0 ∨ D % 4 = 1)
    (f : BQF) (hfD : f.disc = D) (t : ℤ)
    (hb : f.b = 2 * t + (principalForm D).b) :
    f.a * f.c = t ^ 2 + (principalForm D).b * t + (principalForm D).c := by
  have ha0 : (principalForm D).a = 1 := by simp [principalForm]; split_ifs <;> rfl
  have hfp := principal_disc D hD4
  have hfd := hfD
  simp only [BQF.disc] at hfp hfd
  rw [ha0] at hfp
  rw [hb] at hfd
  nlinarith [hfp, hfd]

/-- The leading coefficient times a form value is a principal norm. -/
private theorem leading_mul_eval_eq_principal (D : ℤ)
    (hD4 : D % 4 = 0 ∨ D % 4 = 1)
    (f : BQF) (hfD : f.disc = D) (x y : ℤ) :
    ∃ t : ℤ, f.a * f.eval x y =
      (principalForm D).eval (f.a * x + t * y) y := by
  obtain ⟨t, ht⟩ := exists_shear_param D hD4 f hfD
  refine ⟨t, ?_⟩
  have hc := shear_coeff_identity D hD4 f hfD t ht
  have h := leading_mul_form_eq_norm f.a f.b f.c
    (principalForm D).b (principalForm D).c t ht hc x y
  have ha0 : (principalForm D).a = 1 := by simp [principalForm]; split_ifs <;> rfl
  simpa only [BQF.eval, ha0, one_mul] using h

/-- An integer prime to D determines a unit residue. -/
private theorem integer_unit_of_coprime (D a : ℤ) (ha : IsCoprime a D) :
    IsUnit (a : ZMod D.natAbs) := by
  apply (ZMod.coe_int_isUnit_iff_isCoprime a D.natAbs).2
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  have h := Int.isCoprime_iff_gcd_eq_one.mp ha
  simpa only [Int.gcd_def, Int.natAbs_natCast, Nat.gcd_comm] using h

/-- Scaling a represented value by a coprime leading coefficient gives a
principal represented value. -/
private theorem leading_mul_repValue_mem_principal (D : ℤ)
    (hD4 : D % 4 = 0 ∨ D % 4 = 1)
    (f : BQF) (hfD : f.disc = D) (ha : IsCoprime f.a D)
    (u : (ZMod D.natAbs)ˣ) (hu : u ∈ repValues D f) :
    (integer_unit_of_coprime D f.a ha).unit * u ∈
      repValues D (principalForm D) := by
  rcases hu with ⟨m, ⟨x, y, hxy⟩, hmc, hmu⟩
  obtain ⟨t, ht⟩ := leading_mul_eval_eq_principal D hD4 f hfD x y
  refine ⟨f.a * m, ⟨f.a * x + t * y, y, ?_⟩, ha.mul_left hmc, ?_⟩
  · simpa [hxy] using ht.symm
  · rw [Int.cast_mul, hmu]
    simp

private theorem coprime_of_integer_unit (D m : ℤ)
    (hm : IsUnit (m : ZMod D.natAbs)) : IsCoprime m D := by
  have h := (ZMod.coe_int_isUnit_iff_isCoprime m D.natAbs).mp hm
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  have hg := Int.isCoprime_iff_gcd_eq_one.mp h
  simpa only [Int.gcd_def, Int.natAbs_natCast, Nat.gcd_comm] using hg

/-- Principal represented unit residues can be pulled back through a coprime
leading coefficient and the shear. -/
private theorem leading_mul_repValue_mem_principal_converse (D : ℤ)
    (hD4 : D % 4 = 0 ∨ D % 4 = 1)
    (f : BQF) (hfD : f.disc = D) (ha : IsCoprime f.a D)
    (u : (ZMod D.natAbs)ˣ)
    (hu : (integer_unit_of_coprime D f.a ha).unit * u ∈
      repValues D (principalForm D)) :
    u ∈ repValues D f := by
  let a : (ZMod D.natAbs)ˣ := (integer_unit_of_coprime D f.a ha).unit
  rcases hu with ⟨n, ⟨z, w, hzw⟩, hnc, hnu⟩
  obtain ⟨t, ht⟩ := exists_shear_param D hD4 f hfD
  obtain ⟨⟨X, Y⟩, hXY⟩ :=
    norm_shear_surjective a (t : ZMod D.natAbs)
      ((z : ZMod D.natAbs), (w : ZMod D.natAbs))
  obtain ⟨x, hx⟩ := ZMod.intCast_surjective X
  obtain ⟨y, hy⟩ := ZMod.intCast_surjective Y
  subst X Y
  have hs : ((f.a * x + t * y : ℤ) : ZMod D.natAbs) =
      (z : ZMod D.natAbs) := by
    have h := congrArg Prod.fst hXY
    simpa [a, Int.cast_add, Int.cast_mul] using h
  have hw : (y : ZMod D.natAbs) = (w : ZMod D.natAbs) := by
    exact congrArg Prod.snd hXY
  let m := f.eval x y
  have hmval : (a : ZMod D.natAbs) * (m : ZMod D.natAbs) =
      (n : ZMod D.natAbs) := by
    have hc := shear_coeff_identity D hD4 f hfD t ht
    have hid := leading_mul_form_eq_norm f.a f.b f.c
      (principalForm D).b (principalForm D).c t ht hc x y
    have ha0 : (principalForm D).a = 1 := by simp [principalForm]; split_ifs <;> rfl
    have hid' : f.a * m =
        (principalForm D).eval (f.a*x+t*y) y := by
      simpa only [BQF.eval, ha0, one_mul, m] using hid
    have hpoly : ((principalForm D).eval (f.a*x+t*y) y : ZMod D.natAbs) =
        ((principalForm D).eval z w : ZMod D.natAbs) := by
      simp only [BQF.eval, Int.cast_add, Int.cast_mul, Int.cast_pow] at *
      rw [show (↑f.a * ↑x + ↑t * ↑y : ZMod D.natAbs) = ↑z by simpa using hs, hw]
    have hcast := congrArg (fun k : ℤ => (k : ZMod D.natAbs)) hid'
    simpa only [a, Int.cast_mul, ← hzw, ← hpoly] using hcast
  have hmunit : IsUnit (m : ZMod D.natAbs) := by
    have hnunit := integer_unit_of_coprime D n hnc
    have hh : IsUnit ((a : ZMod D.natAbs) * (m : ZMod D.natAbs)) := by
      rw [hmval]
      exact hnunit
    exact (Units.isUnit_units_mul a (m : ZMod D.natAbs)).mp hh
  refine ⟨m, ⟨x, y, rfl⟩, coprime_of_integer_unit D m hmunit, ?_⟩
  have hunit : a * (integer_unit_of_coprime D m (coprime_of_integer_unit D m hmunit)).unit =
      a * u := by
    apply Units.ext
    simpa only [Units.val_mul, a, (integer_unit_of_coprime D m
      (coprime_of_integer_unit D m hmunit)).unit_spec] using hmval.trans hnu
  have heq := mul_left_cancel hunit
  have hval := congrArg (fun v : (ZMod D.natAbs)ˣ => (v : ZMod D.natAbs)) heq
  simpa only [(integer_unit_of_coprime D m
    (coprime_of_integer_unit D m hmunit)).unit_spec] using hval

/-! Reused and inlined from coordinator scratch `NT0172CosetFromNorm.lean`. -/
section CosetFromNorm
variable {G : Type*} [CommGroup G]
private theorem coset_eq_of_scaled_membership
    (H : Subgroup G) (S : Set G) (a : G) (hsq : a ^ 2 ∈ H)
    (hmem : ∀ u : G, u ∈ S ↔ a * u ∈ H) :
    S = (fun h => a * h) '' (H : Set G) := by
  ext u
  constructor
  · intro hu
    refine ⟨a⁻¹ * u, ?_, by simp⟩
    have h := H.mul_mem (H.inv_mem hsq) ((hmem u).mp hu)
    convert h using 1 <;> group
  · rintro ⟨h, hh, rfl⟩
    apply (hmem _).mpr
    simpa [pow_two, mul_assoc] using H.mul_mem hsq hh
end CosetFromNorm

/-- The coset theorem for a form whose leading coefficient is prime to the
discriminant. -/
private theorem coset_of_coprime_leading (D : ℤ)
    (hD4 : D % 4 = 0 ∨ D % 4 = 1)
    (χ : (ZMod D.natAbs)ˣ →* ℤˣ)
    (H : Subgroup (ZMod D.natAbs)ˣ)
    (hH : (H : Set (ZMod D.natAbs)ˣ) =
      repValues D (principalForm D))
    (f : BQF) (hfD : f.disc = D) (ha : IsCoprime f.a D)
    (hχa : χ ((integer_unit_of_coprime D f.a ha).unit) = 1) :
    ∃ u₀ ∈ χ.ker,
      repValues D f = (fun h => u₀ * h) '' (H : Set (ZMod D.natAbs)ˣ) := by
  let a : (ZMod D.natAbs)ˣ := (integer_unit_of_coprime D f.a ha).unit
  refine ⟨a, hχa, ?_⟩
  apply coset_eq_of_scaled_membership H (repValues D f) a
  · change a ^ 2 ∈ (H : Set _)
    rw [hH]
    exact principal_square_mem D a
  · intro u
    change u ∈ repValues D f ↔ a * u ∈ (H : Set _)
    rw [hH]
    exact ⟨leading_mul_repValue_mem_principal D hD4 f hfD ha u,
      leading_mul_repValue_mem_principal_converse D hD4 f hfD ha u⟩

/-! Reused and inlined from coordinator scratch `NT0172PrimitiveCRT.lean`. -/
private theorem local_nondiv (a b c : ℤ)
    (hprim : Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) = 1)
    (p : ℕ) (hp : p.Prime) :
    ∃ x y : ℕ, ¬ (p : ℤ) ∣ a * (x : ℤ)^2 + b * x * y + c * (y : ℤ)^2 := by
  have hb : (p : ℤ) ∣ a → (p : ℤ) ∣ c → ¬ (p : ℤ) ∣ b := by
    intro ha hc hb
    have ha' : p ∣ a.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr ha)
    have hb' : p ∣ b.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hb)
    have hc' : p ∣ c.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hc)
    have hd := Nat.dvd_gcd ha' (Nat.dvd_gcd hb' hc')
    rw [hprim] at hd
    exact hp.not_dvd_one hd
  by_cases ha : (p : ℤ) ∣ a
  · by_cases hc : (p : ℤ) ∣ c
    · refine ⟨1, 1, ?_⟩
      simp only [Nat.cast_one, one_pow, mul_one]
      intro h
      apply hb ha hc
      have hd := dvd_sub (dvd_sub h hc) ha
      convert hd using 1 <;> ring
    · exact ⟨0, 1, by simpa using hc⟩
  · exact ⟨1, 0, by simpa using ha⟩

private theorem exists_coprime_value (a b c D : ℤ) (hD : D ≠ 0)
    (hprim : Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) = 1) :
    ∃ x y : ℤ, IsCoprime (a*x^2 + b*x*y + c*y^2) D := by
  classical
  have hlocal : ∀ p : ℕ, ∃ x y : ℕ, p.Prime →
      ¬ (p : ℤ) ∣ a*(x:ℤ)^2 + b*x*y + c*(y:ℤ)^2 := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨x, y, h⟩ := local_nondiv a b c hprim p hp
      exact ⟨x, y, fun _ => h⟩
    · exact ⟨0, 0, fun h => (hp h).elim⟩
  choose u v huv using hlocal
  let t := D.natAbs.primeFactors
  have hprime : ∀ p ∈ t, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hn : ∀ p ∈ t, p ≠ 0 := fun p hp => (hprime p hp).ne_zero
  have hcop : Set.Pairwise (t : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq
  let x := Nat.chineseRemainderOfFinset u id t hn hcop
  let y := Nat.chineseRemainderOfFinset v id t hn hcop
  refine ⟨(x.val : ℤ), (y.val : ℤ), Int.isCoprime_iff_nat_coprime.mpr ?_⟩
  by_contra hc
  obtain ⟨p, hp, hpf, hpD⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hpt : p ∈ t := Nat.mem_primeFactors.mpr ⟨hp, hpD, Int.natAbs_ne_zero.mpr hD⟩
  have hx : (x.val : ZMod p) = (u p : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (x.property p hpt)
  have hy : (y.val : ZMod p) = (v p : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (y.property p hpt)
  have hf : (p : ℤ) ∣ a*(x.val:ℤ)^2 + b*x.val*y.val + c*(y.val:ℤ)^2 :=
    Int.natCast_dvd.mpr hpf
  have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hf
  push_cast at hzero
  rw [hx, hy] at hzero
  apply huv p hp
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  simpa using hzero


/-- Removing the common coordinate factor preserves coprimality of a homogeneous value. -/
private theorem coprime_primitive_pair (a b c D x y : ℤ)
    (hD : ¬ IsUnit D)
    (h : IsCoprime (a*x^2 + b*x*y + c*y^2) D) :
    ∃ u v : ℤ, IsCoprime u v ∧ IsCoprime (a*u^2 + b*u*v + c*v^2) D := by
  have hg : 0 < Int.gcd x y := by
    by_contra hn
    have hz : Int.gcd x y = 0 := by omega
    have hxy := Int.gcd_eq_zero_iff.mp hz
    rcases hxy with ⟨rfl, rfl⟩
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at h
    exact hD (isCoprime_zero_left.mp h)
  obtain ⟨g, u, v, hgpos, huv, hx, hy⟩ := Int.exists_gcd_one' hg
  refine ⟨u, v, Int.isCoprime_iff_gcd_eq_one.mpr huv, ?_⟩
  have hfactor : a*x^2 + b*x*y + c*y^2 =
      (a*u^2 + b*u*v + c*v^2) * (g : ℤ)^2 := by
    rw [hx, hy]
    ring
  rw [hfactor] at h
  exact h.of_mul_left_left

/-- A primitive form has a properly represented value coprime to every nonunit modulus. -/
private theorem exists_proper_coprime_value (a b c D : ℤ) (hD0 : D ≠ 0)
    (hD : ¬ IsUnit D)
    (hprim : Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) = 1) :
    ∃ x y : ℤ, IsCoprime x y ∧ IsCoprime (a*x^2 + b*x*y + c*y^2) D := by
  obtain ⟨x, y, h⟩ := exists_coprime_value a b c D hD0 hprim
  exact coprime_primitive_pair a b c D x y hD h

/-- An SL2 substitution makes the leading coefficient coprime to the modulus. -/
private theorem exists_SL2_coprime_leading (a b c D : ℤ) (hD0 : D ≠ 0)
    (hD : ¬ IsUnit D)
    (hprim : Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) = 1) :
    ∃ M : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      IsCoprime (a*(M 0 0)^2 + b*(M 0 0)*(M 1 0) + c*(M 1 0)^2) D := by
  obtain ⟨x, y, hxy, hval⟩ := exists_proper_coprime_value a b c D hD0 hD hprim
  obtain ⟨M, h0, h1⟩ := hxy.exists_SL2_col 0
  exact ⟨M, by simpa [h0, h1] using hval⟩


/-! Reused and inlined from coordinator scratch `NT0172TransformBridge.lean`. -/
private theorem transform_eval (f : BQF) (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (x y : ℤ) :
    (f.transform M).eval x y =
      f.eval (M 0 0 * x + M 0 1 * y) (M 1 0 * x + M 1 1 * y) := by
  simp only [BQF.transform, BQF.eval]
  ring

private theorem coordinate_surjective (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (x y : ℤ) :
    ∃ u v : ℤ, M 0 0*u + M 0 1*v = x ∧ M 1 0*u + M 1 1*v = y := by
  obtain ⟨w, hw⟩ := M.toLin'.surjective (![x, y])
  refine ⟨w 0, w 1, ?_, ?_⟩
  · have h := congrFun hw 0
    simpa [Matrix.SpecialLinearGroup.toLin'_apply, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  · have h := congrFun hw 1
    simpa [Matrix.SpecialLinearGroup.toLin'_apply, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h

private theorem represents_transform_iff (f : BQF)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (m : ℤ) :
    (f.transform M).Represents m ↔ f.Represents m := by
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨_, _, (transform_eval f M x y).symm.trans h⟩
  · rintro ⟨x, y, h⟩
    obtain ⟨u, v, hu, hv⟩ := coordinate_surjective M x y
    refine ⟨u, v, ?_⟩
    rw [transform_eval, hu, hv, h]

private theorem repValues_transform (D : ℤ) (f : BQF)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    repValues D (f.transform M) = repValues D f := by
  ext u
  constructor
  · rintro ⟨m, hm, hmc, hmu⟩
    exact ⟨m, (represents_transform_iff f M m).mp hm, hmc, hmu⟩
  · rintro ⟨m, hm, hmc, hmu⟩
    exact ⟨m, (represents_transform_iff f M m).mpr hm, hmc, hmu⟩

private theorem transform_disc (f : BQF) (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (f.transform M).disc = f.disc := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have hd := M.property
    rw [Matrix.det_fin_two] at hd
    exact hd
  have hid : (f.transform M).disc =
      f.disc * (M 0 0*M 1 1 - M 0 1*M 1 0)^2 := by
    simp only [BQF.transform, BQF.disc, BQF.eval]
    ring
  rw [hid, hdet]
  ring

private theorem transform_posdef_iff (f : BQF)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (f.transform M).IsPosDef ↔ f.IsPosDef := by
  constructor
  · intro h x y hxy
    obtain ⟨u, v, hu, hv⟩ := coordinate_surjective M x y
    have huv : u ≠ 0 ∨ v ≠ 0 := by
      by_contra hh
      push Not at hh
      simp only [hh.1, hh.2, mul_zero, add_zero] at hu hv
      exact hxy.elim (fun h => h hu.symm) (fun h => h hv.symm)
    have hh := h u v huv
    simpa only [transform_eval, hu, hv] using hh
  · intro h x y hxy
    rw [transform_eval]
    apply h
    by_contra hz
    push Not at hz
    have hv : M.toLin' (![x,y]) = 0 := by
      ext i
      fin_cases i
      · simpa [Matrix.SpecialLinearGroup.toLin'_apply, Matrix.toLin'_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hz.1
      · simpa [Matrix.SpecialLinearGroup.toLin'_apply, Matrix.toLin'_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hz.2
    have hzero : (![x,y] : Fin 2 → ℤ) = 0 := M.toLin'.injective (by simpa using hv)
    have hx := congrFun hzero 0
    have hy := congrFun hzero 1
    exact hxy.elim (fun h => h hx) (fun h => h hy)

private theorem exists_transform_coprime_leading (D : ℤ) (hD : D < 0)
    (hD4 : D % 4 = 0 ∨ D % 4 = 1)
    (f : BQF) (hfprim : f.IsPrimitive) (hfD : f.disc = D) :
    ∃ M : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      IsCoprime (f.transform M).a D := by
  have hD0 : D ≠ 0 := by omega
  have hDunit : ¬ IsUnit D := by
    intro h
    have hu : D = 1 ∨ D = -1 := Int.isUnit_iff.mp h
    rcases hu with h | h
    · omega
    · have hdisc : f.b ^ 2 - 4 * f.a * f.c = D := hfD
      have hr : f.b % 2 = 0 ∨ f.b % 2 = 1 := by omega
      have hmod : D % 4 = 0 ∨ D % 4 = 1 := hD4
      omega
  obtain ⟨M, hM⟩ :=
    exists_SL2_coprime_leading f.a f.b f.c D hD0 hDunit hfprim
  exact ⟨M, hM⟩

private theorem coprime_value_mod_double_discriminant (D : ℤ) (hD : D < 0)
    (f : BQF) (hfprim : f.IsPrimitive) :
    ∃ M : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      IsCoprime (f.transform M).a (2 * D) := by
  have hD0 : 2 * D ≠ 0 := by omega
  have hDunit : ¬ IsUnit (2 * D) := by
    intro h
    have hu := Int.isUnit_iff.mp h
    rcases hu with h | h <;> omega
  obtain ⟨M, hM⟩ :=
    exists_SL2_coprime_leading f.a f.b f.c (2*D) hD0 hDunit hfprim
  exact ⟨M, hM⟩

private theorem odd_of_coprime_two_mul (a D : ℤ)
    (ha : IsCoprime a (2 * D)) : Odd a := by
  have h2 : IsCoprime a 2 := ha.of_mul_right_left
  have hmod : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases hmod with he | ho
  · have hd : (2 : ℤ) ∣ a := Int.dvd_of_emod_eq_zero he
    obtain ⟨r, s, hrs⟩ := h2
    obtain ⟨k, hk⟩ := hd
    have h2one : (2 : ℤ) ∣ 1 := by
      rw [← hrs, hk]
      exact ⟨r*k+s, by ring⟩
    norm_num at h2one
  · exact Int.odd_iff.mpr ho

private theorem jacobi_character_leading (D : ℤ) (hD : D < 0)
    (χ : (ZMod D.natAbs)ˣ →* ℤˣ) (hχ : IsJacobiChar D χ)
    (f : BQF) (hfpos : f.IsPosDef) (hfD : f.disc = D)
    (ha : IsCoprime f.a (2*D)) :
    χ ((integer_unit_of_coprime D f.a ha.of_mul_right_right).unit) = 1 := by
  have haD : IsCoprime f.a D := ha.of_mul_right_right
  have hapos : 0 < f.a := by
    have h := hfpos 1 0 (by left; norm_num)
    simpa [BQF.eval] using h
  have haodd : Odd f.a := odd_of_coprime_two_mul f.a D ha
  have haoddnat : Odd f.a.natAbs := by
    simpa [Int.natAbs_of_nonneg (le_of_lt hapos)] using haodd.natAbs
  have hcast : (f.a.natAbs : ℤ) = f.a := by
    simpa using Int.natAbs_of_nonneg (le_of_lt hapos)
  have hχ' := hχ f.a.natAbs haoddnat (by simpa only [hcast] using haD)
    (integer_unit_of_coprime D f.a haD).unit
      (by
        rw [(integer_unit_of_coprime D f.a haD).unit_spec]
        simpa only [Int.cast_natCast] using
          congrArg (fun z : ℤ => (z : ZMod D.natAbs)) hcast.symm)
  have hdisc : f.a ∣ f.b ^ 2 - D := by
    have hd : f.b ^ 2 - 4 * f.a * f.c = D := hfD
    refine ⟨4*f.c, ?_⟩
    nlinarith [hd]
  have hnorm := jacobi_eq_one_of_primitive_norm_divisibility
    D f.b 1 f.a.natAbs isCoprime_one_right
    (by
      have hg := Int.isCoprime_iff_gcd_eq_one.mp haD.symm
      simpa only [hcast] using hg)
    (by simpa only [hcast, mul_one, one_pow] using hdisc)
  change χ ((integer_unit_of_coprime D f.a haD).unit) = 1
  apply Units.ext
  rw [hχ']
  simpa using hnorm

private theorem principal_posdef (D : ℤ) (hD : D < 0) (hD4 : D % 4 = 0) :
    (principalForm D).IsPosDef := by
  intro x y hxy
  rw [principal_eval_zero_mod_four D x y hD4]
  have hd : D / 4 < 0 := by omega
  have hx : 0 ≤ x ^ 2 := sq_nonneg x
  have hy : 0 ≤ y ^ 2 := sq_nonneg y
  by_cases hy0 : y = 0
  · subst y
    have hxn : x ≠ 0 := hxy.resolve_right (by simp)
    nlinarith [sq_pos_of_ne_zero hxn]
  · have hyp : 0 < y ^ 2 := sq_pos_of_ne_zero hy0
    nlinarith

private theorem even_principal_mem_ker (D : ℤ) (hD : D < 0)
    (hD4 : D % 4 = 0) (χ : (ZMod D.natAbs)ˣ →* ℤˣ)
    (hχ : IsJacobiChar D χ)
    (u : (ZMod D.natAbs)ˣ)
    (hu : u ∈ repValues D (principalForm D)) :
    χ u = 1 := by
  obtain ⟨m, ⟨x, y, hxy⟩, hmc, hmu⟩ := hu
  have hmpos : 0 < m := by
    have hnonzero : x ≠ 0 ∨ y ≠ 0 := by
      by_contra hz
      push Not at hz
      have hm0 : m = 0 := by
        rw [← hxy, hz.1, hz.2]
        simp [BQF.eval]
      rw [hm0] at hmc
      have hdunit := isCoprime_zero_left.mp hmc
      have hdabs := Int.isUnit_iff.mp hdunit
      rcases hdabs with hd | hd <;> omega
    rw [← hxy]
    exact principal_posdef D hD hD4 x y hnonzero
  have hmnat : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg (le_of_lt hmpos)
  have hodd : Odd m.natAbs := by
    have htwo : (2 : ℤ) ∣ D := by
      have hfour : 4 ∣ D := Int.dvd_of_emod_eq_zero hD4
      exact dvd_trans (by norm_num) hfour
    have hc2 : IsCoprime m 2 :=
      (hmc.symm.of_isCoprime_of_dvd_left htwo).symm
    have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hmod with he | ho
    · have hdiv : (2 : ℤ) ∣ m := Int.dvd_of_emod_eq_zero he
      obtain ⟨r,s,hrs⟩ := hc2
      obtain ⟨k,hk⟩ := hdiv
      have hbad : (2 : ℤ) ∣ 1 := by
        rw [← hrs, hk]
        exact ⟨r*k+s, by ring⟩
      norm_num at hbad
    · apply Nat.odd_iff.mpr
      have h := congrArg (fun z : ℤ => z % 2) hmnat
      omega
  have hχm := hχ m.natAbs hodd (by simpa only [hmnat] using hmc)
    u (by
      change (u : ZMod D.natAbs) = (m.natAbs : ZMod D.natAbs)
      exact hmu.symm.trans (by
        simpa only [Int.cast_natCast] using congrArg
          (fun z : ℤ => (z : ZMod D.natAbs)) hmnat.symm))
  have hnorm : jacobiSym D m.natAbs = 1 := by
    have hval : m = x^2-(D/4)*y^2 := by
      rw [← hxy]
      exact principal_eval_zero_mod_four D x y hD4
    rw [hval] at hmpos hmc hodd ⊢
    exact jacobi_even_principal_eq_one D x y hD4 hmpos hmc hodd
  apply Units.ext
  rw [hχm]
  simpa using hnorm

/-- Cox, [P31] (Lemma 2.24 (a)). The values in `(ℤ/Dℤ)*` represented by the
principal form of discriminant `D` form a subgroup `H ⊆ ker χ`. -/
theorem statement_i (D : ℤ) (hD : D < 0) (hD4 : D % 4 = 0 ∨ D % 4 = 1)
    (χ : (ZMod D.natAbs)ˣ →* ℤˣ) (hχ : IsJacobiChar D χ) :
    ∃ H : Subgroup (ZMod D.natAbs)ˣ,
      (H : Set (ZMod D.natAbs)ˣ) = repValues D (principalForm D) ∧ H ≤ χ.ker := by
  refine ⟨principalRepSubgroup D, principalRepSubgroup_carrier D, ?_⟩
  rcases hD4 with h0 | h1
  · intro u hu
    change χ u = 1
    exact even_principal_mem_ker D hD h0 χ hχ u hu
  · exact principal_le_ker_of_one_mod_four D h1 χ

/-- Cox, [P31] (Lemma 2.24 (b)). The values in `(ℤ/Dℤ)*` represented by a form
`f(x, y)` of discriminant `D` form a coset of `H` in `ker χ`, where `H` is the
subgroup of values of the principal form from part (a). -/
theorem statement_ii (D : ℤ) (hD : D < 0) (hD4 : D % 4 = 0 ∨ D % 4 = 1)
    (χ : (ZMod D.natAbs)ˣ →* ℤˣ) (hχ : IsJacobiChar D χ)
    (H : Subgroup (ZMod D.natAbs)ˣ)
    (hH : (H : Set (ZMod D.natAbs)ˣ) = repValues D (principalForm D))
    (f : BQF) (hfprim : f.IsPrimitive) (hfpos : f.IsPosDef) (hfD : f.disc = D) :
    ∃ u₀ ∈ χ.ker, repValues D f = (fun h => u₀ * h) '' (H : Set (ZMod D.natAbs)ˣ) := by
  obtain ⟨M, ha2D⟩ := coprime_value_mod_double_discriminant D hD f hfprim
  let g := f.transform M
  have hgD : g.disc = D := (transform_disc f M).trans hfD
  have hgpos : g.IsPosDef := (transform_posdef_iff f M).2 hfpos
  have haD : IsCoprime g.a D := ha2D.of_mul_right_right
  have hχa := jacobi_character_leading D hD χ hχ g hgpos hgD ha2D
  obtain ⟨u₀, hu₀, hcoset⟩ :=
    coset_of_coprime_leading D hD4 χ H hH g hgD haD hχa
  refine ⟨u₀, hu₀, ?_⟩
  rw [← repValues_transform D f M]
  exact hcoset

/-- Cox, [P31] (Lemma 2.24), both parts. -/
theorem statement (D : ℤ) (hD : D < 0) (hD4 : D % 4 = 0 ∨ D % 4 = 1)
    (χ : (ZMod D.natAbs)ˣ →* ℤˣ) (hχ : IsJacobiChar D χ) :
    ∃ H : Subgroup (ZMod D.natAbs)ˣ,
      (H : Set (ZMod D.natAbs)ˣ) = repValues D (principalForm D) ∧ H ≤ χ.ker ∧
      ∀ f : BQF, f.IsPrimitive → f.IsPosDef → f.disc = D →
        ∃ u₀ ∈ χ.ker,
          repValues D f = (fun h => u₀ * h) '' (H : Set (ZMod D.natAbs)ˣ) := by
  obtain ⟨H, hH, hker⟩ := statement_i D hD hD4 χ hχ
  refine ⟨H, hH, hker, ?_⟩
  intro f hfprim hfpos hfD
  exact statement_ii D hD hD4 χ hχ H hH f hfprim hfpos hfD

end Cox_P31

end Cox_P31

#print axioms Cox_P31.Cox_P31.statement_i
#print axioms Cox_P31.Cox_P31.statement_ii
#print axioms Cox_P31.Cox_P31.statement
