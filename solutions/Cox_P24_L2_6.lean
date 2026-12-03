/- @problem
id:          NT-0163
book:        Cox
source:      Cox, Primes of the Form x^2+ny^2, P24.L2.6
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Cox_P24_L2_6.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/173
upstream:
reviewed_by:
defects:
-/
import Mathlib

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

end Cox_BQF
namespace Cox_P24_L2_6
open Cox_BQF

theorem lemma25 (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (m : ℤ) (hm : Odd m) (hcop : IsCoprime m D) :
    (∃ f : BQF, f.IsPrimitive ∧ f.disc = D ∧ f.ProperlyRepresents m) ↔
      ∃ x : ℤ, m ∣ x ^ 2 - D := by
  constructor
  · rintro ⟨f, hprim, hdisc, hrep⟩
    rcases hrep with ⟨x, y, hxy, heval⟩
    rcases hxy with ⟨u, v, huv⟩
    let r : ℤ := -v
    let s : ℤ := u
    let B : ℤ := 2 * f.a * x * r + f.b * (x * s + y * r) + 2 * f.c * y * s
    let C : ℤ := f.eval r s
    have hdet : x * s - y * r = 1 := by
      dsimp [r, s]
      nlinarith [huv]
    have hpoly : B ^ 2 - 4 * f.eval x y * C = f.disc * (x * s - y * r) ^ 2 := by
      rw [BQF.disc]
      dsimp [B, C, BQF.eval]
      ring
    rw [hdet] at hpoly
    rw [heval, hdisc] at hpoly
    refine ⟨B, ?_⟩
    refine ⟨4 * C, ?_⟩
    nlinarith [hpoly]
  · rintro ⟨x, hx⟩
    let z : ℤ := if x % 2 = D % 2 then x else x + m
    have hzpar : z % 2 = D % 2 := by
      by_cases h : x % 2 = D % 2
      · simp [z, h]
      · have hm2 : m % 2 = 1 := Int.odd_iff.mp hm
        simp only [z, if_neg h]
        rw [Int.add_emod, hm2]
        omega
    have hzroot : m ∣ z ^ 2 - D := by
      by_cases h : x % 2 = D % 2
      · simpa [z, h] using hx
      · have hdiff : m ∣ (x + m) ^ 2 - x ^ 2 := by
          refine ⟨2 * x + m, ?_⟩
          ring
        have hsum := dvd_add hx hdiff
        convert hsum using 1 <;> simp [z, h] <;> ring
    have hdiv4 : (4 : ℤ) ∣ z ^ 2 - D := by
      rcases hD with hD | hD
      · have hz2 : z % 2 = 0 := by omega
        refine ⟨(z / 2) ^ 2 - D / 4, ?_⟩
        have hz : z = 2 * (z / 2) := by
          have := Int.ediv_add_emod z 2
          omega
        have hD' : D = 4 * (D / 4) := by
          have := Int.ediv_add_emod D 4
          omega
        have hsq : z ^ 2 = 4 * (z / 2) ^ 2 := by
          calc
            z ^ 2 = (2 * (z / 2)) ^ 2 := congrArg (fun t : ℤ => t ^ 2) hz
            _ = 4 * (z / 2) ^ 2 := by ring
        nlinarith [hsq, hD']
      · have hz2 : z % 2 = 1 := by omega
        refine ⟨(z / 2) ^ 2 + z / 2 - D / 4, ?_⟩
        have hz : z = 2 * (z / 2) + 1 := by
          have := Int.ediv_add_emod z 2
          omega
        have hD' : D = 4 * (D / 4) + 1 := by
          have := Int.ediv_add_emod D 4
          omega
        have hsq : z ^ 2 = 4 * (z / 2) ^ 2 + 4 * (z / 2) + 1 := by
          calc
            z ^ 2 = (2 * (z / 2) + 1) ^ 2 := congrArg (fun t : ℤ => t ^ 2) hz
            _ = 4 * (z / 2) ^ 2 + 4 * (z / 2) + 1 := by ring
        nlinarith [hsq, hD']
    let q : ℤ := (z ^ 2 - D) / m
    have hmq : m * q = z ^ 2 - D := by
      dsimp [q]
      have := Int.ediv_mul_cancel hzroot
      nlinarith
    have hmod4 : m % 4 = 1 ∨ m % 4 = 3 := by
      have hm2 : m % 2 = 1 := Int.odd_iff.mp hm
      have hlo := Int.emod_nonneg m (by norm_num : (4 : ℤ) ≠ 0)
      have hhi := Int.emod_lt_of_pos m (by norm_num : (0 : ℤ) < 4)
      omega
    have hcop4 : IsCoprime (4 : ℤ) m := by
      rcases hmod4 with h | h
      · refine ⟨-(m / 4), 1, ?_⟩
        have hm' : m = 4 * (m / 4) + 1 := by
          have := Int.ediv_add_emod m 4
          omega
        linarith [hm']
      · refine ⟨m / 4 + 1, -1, ?_⟩
        have hm' : m = 4 * (m / 4) + 3 := by
          have := Int.ediv_add_emod m 4
          omega
        linarith [hm']
    have h4q : (4 : ℤ) ∣ q := by
      apply hcop4.dvd_of_dvd_mul_left
      rw [hmq]
      exact hdiv4
    rcases hcop with ⟨a, b, hab⟩
    rcases hzroot with ⟨k, hk⟩
    have hcopmz : IsCoprime m z := by
      refine ⟨a - b * k, b * z, ?_⟩
      have hD' : D = z ^ 2 - m * k := by nlinarith [hk]
      rw [hD'] at hab
      calc
        (a - b * k) * m + (b * z) * z = a * m + b * (z ^ 2 - m * k) := by ring
        _ = 1 := by nlinarith [hab]
    let c : ℤ := q / 4
    have h4c : 4 * c = q := by
      dsimp [c]
      have := Int.ediv_mul_cancel h4q
      nlinarith
    let f : BQF := ⟨m, z, c⟩
    refine ⟨f, ?_, ?_, ?_⟩
    · have hg : m.gcd z = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcopmz
      have hgn : Nat.gcd m.natAbs z.natAbs = 1 := by
        simpa [Int.gcd_eq_natAbs] using hg
      change Nat.gcd m.natAbs (Nat.gcd z.natAbs c.natAbs) = 1
      rw [← Nat.gcd_assoc, hgn]
      simp
    · change z ^ 2 - 4 * m * c = D
      have hmul : 4 * m * c = m * q := by
        rw [← h4c]
        ring
      rw [hmul]
      linarith [hmq]
    · refine ⟨1, 0, ?_, ?_⟩
      · exact ⟨1, 0, by norm_num⟩
      · change m * (1 : ℤ) ^ 2 + z * 1 * 0 + c * (0 : ℤ) ^ 2 = m
        ring


private theorem prime_rep_proper (f : BQF) (p : ℕ) [Fact p.Prime]
    (hrep : f.Represents (p : ℤ)) : f.ProperlyRepresents (p : ℤ) := by
  rcases hrep with ⟨x, y, heval⟩
  have hpz : (p : ℤ) ≠ 0 := by
    exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hn
    have hx : x = 0 := by
      by_contra hx
      exact hn (Or.inl hx)
    have hy : y = 0 := by
      by_contra hy
      exact hn (Or.inr hy)
    subst x
    subst y
    simp [BQF.eval] at heval
    exact hpz heval.symm
  have hgcd : Int.gcd x y = 1 := by
    by_contra hbad
    let d : ℕ := Int.gcd x y
    have hdne : d ≠ 1 := by simpa [d] using hbad
    have hdx : (d : ℤ) ∣ x := by simpa [d] using Int.gcd_dvd_left x y
    have hdy : (d : ℤ) ∣ y := by simpa [d] using Int.gcd_dvd_right x y
    have hdpos : 0 < d := by
      have hdn : d ≠ 0 := by
        intro h0
        rcases hxy with hx | hy
        · have := hdx
          rw [h0] at this
          simp at this
          exact hx this
        · have := hdy
          rw [h0] at this
          simp at this
          exact hy this
      omega
    have hnotUnit : ¬ IsUnit (d : ℤ) := by
      intro hu
      rcases Int.isUnit_iff.mp hu with hu | hu
      · apply hdne
        exact_mod_cast hu
      · have hn : (0 : ℤ) ≤ (d : ℤ) := Int.natCast_nonneg _
        rw [hu] at hn
        norm_num at hn
    rcases hdx with ⟨u, hu⟩
    rcases hdy with ⟨v, hv⟩
    have hfactor : (p : ℤ) = (d : ℤ) * ((d : ℤ) * f.eval u v) := by
      calc
        (p : ℤ) = f.eval x y := heval.symm
        _ = f.eval ((d : ℤ) * u) ((d : ℤ) * v) := by rw [hu, hv]
        _ = (d : ℤ) * ((d : ℤ) * f.eval u v) := by
          simp [BQF.eval]
          ring
    have hpirr : Irreducible (p : ℤ) :=
      ((Int.prime_iff_natAbs_prime).2 (by simpa [Int.natAbs_natCast] using (Fact.out : Nat.Prime p))).irreducible
    rcases hpirr.isUnit_or_isUnit hfactor with hdU | hqU
    · exact hnotUnit hdU
    · exact hnotUnit (isUnit_of_mul_isUnit_left hqU)
  refine ⟨x, y, Int.isCoprime_iff_gcd_eq_one.mpr hgcd, heval⟩

private theorem legendre_iff_four_root (n : ℤ) (p : ℕ) [Fact p.Prime]
    (hodd : Odd p) (hpn : ¬ (p : ℤ) ∣ n) :
    legendreSym p (-n) = 1 ↔ ∃ z : ℤ, (p : ℤ) ∣ z ^ 2 + 4 * n := by
  have hnonzero : ((-n : ℤ) : ZMod p) ≠ 0 := by
    intro hz
    apply hpn
    have hd : (p : ℤ) ∣ -n := (ZMod.intCast_zmod_eq_zero_iff_dvd (-n) p).mp hz
    exact dvd_neg.mp hd
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    have hple : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdiv
    have hpge : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    have hpo : p % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  constructor
  · intro hleg
    have hsquare : IsSquare ((-n : ℤ) : ZMod p) :=
      (legendreSym.eq_one_iff p hnonzero).mp hleg
    rcases hsquare with ⟨y, hy⟩
    have hysq : y ^ 2 = ((-n : ℤ) : ZMod p) := by simpa [pow_two] using hy.symm
    let z : ℤ := 2 * (y.val : ℕ)
    refine ⟨z, ?_⟩
    have hzcast : (z : ZMod p) = 2 * y := by
      simp [z, ZMod.natCast_zmod_val]
    have hzsq : (z : ZMod p) ^ 2 + 4 * (n : ZMod p) = 0 := by
      rw [hzcast]
      calc
        (2 * y) ^ 2 + 4 * (n : ZMod p) = 4 * (y ^ 2 + (n : ZMod p)) := by ring
        _ = 0 := by rw [hysq]; simp [Int.cast_neg]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (z ^ 2 + 4 * n) p).mp
    simpa [Int.cast_add, Int.cast_mul, Int.cast_pow] using hzsq
  · rintro ⟨z, hz⟩
    have hzsq : (z : ZMod p) ^ 2 + 4 * (n : ZMod p) = 0 := by
      simpa [Int.cast_add, Int.cast_mul, Int.cast_pow] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd (z ^ 2 + 4 * n) p).mpr hz
    have hzsq' : (z : ZMod p) ^ 2 = -(4 * (n : ZMod p)) := by
      linear_combination hzsq
    have hsquare : IsSquare ((-n : ℤ) : ZMod p) := by
      refine ⟨(z : ZMod p) * (2 : ZMod p)⁻¹, ?_⟩
      calc
        ((-n : ℤ) : ZMod p) = (-(4 * (n : ZMod p))) * ((2 : ZMod p)⁻¹) ^ 2 := by
          field_simp [htwo]
          simp [Int.cast_neg]
          ring
        _ = ((z : ZMod p) ^ 2) * ((2 : ZMod p)⁻¹) ^ 2 := by
          rw [← hzsq']
        _ = ((z : ZMod p) * (2 : ZMod p)⁻¹) * ((z : ZMod p) * (2 : ZMod p)⁻¹) := by ring
    exact (legendreSym.eq_one_iff p hnonzero).mpr hsquare

/-- Cox, [P24] (Lemma 2.6). Let `n` be an integer and let `p` be an odd prime not
dividing `n`. Then the Legendre symbol `(-n/p) = 1` if and only if `p` is
represented by a primitive form of discriminant `-4n`. -/
theorem statement (n : ℤ) (p : ℕ) [Fact p.Prime] (hodd : Odd p)
    (hpn : ¬ (p : ℤ) ∣ n) :
    legendreSym p (-n) = 1 ↔
      ∃ f : BQF, f.IsPrimitive ∧ f.disc = -(4 * n) ∧ f.Represents (p : ℤ) := by
  have hoddZ : Odd (p : ℤ) := by exact_mod_cast hodd
  have hmod4 : (p : ℤ) % 4 = 1 ∨ (p : ℤ) % 4 = 3 := by
    have hp2 : (p : ℤ) % 2 = 1 := Int.odd_iff.mp hoddZ
    have hlo := Int.emod_nonneg (p : ℤ) (by norm_num : (4 : ℤ) ≠ 0)
    have hhi := Int.emod_lt_of_pos (p : ℤ) (by norm_num : (0 : ℤ) < 4)
    omega
  have hcop4 : IsCoprime (4 : ℤ) (p : ℤ) := by
    rcases hmod4 with h | h
    · refine ⟨-((p : ℤ) / 4), 1, ?_⟩
      have hp := Int.ediv_add_emod (p : ℤ) 4
      rw [h] at hp
      nlinarith
    · refine ⟨(p : ℤ) / 4 + 1, -1, ?_⟩
      have hp := Int.ediv_add_emod (p : ℤ) 4
      rw [h] at hp
      nlinarith
  have hcopn : IsCoprime (p : ℤ) n := by
    have hpI : Prime (p : ℤ) :=
      (Int.prime_iff_natAbs_prime).2 (by simpa using (Fact.out : Nat.Prime p))
    exact hpI.coprime_iff_not_dvd.mpr hpn
  have hcopD : IsCoprime (p : ℤ) (-(4 * n)) := by
    have h := hcop4.symm.mul_right hcopn
    simpa [mul_assoc] using h.neg_right
  rw [legendre_iff_four_root n p hodd hpn]
  constructor
  · rintro ⟨z, hz⟩
    have hz' : (p : ℤ) ∣ z ^ 2 - (-(4 * n)) := by simpa using hz
    rcases (lemma25 (-(4 * n)) (Or.inl (by simp)) (p : ℤ) hoddZ hcopD).2 ⟨z, hz'⟩ with
      ⟨f, hprim, hdisc, hproper⟩
    rcases hproper with ⟨x, y, hxy, heval⟩
    exact ⟨f, hprim, hdisc, ⟨x, y, heval⟩⟩
  · rintro ⟨f, hprim, hdisc, hrep⟩
    have hproper := prime_rep_proper f p hrep
    have hroot := (lemma25 (-(4 * n)) (Or.inl (by simp)) (p : ℤ) hoddZ hcopD).1
      ⟨f, hprim, hdisc, hproper⟩
    rcases hroot with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    simpa using hz


end Cox_P24_L2_6
