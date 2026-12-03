/- @problem
id:          NT-0398
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, Ex4.1
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_Ex4_1.lean
status:      in-review
targets:     statement_a, statement_b, statement_b_both_occur
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/398
upstream:
reviewed_by:
defects:
-/
import Mathlib


/- ═══════════════ Exercise 4.1 (p. 121) — points of the conic ax² + bxy + cy² = dz² over 𝔽_p ═══════════════ -/

namespace SilvermanTate_Ex4_1

set_option maxHeartbeats 1000000
open scoped BigOperators
noncomputable section
private def hyperbolaEquiv (F : Type*) [Field F] (u : F) (hu : u ≠ 0)
    (h2 : (2 : F) ≠ 0) : {a : F × F // a.1 ^ 2 - a.2 ^ 2 = u} ≃ Fˣ where
  toFun a := Units.mk0 (a.1.1 - a.1.2) (by
    intro h; have hxy := sub_eq_zero.mp h
    have := a.property; rw [hxy, sub_self] at this
    exact hu this.symm)
  invFun z := ⟨((z.val + u / z.val) / 2, (u / z.val - z.val) / 2), by
    have hz := z.ne_zero
    field_simp
    ring⟩
  left_inv a := by
    apply Subtype.ext
    have hxy : a.val.1 - a.val.2 ≠ 0 := by
      intro h; have he := a.property
      rw [sub_eq_zero.mp h,sub_self] at he
      exact hu he.symm
    apply Prod.ext <;> dsimp
    · field_simp
      linear_combination -a.property
    · field_simp
      linear_combination -a.property
  right_inv z := by
    apply Units.ext
    dsimp
    field_simp
    ring

private def binaryFiberEquiv (F : Type*) [Field F] (q t : F) :
    {a : F × F // a.1 ^ 2 - q * a.2 ^ 2 = t} ≃
      (Σ y : F, {x : F // x ^ 2 = q * y ^ 2 + t}) where
  toFun a := ⟨a.1.2, a.1.1, by linear_combination a.property⟩
  invFun a := ⟨(a.2.val,a.1), by linear_combination a.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem binary_card (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (q t : F) :
    (Fintype.card {a : F × F // a.1 ^ 2 - q * a.2 ^ 2 = t} : ℤ) =
      ∑ y : F, (quadraticChar F (q * y ^ 2 + t) + 1) := by
  rw [Fintype.card_congr (binaryFiberEquiv F q t), Fintype.card_sigma, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro y _
  simpa only [Set.toFinset_card] using quadraticChar_card_sqrts hF (q * y ^ 2 + t)

private theorem quadratic_sum (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (u : F) (hu : u ≠ 0) :
    ∑ y : F, quadraticChar F (y ^ 2 + u) = -1 := by
  have hc := Fintype.card_congr (hyperbolaEquiv F u hu (Ring.two_ne_zero hF))
  have he := binary_card F hF 1 u
  simp only [one_mul] at he
  rw [hc, Fintype.card_units] at he
  have hp : 0 < Fintype.card F := Fintype.card_pos
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, Nat.cast_sub hp, Nat.cast_one] at he
  linarith

private theorem binary_card_nonzero (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (q t : F) (hq : q ≠ 0) (ht : t ≠ 0) :
    (Fintype.card {a : F × F // a.1 ^ 2 - q * a.2 ^ 2 = t} : ℤ) =
      Fintype.card F - quadraticChar F q := by
  rw [binary_card F hF]
  have hf (y : F) : q * y ^ 2 + t = q * (y ^ 2 + t / q) := by field_simp
  simp_rw [hf, map_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    quadratic_sum F hF (t/q) (div_ne_zero ht hq)]
  simp only [mul_neg, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

private theorem binary_card_zero (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (q : F) :
    (Fintype.card {a : F × F // a.1 ^ 2 - q * a.2 ^ 2 = 0} : ℤ) =
      Fintype.card F + (Fintype.card F - 1) * quadraticChar F q := by
  rw [binary_card F hF]
  have hs : ∑ y : F, quadraticChar F (q * y ^ 2 + 0) =
      (Fintype.card F - 1) * quadraticChar F q := by
    have hf (y : F) : quadraticChar F (q * y ^ 2 + 0) =
        if y = 0 then 0 else quadraticChar F q := by
      by_cases hy : y = 0
      · simp [hy]
      · simp [hy, map_mul, quadraticChar_sq_one' hy]
    simp_rw [hf]
    simp [Finset.sum_ite, Finset.filter_ne', Finset.card_erase_of_mem,
      Nat.cast_sub (show 1 ≤ Fintype.card F from Fintype.card_pos)]
  rw [Finset.sum_add_distrib, hs]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

private def ternaryFiberEquiv (F : Type*) [Field F] (q t : F) :
    {v : Fin 3 → F // v 0 ^ 2 - q * v 1 ^ 2 = t * v 2 ^ 2} ≃
      (Σ z : F, {a : F × F // a.1 ^ 2 - q * a.2 ^ 2 = t * z ^ 2}) where
  toFun v := ⟨v.val 2, (v.val 0,v.val 1), v.property⟩
  invFun a := ⟨![a.2.val.1,a.2.val.2,a.1],a.2.property⟩
  left_inv v := by apply Subtype.ext; funext i; fin_cases i <;> rfl
  right_inv _ := rfl

private theorem ternary_card_nonzero (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (q t : F) (hq : q ≠ 0) (ht : t ≠ 0) :
    (Fintype.card {v : Fin 3 → F // v 0 ^ 2 - q * v 1 ^ 2 = t * v 2 ^ 2} : ℤ) =
      (Fintype.card F : ℤ) ^ 2 := by
  rw [Fintype.card_congr (ternaryFiberEquiv F q t), Fintype.card_sigma, Nat.cast_sum]
  have hf (z : F) :
      (Fintype.card {a : F × F // a.1 ^ 2 - q * a.2 ^ 2 = t * z ^ 2} : ℤ) =
        if z = 0 then Fintype.card F + (Fintype.card F - 1) * quadraticChar F q
        else Fintype.card F - quadraticChar F q := by
    by_cases hz : z = 0
    · simpa [hz] using binary_card_zero F hF q
    · simpa [hz] using binary_card_nonzero F hF q (t * z^2) hq
        (mul_ne_zero ht (pow_ne_zero _ hz))
  simp_rw [hf]
  simp only [Finset.sum_ite, Finset.filter_eq', Finset.mem_univ, if_true,
    Finset.card_singleton, Nat.cast_one, Finset.filter_ne', Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ, nsmul_eq_mul]
  rw [Nat.cast_sub (show 1 ≤ Fintype.card F from Fintype.card_pos), Nat.cast_one]
  ring

private theorem ternary_card_zero (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (t : F) :
    (Fintype.card {v : Fin 3 → F // v 0 ^ 2 - 0 * v 1 ^ 2 = t * v 2 ^ 2} : ℤ) =
      (Fintype.card F : ℤ) ^ 2 + Fintype.card F * (Fintype.card F - 1) * quadraticChar F t := by
  rw [Fintype.card_congr (ternaryFiberEquiv F 0 t), Fintype.card_sigma, Nat.cast_sum]
  simp_rw [binary_card F hF, zero_mul, zero_add, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have he := binary_card F hF t 0
  simp only [add_zero] at he
  rw [← he, binary_card_zero F hF]
  ring

private theorem projective_zero_card (F V : Type*) [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V]
    (Q : V → F) (hQ : ∀ (r : F) v, Q (r • v) = r ^ 2 * Q v) (h0 : Q 0 = 0) :
    Nat.card {v : V // Q v = 0} =
      Nat.card {P : Projectivization F V // Q P.rep = 0} * (Nat.card F - 1) + 1 := by
  classical
  let P := {P : Projectivization F V // Q P.rep = 0}
  let Z := {v : V // v ≠ 0 ∧ Q v = 0}
  let f : P × Fˣ → Z := fun a =>
    ⟨(a.2 : F) • a.1.val.rep,
      smul_ne_zero a.2.ne_zero a.1.val.rep_nonzero, by rw [hQ,a.1.property,mul_zero]⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨p,r⟩ ⟨q,s⟩ he
      have hv : (r : F) • p.val.rep = (s : F) • q.val.rep := congrArg Subtype.val he
      have hpq : p.val = q.val := by
        rw [← Projectivization.mk_rep p.val, ← Projectivization.mk_rep q.val,
          Projectivization.mk_eq_mk_iff]
        refine ⟨r⁻¹ * s, ?_⟩
        have he' := congrArg (fun v : V => r⁻¹ • v) hv
        simpa [Units.smul_def, ← mul_smul] using he'.symm
      have hpqe : p = q := Subtype.ext hpq
      subst q
      have hrs : r = s := Units.ext ((smul_left_injective F p.val.rep_nonzero) hv)
      subst s
      rfl
    · rintro ⟨v,hv,hq⟩
      let p := Projectivization.mk F v hv
      obtain ⟨r,hr⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
      have hp : Q p.rep = 0 := by rw [← hr]; change Q ((r : F) • v) = 0; rw [hQ,hq,mul_zero]
      refine ⟨(⟨p,hp⟩,r⁻¹), ?_⟩
      apply Subtype.ext
      change (r⁻¹ : Fˣ) • p.rep = v
      rw [← hr, inv_smul_smul]
  have hc : Nat.card Z = Nat.card P * (Nat.card F - 1) := by
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod]
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_units, Nat.card_eq_fintype_card]
  let g : Z ⊕ Unit ≃ {v : V // Q v = 0} :=
    { toFun := Sum.elim (fun v => ⟨v.val,v.property.2⟩) (fun _ => ⟨0,h0⟩)
      invFun := fun v => if h : v.val = 0 then Sum.inr () else Sum.inl ⟨v.val,h,v.property⟩
      left_inv := by
        intro z
        cases z with
        | inl z => simp [z.property.1]
        | inr z => cases z; simp
      right_inv := by
        intro v
        by_cases h : v.val = 0
        · simp [h]; exact Subtype.ext h.symm
        · simp [h] }
  rw [← Nat.card_congr g, Nat.card_sum, hc, Nat.card_unique (α := Unit)]

private def completeSquareEquiv (F : Type*) [Field F] (a b c d : F)
    (ha : a ≠ 0) (h2 : (2 : F) ≠ 0) :
    {v : Fin 3 → F // a * v 0 ^ 2 + b * (v 0 * v 1) + c * v 1 ^ 2 = d * v 2 ^ 2} ≃
    {v : Fin 3 → F // v 0 ^ 2 - (b ^ 2 - 4 * a * c) * v 1 ^ 2 = (4 * a * d) * v 2 ^ 2} := by
  let e : (Fin 3 → F) ≃ (Fin 3 → F) :=
    { toFun := fun v => ![2*a*v 0 + b*v 1,v 1,v 2]
      invFun := fun v => ![(v 0 - b*v 1)/(2*a),v 1,v 2]
      left_inv := by
        intro v; funext i; fin_cases i
        · dsimp; field_simp; ring
        · rfl
        · rfl
      right_inv := by
        intro v; funext i; fin_cases i
        · dsimp; field_simp; ring
        · rfl
        · rfl }
  apply e.subtypeEquiv
  intro v
  change (a * v 0 ^ 2 + b * (v 0 * v 1) + c * v 1 ^ 2 = d * v 2 ^ 2) ↔
    (2*a*v 0 + b*v 1)^2 - (b^2-4*a*c)*v 1^2 = (4*a*d)*v 2^2
  constructor
  · intro h
    linear_combination 4*a*h
  · intro h
    have h4 : (4 : F) ≠ 0 := by simpa only [show (4 : F) = 2*2 by ring] using mul_ne_zero h2 h2
    apply (mul_left_inj' (mul_ne_zero h4 ha)).mp
    linear_combination h


/-- `#C(𝔽_p)` for the conic `C : ax² + bxy + cy² = dz²`: the number of points of
`ℙ²(𝔽_p)` whose representative satisfies the homogeneous equation.

FIDELITY: both sides of the equation are homogeneous of degree 2, so the
condition on `Projectivization.rep` is representative-independent; this is the
book's projective point count `#C(𝔽_p)`. -/
noncomputable def conicCount (p : ℕ) [Fact p.Prime] (a b c d : ZMod p) : ℕ :=
  Nat.card {P : Projectivization (ZMod p) (Fin 3 → ZMod p) //
    a * P.rep 0 ^ 2 + b * (P.rep 0 * P.rep 1) + c * P.rep 1 ^ 2 = d * P.rep 2 ^ 2}

private theorem count_relation (p : ℕ) [Fact p.Prime] (a b c d : ZMod p) :
    Nat.card {v : Fin 3 → ZMod p //
      a * v 0 ^ 2 + b * (v 0 * v 1) + c * v 1 ^ 2 = d * v 2 ^ 2} =
      conicCount p a b c d * (p - 1) + 1 := by
  let Q : (Fin 3 → ZMod p) → ZMod p := fun v =>
    a * v 0 ^ 2 + b * (v 0 * v 1) + c * v 1 ^ 2 - d * v 2 ^ 2
  have hQ (r : ZMod p) (v : Fin 3 → ZMod p) : Q (r • v) = r ^ 2 * Q v := by
    simp only [Q, Pi.smul_apply, smul_eq_mul]
    ring
  have he := projective_zero_card (ZMod p) (Fin 3 → ZMod p) Q hQ (by simp [Q])
  simpa only [Q, sub_eq_zero, conicCount, Nat.card_eq_fintype_card (α := ZMod p),
    ZMod.card] using he

private theorem count_nondegenerate (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (a b c d : ZMod p) (ha : a ≠ 0) (hd : d ≠ 0) (hb : b^2 ≠ 4*a*c) :
    conicCount p a b c d = p + 1 := by
  classical
  have hF : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have h2 := Ring.two_ne_zero hF
  have h4 : (4 : ZMod p) ≠ 0 := by
    simpa only [show (4 : ZMod p) = 2*2 by ring] using mul_ne_zero h2 h2
  have hc := count_relation p a b c d
  have he := Nat.card_congr (completeSquareEquiv (ZMod p) a b c d ha h2)
  rw [he] at hc
  have hz := ternary_card_nonzero (ZMod p) hF (b^2-4*a*c) (4*a*d)
    (sub_ne_zero.mpr hb) (mul_ne_zero (mul_ne_zero h4 ha) hd)
  simp only [ZMod.card] at hz
  rw [← Nat.card_eq_fintype_card] at hz
  rw [hc] at hz
  have hpp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  push_cast [Nat.cast_sub hpp] at hz
  have hp1 : (1 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have heq : (conicCount p a b c d : ℤ) = p + 1 := by nlinarith
  exact_mod_cast heq

private theorem count_degenerate (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (a b c d : ZMod p) (ha : a ≠ 0) (hb : b^2 = 4*a*c) :
    (conicCount p a b c d : ℤ) = p + 1 + p * quadraticChar (ZMod p) (4*a*d) := by
  classical
  have hF : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hc := count_relation p a b c d
  have he := Nat.card_congr (completeSquareEquiv (ZMod p) a b c d ha (Ring.two_ne_zero hF))
  rw [he, hb, sub_self] at hc
  have hz := ternary_card_zero (ZMod p) hF (4*a*d)
  simp only [ZMod.card] at hz
  rw [← Nat.card_eq_fintype_card] at hz
  rw [hc] at hz
  have hpp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  push_cast [Nat.cast_sub hpp] at hz
  have hp1 : (1 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  nlinarith

/-- Exercise 4.1(a): if `p ≠ 2`, `acd ≠ 0` and `b² ≠ 4ac`, then `#C(𝔽_p) = p + 1`. -/
theorem statement_a (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a b c d : ZMod p)
    (hacd : a * c * d ≠ 0) (hb : b ^ 2 ≠ 4 * a * c) :
    conicCount p a b c d = p + 1 := by
  exact count_nondegenerate p hp a b c d
    (left_ne_zero_of_mul (left_ne_zero_of_mul hacd)) (right_ne_zero_of_mul hacd) hb

/-- Exercise 4.1(b), first part: if `p ≠ 2`, `acd ≠ 0` and `b² = 4ac`, then
`#C(𝔽_p) = 1` or `#C(𝔽_p) = 2p + 1`. -/
theorem statement_b (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a b c d : ZMod p)
    (hacd : a * c * d ≠ 0) (hb : b ^ 2 = 4 * a * c) :
    conicCount p a b c d = 1 ∨ conicCount p a b c d = 2 * p + 1 := by
  have hF : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have h2 := Ring.two_ne_zero hF
  have h4 : (4 : ZMod p) ≠ 0 := by
    simpa only [show (4 : ZMod p) = 2*2 by ring] using mul_ne_zero h2 h2
  have ha : a ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hacd)
  have hd : d ≠ 0 := right_ne_zero_of_mul hacd
  have hc := count_degenerate p hp a b c d ha hb
  have hχ := quadraticChar_sq_one (mul_ne_zero (mul_ne_zero h4 ha) hd)
  rcases sq_eq_one_iff.mp hχ with hχ | hχ
  · right
    rw [hχ] at hc
    exact_mod_cast (show (conicCount p a b c d : ℤ) = 2*p+1 by linarith)
  · left
    rw [hχ] at hc
    exact_mod_cast (show (conicCount p a b c d : ℤ) = 1 by linarith)

/-- Exercise 4.1(b), second part: both possibilities of `statement_b` occur for
every odd prime `p`.

FIDELITY: the book first asks for examples for `p = 3` and then to "show that
both possibilities occur for all odd primes"; the latter (stated here) contains
the former as the instance `p = 3`. -/
theorem statement_b_both_occur (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (∃ a b c d : ZMod p, a * c * d ≠ 0 ∧ b ^ 2 = 4 * a * c ∧
      conicCount p a b c d = 1) ∧
    (∃ a b c d : ZMod p, a * c * d ≠ 0 ∧ b ^ 2 = 4 * a * c ∧
      conicCount p a b c d = 2 * p + 1) := by
  classical
  have hF : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have h2 := Ring.two_ne_zero hF
  have hfour : quadraticChar (ZMod p) 4 = 1 := by
    simpa only [show (2 : ZMod p)^2 = 4 by ring] using quadraticChar_sq_one' h2
  obtain ⟨u,hu⟩ := quadraticChar_exists_neg_one hF
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  constructor
  · refine ⟨1,2,1,u, by simpa using hu0, by ring, ?_⟩
    have hc := count_degenerate p hp 1 2 1 u one_ne_zero (by ring)
    simp only [mul_one, map_mul, hfour, hu, one_mul] at hc
    exact_mod_cast (show (conicCount p 1 2 1 u : ℤ) = 1 by linarith)
  · refine ⟨1,2,1,1, by norm_num, by ring, ?_⟩
    have hc := count_degenerate p hp 1 2 1 1 one_ne_zero (by ring)
    simp only [mul_one, hfour] at hc
    exact_mod_cast (show (conicCount p 1 2 1 1 : ℤ) = 2*p+1 by linarith)

end

end SilvermanTate_Ex4_1
