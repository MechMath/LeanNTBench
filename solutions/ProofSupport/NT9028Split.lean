import solutions.ProofSupport.NT9028Arithmetic

namespace NT9028Split

variable (d g : ℕ) (x : ℤ) (hgpos : 0 < g)
  (hd_eq : (d : ℤ) = 3 ^ g - x ^ 2)

noncomputable def evalPlus : ℤ√(-(d : ℤ)) →+* ZMod 3 :=
  Zsqrtd.lift ⟨(x : ZMod 3), by
    have h : (x : ZMod 3)^2 = ((-(d : ℤ)) : ZMod 3) := by
      have he := congrArg (Int.castRingHom (ZMod 3)) hd_eq
      change ((d : ℤ) : ZMod 3) = ((3 ^ g - x ^ 2 : ℤ) : ZMod 3) at he
      have h3 : ((3 : ℤ) : ZMod 3) = 0 := by decide
      have he' : (d : ZMod 3) = -(x : ZMod 3)^2 := by
        simpa [Int.cast_sub, Int.cast_pow, h3, show (3 : ZMod 3) = 0 by decide,
          hgpos.ne'] using he
      simpa only [Int.cast_neg, Int.cast_natCast] using
        (show (x : ZMod 3)^2 = -(d : ZMod 3) by linear_combination he')
    simpa only [Int.cast_neg, pow_two] using h⟩

noncomputable def evalMinus : ℤ√(-(d : ℤ)) →+* ZMod 3 :=
  Zsqrtd.lift ⟨-(x : ZMod 3), by
    have h : (x : ZMod 3)^2 = ((-(d : ℤ)) : ZMod 3) := by
      have he := congrArg (Int.castRingHom (ZMod 3)) hd_eq
      change ((d : ℤ) : ZMod 3) = ((3 ^ g - x ^ 2 : ℤ) : ZMod 3) at he
      have h3 : ((3 : ℤ) : ZMod 3) = 0 := by decide
      have he' : (d : ZMod 3) = -(x : ZMod 3)^2 := by
        simpa [Int.cast_sub, Int.cast_pow, h3, show (3 : ZMod 3) = 0 by decide,
          hgpos.ne'] using he
      simpa only [Int.cast_neg, Int.cast_natCast] using
        (show (x : ZMod 3)^2 = -(d : ZMod 3) by linear_combination he')
    simpa only [Int.cast_neg, neg_mul_neg, pow_two] using h⟩

noncomputable def P : Ideal (ℤ√(-(d : ℤ))) :=
  RingHom.ker (evalPlus d g x hgpos hd_eq)

noncomputable def Q : Ideal (ℤ√(-(d : ℤ))) :=
  RingHom.ker (evalMinus d g x hgpos hd_eq)

theorem plus_surjective : Function.Surjective (evalPlus d g x hgpos hd_eq) := by
  intro y
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective y
  exact ⟨(n : ℤ√(-(d : ℤ))), by simp [evalPlus]⟩

theorem minus_surjective : Function.Surjective (evalMinus d g x hgpos hd_eq) := by
  intro y
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective y
  exact ⟨(n : ℤ√(-(d : ℤ))), by simp [evalMinus]⟩

theorem card_quot_P : Nat.card (ℤ√(-(d : ℤ)) ⧸ P d g x hgpos hd_eq) = 3 := by
  let e := RingHom.quotientKerEquivOfSurjective
    (plus_surjective d g x hgpos hd_eq)
  calc
    Nat.card (ℤ√(-(d : ℤ)) ⧸ P d g x hgpos hd_eq) = Nat.card (ZMod 3) :=
      Nat.card_congr e.toEquiv
    _ = 3 := by simp

theorem P_isMaximal : (P d g x hgpos hd_eq).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (evalPlus d g x hgpos hd_eq)
    (plus_surjective d g x hgpos hd_eq)

theorem Q_isMaximal : (Q d g x hgpos hd_eq).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (evalMinus d g x hgpos hd_eq)
    (minus_surjective d g x hgpos hd_eq)

theorem P_ne_Q (hx3 : ¬ (3 : ℤ) ∣ x) :
    P d g x hgpos hd_eq ≠ Q d g x hgpos hd_eq := by
  intro h
  have hm : Zsqrtd.sqrtd - (x : ℤ√(-(d : ℤ))) ∈ P d g x hgpos hd_eq := by
    simp [P, evalPlus]
  rw [h] at hm
  have hz : (x : ZMod 3) = 0 := by
    have h2 : (2 : ZMod 3) * (x : ZMod 3) = 0 := by
      have hh : -(x : ZMod 3) + -x = 0 := by
        simpa [Q, evalMinus] using hm
      linear_combination -hh
    exact (mul_eq_zero.mp h2).resolve_left (by decide)
  exact hx3 ((ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp hz)

theorem P_coprime_Q (hx3 : ¬ (3 : ℤ) ∣ x) :
    IsCoprime (P d g x hgpos hd_eq) (Q d g x hgpos hd_eq) := by
  apply Ideal.isCoprime_iff_codisjoint.mpr
  exact codisjoint_iff.mpr ((P_isMaximal d g x hgpos hd_eq).coprime_of_ne
    (Q_isMaximal d g x hgpos hd_eq) (P_ne_Q d g x hgpos hd_eq hx3))

theorem P_inf_Q_eq_span_three (hx3 : ¬ (3 : ℤ) ∣ x) :
    P d g x hgpos hd_eq ⊓ Q d g x hgpos hd_eq =
      Ideal.span {(3 : ℤ√(-(d : ℤ)))} := by
  have hxz : (x : ZMod 3) ≠ 0 := by
    intro h
    exact hx3 ((ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp h)
  apply le_antisymm
  · intro y hy
    have hp : y ∈ P d g x hgpos hd_eq := hy.1
    have hq : y ∈ Q d g x hgpos hd_eq := hy.2
    have hplus : (y.re : ZMod 3) + y.im * x = 0 := by
      simpa [P, evalPlus, mul_comm] using hp
    have hminus : (y.re : ZMod 3) + y.im * (-x) = 0 := by
      simpa [Q, evalMinus, mul_comm] using hq
    have him : (y.im : ZMod 3) = 0 := by
      have h2 : ((2 : ZMod 3) * (x : ZMod 3)) * y.im = 0 := by
        linear_combination hplus - hminus
      exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by decide) hxz)
    have hre : (y.re : ZMod 3) = 0 := by linear_combination hplus - him * x
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y.re 3).mp hre
    obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y.im 3).mp him
    rw [Ideal.mem_span_singleton]
    refine ⟨⟨a, b⟩, ?_⟩
    apply Zsqrtd.ext <;> simp [ha, hb, mul_comm]
  · have hP3 : (3 : ℤ√(-(d : ℤ))) ∈ P d g x hgpos hd_eq := by
      simp [P, evalPlus]
      decide
    have hQ3 : (3 : ℤ√(-(d : ℤ))) ∈ Q d g x hgpos hd_eq := by
      simp [Q, evalMinus]
      decide
    intro y hy
    rw [Ideal.mem_span_singleton] at hy
    obtain ⟨z, rfl⟩ := hy
    constructor
    · simpa [mul_comm] using (P d g x hgpos hd_eq).mul_mem_left z hP3
    · simpa [mul_comm] using (Q d g x hgpos hd_eq).mul_mem_left z hQ3

theorem P_mul_Q_eq_span_three (hx3 : ¬ (3 : ℤ) ∣ x) :
    P d g x hgpos hd_eq * Q d g x hgpos hd_eq =
      Ideal.span {(3 : ℤ√(-(d : ℤ)))} := by
  rw [Ideal.mul_eq_inf_of_isCoprime (P_coprime_Q d g x hgpos hd_eq hx3)]
  exact P_inf_Q_eq_span_three d g x hgpos hd_eq hx3

def A : ℤ√(-(d : ℤ)) := (x : ℤ√(-(d : ℤ))) - Zsqrtd.sqrtd
def B : ℤ√(-(d : ℤ)) := (x : ℤ√(-(d : ℤ))) + Zsqrtd.sqrtd

include hd_eq in
theorem A_mul_B : A d x * B d x = (3 : ℤ√(-(d : ℤ))) ^ g := by
  have he : (d : ℤ√(-(d : ℤ))) = (3 : ℤ√(-(d : ℤ))) ^ g -
      (x : ℤ√(-(d : ℤ))) ^ 2 := by
    exact_mod_cast hd_eq
  have hs : (Zsqrtd.sqrtd : ℤ√(-(d : ℤ))) ^ 2 = -(d : ℤ√(-(d : ℤ))) := by
    rw [pow_two, Zsqrtd.dmuld]
    norm_cast
  unfold A B
  calc
    _ = (x : ℤ√(-(d : ℤ))) ^ 2 - (Zsqrtd.sqrtd : ℤ√(-(d : ℤ))) ^ 2 := by ring
    _ = (x : ℤ√(-(d : ℤ))) ^ 2 + d := by rw [hs]; ring
    _ = (3 : ℤ√(-(d : ℤ))) ^ g := by linear_combination he

include hd_eq in
theorem span_A_mul_span_B :
    Ideal.span {A d x} * Ideal.span {B d x} =
      (Ideal.span {(3 : ℤ√(-(d : ℤ)))}) ^ g := by
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_pow,
    A_mul_B d g x hd_eq]

theorem A_mem_P : A d x ∈ P d g x hgpos hd_eq := by
  simp [A, P, evalPlus]

theorem B_mem_Q : B d x ∈ Q d g x hgpos hd_eq := by
  simp [B, Q, evalMinus]

theorem B_not_mem_P (hx3 : ¬ (3 : ℤ) ∣ x) :
    B d x ∉ P d g x hgpos hd_eq := by
  intro h
  have h2 : (2 : ZMod 3) * (x : ZMod 3) = 0 := by
    simpa [B, P, evalPlus, two_mul] using h
  have hxz : (x : ZMod 3) = 0 :=
    (mul_eq_zero.mp h2).resolve_left (by decide)
  exact hx3 ((ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp hxz)

theorem P_coprime_span_B (hx3 : ¬ (3 : ℤ) ∣ x) :
    IsCoprime (P d g x hgpos hd_eq) (Ideal.span {B d x}) := by
  apply Ideal.isCoprime_iff_sup_eq.mpr
  by_contra htop
  have he : P d g x hgpos hd_eq =
      P d g x hgpos hd_eq ⊔ Ideal.span {B d x} :=
    (P_isMaximal d g x hgpos hd_eq).eq_of_le htop le_sup_left
  have hb : B d x ∈ P d g x hgpos hd_eq ⊔ Ideal.span {B d x} :=
    (le_sup_right : Ideal.span {B d x} ≤
      P d g x hgpos hd_eq ⊔ Ideal.span {B d x})
      (Ideal.subset_span (Set.mem_singleton _))
  exact B_not_mem_P d g x hgpos hd_eq hx3 (he.symm ▸ hb)

theorem A_not_mem_Q (hx3 : ¬ (3 : ℤ) ∣ x) :
    A d x ∉ Q d g x hgpos hd_eq := by
  intro h
  have h2 : (2 : ZMod 3) * (x : ZMod 3) = 0 := by
    have hh : (x : ZMod 3) - -x = 0 := by
      simpa [A, Q, evalMinus] using h
    linear_combination hh
  have hxz : (x : ZMod 3) = 0 :=
    (mul_eq_zero.mp h2).resolve_left (by decide)
  exact hx3 ((ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp hxz)

theorem Q_coprime_span_A (hx3 : ¬ (3 : ℤ) ∣ x) :
    IsCoprime (Q d g x hgpos hd_eq) (Ideal.span {A d x}) := by
  apply Ideal.isCoprime_iff_sup_eq.mpr
  by_contra htop
  have he : Q d g x hgpos hd_eq =
      Q d g x hgpos hd_eq ⊔ Ideal.span {A d x} :=
    (Q_isMaximal d g x hgpos hd_eq).eq_of_le htop le_sup_left
  have ha : A d x ∈ Q d g x hgpos hd_eq ⊔ Ideal.span {A d x} :=
    (le_sup_right : Ideal.span {A d x} ≤
      Q d g x hgpos hd_eq ⊔ Ideal.span {A d x})
      (Ideal.subset_span (Set.mem_singleton _))
  exact A_not_mem_Q d g x hgpos hd_eq hx3 (he.symm ▸ ha)

theorem P_power_le_span_A (hx3 : ¬ (3 : ℤ) ∣ x) :
    (P d g x hgpos hd_eq) ^ g ≤ Ideal.span {A d x} := by
  have hprod : Ideal.span {A d x} * Ideal.span {B d x} =
      (P d g x hgpos hd_eq) ^ g * (Q d g x hgpos hd_eq) ^ g := by
    rw [span_A_mul_span_B d g x hd_eq,
      ← P_mul_Q_eq_span_three d g x hgpos hd_eq hx3, mul_pow]
  have hdiv : Ideal.span {A d x} ∣ (P d g x hgpos hd_eq) ^ g *
      (Q d g x hgpos hd_eq) ^ g := by
    rw [← hprod]
    exact dvd_mul_right _ _
  have hc : IsCoprime (Ideal.span {A d x})
      ((Q d g x hgpos hd_eq) ^ g) :=
    (Q_coprime_span_A d g x hgpos hd_eq hx3).symm.pow_right
  obtain ⟨J, hJ⟩ := hc.dvd_of_dvd_mul_right hdiv
  rw [hJ]
  exact Ideal.mul_le_right (I := Ideal.span {A d x}) (J := J)

theorem Q_power_le_span_B (hx3 : ¬ (3 : ℤ) ∣ x) :
    (Q d g x hgpos hd_eq) ^ g ≤ Ideal.span {B d x} := by
  have hprod : Ideal.span {A d x} * Ideal.span {B d x} =
      (P d g x hgpos hd_eq) ^ g * (Q d g x hgpos hd_eq) ^ g := by
    rw [span_A_mul_span_B d g x hd_eq,
      ← P_mul_Q_eq_span_three d g x hgpos hd_eq hx3, mul_pow]
  have hdiv : Ideal.span {B d x} ∣ (P d g x hgpos hd_eq) ^ g *
      (Q d g x hgpos hd_eq) ^ g := by
    rw [← hprod]
    exact dvd_mul_left _ _
  have hc : IsCoprime (Ideal.span {B d x})
      ((P d g x hgpos hd_eq) ^ g) :=
    (P_coprime_span_B d g x hgpos hd_eq hx3).symm.pow_right
  obtain ⟨J, hJ⟩ := hc.dvd_of_dvd_mul_left hdiv
  rw [hJ]
  exact Ideal.mul_le_right (I := Ideal.span {B d x}) (J := J)

end NT9028Split
