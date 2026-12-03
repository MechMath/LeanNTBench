import Mathlib

namespace JonesJones_Ex_7_19

open scoped BigOperators

namespace ENT_7_ex19

private lemma no_square_between (x m n : ℤ) (hm : 0 ≤ m)
    (hlo : m ^ 2 < n) (hhi : n < (m + 1) ^ 2) : x ^ 2 ≠ n := by
  intro hx
  by_cases h₁ : x ≤ m
  · by_cases h₂ : -m ≤ x
    · nlinarith [sq_nonneg (m - x), sq_nonneg (m + x)]
    · have : x ≤ -m - 1 := by omega
      nlinarith [sq_nonneg (x + m + 1)]
  · have : m + 1 ≤ x := by omega
    nlinarith [sq_nonneg (x - m - 1)]

private lemma padic_square_lift {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (c a : ℤ) (hmod : (a : ZMod p) ^ 2 = (c : ZMod p))
    (ha : (a : ZMod p) ≠ 0) : ∃ z : ℤ_[p], z ^ 2 = c := by
  let F : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C c
  have hev : Polynomial.aeval (a : ℤ_[p]) F = (a : ℤ_[p]) ^ 2 - c := by
    simp [F]
  have hderv : Polynomial.aeval (a : ℤ_[p]) F.derivative = 2 * (a : ℤ_[p]) := by
    simp [F, pow_succ, two_mul]
  have hmod' : PadicInt.toZMod ((a : ℤ_[p]) ^ 2 - (c : ℤ_[p])) = 0 := by
    simpa using sub_eq_zero.mpr hmod
  have hdiv : (p : ℤ_[p]) ∣ (a : ℤ_[p]) ^ 2 - (c : ℤ_[p]) := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod, RingHom.mem_ker]
    exact hmod'
  have hsmall : ‖(a : ℤ_[p]) ^ 2 - (c : ℤ_[p])‖ < 1 :=
    (PadicInt.norm_lt_one_iff_dvd _).2 hdiv
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).1 h
    rcases (Nat.dvd_prime Nat.prime_two).1 this with h | h
    · exact (Fact.out : p.Prime).ne_one h
    · exact hp2 h
  have hdermod : PadicInt.toZMod (2 * (a : ℤ_[p])) ≠ 0 := by
    rw [map_mul, mul_ne_zero_iff]
    exact ⟨by simpa only [map_ofNat] using h2, by simpa only [map_intCast] using ha⟩
  have hderdiv : ¬ (p : ℤ_[p]) ∣ 2 * (a : ℤ_[p]) := by
    intro h
    apply hdermod
    have : 2 * (a : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [PadicInt.maximalIdeal_eq_span_p]
      exact Ideal.mem_span_singleton.mpr h
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at this
    exact this
  have hdernorm : ‖2 * (a : ℤ_[p])‖ = 1 := by
    have hle := PadicInt.norm_le_one (2 * (a : ℤ_[p]))
    rcases hle.lt_or_eq with hlt | heq
    · exact False.elim (hderdiv ((PadicInt.norm_lt_one_iff_dvd _).1 hlt))
    · exact heq
  have hnorm : ‖Polynomial.aeval (a : ℤ_[p]) F‖ <
      ‖Polynomial.aeval (a : ℤ_[p]) F.derivative‖ ^ 2 := by
    simpa [hev, hderv, hdernorm] using hsmall
  obtain ⟨z, hz, _, _, _⟩ := hensels_lemma hnorm
  refine ⟨z, ?_⟩
  exact sub_eq_zero.mp (by simpa [F] using hz)

private lemma zmod_pow_square {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (c a : ℤ) (hmod : (a : ZMod p) ^ 2 = (c : ZMod p))
    (ha : (a : ZMod p) ≠ 0) (k : ℕ) :
    ∃ x : ZMod (p ^ k), x ^ 2 = c := by
  obtain ⟨z, hz⟩ := padic_square_lift hp2 c a hmod ha
  refine ⟨PadicInt.toZModPow k z, ?_⟩
  simpa only [map_pow, map_intCast] using congrArg (PadicInt.toZModPow k) hz

private lemma two_padic_41 : ∃ z : ℤ_[2], z ^ 2 = 41 := by
  let F : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C 41
  have hev : Polynomial.aeval (3 : ℤ_[2]) F = -32 := by
    simp only [F, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    norm_num
  have hderv : Polynomial.aeval (3 : ℤ_[2]) F.derivative = 6 := by
    simp [F, pow_succ]
    norm_num
  have hnorm : ‖Polynomial.aeval (3 : ℤ_[2]) F‖ <
      ‖Polynomial.aeval (3 : ℤ_[2]) F.derivative‖ ^ 2 := by
    rw [hev, hderv]
    have hnorm3 : ‖(3 : ℤ_[2])‖ = 1 := (PadicInt.norm_natCast_eq_one_iff).2 (by decide)
    have hnorm2 : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := PadicInt.norm_p
    have h32 : (-32 : ℤ_[2]) = -((2 : ℤ_[2]) ^ 5) := by norm_num
    have h6 : (6 : ℤ_[2]) = (2 : ℤ_[2]) * 3 := by norm_num
    rw [h32, h6, norm_neg, norm_pow, norm_mul, hnorm2, hnorm3]
    norm_num
  obtain ⟨z, hz, _, _, _⟩ := hensels_lemma hnorm
  refine ⟨z, ?_⟩
  exact sub_eq_zero.mp (by simpa only [F, map_sub, map_pow, Polynomial.aeval_X,
    Polynomial.aeval_C] using hz)

private lemma odd_square_choice (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ c : ℕ, (c = 5 ∨ c = 41 ∨ c = 205) ∧
      IsSquare (c : ZMod p) ∧ (c : ZMod p) ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hp5 : p = 5
  · subst p
    refine ⟨41, Or.inr (Or.inl rfl), ⟨1, by decide +revert⟩, by decide +revert⟩
  by_cases hp41 : p = 41
  · subst p
    refine ⟨5, Or.inl rfl, ⟨13, by decide +revert⟩, by decide +revert⟩
  have h5 : (5 : ZMod p) ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime Nat.prime_five).1 ((ZMod.natCast_eq_zero_iff 5 p).1 h) with h | h
    · exact hp.ne_one h
    · exact hp5 h
  have h41 : (41 : ZMod p) ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 41)).1
        ((ZMod.natCast_eq_zero_iff 41 p).1 h) with h | h
    · exact hp.ne_one h
    · exact hp41 h
  by_cases hs5 : IsSquare (5 : ZMod p)
  · exact ⟨5, Or.inl rfl, hs5, h5⟩
  by_cases hs41 : IsSquare (41 : ZMod p)
  · exact ⟨41, Or.inr (Or.inl rfl), hs41, h41⟩
  have h205 : (205 : ZMod p) ≠ 0 := by
    convert mul_ne_zero h5 h41 using 1; norm_num
  have hleg5 : legendreSym p 5 = -1 := (legendreSym.eq_neg_one_iff' p).2 hs5
  have hleg41 : legendreSym p 41 = -1 := (legendreSym.eq_neg_one_iff' p).2 hs41
  have hleg205 : legendreSym p 205 = 1 := by
    convert legendreSym.mul p 5 41 using 1; norm_num [hleg5, hleg41]
  exact ⟨205, Or.inr (Or.inr rfl), (legendreSym.eq_one_iff' p h205).1 hleg205,
    h205⟩

private def rootable (n : ℕ) : Prop :=
  ∃ x : ZMod n, (x ^ 2 - 5) * (x ^ 2 - 41) * (x ^ 2 - 205) = 0

private lemma rootable_one : rootable 1 := by
  refine ⟨0, ?_⟩
  exact Subsingleton.elim _ _

private lemma rootable_mul {m n : ℕ} (hc : m.Coprime n)
    (hm : rootable m) (hn : rootable n) : rootable (m * n) := by
  obtain ⟨x, hx⟩ := hm
  obtain ⟨y, hy⟩ := hn
  let e := ZMod.chineseRemainder hc
  refine ⟨e.symm (x, y), ?_⟩
  apply e.injective
  simp only [map_mul, map_sub, map_pow, map_ofNat, map_zero,
    RingEquiv.apply_symm_apply]
  exact Prod.ext hx hy

private lemma rootable_prime_pow (p k : ℕ) (hp : p.Prime) : rootable (p ^ k) := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst p
    obtain ⟨z, hz⟩ := two_padic_41
    refine ⟨PadicInt.toZModPow k z, ?_⟩
    have h41 : (PadicInt.toZModPow k z) ^ 2 = (41 : ZMod (2 ^ k)) := by
      simpa only [map_pow, map_ofNat] using congrArg (PadicInt.toZModPow k) hz
    simp [h41]
  · obtain ⟨c, hc, hs, hcz⟩ := odd_square_choice p hp hp2
    obtain ⟨u, hu⟩ := hs
    let a : ℤ := u.val
    have ha : (a : ZMod p) = u := by simp [a]
    have haroot : (a : ZMod p) ^ 2 = (c : ZMod p) := by
      simpa [ha, pow_two] using hu.symm
    have hunz : u ≠ 0 := by
      intro hu0
      apply hcz
      simpa [hu0] using hu
    have hanz : (a : ZMod p) ≠ 0 := by simpa [ha] using hunz
    have haroot' : (a : ZMod p) ^ 2 = ((c : ℤ) : ZMod p) := by
      exact_mod_cast haroot
    obtain ⟨z, hz⟩ := zmod_pow_square hp2 (c : ℤ) a haroot' hanz k
    refine ⟨z, ?_⟩
    rcases hc with rfl | rfl | rfl
    · simp [hz]
    · simp [hz]
    · simp [hz]

private lemma rootable_all (n : ℕ) (hn : 1 ≤ n) : rootable n := by
  have hall : ∀ m : ℕ, m ≠ 0 → rootable m :=
    Nat.recOnPosPrimePosCoprime
      (fun p k hp _ _ => rootable_prime_pow p k hp)
      (by intro h; exact (h rfl).elim)
      (by intro _; exact rootable_one)
      (fun a b ha hb hc hma hmb hab =>
        rootable_mul hc (hma (by omega)) (hmb (by omega)))
  exact hall n (by omega)

theorem statement_a (x : ℤ) :
    (x ^ 2 - 5) * (x ^ 2 - 41) * (x ^ 2 - 205) ≠ 0 := by
  have h5 : x ^ 2 ≠ 5 := no_square_between x 2 5 (by norm_num) (by norm_num) (by norm_num)
  have h41 : x ^ 2 ≠ 41 := no_square_between x 6 41 (by norm_num) (by norm_num) (by norm_num)
  have h205 : x ^ 2 ≠ 205 := no_square_between x 14 205 (by norm_num) (by norm_num) (by norm_num)
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h5) (sub_ne_zero.mpr h41))
    (sub_ne_zero.mpr h205)

theorem statement_b (n : ℕ) (hn : 1 ≤ n) :
    ∃ x : ZMod n, (x ^ 2 - 5) * (x ^ 2 - 41) * (x ^ 2 - 205) = 0 := by
  exact rootable_all n hn

end ENT_7_ex19

end JonesJones_Ex_7_19
