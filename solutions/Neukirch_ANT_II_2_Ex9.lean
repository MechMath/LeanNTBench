/- @problem
id:          NT-0336
book:        Neukirch_I_II
source:      Neukirch, Algebraic Number Theory, Ch. I-II, 2.Ex9
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_II_2_Ex9.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/345
upstream:
reviewed_by:
defects:
-/
import Mathlib

/- ═══════════════ II.§2 Exercise 9 — p-adic Weierstrass Preparation: f = p^μ·P·U uniquely (P distinguished, U unit) ═══════════════ -/

namespace II_2_ex9

open Polynomial PowerSeries

private theorem exists_primitive_factor (p : ℕ) [Fact p.Prime]
    (f : PowerSeries ℤ_[p]) (hf : f ≠ 0) :
    ∃ m : ℕ, ∃ g : PowerSeries ℤ_[p],
      f = PowerSeries.C ((p : ℤ_[p]) ^ m) * g ∧
      g.map (IsLocalRing.residue ℤ_[p]) ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, PowerSeries.coeff i f ≠ 0 := by
    by_contra h
    exact hf ((PowerSeries.forall_coeff_eq_zero f).mp (fun j => by
      by_contra hj
      exact h ⟨j, hj⟩))
  let r := (PowerSeries.coeff i f).valuation
  let P : ℕ → Prop := fun n => ∀ j,
    PowerSeries.coeff j f ∈ Ideal.span {(p : ℤ_[p]) ^ n}
  have hP0 : P 0 := by
    intro j
    simp
  have hr : r ≤ (PowerSeries.coeff i f).valuation := le_rfl
  have hnot : ¬ P (r + 1) := by
    intro h
    have hmem := h i
    change PowerSeries.coeff i f ∈ Ideal.span {(p : ℤ_[p]) ^ (r + 1)} at hmem
    rw [PadicInt.mem_span_pow_iff_le_valuation _ hi] at hmem
    omega
  let m := Nat.findGreatest P r
  have hmP : P m := Nat.findGreatest_spec (m := 0) (n := r) (Nat.zero_le _) hP0
  have hmle : m ≤ r := Nat.findGreatest_le r
  have hmax : ∀ ⦃n⦄, m < n → n ≤ r → ¬ P n :=
    (Nat.findGreatest_eq_iff (P := P) (k := r) (m := m)).mp rfl |>.2.2
  have hmnext : ¬ P (m + 1) := by
    by_cases hmr : m = r
    · simpa [hmr] using hnot
    · apply hmax (Nat.lt_succ_self m) (by omega)
  let g : PowerSeries ℤ_[p] := PowerSeries.mk fun j =>
    Classical.choose (Ideal.mem_span_singleton.mp (hmP j))
  have hgcoeff (j : ℕ) :
      PowerSeries.coeff j f = (p : ℤ_[p]) ^ m * PowerSeries.coeff j g := by
    simp only [g, PowerSeries.coeff_mk]
    exact Classical.choose_spec (Ideal.mem_span_singleton.mp (hmP j))
  have hfg : f = PowerSeries.C ((p : ℤ_[p]) ^ m) * g := by
    apply PowerSeries.ext
    intro j
    rw [PowerSeries.coeff_C_mul]
    exact hgcoeff j
  have hgmap : g.map (IsLocalRing.residue ℤ_[p]) ≠ 0 := by
    intro hz
    have hmemg (j : ℕ) : PowerSeries.coeff j g ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      have hzero := congrArg (PowerSeries.coeff j) hz
      rw [PowerSeries.coeff_map] at hzero
      exact (Ideal.Quotient.eq_zero_iff_mem).mp hzero
    rw [PadicInt.maximalIdeal_eq_span_p] at hmemg
    have hPnext : P (m + 1) := by
      intro j
      have hdiv : (p : ℤ_[p]) ∣ PowerSeries.coeff j g := by
        exact Ideal.mem_span_singleton.mp (hmemg j)
      rcases hdiv with ⟨a, ha⟩
      rw [hgcoeff j, ha]
      apply Ideal.mem_span_singleton.mpr
      refine ⟨a, ?_⟩
      rw [← mul_assoc, ← pow_succ]
    exact hmnext hPnext
  exact ⟨m, g, hfg, hgmap⟩

private theorem primitive_scale_exponent_unique (p : ℕ) [Fact p.Prime]
    (m n : ℕ) (a b : PowerSeries ℤ_[p])
    (ha : a.map (IsLocalRing.residue ℤ_[p]) ≠ 0)
    (hb : b.map (IsLocalRing.residue ℤ_[p]) ≠ 0)
    (h : (PowerSeries.C (p : ℤ_[p])) ^ m * a =
      (PowerSeries.C (p : ℤ_[p])) ^ n * b) : m = n := by
  classical
  have hpC : PowerSeries.C (p : ℤ_[p]) ≠ (0 : PowerSeries ℤ_[p]) := by
    intro hz
    have hp0 : p ≠ 0 := (Fact.out : Nat.Prime p).ne_zero
    have hpcast : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp0
    exact hpcast (by simpa using congrArg (PowerSeries.coeff 0) hz)
  have hpmax : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton.mpr ⟨1, by simp⟩
  have hres : IsLocalRing.residue ℤ_[p] (p : ℤ_[p]) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).2 hpmax
  have hmap_p : (PowerSeries.C (p : ℤ_[p])).map (IsLocalRing.residue ℤ_[p]) = 0 := by
    rw [PowerSeries.map_C, hres]
    simp
  rcases lt_trichotomy m n with hmn | heq | hnm
  · have hmn' : m ≤ n := Nat.le_of_lt hmn
    have hPow : n = m + (n - m) := (Nat.add_sub_of_le hmn').symm
    have h' : (PowerSeries.C (p : ℤ_[p])) ^ m * a =
        (PowerSeries.C (p : ℤ_[p])) ^ m *
          ((PowerSeries.C (p : ℤ_[p])) ^ (n - m) * b) := by
      rw [hPow, pow_add] at h
      simpa [mul_assoc] using h
    have hcancel := mul_left_cancel₀ (pow_ne_zero m hpC) h'
    have hz := congrArg (PowerSeries.map (IsLocalRing.residue ℤ_[p])) hcancel
    have : a.map (IsLocalRing.residue ℤ_[p]) = 0 := by
      rw [map_mul, map_pow, hmap_p] at hz
      rw [zero_pow (Nat.sub_ne_zero_of_lt hmn), zero_mul] at hz
      exact hz
    exact (ha this).elim
  · exact heq
  · have hnm' : n ≤ m := Nat.le_of_lt hnm
    have hPow : m = n + (m - n) := (Nat.add_sub_of_le hnm').symm
    have h' : (PowerSeries.C (p : ℤ_[p])) ^ n * b =
        (PowerSeries.C (p : ℤ_[p])) ^ n *
          ((PowerSeries.C (p : ℤ_[p])) ^ (m - n) * a) := by
      rw [hPow, pow_add] at h
      simpa [mul_assoc] using h.symm
    have hcancel := mul_left_cancel₀ (pow_ne_zero n hpC) h'
    have hz := congrArg (PowerSeries.map (IsLocalRing.residue ℤ_[p])) hcancel
    have : b.map (IsLocalRing.residue ℤ_[p]) = 0 := by
      rw [map_mul, map_pow, hmap_p] at hz
      rw [zero_pow (Nat.sub_ne_zero_of_lt hnm), zero_mul] at hz
      exact hz
    exact (hb this).elim

/-- §2 Exercise 9 (p-adic Weierstrass Preparation Theorem).

Every nonzero power series `f = Σ aᵥ Xᵛ ∈ ℤ_[p]⟦X⟧` admits a *unique* representation
`f = pᵐ · P(X) · U(X)`, where `U` is a unit of `ℤ_[p]⟦X⟧` and `P ∈ ℤ_[p][X]` is a
monic polynomial with `P ≡ Xⁿ mod p` (`n = deg P`).

The condition `P ≡ Xⁿ mod p` for a monic `P` of degree `n` is encoded exactly as
"`P` is *distinguished* at the maximal ideal `(p)` of `ℤ_[p]`", i.e.
`P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])`.  The Mathlib predicate
`Polynomial.IsDistinguishedAt I` bundles `P` monic together with
`∀ i < P.natDegree, P.coeff i ∈ I`; for `I = maximalIdeal ℤ_[p]` this is exactly
"`P` is monic and every lower coefficient is divisible by `p`" (so `P` reduces to
`Xⁿ` modulo `pℤ_[p][X]`), since `PadicInt.maximalIdeal_eq_span_p` together with
`Ideal.mem_span_singleton` give `x ∈ maximalIdeal ℤ_[p] ↔ (p : ℤ_[p]) ∣ x`.

The unique datum is the triple `(m, P, U) : ℕ × ℤ_[p][X] × (ℤ_[p]⟦X⟧)ˣ`. -/
theorem statement (p : ℕ) [Fact p.Prime] (f : PowerSeries ℤ_[p]) (hf : f ≠ 0) :
    ∃! data : ℕ × Polynomial ℤ_[p] × (PowerSeries ℤ_[p])ˣ,
      data.2.1.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) ∧
      f = (p : PowerSeries ℤ_[p]) ^ data.1 *
            (data.2.1 : PowerSeries ℤ_[p]) * (data.2.2 : PowerSeries ℤ_[p]) := by
  classical
  obtain ⟨m, g, hfg, hg⟩ := exists_primitive_factor p f hf
  obtain ⟨P, u, hW⟩ := g.exists_isWeierstrassFactorization hg
  let v : (PowerSeries ℤ_[p])ˣ := hW.isUnit.unit
  let data : ℕ × Polynomial ℤ_[p] × (PowerSeries ℤ_[p])ˣ := (m, P, v)
  have hv : (v : PowerSeries ℤ_[p]) = u := IsUnit.unit_spec hW.isUnit
  have hrepr : f = (PowerSeries.C (p : ℤ_[p])) ^ m *
      ((P : PowerSeries ℤ_[p]) * u) := by
    calc
      f = PowerSeries.C ((p : ℤ_[p]) ^ m) * g := hfg
      _ = PowerSeries.C ((p : ℤ_[p]) ^ m) * ((P : PowerSeries ℤ_[p]) * u) := by
        rw [hW.eq_mul]
      _ = (PowerSeries.C (p : ℤ_[p])) ^ m *
          ((P : PowerSeries ℤ_[p]) * u) := by rw [← map_pow]
  have hfac : ∃! data : ℕ × Polynomial ℤ_[p] × (PowerSeries ℤ_[p])ˣ,
      data.2.1.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) ∧
      f = (p : PowerSeries ℤ_[p]) ^ data.1 *
            (data.2.1 : PowerSeries ℤ_[p]) * (data.2.2 : PowerSeries ℤ_[p]) := by
    refine ⟨data, ?_, ?_⟩
    · constructor
      · exact hW.isDistinguishedAt
      · calc
          f = (PowerSeries.C (p : ℤ_[p])) ^ m *
              ((P : PowerSeries ℤ_[p]) * u) := hrepr
          _ = (PowerSeries.C (p : ℤ_[p])) ^ m *
              (P : PowerSeries ℤ_[p]) * (v : PowerSeries ℤ_[p]) := by
                rw [hv, mul_assoc]
          _ = (p : PowerSeries ℤ_[p]) ^ data.1 *
              (data.2.1 : PowerSeries ℤ_[p]) * (data.2.2 : PowerSeries ℤ_[p]) := by
                rfl
    · intro d hd
      rcases d with ⟨n, Q, V⟩
      rcases hd with ⟨hQ, hEq⟩
      let a : PowerSeries ℤ_[p] := (P : PowerSeries ℤ_[p]) * u
      let b : PowerSeries ℤ_[p] := (Q : PowerSeries ℤ_[p]) * (V : PowerSeries ℤ_[p])
      have ha : a.map (IsLocalRing.residue ℤ_[p]) ≠ 0 := by
        dsimp [a]
        rw [← hW.eq_mul]
        exact hW.map_ne_zero
      have Hq : b.IsWeierstrassFactorization Q (V : PowerSeries ℤ_[p]) := by
        exact ⟨hQ, V.isUnit, rfl⟩
      have hb : b.map (IsLocalRing.residue ℤ_[p]) ≠ 0 := Hq.map_ne_zero
      have hscale : (PowerSeries.C (p : ℤ_[p])) ^ m * a =
          (PowerSeries.C (p : ℤ_[p])) ^ n * b := by
        dsimp [a, b]
        calc
          (PowerSeries.C (p : ℤ_[p])) ^ m * ((P : PowerSeries ℤ_[p]) * u) = f := hrepr.symm
          _ = (PowerSeries.C (p : ℤ_[p])) ^ n * ((Q : PowerSeries ℤ_[p]) * (V : PowerSeries ℤ_[p])) := by
            simpa [mul_assoc] using hEq
      have hmn : m = n := primitive_scale_exponent_unique p m n a b ha hb hscale
      have hpC : PowerSeries.C (p : ℤ_[p]) ≠ (0 : PowerSeries ℤ_[p]) := by
        intro hz
        have hpcast : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
        exact hpcast (by simpa using congrArg (PowerSeries.coeff 0) hz)
      have hcancel : a = b := by
        apply mul_left_cancel₀ (pow_ne_zero m hpC)
        simpa [hmn] using hscale
      have H1 : a.IsWeierstrassFactorization P u := by
        exact ⟨hW.isDistinguishedAt, hW.isUnit, rfl⟩
      have H2 : a.IsWeierstrassFactorization Q (V : PowerSeries ℤ_[p]) := by
        exact ⟨hQ, V.isUnit, hcancel⟩
      have hpair := H1.elim H2
      have hV : v = V := by
        apply Units.ext
        change (v : PowerSeries ℤ_[p]) = (V : PowerSeries ℤ_[p])
        rw [hv, hpair.2]
      simp [data, hmn, hpair.1, hV]
  exact hfac

end II_2_ex9
