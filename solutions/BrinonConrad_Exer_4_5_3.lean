/- @problem
id:          NT-0141
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Exer.4.5.3, p. 65
difficulty:  hard
status:      in-review
issue:       https://github.com/EonMath/LeanNTBench/issues/151
origin:      NTbenchmark@21f1a31:hard/BrinonConrad_Exer_4_5_3.lean
targets:     exer_4_5_3_2_disproof
interface:   none
defects:     source-erratum-disclosed
-/
import Mathlib

set_option autoImplicit false



-- Literal source-disproof benchmark signature and public definitions.


set_option autoImplicit false

namespace BrinonConrad_Exer_4_5_3

namespace PAdicHodge.Section04

local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

variable (R : Type*) [CommRing R] [IsDomain R] [ValuationRing R] [CharP R 3]
  [TopologicalSpace R] [IsTopologicalRing R]

/-- Frobenius on a perfect characteristic-three valuation ring. -/
noncomputable def frobeniusEquiv
    (hperf : Function.Bijective (fun x : R => x ^ 3)) : R ≃+* R :=
  RingEquiv.ofBijective (frobenius R 3) (by
    simpa only [frobenius_def] using hperf)

/-- The source notation `𝒶^(3^j)` for an integer `j`: transport the ideal by
the corresponding integer iterate of Frobenius. -/
noncomputable def idealFrobZ
    (hperf : Function.Bijective (fun x : R => x ^ 3))
    (j : ℤ) (I : Ideal R) : Ideal R :=
  Ideal.map (((frobeniusEquiv R hperf) ^ j).toRingHom) I

abbrev W := WittVector 3 R
abbrev WRQ := Localization.Away (3 : W R)

/-- `W(J)`: Witt vectors all of whose components belong to `J`. -/
def WittIdeal (J : Ideal R) : Set (W R) := {w | ∀ n, w.coeff n ∈ J}

/-- The displayed source neighborhoods
`U_{N,𝒶} = ⋃_{j > -N} (3^(-j) W(𝒶^(3^j)) + 3^N W(R))`. -/
noncomputable def U_NA
    (hperf : Function.Bijective (fun x : R => x ^ 3))
    (N : ℕ) (I : Ideal R) : Set (WRQ R) :=
  {x | ∃ j : ℤ, -(N : ℤ) < j ∧
    ∃ w ∈ WittIdeal R (idealFrobZ R hperf j I),
      ∃ s : W R,
        x = (if 0 ≤ j then IsLocalization.Away.invSelf (3 : W R) ^ j.toNat
          else algebraMap (W R) (WRQ R) ((3 : W R) ^ (-j).toNat)) *
            algebraMap (W R) (WRQ R) w
          + algebraMap (W R) (WRQ R) ((3 : W R) ^ N) *
            algebraMap (W R) (WRQ R) s}

end PAdicHodge.Section04
end BrinonConrad_Exer_4_5_3

namespace NT0141ReferenceProof

namespace PAdicHodge.Section04

local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

variable (R : Type*) [CommRing R] [IsDomain R] [ValuationRing R] [CharP R 3]
  [TopologicalSpace R] [IsTopologicalRing R]
  (hperf : Function.Bijective (fun x : R => x ^ 3))

noncomputable def frobeniusEquiv : R ≃+* R :=
  RingEquiv.ofBijective (frobenius R 3) (by
    simpa only [frobenius_def] using hperf)

noncomputable def idealFrobZ (j : ℤ) (I : Ideal R) : Ideal R :=
  Ideal.map (((frobeniusEquiv R hperf) ^ j).toRingHom) I

abbrev W := WittVector 3 R
abbrev WRQ := Localization.Away (3 : W R)

def WittIdeal (J : Ideal R) : Set (W R) := {w | ∀ n, w.coeff n ∈ J}

noncomputable def U_NA (N : ℕ) (I : Ideal R) : Set (WRQ R) :=
  {x | ∃ j : ℤ, -(N : ℤ) < j ∧
    ∃ w ∈ WittIdeal R (idealFrobZ R hperf j I),
      ∃ s : W R,
        x = (if 0 ≤ j then IsLocalization.Away.invSelf (3 : W R) ^ j.toNat
          else algebraMap (W R) (WRQ R) ((3 : W R) ^ (-j).toNat)) * algebraMap (W R) (WRQ R) w
          + algebraMap (W R) (WRQ R) ((3 : W R) ^ N) * algebraMap (W R) (WRQ R) s}

variable {R} {hperf}

private lemma idealFrobZ_span (r : R) (n : ℕ) :
    idealFrobZ R hperf (n : ℤ) (Ideal.span {r}) = Ideal.span {r ^ (3 ^ n)} := by
  rw [idealFrobZ, zpow_natCast, Ideal.map_span]
  congr 1
  apply Set.image_singleton.trans
  congr 2
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ']
      change frobeniusEquiv R hperf ((frobeniusEquiv R hperf ^ n) r) = _
      change frobeniusEquiv R hperf (((frobeniusEquiv R hperf ^ n).toRingHom) r) = _
      rw [ih]
      change (r ^ 3 ^ n) ^ 3 = r ^ 3 ^ (n + 1)
      rw [← pow_mul, pow_succ]

private lemma pow_not_mem (r : R) (hr0 : r ≠ 0) (hru : ¬ IsUnit r) (n : ℕ) :
    r ^ (6 * 3 ^ n) ∉ Ideal.span {r ^ (9 * 3 ^ n)} := by
  rw [Ideal.mem_span_singleton]
  intro h
  have hdvd : r ^ (9 * 3 ^ n) ∣ r ^ (6 * 3 ^ n) := h
  rw [pow_dvd_pow_iff hr0 hru] at hdvd
  have hp : 0 < 3 ^ n := pow_pos (by omega) _
  omega

private lemma pow_mul_inv_pow (n : ℕ) :
    algebraMap (W R) (WRQ R) (3 : W R) ^ n * IsLocalization.Away.invSelf (3 : W R) ^ n = 1 := by
  rw [← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]

private lemma clear_square (T : W R) (j : ℕ) :
    algebraMap (W R) (WRQ R) (3 : W R) ^ (j + 2) *
      (IsLocalization.Away.invSelf (3 : W R) * algebraMap (W R) (WRQ R) T) ^ 2 =
      algebraMap (W R) (WRQ R) ((3 : W R) ^ j * T ^ 2) := by
  rw [map_mul, map_pow]
  have h2 := pow_mul_inv_pow (R := R) 2
  rw [pow_add, mul_pow]
  calc
    _ = algebraMap (W R) (WRQ R) (3 : W R) ^ j *
        (algebraMap (W R) (WRQ R) (3 : W R) ^ 2 * IsLocalization.Away.invSelf (3 : W R) ^ 2) *
        algebraMap (W R) (WRQ R) T ^ 2 := by ring
    _ = _ := by rw [h2]; simp

private lemma clear_witness (w s : W R) (j : ℕ) :
    algebraMap (W R) (WRQ R) (3 : W R) ^ (j + 2) *
      (IsLocalization.Away.invSelf (3 : W R) ^ j * algebraMap (W R) (WRQ R) w +
        algebraMap (W R) (WRQ R) ((3 : W R) ^ 1) * algebraMap (W R) (WRQ R) s) =
      algebraMap (W R) (WRQ R) ((3 : W R) ^ 2 * w + (3 : W R) ^ (j + 3) * s) := by
  rw [map_add, map_mul, map_mul, map_pow, map_pow, map_pow]
  have h := pow_mul_inv_pow (R := R) j
  calc
    _ = (algebraMap (W R) (WRQ R) (3 : W R) ^ j * IsLocalization.Away.invSelf (3 : W R) ^ j) *
          algebraMap (W R) (WRQ R) (3 : W R) ^ 2 * algebraMap (W R) (WRQ R) w +
        algebraMap (W R) (WRQ R) (3 : W R) ^ (j + 3) * algebraMap (W R) (WRQ R) s := by ring
    _ = _ := by rw [h]; simp

private lemma prefix_add_right (x y : W R) (k : ℕ)
    (hy : ∀ i < k, y.coeff i = 0) : ∀ i < k, (x + y).coeff i = x.coeff i := by
  rw [WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero]
  simpa using hy

private lemma teich_r3_mem (r : R) (n : ℕ) :
    (WittVector.teichmuller 3 (r ^ 3)).coeff n ∈
      idealFrobZ R hperf 1 (Ideal.span {r}) := by
  have heq := idealFrobZ_span (hperf := hperf) r 1
  norm_num at heq
  rw [heq]
  by_cases hn : n = 0
  · subst n
    simp only [WittVector.teichmuller_coeff_zero, pow_one]
    exact Ideal.subset_span (Set.mem_singleton _)
  · rw [WittVector.teichmuller_coeff_pos _ _ _ (Nat.pos_of_ne_zero hn)]
    exact (Ideal.span {r ^ 3}).zero_mem

private lemma q_mem (r : R) :
    IsLocalization.Away.invSelf (3 : W R) *
      algebraMap (W R) (WRQ R) (WittVector.teichmuller 3 (r ^ 3)) ∈
        U_NA R hperf 1 (Ideal.span {r}) := by
  refine ⟨1, by norm_num, WittVector.teichmuller 3 (r ^ 3), ?_, 0, ?_⟩
  · simpa [WittIdeal] using teich_r3_mem (hperf := hperf) r
  · norm_num [show (0 : ℤ) ≤ 1 by norm_num]

private lemma q_sq_not_mem (r : R) (hr0 : r ≠ 0) (hru : ¬ IsUnit r) :
    (IsLocalization.Away.invSelf (3 : W R) *
      algebraMap (W R) (WRQ R) (WittVector.teichmuller 3 (r ^ 3))) ^ 2 ∉
        U_NA R hperf 1 (Ideal.span {r}) := by
  intro h
  obtain ⟨j, hj, w, hw, s, heq⟩ := h
  have hj0 : 0 ≤ j := by omega
  have hjnat : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj0
  have heq' := congrArg (fun z : WRQ R => algebraMap (W R) (WRQ R) (3 : W R) ^ (j.toNat + 2) * z) heq
  rw [if_pos hj0] at heq'
  dsimp only at heq'
  rw [clear_square, clear_witness] at heq'
  have hpW : (3 : W R) ≠ 0 := by
    intro hzero
    have hc := congrArg (fun z : W R => z.coeff 1) hzero
    change (3 : W R).coeff 1 = (0 : W R).coeff 1 at hc
    have h3 := WittVector.coeff_p 3 R 1
    have hh : ((3 : ℕ) : W R) = (3 : W R) := by norm_num
    rw [hh, hzero] at h3
    have hz : (0 : W R).coeff 1 = (0 : R) := WittVector.zero_coeff 3 R 1
    rw [hz] at h3
    exact (zero_ne_one : (0 : R) ≠ 1) (by simpa using h3)
  have hinj : Function.Injective (algebraMap (W R) (WRQ R)) :=
    IsLocalization.injective (WRQ R) (powers_le_nonZeroDivisors_of_noZeroDivisors hpW)
  have hW : (3 : W R) ^ j.toNat * (WittVector.teichmuller 3 (r ^ 3)) ^ 2 =
      (3 : W R) ^ 2 * w + (3 : W R) ^ (j.toNat + 3) * s := hinj heq'
  have hteich : (WittVector.teichmuller 3 (r ^ 3)) ^ 2 =
      WittVector.teichmuller 3 (r ^ 6) := by
    rw [← map_pow]
    congr 1
    ring
  rw [hteich] at hW
  have hprefix := prefix_add_right ((3 : W R) ^ 2 * w) ((3 : W R) ^ (j.toNat + 3) * s)
    (j.toNat + 3) (by
      intro i hi
      rw [mul_comm]
      exact WittVector.mul_pow_charP_coeff_zero s hi)
  have hcoord := congrArg (fun z : W R => z.coeff j.toNat) hW
  change ((3 : W R) ^ j.toNat * WittVector.teichmuller 3 (r ^ 6)).coeff j.toNat =
    ((3 : W R) ^ 2 * w + (3 : W R) ^ (j.toNat + 3) * s).coeff j.toNat at hcoord
  rw [hprefix j.toNat (by omega)] at hcoord
  rw [mul_comm ((3 : W R) ^ j.toNat)] at hcoord
  have htc : ((WittVector.teichmuller 3 (r ^ 6)) * (3 : W R) ^ j.toNat).coeff j.toNat =
      (r ^ 6) ^ 3 ^ j.toNat := by
    convert WittVector.teichmuller_mul_pow_coeff (p := 3) j.toNat (r ^ 6) using 1 <;> norm_num
  rw [htc] at hcoord
  by_cases hj2 : j.toNat < 2
  · have hz : (w * (3 : W R) ^ 2).coeff j.toNat = 0 :=
      WittVector.mul_pow_charP_coeff_zero w hj2
    rw [mul_comm ((3 : W R) ^ 2)] at hcoord
    rw [hz] at hcoord
    exact (pow_ne_zero _ (pow_ne_zero 6 hr0)) hcoord
  · have h2j : 2 ≤ j.toNat := Nat.le_of_not_gt hj2
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2j
    rw [hk] at hcoord
    have hcoeff : (w * (3 : W R) ^ 2).coeff (k + 2) = w.coeff k ^ 9 := by
      convert WittVector.mul_pow_charP_coeff_succ (p := 3) w (m := k) (n := 2) using 1 <;> norm_num
    rw [mul_comm ((3 : W R) ^ 2)] at hcoord
    have hcoord' : (r ^ 6) ^ 3 ^ (2 + k) = (w * (3 : W R) ^ 2).coeff (k + 2) := by
      simpa [Nat.add_comm] using hcoord
    rw [hcoeff] at hcoord'
    have hwk : w.coeff k ∈ Ideal.span {r ^ (3 ^ (k + 2))} := by
      have hwk' := hw k
      rw [← hjnat] at hwk'
      rw [hk, idealFrobZ_span] at hwk'
      simpa [Nat.add_comm] using hwk'
    rw [Ideal.mem_span_singleton] at hwk
    have hw9 : (r ^ (3 ^ (k + 2))) ^ 9 ∣ w.coeff k ^ 9 :=
      pow_dvd_pow_of_dvd hwk 9
    rw [← hcoord'] at hw9
    have hbad : r ^ (9 * 3 ^ (k + 2)) ∣ r ^ (6 * 3 ^ (k + 2)) := by
      have he : 3 ^ (2 + k) = 3 ^ (k + 2) := by rw [Nat.add_comm 2 k]
      rw [he] at hw9
      rw [← pow_mul] at hw9
      convert hw9 using 1
      · rw [mul_comm]
      · rw [← pow_mul]
    exact pow_not_mem (R := R) r hr0 hru (k + 2) (by
      rw [Ideal.mem_span_singleton]
      exact hbad)

/-- The multiplicative-closure assertion in Exercise 4.5.3(2) is false already
for `p = 3` in every perfect valuation domain having an open principal ideal
generated by a nonzero nonunit.  The explicit witness is `q = 3⁻¹[r³]`.

The coordinate argument is adapted from the generic valuation-ring
counterexample developed during the NT-0141 source audit. -/
theorem exer_4_5_3_2_disproof
    {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R] [CharP R 3]
    [TopologicalSpace R] [IsTopologicalRing R]
    {hperf : Function.Bijective (fun x : R => x ^ 3)}
    (r : R) (hr0 : r ≠ 0) (hru : ¬ IsUnit r)
    (hropen : IsOpen (Ideal.span {r} : Set R)) :
    let q := IsLocalization.Away.invSelf (3 : W R) *
      algebraMap (W R) (WRQ R) (WittVector.teichmuller 3 (r ^ 3))
    q ∈ U_NA R hperf 1 (Ideal.span {r}) ∧
      q * q ∉ U_NA R hperf 1 (Ideal.span {r}) ∧
      ¬ ∀ x ∈ U_NA R hperf 1 (Ideal.span {r}),
        ∀ y ∈ U_NA R hperf 1 (Ideal.span {r}),
          x * y ∈ U_NA R hperf 1 (Ideal.span {r}) := by
  clear hropen
  dsimp only
  have hq := q_mem (hperf := hperf) r
  have hq2 := q_sq_not_mem (hperf := hperf) r hr0 hru
  refine ⟨hq, ?_, ?_⟩
  · simpa [pow_two] using hq2
  · intro h
    exact hq2 (by simpa [pow_two] using h _ hq _ hq)

end PAdicHodge.Section04

end NT0141ReferenceProof

namespace BrinonConrad_Exer_4_5_3
namespace PAdicHodge.Section04

/-- The multiplicative-closure assertion in Exercise 4.5.3(2) is false already
for `p = 3` in every perfect valuation domain having an open principal ideal
generated by a nonzero nonunit.  The explicit witness is `q = 3⁻¹[r³]`. -/
theorem exer_4_5_3_2_disproof
    {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R] [CharP R 3]
    [TopologicalSpace R] [IsTopologicalRing R]
    {hperf : Function.Bijective (fun x : R => x ^ 3)}
    (r : R) (hr0 : r ≠ 0) (hru : ¬ IsUnit r)
    (hropen : IsOpen (Ideal.span {r} : Set R)) :
    let q := IsLocalization.Away.invSelf (3 : W R) *
      algebraMap (W R) (WRQ R) (WittVector.teichmuller 3 (r ^ 3))
    q ∈ U_NA R hperf 1 (Ideal.span {r}) ∧
      q * q ∉ U_NA R hperf 1 (Ideal.span {r}) ∧
      ¬ ∀ x ∈ U_NA R hperf 1 (Ideal.span {r}),
        ∀ y ∈ U_NA R hperf 1 (Ideal.span {r}),
          x * y ∈ U_NA R hperf 1 (Ideal.span {r}) := by
  exact NT0141ReferenceProof.PAdicHodge.Section04.exer_4_5_3_2_disproof (hperf := hperf) r hr0 hru hropen

end PAdicHodge.Section04

end BrinonConrad_Exer_4_5_3

#print axioms BrinonConrad_Exer_4_5_3.PAdicHodge.Section04.exer_4_5_3_2_disproof
