import Mathlib

namespace PAdicHodge.Section04

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped BigOperators Pointwise

variable (p : ℕ) [Fact p.Prime]

section BrinonConrad_4_4_8

private def logPart {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (N : ℕ) : R :=
  ∑ n ∈ Finset.Ico 1 N, ((-1 : ℚ) ^ (n + 1) / (n : ℚ)) • (x - 1) ^ n

private lemma act_logPart {G R : Type*} [Group G] [CommRing R]
    [MulSemiringAction G R] [Algebra ℚ R] (g : G) (x : R) (N : ℕ) :
    g • logPart x N = logPart (g • x) N := by
  have hx : g • (x - 1) = g • x - 1 := by
    change (MulSemiringAction.toRingHom G R g) (x - 1) = _
    rw [map_sub, map_one]
    rfl
  change (MulSemiringAction.toRingHom G R g) (logPart x N) = _
  simp [logPart, hx, Algebra.smul_def, map_sum]

private lemma logPart_sub_mem_sq {R : Type*} [CommRing R] [Algebra ℚ R]
    [IsLocalRing R] (x : R) (hx : x - 1 ∈ IsLocalRing.maximalIdeal R) {N : ℕ}
    (hN : 2 ≤ N) :
    logPart x N - (x - 1) ∈ IsLocalRing.maximalIdeal R ^ 2 := by
  let m := IsLocalRing.maximalIdeal R
  let z := x - 1
  have hz : z ∈ m := hx
  have hmem : 1 ∈ Finset.Ico 1 N := by simp [Finset.mem_Ico]; omega
  rw [logPart, Finset.sum_eq_sum_diff_singleton_add hmem]
  have htail : (∑ n ∈ Finset.Ico 1 N \ {1},
      ((-1 : ℚ) ^ (n + 1) / (n : ℚ)) • z ^ n) ∈ m ^ 2 := by
    apply Ideal.sum_mem
    intro n hn
    have hn' : n ∈ Finset.Ico 1 N \ {1} := hn
    have hlo : 1 ≤ n := by
      have := (Finset.mem_sdiff.mp hn').1
      exact (Finset.mem_Ico.mp this).1
    have hne : n ≠ 1 := by
      intro h
      subst n
      exact (Finset.mem_sdiff.mp hn').2 (Finset.mem_singleton_self 1)
    have hn2 : 2 ≤ n := by omega
    have hpow : z ^ n ∈ m ^ 2 := by
      exact (Ideal.pow_le_pow_right hn2) (Ideal.pow_mem_pow hz n)
    have hterm : ((-1 : ℚ) ^ (n + 1) / (n : ℚ)) • z ^ n =
        algebraMap ℚ R ((-1 : ℚ) ^ (n + 1) / (n : ℚ)) * z ^ n := Algebra.smul_def _ _
    rw [hterm]
    exact Ideal.mul_mem_left _ _ hpow
  have hfirst : ((-1 : ℚ) ^ (1 + 1) / (1 : ℚ)) • z ^ 1 = z := by
    simp [Algebra.smul_def]
  simpa [hfirst, z] using htail

theorem prop_4_4_8
    (BdRplus : Type*) [CommRing BdRplus] [IsDomain BdRplus] [IsLocalRing BdRplus]
    [IsDiscreteValuationRing BdRplus] [Algebra ℚ BdRplus]
    [TopologicalSpace BdRplus] [IsTopologicalRing BdRplus] [T2Space BdRplus]
    (hmadic : IsAdic (IsLocalRing.maximalIdeal BdRplus))
    (epsW : BdRplus) (heps : epsW - 1 ∈ IsLocalRing.maximalIdeal BdRplus)
    (heps2 : epsW - 1 ∉ IsLocalRing.maximalIdeal BdRplus ^ 2)
    (t : BdRplus)
    (ht : Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Ico 1 N,
        ((-1 : ℚ) ^ (n + 1) / (n : ℚ)) • (epsW - 1) ^ n)
    Filter.atTop (nhds t)) :
    Ideal.span {t} = IsLocalRing.maximalIdeal BdRplus := by
  let m := IsLocalRing.maximalIdeal BdRplus
  let z := epsW - 1
  have hopen : IsOpen ((m ^ 2 : Ideal BdRplus) : Set BdRplus) :=
    (isAdic_iff.mp hmadic).1 2
  have hclosed : IsClosed ((m ^ 2 : Ideal BdRplus) : Set BdRplus) :=
    AddSubgroup.isClosed_of_isOpen (m ^ 2).toAddSubgroup hopen
  have ht' : Filter.Tendsto (logPart epsW) Filter.atTop (nhds t) := by
    simpa [logPart] using ht
  have hdiff : Filter.Tendsto (fun N => logPart epsW N - z) Filter.atTop (nhds (t - z)) :=
    ht'.sub_const z
  have hevent : ∀ᶠ N : ℕ in Filter.atTop, logPart epsW N - z ∈ m ^ 2 := by
    filter_upwards [Filter.eventually_atTop.2 ⟨2, fun N hN => hN⟩] with N hN
    exact logPart_sub_mem_sq epsW heps hN
  have hdelta : t - z ∈ m ^ 2 := hclosed.mem_of_tendsto hdiff hevent
  have htin : t ∈ m := by
    have hdelta' : t - z ∈ m := (Ideal.pow_le_self (by norm_num : 2 ≠ 0)) hdelta
    have hz : z ∈ m := heps
    have : (t - z) + z ∈ m := m.add_mem hdelta' hz
    simpa [z] using this
  have htout : t ∉ m ^ 2 := by
    intro htm2
    have hz : z ∈ m ^ 2 := by
      have : t - (t - z) ∈ m ^ 2 := (m ^ 2).sub_mem htm2 hdelta
      simpa [z] using this
    exact heps2 hz
  obtain ⟨π, hπirr⟩ := IsDiscreteValuationRing.exists_irreducible BdRplus
  have hmπ : m = Ideal.span {π} := hπirr.maximalIdeal_eq
  have hπmem : π ∈ m := by rw [hmπ]; exact Ideal.mem_span_singleton_self π
  obtain ⟨a, ha⟩ := (Ideal.mem_span_singleton.mp (hmπ ▸ htin))
  have ha_not : a ∉ m := by
    intro ham
    have hta : π * a ∈ m ^ 2 := by
      simpa [pow_two] using (Ideal.mul_mem_mul (I := m) (J := m) hπmem ham)
    exact htout (ha ▸ hta)
  have haunit : IsUnit a := IsLocalRing.notMem_maximalIdeal.mp ha_not
  have hgen : π ∈ Ideal.span {t} := by
    rw [Ideal.mem_span_singleton]
    refine ⟨↑(haunit.unit⁻¹), ?_⟩
    rw [ha]
    have hmul : a * ↑(haunit.unit⁻¹) = 1 := by
      calc
        a * ↑(haunit.unit⁻¹) = ↑(haunit.unit * haunit.unit⁻¹) := by simp
        _ = 1 := by simp
    calc
      π = π * 1 := by simp
      _ = π * (a * ↑(haunit.unit⁻¹)) := by rw [hmul]
      _ = π * a * ↑(haunit.unit⁻¹) := by ring
  apply le_antisymm
  · exact Ideal.span_le.mpr (by simpa using htin)
  · change m ≤ Ideal.span {t}
    rw [hmπ]
    exact Ideal.span_le.mpr (by simpa using hgen)

theorem prop_4_4_8'
    (G : Type*) [Group G]
    (BdRplus : Type*) [CommRing BdRplus] [MulSemiringAction G BdRplus]
    [Module ℤ_[p] BdRplus] [TopologicalSpace BdRplus] [IsTopologicalRing BdRplus]
    [T2Space BdRplus] [Algebra ℚ BdRplus]
    (hGcont : ∀ g : G, Continuous (fun x : BdRplus => g • x))
    (χ : G →* ℤ_[p]ˣ)
    (epsW : BdRplus) (heps : epsW - 1 ∈ nonZeroDivisors BdRplus)
    (epsPow : G → BdRplus)
    (hepsAct : ∀ g : G, g • epsW = epsPow g)
    (t : BdRplus)
    (ht : Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Ico 1 N,
        ((-1 : ℚ) ^ (n + 1) / (n : ℚ)) • (epsW - 1) ^ n)
      Filter.atTop (nhds t))
    (htAct : ∀ g : G, Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Ico 1 N,
        ((-1 : ℚ) ^ (n + 1) / (n : ℚ)) • (epsPow g - 1) ^ n)
      Filter.atTop (nhds ((χ g : ℤ_[p]) • t))) :
    ∀ g : G, g • t = (χ g : ℤ_[p]) • t := by
  intro g
  have ht' : Filter.Tendsto (logPart epsW) Filter.atTop (nhds t) := by
    simpa [logPart] using ht
  have hmap : Filter.Tendsto (fun N => g • logPart epsW N) Filter.atTop (nhds (g • t)) :=
    (hGcont g).tendsto t |>.comp ht'
  have hseq : (fun N => g • logPart epsW N) = fun N => logPart (epsPow g) N := by
    funext N
    rw [act_logPart, hepsAct]
  rw [hseq] at hmap
  have hlim := tendsto_nhds_unique hmap (by simpa [logPart] using htAct g)
  exact hlim

end BrinonConrad_4_4_8

end PAdicHodge.Section04
