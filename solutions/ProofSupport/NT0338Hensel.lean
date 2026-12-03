import Common.LocalField.NormedIntegers

namespace Neukirch_ANT_II_4_6.ProofSupport

open LeanNTBench.LocalField
open Filter

variable (K : Type*) [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

instance normedIntegers_completeSpace : CompleteSpace (normedIntegers K) := by
  let s : Set K := {x | ‖x‖ ≤ 1}
  have hs : IsClosed s := isClosed_le continuous_norm continuous_const
  change CompleteSpace s
  exact hs.completeSpace_coe

omit [CompleteSpace K] in
theorem mem_maximalIdeal_iff_norm_lt_one (x : normedIntegers K) :
    x ∈ IsLocalRing.maximalIdeal (normedIntegers K) ↔ ‖(x : K)‖ < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, normedIntegers_isUnit_iff]
  constructor
  · intro h
    exact lt_of_le_of_ne (show ‖(x : K)‖ ≤ 1 from x.property) h
  · exact ne_of_lt

omit [CompleteSpace K] in
theorem mem_span_singleton_iff_norm_le (t x : normedIntegers K)
    (ht : (t : K) ≠ 0) :
    x ∈ Ideal.span {t} ↔ ‖(x : K)‖ ≤ ‖(t : K)‖ := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨y, hy⟩
    have h : (x : K) = (y : K) * (t : K) := congrArg Subtype.val hy.symm
    rw [h, norm_mul]
    exact (mul_le_mul_of_nonneg_right (show ‖(y : K)‖ ≤ 1 from y.property)
      (norm_nonneg _)).trans (one_mul _).le
  · intro hx
    let y : normedIntegers K := ⟨(x : K) / (t : K), by
      change ‖(x : K) / (t : K)‖ ≤ 1
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr ht)).mpr hx⟩
    refine ⟨y, Subtype.ext ?_⟩
    change ((x : K) / (t : K)) * (t : K) = (x : K)
    exact div_mul_cancel₀ (x : K) ht

omit [CompleteSpace K] in
theorem mem_span_singleton_pow_iff_norm_le (t x : normedIntegers K)
    (ht : (t : K) ≠ 0) (n : ℕ) :
    x ∈ (Ideal.span {t}) ^ n ↔ ‖(x : K)‖ ≤ ‖(t : K)‖ ^ n := by
  rw [Ideal.span_singleton_pow, mem_span_singleton_iff_norm_le K (t ^ n) x]
  · simp only [Subring.coe_pow, norm_pow]
  · exact pow_ne_zero n ht

omit [CompleteSpace K] in
theorem isAdic_span_singleton (t : normedIntegers K)
    (ht0 : (t : K) ≠ 0) (ht1 : ‖(t : K)‖ < 1) :
    IsAdic (Ideal.span {t}) := by
  rw [isAdic_iff]
  constructor
  · intro n
    have hset : (((Ideal.span {t}) ^ n : Ideal (normedIntegers K)) : Set (normedIntegers K)) =
        Metric.closedBall 0 (‖(t : K)‖ ^ n) := by
      ext x
      rw [SetLike.mem_coe, mem_span_singleton_pow_iff_norm_le K t x ht0 n]
      simp [Metric.mem_closedBall, Subtype.dist_eq]
    rw [hset]
    exact IsUltrametricDist.isOpen_closedBall 0 (pow_ne_zero n (norm_pos_iff.mpr ht0).ne')
  · intro s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    have hpw : Tendsto (fun n : ℕ => ‖(t : K)‖ ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ht1
    obtain ⟨n, hn⟩ : ∃ n, ‖(t : K)‖ ^ n < ε := by
      have hh := hpw.eventually (eventually_lt_nhds (by simpa using hε))
      exact Filter.Eventually.exists hh
    refine ⟨n, ?_⟩
    intro x hx
    apply hball
    rw [Metric.mem_ball]
    simpa only [Subtype.dist_eq, Subring.coe_zero, dist_zero_right] using
      ((mem_span_singleton_pow_iff_norm_le K t x ht0 n).mp hx).trans_lt hn

theorem isAdicComplete_span_singleton (t : normedIntegers K)
    (ht0 : (t : K) ≠ 0) (ht1 : ‖(t : K)‖ < 1) :
    IsAdicComplete (Ideal.span {t}) (normedIntegers K) := by
  letI : IsUniformAddGroup (normedIntegers K) := (normedIntegers K).toAddSubgroup.isUniformAddGroup
  exact (isAdic_span_singleton K t ht0 ht1).isAdicComplete_iff.mpr
    ⟨inferInstance, inferInstance⟩

omit [CompleteSpace K] in
theorem finite_maximal_elements_in_principal_ideal
    (s : Finset (normedIntegers K))
    (hs : ∀ x ∈ s, x ∈ IsLocalRing.maximalIdeal (normedIntegers K))
    (hs0 : ∃ x ∈ s, (x : K) ≠ 0) :
    ∃ t : normedIntegers K, (t : K) ≠ 0 ∧ ‖(t : K)‖ < 1 ∧
      ∀ x ∈ s, x ∈ Ideal.span {t} := by
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := hs0
  obtain ⟨t, ht, htmax⟩ := s.exists_max_image (fun x ↦ ‖(x : K)‖) ⟨x₀, hx₀⟩
  have ht0 : (t : K) ≠ 0 := by
    intro h
    have hnorm : ‖(x₀ : K)‖ ≤ 0 := by simpa [h] using htmax x₀ hx₀
    exact hx₀_ne (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _)))
  refine ⟨t, ht0, (mem_maximalIdeal_iff_norm_lt_one K t).mp (hs t ht), ?_⟩
  intro x hx
  exact (mem_span_singleton_iff_norm_le K t x ht0).mpr (htmax x hx)

omit [CompleteSpace K] in
theorem polynomial_residue_zero_in_principal_ideal
    (p : Polynomial (normedIntegers K)) (hp : p ≠ 0)
    (hpbar : p.map (IsLocalRing.residue (normedIntegers K)) = 0) :
    ∃ t : normedIntegers K, (t : K) ≠ 0 ∧ ‖(t : K)‖ < 1 ∧
      ∀ n : ℕ, p.coeff n ∈ Ideal.span {t} := by
  classical
  have hcoeff : ∀ n : ℕ, p.coeff n ∈
      IsLocalRing.maximalIdeal (normedIntegers K) := by
    intro n
    apply (IsLocalRing.residue_eq_zero_iff (p.coeff n)).mp
    have h := congrArg (fun q : Polynomial (IsLocalRing.ResidueField (normedIntegers K)) =>
      q.coeff n) hpbar
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using h
  obtain ⟨t, ht0, ht1, ht⟩ := finite_maximal_elements_in_principal_ideal K p.coeffs
    (by
      intro x hx
      obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hx
      exact hcoeff n)
    (by
      refine ⟨p.leadingCoeff, ?_, ?_⟩
      · exact Polynomial.coeff_mem_coeffs (by
          simpa only [Polynomial.coeff_natDegree] using
            (Polynomial.leadingCoeff_ne_zero.mpr hp))
      · exact fun h => (Polynomial.leadingCoeff_ne_zero.mpr hp) (Subtype.ext h))
  refine ⟨t, ht0, ht1, ?_⟩
  intro n
  by_cases hn : p.coeff n = 0
  · simp [hn]
  · exact ht (p.coeff n) (Polynomial.coeff_mem_coeffs hn)

omit [CompleteSpace K] in
theorem polynomial_residue_zero_iff_mem_map_maximal
    (p : Polynomial (normedIntegers K)) :
    p.map (IsLocalRing.residue (normedIntegers K)) = 0 ↔
      p ∈ (IsLocalRing.maximalIdeal (normedIntegers K)).map
        (Polynomial.C : normedIntegers K →+* Polynomial (normedIntegers K)) := by
  rw [Ideal.mem_map_C_iff, Polynomial.ext_iff]
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero,
    IsLocalRing.residue_eq_zero_iff]

omit [CompleteSpace K] in
theorem lift_residue_polynomial_same_degree
    (p : Polynomial (IsLocalRing.ResidueField (normedIntegers K))) :
    ∃ q : Polynomial (normedIntegers K),
      q.map (IsLocalRing.residue (normedIntegers K)) = p ∧
      q.natDegree = p.natDegree := by
  obtain ⟨q, hmap, hdeg⟩ := Polynomial.exists_degree_eq_of_mem_lifts
    (Polynomial.map_surjective (IsLocalRing.residue (normedIntegers K))
      Ideal.Quotient.mk_surjective p)
  exact ⟨q, hmap, by simp only [Polynomial.natDegree, hdeg]⟩

omit [CompleteSpace K] in
theorem isUnit_leadingCoeff_of_residue_degree
    (p : Polynomial (normedIntegers K))
    (hp : (p.map (IsLocalRing.residue (normedIntegers K))).natDegree = p.natDegree)
    (hp0 : p.map (IsLocalRing.residue (normedIntegers K)) ≠ 0) :
    IsUnit p.leadingCoeff := by
  apply (isUnit_map_iff (IsLocalRing.residue (normedIntegers K)) p.leadingCoeff).mp
  apply isUnit_iff_ne_zero.mpr
  have hcoeff := Polynomial.leadingCoeff_ne_zero.mpr hp0
  simpa only [← hp, ← Polynomial.coeff_natDegree, Polynomial.coeff_map] using hcoeff

omit [CompleteSpace K] in
theorem resultant_isUnit_of_coprime_residue
    (g h : Polynomial (normedIntegers K))
    (hg : (g.map (IsLocalRing.residue (normedIntegers K))).natDegree = g.natDegree)
    (hh : (h.map (IsLocalRing.residue (normedIntegers K))).natDegree = h.natDegree)
    (hcoprime : IsCoprime
      (g.map (IsLocalRing.residue (normedIntegers K)))
      (h.map (IsLocalRing.residue (normedIntegers K)))) :
    IsUnit (Polynomial.resultant g h) := by
  apply (isUnit_map_iff (IsLocalRing.residue (normedIntegers K))
    (Polynomial.resultant g h)).mp
  rw [← Polynomial.resultant_map_map, ← hg, ← hh]
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have hz' := (Polynomial.resultant_eq_zero_iff).mp hz
  exact hz'.2 hcoprime

omit [CompleteSpace K] in
theorem sylvester_correction_of_coprime_residue
    (g h e : Polynomial (normedIntegers K))
    (hg : (g.map (IsLocalRing.residue (normedIntegers K))).natDegree = g.natDegree)
    (hh : (h.map (IsLocalRing.residue (normedIntegers K))).natDegree = h.natDegree)
    (hcoprime : IsCoprime
      (g.map (IsLocalRing.residue (normedIntegers K)))
      (h.map (IsLocalRing.residue (normedIntegers K))))
    (he : e.degree < (g.natDegree + h.natDegree : ℕ)) :
    ∃ u v : Polynomial (normedIntegers K),
      u.degree < h.natDegree ∧ v.degree < g.natDegree ∧
      g * u + h * v = e := by
  let w := Polynomial.adjSylvester g h
    (m := g.natDegree) (n := h.natDegree)
    ⟨e, by simpa only [Polynomial.mem_degreeLT] using he⟩
  let c := (resultant_isUnit_of_coprime_residue K g h hg hh hcoprime).unit⁻¹
  refine ⟨c.1 • w.2.1, c.1 • w.1.1, ?_, ?_, ?_⟩
  · exact (Polynomial.degree_smul_le _ _).trans_lt
      (Polynomial.mem_degreeLT.mp w.2.2)
  · exact (Polynomial.degree_smul_le _ _).trans_lt
      (Polynomial.mem_degreeLT.mp w.1.2)
  · have hlin := congrArg Subtype.val
      (LinearMap.congr_fun
        (Polynomial.sylveserMap_comp_adjSylvester g h le_rfl le_rfl)
        (⟨e, by simpa only [Polynomial.mem_degreeLT] using he⟩ :
          Polynomial.degreeLT (normedIntegers K) (g.natDegree + h.natDegree)))
    dsimp [Polynomial.sylvesterMap] at hlin
    calc
      g * (c.1 • w.2.1) + h * (c.1 • w.1.1) =
          c.1 • (g * w.2.1 + h * w.1.1) := by simp
      _ = c.1 • (Polynomial.resultant g h • e) := by rw [hlin]
      _ = e := by
        simp only [smul_smul]
        change
          (↑((resultant_isUnit_of_coprime_residue K g h hg hh hcoprime).unit⁻¹) *
            ↑((resultant_isUnit_of_coprime_residue K g h hg hh hcoprime).unit)) • e = e
        simp

omit [CompleteSpace K] in
theorem bezout_of_coprime_residue
    (g h : Polynomial (normedIntegers K))
    (hg : (g.map (IsLocalRing.residue (normedIntegers K))).natDegree = g.natDegree)
    (hh : (h.map (IsLocalRing.residue (normedIntegers K))).natDegree = h.natDegree)
    (hcoprime : IsCoprime
      (g.map (IsLocalRing.residue (normedIntegers K)))
      (h.map (IsLocalRing.residue (normedIntegers K))))
    (hpos : 0 < g.natDegree + h.natDegree) :
    ∃ u v : Polynomial (normedIntegers K),
      u.degree < h.natDegree ∧ v.degree < g.natDegree ∧
      g * u + h * v = 1 := by
  apply sylvester_correction_of_coprime_residue K g h 1 hg hh hcoprime
  simpa only [Polynomial.degree_one] using
    (WithBot.coe_lt_coe.mpr (show 0 < g.natDegree + h.natDegree from hpos))

omit [CompleteSpace K] in
theorem coprime_of_coprime_residue
    (g h : Polynomial (normedIntegers K))
    (hg : (g.map (IsLocalRing.residue (normedIntegers K))).natDegree = g.natDegree)
    (hh : (h.map (IsLocalRing.residue (normedIntegers K))).natDegree = h.natDegree)
    (hcoprime : IsCoprime
      (g.map (IsLocalRing.residue (normedIntegers K)))
      (h.map (IsLocalRing.residue (normedIntegers K)))) :
    IsCoprime g h := by
  by_cases hn : g.natDegree + h.natDegree = 0
  · have hg0 : g.natDegree = 0 := (Nat.add_eq_zero_iff.mp hn).1
    have hh0 : h.natDegree = 0 := (Nat.add_eq_zero_iff.mp hn).2
    obtain ⟨a, rfl⟩ := Polynomial.natDegree_eq_zero.mp hg0
    obtain ⟨b, rfl⟩ := Polynomial.natDegree_eq_zero.mp hh0
    have hbar : IsCoprime
        (IsLocalRing.residue (normedIntegers K) a)
        (IsLocalRing.residue (normedIntegers K) b) := by
      simpa using hcoprime.map (Polynomial.evalRingHom (0 :
        IsLocalRing.ResidueField (normedIntegers K)))
    rcases (Semifield.isCoprime_iff.mp hbar) with ha | hb
    · have hua : IsUnit a :=
        (isUnit_map_iff (IsLocalRing.residue (normedIntegers K)) a).mp
          (isUnit_iff_ne_zero.mpr ha)
      have hCa : IsUnit (Polynomial.C a) := hua.map Polynomial.C
      obtain ⟨u, hu⟩ := isUnit_iff_exists_inv'.mp hCa
      exact ⟨u, 0, by simp [hu]⟩
    · have hub : IsUnit b :=
        (isUnit_map_iff (IsLocalRing.residue (normedIntegers K)) b).mp
          (isUnit_iff_ne_zero.mpr hb)
      have hCb : IsUnit (Polynomial.C b) := hub.map Polynomial.C
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv'.mp hCb
      exact ⟨0, v, by simp [hv]⟩
  · obtain ⟨u, v, _, _, huv⟩ := bezout_of_coprime_residue K g h hg hh
      hcoprime (Nat.pos_of_ne_zero hn)
    exact ⟨u, v, by simpa only [mul_comm g u, mul_comm h v] using huv⟩

theorem bounded_sylvester_kernel_zero_of_unit_resultant
    {R : Type*} [CommRing R] (g h u v : Polynomial R)
    (hr : IsUnit (Polynomial.resultant g h))
    (hu : u.degree < h.natDegree) (hv : v.degree < g.natDegree)
    (heq : g * u + h * v = 0) : u = 0 ∧ v = 0 := by
  let w : Polynomial.degreeLT R g.natDegree ×
      Polynomial.degreeLT R h.natDegree :=
    (⟨v, Polynomial.mem_degreeLT.mpr hv⟩,
      ⟨u, Polynomial.mem_degreeLT.mpr hu⟩)
  have hmap : Polynomial.sylvesterMap g h le_rfl le_rfl w = 0 := by
    apply Subtype.ext
    exact heq
  have hlin := congrArg (fun F :
      Polynomial.degreeLT R g.natDegree × Polynomial.degreeLT R h.natDegree →ₗ[R]
        Polynomial.degreeLT R g.natDegree × Polynomial.degreeLT R h.natDegree => F w)
      (Polynomial.adjSylvester_comp_sylveserMap g h le_rfl le_rfl)
  simp only [LinearMap.comp_apply, hmap, map_zero, LinearMap.smul_apply,
    LinearMap.id_apply] at hlin
  have hw : w = 0 := by
    exact hr.smul_eq_zero.mp hlin.symm
  have hv0 := congrArg (fun x :
    Polynomial.degreeLT R g.natDegree × Polynomial.degreeLT R h.natDegree => x.1.1) hw
  have hu0 := congrArg (fun x :
    Polynomial.degreeLT R g.natDegree × Polynomial.degreeLT R h.natDegree => x.2.1) hw
  exact ⟨hu0, hv0⟩

omit [CompleteSpace K] in
theorem bounded_sylvester_kernel_zero
    (g h u v : Polynomial (normedIntegers K))
    (hg : (g.map (IsLocalRing.residue (normedIntegers K))).natDegree = g.natDegree)
    (hh : (h.map (IsLocalRing.residue (normedIntegers K))).natDegree = h.natDegree)
    (hcoprime : IsCoprime
      (g.map (IsLocalRing.residue (normedIntegers K)))
      (h.map (IsLocalRing.residue (normedIntegers K))))
    (hu : u.degree < h.natDegree) (hv : v.degree < g.natDegree)
    (heq : g * u + h * v = 0) : u = 0 ∧ v = 0 := by
  exact bounded_sylvester_kernel_zero_of_unit_resultant g h u v
    (resultant_isUnit_of_coprime_residue K g h hg hh hcoprime) hu hv heq

omit [CompleteSpace K] in
theorem correction_residue_zero_of_error_residue_zero
    (g h e u v : Polynomial (normedIntegers K))
    (hg : (g.map (IsLocalRing.residue (normedIntegers K))).natDegree = g.natDegree)
    (hh : (h.map (IsLocalRing.residue (normedIntegers K))).natDegree = h.natDegree)
    (hcoprime : IsCoprime
      (g.map (IsLocalRing.residue (normedIntegers K)))
      (h.map (IsLocalRing.residue (normedIntegers K))))
    (he : e.map (IsLocalRing.residue (normedIntegers K)) = 0)
    (hu : u.degree < h.natDegree) (hv : v.degree < g.natDegree)
    (heq : g * u + h * v = e) :
    u.map (IsLocalRing.residue (normedIntegers K)) = 0 ∧
      v.map (IsLocalRing.residue (normedIntegers K)) = 0 := by
  let ρ := IsLocalRing.residue (normedIntegers K)
  have hr : IsUnit (Polynomial.resultant (g.map ρ) (h.map ρ)) := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    exact (Polynomial.resultant_eq_zero_iff.mp hz).2 hcoprime
  have hu' : (u.map ρ).degree < (h.map ρ).natDegree :=
    (Polynomial.degree_map_le (p := u) (f := ρ)).trans_lt (by rw [hh]; exact hu)
  have hv' : (v.map ρ).degree < (g.map ρ).natDegree :=
    (Polynomial.degree_map_le (p := v) (f := ρ)).trans_lt (by rw [hg]; exact hv)
  have heq' : (g.map ρ) * (u.map ρ) + (h.map ρ) * (v.map ρ) = 0 := by
    have h := congrArg (Polynomial.map ρ) heq
    change Polynomial.map ρ e = 0 at he
    rw [he] at h
    simpa only [Polynomial.map_mul, Polynomial.map_add] using h
  exact bounded_sylvester_kernel_zero_of_unit_resultant
    (g.map ρ) (h.map ρ) (u.map ρ) (v.map ρ) hr hu' hv' heq'

theorem coeff_mul_mem_ideal_square
    {R : Type*} [CommRing R] (I : Ideal R) (u v : Polynomial R)
    (hu : ∀ n : ℕ, u.coeff n ∈ I)
    (hv : ∀ n : ℕ, v.coeff n ∈ I) (n : ℕ) :
    (u * v).coeff n ∈ I ^ 2 := by
  rw [Polynomial.coeff_mul, pow_two]
  exact (I * I).sum_mem fun x _ =>
    Ideal.mul_mem_mul (hu x.1) (hv x.2)

theorem bounded_correction_coeff_mem_ideal
    {R : Type*} [CommRing R] (I : Ideal R)
    (g h e u v : Polynomial R)
    (hr : IsUnit (Polynomial.resultant g h))
    (hgunit : IsUnit g.leadingCoeff) (hhunit : IsUnit h.leadingCoeff)
    (he : ∀ n : ℕ, e.coeff n ∈ I)
    (hu : u.degree < h.natDegree) (hv : v.degree < g.natDegree)
    (heq : g * u + h * v = e) :
    (∀ n : ℕ, u.coeff n ∈ I) ∧ (∀ n : ℕ, v.coeff n ∈ I) := by
  by_cases hI : I = ⊤
  · subst I
    simp
  haveI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  let φ : R →+* R ⧸ I := Ideal.Quotient.mk I
  have hgeq : (g.map φ).natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_isUnit_leadingCoeff φ hgunit
  have hheq : (h.map φ).natDegree = h.natDegree :=
    Polynomial.natDegree_map_eq_of_isUnit_leadingCoeff φ hhunit
  have hr' : IsUnit (Polynomial.resultant (g.map φ) (h.map φ)) := by
    rw [hgeq, hheq, Polynomial.resultant_map_map]
    exact hr.map φ
  have he' : e.map φ = 0 := by
    ext n
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (he n)
  have hu' : (u.map φ).degree < (h.map φ).natDegree :=
    (Polynomial.degree_map_le (p := u) (f := φ)).trans_lt (by rw [hheq]; exact hu)
  have hv' : (v.map φ).degree < (g.map φ).natDegree :=
    (Polynomial.degree_map_le (p := v) (f := φ)).trans_lt (by rw [hgeq]; exact hv)
  have heq' : (g.map φ) * (u.map φ) + (h.map φ) * (v.map φ) = 0 := by
    have H := congrArg (Polynomial.map φ) heq
    rw [he'] at H
    simpa only [Polynomial.map_mul, Polynomial.map_add] using H
  obtain ⟨hu0, hv0⟩ := bounded_sylvester_kernel_zero_of_unit_resultant
    (g.map φ) (h.map φ) (u.map φ) (v.map φ) hr' hu' hv' heq'
  constructor
  · intro n
    have H := congrArg (fun p : Polynomial (R ⧸ I) => p.coeff n) hu0
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [Polynomial.coeff_map,
      Polynomial.coeff_zero] using H)
  · intro n
    have H := congrArg (fun p : Polynomial (R ⧸ I) => p.coeff n) hv0
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [Polynomial.coeff_map,
      Polynomial.coeff_zero] using H)

theorem corrected_factorization_error
    {R : Type*} [CommRing R]
    (f g h e u v : Polynomial R)
    (hf : f = g * h + e) (he : e = g * u + h * v) :
    f - (g + v) * (h + u) = -(v * u) := by
  rw [hf, he]
  ring

omit [CompleteSpace K] in
theorem hensel_factor_step_monic
    (f g h e : Polynomial (normedIntegers K))
    (I : Ideal (normedIntegers K))
    (hgf : g.Monic) (hhf : h.Monic)
    (hg : (g.map (IsLocalRing.residue (normedIntegers K))).natDegree = g.natDegree)
    (hh : (h.map (IsLocalRing.residue (normedIntegers K))).natDegree = h.natDegree)
    (hcoprime : IsCoprime
      (g.map (IsLocalRing.residue (normedIntegers K)))
      (h.map (IsLocalRing.residue (normedIntegers K))))
    (hfe : f = g * h + e)
    (hedeg : e.degree < (g.natDegree + h.natDegree : ℕ))
    (heI : ∀ n : ℕ, e.coeff n ∈ I) :
    ∃ g' h' : Polynomial (normedIntegers K),
      g'.Monic ∧ h'.Monic ∧
      (∀ n : ℕ, (g' - g).coeff n ∈ I) ∧
      (∀ n : ℕ, (h' - h).coeff n ∈ I) ∧
      (∀ n : ℕ, (f - g' * h').coeff n ∈ I ^ 2) := by
  obtain ⟨u, v, hu, hv, huv⟩ :=
    sylvester_correction_of_coprime_residue K g h e hg hh hcoprime hedeg
  have hcoeff := bounded_correction_coeff_mem_ideal I g h e u v
    (resultant_isUnit_of_coprime_residue K g h hg hh hcoprime)
    (by simp [hgf.leadingCoeff]) (by simp [hhf.leadingCoeff]) heI hu hv huv
  refine ⟨g + v, h + u, ?_, ?_, ?_, ?_, ?_⟩
  · exact hgf.add_of_left (by simpa only [Polynomial.degree_eq_natDegree hgf.ne_zero] using hv)
  · exact hhf.add_of_left (by simpa only [Polynomial.degree_eq_natDegree hhf.ne_zero] using hu)
  · intro n
    simpa only [add_sub_cancel_left] using hcoeff.2 n
  · intro n
    simpa only [add_sub_cancel_left] using hcoeff.1 n
  · intro n
    rw [corrected_factorization_error f g h e u v hfe huv.symm]
    simpa only [Polynomial.coeff_neg, Ideal.neg_mem_iff] using
      coeff_mul_mem_ideal_square I v u hcoeff.2 hcoeff.1 n

omit [CompleteSpace K] in
theorem polynomial_map_residue_eq_of_coeff_sub_mem
    (I : Ideal (normedIntegers K))
    (hI : I ≤ IsLocalRing.maximalIdeal (normedIntegers K))
    (p q : Polynomial (normedIntegers K))
    (hpq : ∀ n : ℕ, (p - q).coeff n ∈ I) :
    p.map (IsLocalRing.residue (normedIntegers K)) =
      q.map (IsLocalRing.residue (normedIntegers K)) := by
  have hz : (p - q).map (IsLocalRing.residue (normedIntegers K)) = 0 := by
    apply (polynomial_residue_zero_iff_mem_map_maximal K (p - q)).mpr
    rw [Ideal.mem_map_C_iff]
    exact fun n => hI (hpq n)
  rw [Polynomial.map_sub, sub_eq_zero] at hz
  exact hz

omit [CompleteSpace K] in
theorem hensel_factor_step_monic_residue
    (f g h e : Polynomial (normedIntegers K))
    (I : Ideal (normedIntegers K))
    (hI : I ≤ IsLocalRing.maximalIdeal (normedIntegers K))
    (hgf : g.Monic) (hhf : h.Monic)
    (hg : (g.map (IsLocalRing.residue (normedIntegers K))).natDegree = g.natDegree)
    (hh : (h.map (IsLocalRing.residue (normedIntegers K))).natDegree = h.natDegree)
    (hcoprime : IsCoprime
      (g.map (IsLocalRing.residue (normedIntegers K)))
      (h.map (IsLocalRing.residue (normedIntegers K))))
    (hfe : f = g * h + e)
    (hedeg : e.degree < (g.natDegree + h.natDegree : ℕ))
    (heI : ∀ n : ℕ, e.coeff n ∈ I) :
    ∃ g' h' : Polynomial (normedIntegers K),
      g'.Monic ∧ h'.Monic ∧
      g'.map (IsLocalRing.residue (normedIntegers K)) =
        g.map (IsLocalRing.residue (normedIntegers K)) ∧
      h'.map (IsLocalRing.residue (normedIntegers K)) =
        h.map (IsLocalRing.residue (normedIntegers K)) ∧
      (∀ n : ℕ, (g' - g).coeff n ∈ I) ∧
      (∀ n : ℕ, (h' - h).coeff n ∈ I) ∧
      (∀ n : ℕ, (f - g' * h').coeff n ∈ I ^ 2) := by
  obtain ⟨g', h', hgm, hhm, hgd, hhd, herr⟩ :=
    hensel_factor_step_monic K f g h e I hgf hhf hg hh hcoprime hfe hedeg heI
  exact ⟨g', h', hgm, hhm,
    polynomial_map_residue_eq_of_coeff_sub_mem K I hI g' g hgd,
    polynomial_map_residue_eq_of_coeff_sub_mem K I hI h' h hhd,
    hgd, hhd, herr⟩

omit [CompleteSpace K] in
theorem monic_factor_error_degree_lt
    (f g h : Polynomial (normedIntegers K))
    (hf : f.Monic) (hg : g.Monic) (hh : h.Monic)
    (hdeg : f.natDegree = g.natDegree + h.natDegree) :
    (f - g * h).degree < (g.natDegree + h.natDegree : ℕ) := by
  have hgh : (g * h).Monic := hg.mul hh
  have hdeg' : f.degree = (g * h).degree := by
    rw [Polynomial.degree_eq_natDegree hf.ne_zero,
      Polynomial.degree_eq_natDegree hgh.ne_zero, hg.natDegree_mul hh, hdeg]
  have hlt := Polynomial.degree_sub_lt hdeg' hf.ne_zero (by
    rw [hf.leadingCoeff, hgh.leadingCoeff])
  simpa only [Polynomial.degree_eq_natDegree hf.ne_zero, hdeg] using hlt

omit [CompleteSpace K] in
theorem ideal_power_le_maximal
    (I : Ideal (normedIntegers K))
    (hI : I ≤ IsLocalRing.maximalIdeal (normedIntegers K))
    (n : ℕ) : I ^ (n + 1) ≤ IsLocalRing.maximalIdeal (normedIntegers K) :=
  (Ideal.pow_le_self (Nat.succ_ne_zero n)).trans hI

omit [CompleteSpace K] in
theorem hensel_factor_step_power
    (f g h : Polynomial (normedIntegers K))
    (I : Ideal (normedIntegers K))
    (hI : I ≤ IsLocalRing.maximalIdeal (normedIntegers K))
    (n : ℕ) (hf : f.Monic) (hgf : g.Monic) (hhf : h.Monic)
    (hdeg : f.natDegree = g.natDegree + h.natDegree)
    (hg : (g.map (IsLocalRing.residue (normedIntegers K))).natDegree = g.natDegree)
    (hh : (h.map (IsLocalRing.residue (normedIntegers K))).natDegree = h.natDegree)
    (hcoprime : IsCoprime
      (g.map (IsLocalRing.residue (normedIntegers K)))
      (h.map (IsLocalRing.residue (normedIntegers K))))
    (he : ∀ i : ℕ, (f - g * h).coeff i ∈ I ^ (n + 1)) :
    ∃ g' h' : Polynomial (normedIntegers K),
      g'.Monic ∧ h'.Monic ∧
      g'.map (IsLocalRing.residue (normedIntegers K)) =
        g.map (IsLocalRing.residue (normedIntegers K)) ∧
      h'.map (IsLocalRing.residue (normedIntegers K)) =
        h.map (IsLocalRing.residue (normedIntegers K)) ∧
      (∀ i : ℕ, (g' - g).coeff i ∈ I ^ (n + 1)) ∧
      (∀ i : ℕ, (h' - h).coeff i ∈ I ^ (n + 1)) ∧
      (∀ i : ℕ, (f - g' * h').coeff i ∈ I ^ (n + 2)) := by
  obtain ⟨g', h', hgm, hhm, hgmbar, hhmbar, hgd, hhd, herr⟩ :=
    hensel_factor_step_monic_residue K f g h (f - g * h) (I ^ (n + 1))
      (ideal_power_le_maximal K I hI n) hgf hhf hg hh hcoprime
      (by ring) (monic_factor_error_degree_lt K f g h hf hgf hhf hdeg) he
  refine ⟨g', h', hgm, hhm, hgmbar, hhmbar, hgd, hhd, ?_⟩
  intro i
  have hpow : (I ^ (n + 1)) ^ 2 ≤ I ^ (n + 2) := by
    rw [← pow_mul]
    exact Ideal.pow_le_pow_right (by omega)
  exact hpow (herr i)

structure MonicFactorApprox
    (f : Polynomial (normedIntegers K))
    (I : Ideal (normedIntegers K))
    (gBar hBar : Polynomial (IsLocalRing.ResidueField (normedIntegers K)))
    (n : ℕ) where
  g : Polynomial (normedIntegers K)
  h : Polynomial (normedIntegers K)
  g_monic : g.Monic
  h_monic : h.Monic
  g_bar : g.map (IsLocalRing.residue (normedIntegers K)) = gBar
  h_bar : h.map (IsLocalRing.residue (normedIntegers K)) = hBar
  error : ∀ i : ℕ, (f - g * h).coeff i ∈ I ^ (n + 1)

omit [CompleteSpace K] in
theorem MonicFactorApprox.step
    (f : Polynomial (normedIntegers K))
    (I : Ideal (normedIntegers K))
    (gBar hBar : Polynomial (IsLocalRing.ResidueField (normedIntegers K)))
    (hf : f.Monic)
    (hdeg : f.natDegree = gBar.natDegree + hBar.natDegree)
    (hI : I ≤ IsLocalRing.maximalIdeal (normedIntegers K))
    (hcoprime : IsCoprime gBar hBar)
    (n : ℕ) (a : MonicFactorApprox K f I gBar hBar n) :
    ∃ b : MonicFactorApprox K f I gBar hBar (n + 1),
      (∀ i : ℕ, (b.g - a.g).coeff i ∈ I ^ (n + 1)) ∧
      (∀ i : ℕ, (b.h - a.h).coeff i ∈ I ^ (n + 1)) := by
  have hg : (a.g.map (IsLocalRing.residue (normedIntegers K))).natDegree = a.g.natDegree :=
    a.g_monic.natDegree_map _
  have hh : (a.h.map (IsLocalRing.residue (normedIntegers K))).natDegree = a.h.natDegree :=
    a.h_monic.natDegree_map _
  have hdeg' : f.natDegree = a.g.natDegree + a.h.natDegree := by
    rw [← hg, ← hh, a.g_bar, a.h_bar]
    exact hdeg
  obtain ⟨g', h', hgm, hhm, hgb, hhb, hgd, hhd, herr⟩ :=
    hensel_factor_step_power K f a.g a.h I hI n hf a.g_monic a.h_monic
      hdeg' hg hh (by simpa [a.g_bar, a.h_bar] using hcoprime) a.error
  refine ⟨⟨g', h', hgm, hhm, hgb.trans a.g_bar, hhb.trans a.h_bar, herr⟩,
    hgd, hhd⟩

noncomputable def monicFactorApproxSeq
    (f : Polynomial (normedIntegers K))
    (I : Ideal (normedIntegers K))
    (gBar hBar : Polynomial (IsLocalRing.ResidueField (normedIntegers K)))
    (hf : f.Monic)
    (hdeg : f.natDegree = gBar.natDegree + hBar.natDegree)
    (hI : I ≤ IsLocalRing.maximalIdeal (normedIntegers K))
    (hcoprime : IsCoprime gBar hBar)
    (a₀ : MonicFactorApprox K f I gBar hBar 0) :
    ∀ n : ℕ, MonicFactorApprox K f I gBar hBar n
  | 0 => a₀
  | n + 1 =>
    (MonicFactorApprox.step K f I gBar hBar hf hdeg hI hcoprime n
      (monicFactorApproxSeq f I gBar hBar hf hdeg hI hcoprime a₀ n)).choose

omit [CompleteSpace K] in
theorem monicFactorApproxSeq_diff
    (f : Polynomial (normedIntegers K))
    (I : Ideal (normedIntegers K))
    (gBar hBar : Polynomial (IsLocalRing.ResidueField (normedIntegers K)))
    (hf : f.Monic)
    (hdeg : f.natDegree = gBar.natDegree + hBar.natDegree)
    (hI : I ≤ IsLocalRing.maximalIdeal (normedIntegers K))
    (hcoprime : IsCoprime gBar hBar)
    (a₀ : MonicFactorApprox K f I gBar hBar 0) (n : ℕ) :
    (∀ i : ℕ, ((monicFactorApproxSeq K f I gBar hBar hf hdeg hI hcoprime a₀ (n+1)).g -
      (monicFactorApproxSeq K f I gBar hBar hf hdeg hI hcoprime a₀ n).g).coeff i ∈
      I ^ (n + 1)) ∧
    (∀ i : ℕ, ((monicFactorApproxSeq K f I gBar hBar hf hdeg hI hcoprime a₀ (n+1)).h -
      (monicFactorApproxSeq K f I gBar hBar hf hdeg hI hcoprime a₀ n).h).coeff i ∈
      I ^ (n + 1)) := by
  exact (MonicFactorApprox.step K f I gBar hBar hf hdeg hI hcoprime n
    (monicFactorApproxSeq K f I gBar hBar hf hdeg hI hcoprime a₀ n)).choose_spec

theorem adic_limit_of_successive_differences
    {R : Type*} [CommRing R] (I : Ideal R) [IsPrecomplete I R]
    (c : ℕ → R)
    (hc : ∀ n : ℕ, c (n + 1) - c n ∈ I ^ (n + 1)) :
    ∃ L : R, ∀ n : ℕ, c n ≡ L [SMOD I ^ n] := by
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) c (by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih =>
      refine ih.trans ?_
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      have hpow : I ^ (n + 1) ≤ I ^ m := Ideal.pow_le_pow_right (by omega)
      exact hpow (by rw [← Ideal.neg_mem_iff, neg_sub]; exact hc n))
  exact ⟨L, fun n => by simpa only [smul_eq_mul, Ideal.mul_top] using hL n⟩

theorem polynomial_adic_limit_of_bounded_degree
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    (m : ℕ) (p : ℕ → Polynomial R)
    (hdeg : ∀ n : ℕ, (p n).natDegree ≤ m)
    (hdiff : ∀ n i : ℕ, (p (n + 1) - p n).coeff i ∈ I ^ (n + 1)) :
    ∃ q : Polynomial R, q.natDegree ≤ m ∧
      ∀ n i : ℕ, (p n).coeff i ≡ q.coeff i [SMOD I ^ n] := by
  classical
  let L (i : Fin (m + 1)) : R :=
    (adic_limit_of_successive_differences I (fun n => (p n).coeff i)
      (by intro n; simpa only [Polynomial.coeff_sub] using hdiff n i)).choose
  have hL (i : Fin (m + 1)) (n : ℕ) :
      (p n).coeff i ≡ L i [SMOD I ^ n] :=
    (adic_limit_of_successive_differences I (fun n => (p n).coeff i)
      (by intro k; simpa only [Polynomial.coeff_sub] using hdiff k i)).choose_spec n
  let q : Polynomial R := Polynomial.ofFn (m + 1) L
  refine ⟨q, by
    exact Nat.lt_succ_iff.mp (Polynomial.ofFn_natDegree_lt (by omega) L), ?_⟩
  intro n i
  by_cases hi : i < m + 1
  · simpa only [q, Polynomial.ofFn_coeff_eq_val_of_lt L hi] using hL ⟨i, hi⟩ n
  · have hip : m < i := by omega
    have hp0 : (p n).coeff i = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg n).trans_lt hip)
    have hq0 : q.coeff i = 0 := Polynomial.ofFn_coeff_eq_zero_of_ge L (by omega)
    simp [hp0, hq0]

theorem monic_of_adic_limit
    {R : Type*} [CommRing R] [Nontrivial R] (I : Ideal R) [IsAdicComplete I R]
    (m : ℕ) (p : ℕ → Polynomial R) (q : Polynomial R)
    (hp : ∀ n : ℕ, (p n).Monic ∧ (p n).natDegree = m)
    (hqdeg : q.natDegree ≤ m)
    (hlim : ∀ n i : ℕ, (p n).coeff i ≡ q.coeff i [SMOD I ^ n]) :
    q.Monic := by
  have hqm : q.coeff m = 1 := by
    apply sub_eq_zero.mp
    apply IsHausdorff.haus' (I := I)
    intro n
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    have h := hlim n m
    rw [SModEq.sub_mem] at h
    have hpm : (p n).coeff m = 1 := by rw [← (hp n).2]; exact (hp n).1.coeff_natDegree
    rw [hpm] at h
    rw [← Ideal.neg_mem_iff, neg_sub]
    exact h
  have hqdeg' : q.natDegree = m :=
    le_antisymm hqdeg (Polynomial.le_natDegree_of_ne_zero (by rw [hqm]; exact one_ne_zero))
  rw [Polynomial.Monic.def, ← Polynomial.coeff_natDegree, hqdeg']
  exact hqm

theorem polynomial_product_of_adic_limits
    {R : Type*} [CommRing R] (I : Ideal R) [IsHausdorff I R]
    (f : Polynomial R) (p q : ℕ → Polynomial R) (P Q : Polynomial R)
    (hp : ∀ n i : ℕ, (p n).coeff i ≡ P.coeff i [SMOD I ^ n])
    (hq : ∀ n i : ℕ, (q n).coeff i ≡ Q.coeff i [SMOD I ^ n])
    (he : ∀ n i : ℕ, (f - p n * q n).coeff i ∈ I ^ n) :
    f = P * Q := by
  apply Polynomial.ext
  intro i
  have hz : (f - P * Q).coeff i = 0 := by
    apply IsHausdorff.haus' (I := I)
    intro n
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    let J : Ideal (Polynomial R) := (I ^ n).map Polynomial.C
    have hpn : p n - P ∈ J := by
      change p n - P ∈ (I ^ n).map Polynomial.C
      rw [Ideal.mem_map_C_iff]
      intro j
      simpa only [Polynomial.coeff_sub] using SModEq.sub_mem.mp (hp n j)
    have hqn : q n - Q ∈ J := by
      change q n - Q ∈ (I ^ n).map Polynomial.C
      rw [Ideal.mem_map_C_iff]
      intro j
      simpa only [Polynomial.coeff_sub] using SModEq.sub_mem.mp (hq n j)
    have hen : f - p n * q n ∈ J := by
      change f - p n * q n ∈ (I ^ n).map Polynomial.C
      rw [Ideal.mem_map_C_iff]
      exact he n
    have hmem : f - P * Q ∈ J := by
      have hident : f - P * Q =
          (f - p n * q n) + (p n - P) * q n + P * (q n - Q) := by ring
      rw [hident]
      exact J.add_mem (J.add_mem hen (J.mul_mem_right _ hpn))
        (J.mul_mem_left _ hqn)
    exact (Ideal.mem_map_C_iff.mp hmem) i
  simpa only [Polynomial.coeff_sub, sub_eq_zero] using hz

omit [CompleteSpace K] in
theorem monic_factor_lift_of_initial
    (f : Polynomial (normedIntegers K))
    (I : Ideal (normedIntegers K)) [IsAdicComplete I (normedIntegers K)]
    (gBar hBar : Polynomial (IsLocalRing.ResidueField (normedIntegers K)))
    (hf : f.Monic)
    (hdeg : f.natDegree = gBar.natDegree + hBar.natDegree)
    (hI : I ≤ IsLocalRing.maximalIdeal (normedIntegers K))
    (hcoprime : IsCoprime gBar hBar)
    (a₀ : MonicFactorApprox K f I gBar hBar 0) :
    ∃ g h : Polynomial (normedIntegers K),
      g.Monic ∧ h.Monic ∧ f = g * h ∧
      g.map (IsLocalRing.residue (normedIntegers K)) = gBar ∧
      h.map (IsLocalRing.residue (normedIntegers K)) = hBar := by
  let a := monicFactorApproxSeq K f I gBar hBar hf hdeg hI hcoprime a₀
  let p : ℕ → Polynomial (normedIntegers K) := fun n => (a n).g
  let q : ℕ → Polynomial (normedIntegers K) := fun n => (a n).h
  have hpdeg (n : ℕ) : (p n).natDegree = gBar.natDegree := by
    rw [← (a n).g_bar]
    exact ((a n).g_monic.natDegree_map _).symm
  have hqdeg (n : ℕ) : (q n).natDegree = hBar.natDegree := by
    rw [← (a n).h_bar]
    exact ((a n).h_monic.natDegree_map _).symm
  have hpdiff (n i : ℕ) : (p (n + 1) - p n).coeff i ∈ I ^ (n + 1) :=
    (monicFactorApproxSeq_diff K f I gBar hBar hf hdeg hI hcoprime a₀ n).1 i
  have hqdiff (n i : ℕ) : (q (n + 1) - q n).coeff i ∈ I ^ (n + 1) :=
    (monicFactorApproxSeq_diff K f I gBar hBar hf hdeg hI hcoprime a₀ n).2 i
  obtain ⟨g, hgdeg, hglim⟩ := polynomial_adic_limit_of_bounded_degree I
    gBar.natDegree p (fun n => (hpdeg n).le) hpdiff
  obtain ⟨h, hhdeg, hhlim⟩ := polynomial_adic_limit_of_bounded_degree I
    hBar.natDegree q (fun n => (hqdeg n).le) hqdiff
  have hgm : g.Monic := monic_of_adic_limit I gBar.natDegree p g
    (fun n => ⟨(a n).g_monic, hpdeg n⟩) hgdeg hglim
  have hhm : h.Monic := monic_of_adic_limit I hBar.natDegree q h
    (fun n => ⟨(a n).h_monic, hqdeg n⟩) hhdeg hhlim
  have hgeq : g.map (IsLocalRing.residue (normedIntegers K)) = gBar := by
    have heq := polynomial_map_residue_eq_of_coeff_sub_mem K I hI (p 1) g (by
      intro i
      have hi := SModEq.sub_mem.mp (hglim 1 i)
      simpa only [Polynomial.coeff_sub, pow_one] using hi)
    exact heq.symm.trans (a 1).g_bar
  have hheq : h.map (IsLocalRing.residue (normedIntegers K)) = hBar := by
    have heq := polynomial_map_residue_eq_of_coeff_sub_mem K I hI (q 1) h (by
      intro i
      have hi := SModEq.sub_mem.mp (hhlim 1 i)
      simpa only [Polynomial.coeff_sub, pow_one] using hi)
    exact heq.symm.trans (a 1).h_bar
  have hprod : f = g * h := polynomial_product_of_adic_limits I f p q g h
    hglim hhlim (by
      intro n i
      exact Ideal.pow_le_pow_right (Nat.le_succ n) ((a n).error i))
  exact ⟨g, h, hgm, hhm, hprod, hgeq, hheq⟩

theorem lift_monic_coprime_factorization
    (f : Polynomial (normedIntegers K)) (hf : f.Monic)
    (gBar hBar : Polynomial (IsLocalRing.ResidueField (normedIntegers K)))
    (hgBar : gBar.Monic) (hhBar : hBar.Monic)
    (hfactor : f.map (IsLocalRing.residue (normedIntegers K)) = gBar * hBar)
    (hcoprime : IsCoprime gBar hBar) :
    ∃ g h : Polynomial (normedIntegers K),
      g.Monic ∧ h.Monic ∧ f = g * h ∧
      g.map (IsLocalRing.residue (normedIntegers K)) = gBar ∧
      h.map (IsLocalRing.residue (normedIntegers K)) = hBar := by
  obtain ⟨g₀, hgmap, _, hgm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.map_surjective (IsLocalRing.residue (normedIntegers K))
      Ideal.Quotient.mk_surjective gBar) hgBar
  obtain ⟨h₀, hhmap, _, hhm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.map_surjective (IsLocalRing.residue (normedIntegers K))
      Ideal.Quotient.mk_surjective hBar) hhBar
  have hdeg : f.natDegree = gBar.natDegree + hBar.natDegree := by
    calc
      f.natDegree = (f.map (IsLocalRing.residue (normedIntegers K))).natDegree :=
        (hf.natDegree_map _).symm
      _ = (gBar * hBar).natDegree := by rw [hfactor]
      _ = gBar.natDegree + hBar.natDegree := hgBar.natDegree_mul hhBar
  let e := f - g₀ * h₀
  have hebar : e.map (IsLocalRing.residue (normedIntegers K)) = 0 := by
    change (f - g₀ * h₀).map _ = 0
    rw [Polynomial.map_sub, Polynomial.map_mul, hfactor, hgmap, hhmap, sub_self]
  by_cases he0 : e = 0
  · refine ⟨g₀, h₀, hgm, hhm, ?_, hgmap, hhmap⟩
    exact sub_eq_zero.mp he0
  obtain ⟨t, ht0, ht1, htcoeff⟩ :=
    polynomial_residue_zero_in_principal_ideal K e he0 hebar
  let I : Ideal (normedIntegers K) := Ideal.span {t}
  letI : IsAdicComplete I (normedIntegers K) :=
    isAdicComplete_span_singleton K t ht0 ht1
  have hI : I ≤ IsLocalRing.maximalIdeal (normedIntegers K) := by
    exact (IsLocalRing.maximalIdeal (normedIntegers K)).span_singleton_le_iff_mem.mpr
      ((mem_maximalIdeal_iff_norm_lt_one K t).mpr ht1)
  let a₀ : MonicFactorApprox K f I gBar hBar 0 :=
    ⟨g₀, h₀, hgm, hhm, hgmap, hhmap, by
      intro i
      simpa [e, I] using htcoeff i⟩
  exact monic_factor_lift_of_initial K f I gBar hBar hf hdeg hI hcoprime a₀

theorem lift_coprime_factorization_of_monic
    (f : Polynomial (normedIntegers K)) (hf : f.Monic)
    (gBar hBar : Polynomial (IsLocalRing.ResidueField (normedIntegers K)))
    (hfactor : f.map (IsLocalRing.residue (normedIntegers K)) = gBar * hBar)
    (hcoprime : IsCoprime gBar hBar) :
    ∃ g h : Polynomial (normedIntegers K),
      f = g * h ∧ g.natDegree = gBar.natDegree ∧
      g.map (IsLocalRing.residue (normedIntegers K)) = gBar ∧
      h.map (IsLocalRing.residue (normedIntegers K)) = hBar := by
  let ρ := IsLocalRing.residue (normedIntegers K)
  have hprod0 : gBar * hBar ≠ 0 := by
    rw [← hfactor]
    exact (hf.map ρ).ne_zero
  have hg0 : gBar ≠ 0 := left_ne_zero_of_mul hprod0
  let c := gBar.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
  let GBar := gBar * Polynomial.C c⁻¹
  let HBar := Polynomial.C c * hBar
  have hnorm : GBar * HBar = gBar * hBar := by
    calc
      GBar * HBar = gBar * (Polynomial.C c⁻¹ * Polynomial.C c) * hBar := by
        dsimp [GBar, HBar]; ring
      _ = gBar * hBar := by simp [← Polynomial.C_mul, inv_mul_cancel₀ hc]
  have hGmonic : GBar.Monic := Polynomial.monic_mul_leadingCoeff_inv hg0
  have hHmonic : HBar.Monic := hGmonic.of_mul_monic_left (by
    rw [hnorm, ← hfactor]
    exact hf.map ρ)
  have hcoprimeNorm : IsCoprime GBar HBar := by
    have hCu : IsUnit (Polynomial.C (c⁻¹)) :=
      (isUnit_iff_ne_zero.mpr (inv_ne_zero hc)).map Polynomial.C
    have hCv : IsUnit (Polynomial.C c) :=
      (isUnit_iff_ne_zero.mpr hc).map Polynomial.C
    simpa only [GBar, HBar, mul_comm gBar (Polynomial.C c⁻¹)] using
      (isCoprime_mul_units_left hCu hCv gBar hBar).mpr hcoprime
  obtain ⟨G, H, hGmonic', _, hGH, hGmap, hHmap⟩ :=
    lift_monic_coprime_factorization K f hf GBar HBar hGmonic hHmonic
      (hfactor.trans hnorm.symm) hcoprimeNorm
  obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective c
  change ρ d = c at hd
  have hdu : IsUnit d := (isUnit_map_iff ρ d).mp
    (by rw [hd]; exact isUnit_iff_ne_zero.mpr hc)
  let D := hdu.unit
  have hD : ρ (D : normedIntegers K) = c := hd
  let g := G * Polynomial.C (D : normedIntegers K)
  let h := Polynomial.C ((D⁻¹ : (normedIntegers K)ˣ) : normedIntegers K) * H
  refine ⟨g, h, ?_, ?_, ?_, ?_⟩
  · rw [hGH]
    dsimp [g, h]
    calc
      G * H = G * (Polynomial.C (D : normedIntegers K) *
          Polynomial.C ((D⁻¹ : (normedIntegers K)ˣ) : normedIntegers K)) * H := by
        simp [← Polynomial.C_mul]
      _ = (G * Polynomial.C (D : normedIntegers K)) *
          (Polynomial.C ((D⁻¹ : (normedIntegers K)ˣ) : normedIntegers K) * H) := by ring
  · dsimp [g]
    rw [Polynomial.natDegree_mul_C_of_isUnit D.isUnit]
    have hGdeg : G.natDegree = GBar.natDegree := by
      rw [← hGmap]
      exact (hGmonic'.natDegree_map ρ).symm
    rw [hGdeg]
    exact Polynomial.natDegree_mul_C (inv_ne_zero hc)
  · dsimp [g]
    rw [Polynomial.map_mul, Polynomial.map_C, hGmap, hD]
    dsimp [GBar]
    calc
      gBar * Polynomial.C c⁻¹ * Polynomial.C c =
          gBar * Polynomial.C (c⁻¹ * c) := by rw [mul_assoc, ← Polynomial.C_mul]
      _ = gBar := by simp [inv_mul_cancel₀ hc]
  · dsimp [h]
    rw [Polynomial.map_mul, Polynomial.map_C, hHmap]
    have hDinv : ρ ((D⁻¹ : (normedIntegers K)ˣ) : normedIntegers K) = c⁻¹ := by
      rw [← hD]
      exact map_units_inv ρ D
    rw [hDinv]
    dsimp [HBar]
    calc
      Polynomial.C c⁻¹ * (Polynomial.C c * hBar) =
          Polynomial.C (c⁻¹ * c) * hBar := by rw [← mul_assoc, ← Polynomial.C_mul]
      _ = hBar := by simp [inv_mul_cancel₀ hc]

theorem lift_coprime_factorization_of_unit_leading_coeff
    (f : Polynomial (normedIntegers K)) (hu : IsUnit f.leadingCoeff)
    (gBar hBar : Polynomial (IsLocalRing.ResidueField (normedIntegers K)))
    (hfactor : f.map (IsLocalRing.residue (normedIntegers K)) = gBar * hBar)
    (hcoprime : IsCoprime gBar hBar) :
    ∃ g h : Polynomial (normedIntegers K),
      f = g * h ∧ g.natDegree = gBar.natDegree ∧
      g.map (IsLocalRing.residue (normedIntegers K)) = gBar ∧
      h.map (IsLocalRing.residue (normedIntegers K)) = hBar := by
  let ρ := IsLocalRing.residue (normedIntegers K)
  let u := hu.unit
  let F := (u⁻¹ : (normedIntegers K)ˣ) • f
  have hF : F.Monic := Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hu
  let c := ρ (u : normedIntegers K)
  have hc : c ≠ 0 := (u.isUnit.map ρ).ne_zero
  have hFbar : F.map ρ = (Polynomial.C c⁻¹ * gBar) * hBar := by
    dsimp [F, c, ρ]
    rw [Units.smul_def, Polynomial.map_smul, map_units_inv]
    rw [hfactor]
    simp only [Polynomial.smul_eq_C_mul]
    ring
  have hcoprime' : IsCoprime (Polynomial.C c⁻¹ * gBar) hBar :=
    (isCoprime_mul_unit_left_left
      ((isUnit_iff_ne_zero.mpr (inv_ne_zero hc)).map Polynomial.C) gBar hBar).mpr hcoprime
  obtain ⟨G, H, hprod, hdeg, hGmap, hHmap⟩ :=
    lift_coprime_factorization_of_monic K F hF _ _ hFbar hcoprime'
  refine ⟨(u : normedIntegers K) • G, H, ?_, ?_, ?_, hHmap⟩
  · have hfF : f = (u : normedIntegers K) • F := by
      dsimp [F]
      change f = u • u⁻¹ • f
      exact (smul_inv_smul u f).symm
    rw [hfF, hprod, smul_mul_assoc]
  · rw [Polynomial.natDegree_smul_of_smul_regular _ (isSMulRegular_of_group u)]
    rw [hdeg]
    exact Polynomial.natDegree_C_mul_of_isUnit
      (isUnit_iff_ne_zero.mpr (inv_ne_zero hc)) _
  · rw [Polynomial.map_smul, hGmap]
    simp only [Polynomial.smul_eq_C_mul]
    change Polynomial.C c * (Polynomial.C c⁻¹ * gBar) = gBar
    rw [← mul_assoc, ← Polynomial.C_mul]
    simp [hc]

theorem weierstrass_division_unit_of_same_order
    {A : Type*} [CommRing A] [IsLocalRing A]
    (I : Ideal A) (z q : PowerSeries A) (r : Polynomial A) (n : ℕ)
    (horderI : (z.map (Ideal.Quotient.mk I)).order.toNat = n)
    (horderM : (z.map (IsLocalRing.residue A)).order.toNat = n)
    (hz : z.map (IsLocalRing.residue A) ≠ 0)
    (hdiv : (PowerSeries.X ^ n).IsWeierstrassDivisionAt z q r I) :
    IsUnit q := by
  have hdiv' : PowerSeries.IsWeierstrassDivision
      (PowerSeries.X ^ (z.map (IsLocalRing.residue A)).order.toNat) z q r := by
    rw [horderM]
    refine ⟨?_, hdiv.eq_mul_add⟩
    change r.degree < (z.map (IsLocalRing.residue A)).order.toNat
    rw [horderM]
    simpa only [horderI] using hdiv.degree_lt
  exact hdiv'.isUnit_of_map_ne_zero hz

theorem weierstrass_factorization_of_adic_order
    {A : Type*} [CommRing A] [IsLocalRing A]
    (I : Ideal A) [IsAdicComplete I A] (z : PowerSeries A) (n : ℕ)
    (horderI : (z.map (Ideal.Quotient.mk I)).order.toNat = n)
    (horderM : (z.map (IsLocalRing.residue A)).order.toNat = n)
    (hunit : IsUnit (PowerSeries.coeff n z))
    (hz : z.map (IsLocalRing.residue A) ≠ 0) :
    ∃ p : Polynomial A, ∃ u : PowerSeries A,
      PowerSeries.IsWeierstrassFactorization z p u := by
  have H : PowerSeries.IsWeierstrassDivisorAt z I := by
    simpa only [PowerSeries.IsWeierstrassDivisorAt, horderI] using hunit
  let q := H.div (PowerSeries.X ^ n)
  let r := H.mod (PowerSeries.X ^ n)
  have hdiv := H.isWeierstrassDivisionAt_div_mod (PowerSeries.X ^ n)
  have hdiv' : PowerSeries.IsWeierstrassDivision
      (PowerSeries.X ^ (z.map (IsLocalRing.residue A)).order.toNat) z q r := by
    rw [horderM]
    refine ⟨?_, hdiv.eq_mul_add⟩
    change r.degree < (z.map (IsLocalRing.residue A)).order.toNat
    rw [horderM]
    simpa only [horderI] using hdiv.degree_lt
  exact ⟨_, _, hdiv'.isWeierstrassFactorization hz⟩

theorem polynomial_dvd_of_distinguished_power_series_factor
    (z P : Polynomial (normedIntegers K)) (u : PowerSeries (normedIntegers K))
    (H : PowerSeries.IsWeierstrassFactorization z P u)
    (t₀ : normedIntegers K) (ht₀0 : (t₀ : K) ≠ 0)
    (ht₀1 : ‖(t₀ : K)‖ < 1) :
    P ∣ z := by
  classical
  let s : Finset (normedIntegers K) :=
    insert t₀ ((Finset.range P.natDegree).image P.coeff)
  have hs : ∀ x ∈ s, x ∈ IsLocalRing.maximalIdeal (normedIntegers K) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hx0 | hx
    · simpa only [hx0] using (mem_maximalIdeal_iff_norm_lt_one K t₀).mpr ht₀1
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact H.isDistinguishedAt.mem (Finset.mem_range.mp hi)
  obtain ⟨t, ht0, ht1, ht⟩ := finite_maximal_elements_in_principal_ideal K
    s hs ⟨t₀, Finset.mem_insert_self _ _, ht₀0⟩
  let I : Ideal (normedIntegers K) := Ideal.span {t}
  letI : IsAdicComplete I (normedIntegers K) :=
    isAdicComplete_span_singleton K t ht0 ht1
  have hIle : I ≤ IsLocalRing.maximalIdeal (normedIntegers K) :=
    (IsLocalRing.maximalIdeal (normedIntegers K)).span_singleton_le_iff_mem.mpr
      ((mem_maximalIdeal_iff_norm_lt_one K t).mpr ht1)
  have hIne : I ≠ ⊤ := by
    intro h
    have hm : (⊤ : Ideal (normedIntegers K)) ≤
        IsLocalRing.maximalIdeal (normedIntegers K) := by simpa [h] using hIle
    exact (Ideal.IsMaximal.ne_top (inferInstance :
      (IsLocalRing.maximalIdeal (normedIntegers K)).IsMaximal)) (top_le_iff.mp hm)
  haveI : Nontrivial (normedIntegers K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hIne
  have HP : P.IsDistinguishedAt I := by
    refine ⟨⟨fun {i} hi => ?_⟩, H.isDistinguishedAt.monic⟩
    exact ht (P.coeff i) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩))
  let q := z /ₘ P
  let r := z %ₘ P
  have hr : r.degree < ((P : PowerSeries (normedIntegers K)).map
      (Ideal.Quotient.mk I)).order.toNat := by
    have hord : ((P : PowerSeries (normedIntegers K)).map
        (Ideal.Quotient.mk I)).order.toNat = P.natDegree := by
      rw [← Polynomial.polynomial_map_coe, HP.map_eq_X_pow]
      simp
    rw [hord]
    simpa only [Polynomial.degree_eq_natDegree HP.monic.ne_zero] using
      (Polynomial.degree_modByMonic_lt z HP.monic)
  have hmul : (P : PowerSeries (normedIntegers K)) * (u - q) = r := by
    have hz : (z : PowerSeries (normedIntegers K)) = P * u := H.eq_mul
    have hpdiv : z = P * q + r := by
      simpa only [add_comm] using (Polynomial.modByMonic_add_div z P).symm
    have hdiv := congrArg (fun x : Polynomial (normedIntegers K) =>
      (x : PowerSeries (normedIntegers K))) hpdiv
    simp only [Polynomial.coe_add, Polynomial.coe_mul] at hdiv
    rw [hz] at hdiv
    calc
      (P : PowerSeries (normedIntegers K)) * (u - q) = P * u - P * q := by ring
      _ = r := by linear_combination hdiv
  have hzero := HP.isWeierstrassDivisorAt'.eq_zero_of_mul_eq hr hmul
  have hr0 : r = 0 := hzero.2
  refine ⟨q, ?_⟩
  have hdiv := Polynomial.modByMonic_add_div z P
  change z %ₘ P = 0 at hr0
  rw [hr0, zero_add] at hdiv
  exact hdiv.symm

theorem reflect_order_map_of_high_coeff_mem
    {A : Type*} [CommRing A]
    (f : Polynomial A) (I : Ideal A) (n : ℕ)
    (hn : n ≤ f.natDegree)
    (hhigh : ∀ j : ℕ, n < j → f.coeff j ∈ I)
    (hcoeff : Ideal.Quotient.mk I (f.coeff n) ≠ 0) :
    (((f.reflect f.natDegree : Polynomial A) : PowerSeries A).map
      (Ideal.Quotient.mk I)).order.toNat = f.natDegree - n := by
  let d := f.natDegree
  have hord : (((f.reflect d : Polynomial A) : PowerSeries A).map
      (Ideal.Quotient.mk I)).order = (d - n : ℕ) := by
    apply PowerSeries.order_eq_nat.mpr
    constructor
    · simpa [PowerSeries.coeff_map, Polynomial.coeff_reflect,
        Polynomial.revAt_le (Nat.sub_le d n), d, Nat.sub_sub_self hn] using hcoeff
    · intro i hi
      have hid : i ≤ d := by omega
      have hni : n < d - i := by omega
      have hmem := hhigh (d - i) hni
      simpa [PowerSeries.coeff_map, Polynomial.coeff_reflect,
        Polynomial.revAt_le hid, d, Ideal.Quotient.eq_zero_iff_mem] using hmem
  change (((f.reflect d : Polynomial A) : PowerSeries A).map
    (Ideal.Quotient.mk I)).order.toNat = d - n
  rw [hord]
  exact ENat.toNat_coe _

omit [CompleteSpace K] in
theorem reflect_distinguished_factor_to_polynomial_factor
    (f P Q : Polynomial (normedIntegers K)) (n : ℕ)
    (hn : n ≤ f.natDegree)
    (hPdeg : P.natDegree = f.natDegree - n)
    (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal (normedIntegers K)))
    (hprod : f.reflect f.natDegree = P * Q) :
    ∃ a b : Polynomial (normedIntegers K),
      f = a * b ∧
      a.map (IsLocalRing.residue (normedIntegers K)) = 1 ∧
      b.map (IsLocalRing.residue (normedIntegers K)) =
        f.map (IsLocalRing.residue (normedIntegers K)) ∧
      b.natDegree ≤ n := by
  let d := f.natDegree
  let r := d - n
  have hQdeg : Q.natDegree ≤ n := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hdeg : r + Q.natDegree = (f.reflect d).natDegree := by
        calc
          r + Q.natDegree = (P * Q).natDegree := by
            rw [hP.monic.natDegree_mul' hQ0, hPdeg]
          _ = (f.reflect d).natDegree := by rw [hprod]
      have hbound : (f.reflect d).natDegree ≤ d := by
        simpa [d] using (Polynomial.natDegree_reflect_le (N := d) (p := f))
      omega
  let a := P.reflect r
  let b := Q.reflect n
  have hfactor : f = a * b := by
    have hmul := Polynomial.reflect_mul P Q (by simpa [r] using hPdeg.le) hQdeg
    have hdr : r + n = d := Nat.sub_add_cancel hn
    dsimp [a, b]
    rw [← hmul, ← hprod, hdr]
    exact (Polynomial.reflect_reflect (N := d) (p := f)).symm
  have habar : a.map (IsLocalRing.residue (normedIntegers K)) = 1 := by
    have hPbar : P.map (IsLocalRing.residue (normedIntegers K)) =
        Polynomial.X ^ r := by
      simpa [r, d, hPdeg] using hP.map_eq_X_pow
    dsimp [a]
    rw [← Polynomial.reflect_map, hPbar]
    simp [r, Polynomial.revAt]
  refine ⟨a, b, hfactor, habar, ?_, ?_⟩
  have hm := congrArg (Polynomial.map (IsLocalRing.residue (normedIntegers K))) hfactor
  rw [Polynomial.map_mul, habar, one_mul] at hm
  · exact hm.symm
  · exact (Polynomial.natDegree_reflect_le (N := n) (p := Q)).trans_eq (max_eq_left hQdeg)

theorem factor_through_unit_leading_coeff
    (f : Polynomial (normedIntegers K))
    (hfbar : f.map (IsLocalRing.residue (normedIntegers K)) ≠ 0) :
    ∃ a b : Polynomial (normedIntegers K),
      f = a * b ∧
      a.map (IsLocalRing.residue (normedIntegers K)) = 1 ∧
      b.map (IsLocalRing.residue (normedIntegers K)) =
        f.map (IsLocalRing.residue (normedIntegers K)) ∧
      IsUnit b.leadingCoeff := by
  classical
  let ρ := IsLocalRing.residue (normedIntegers K)
  let n := (f.map ρ).natDegree
  let d := f.natDegree
  have hn : n ≤ d := Polynomial.natDegree_map_le
  have hcoeff : ρ (f.coeff n) ≠ 0 := by
    have hlead := Polynomial.leadingCoeff_ne_zero.mpr hfbar
    simpa only [Polynomial.leadingCoeff, Polynomial.coeff_map] using hlead
  have hcoeffUnit : IsUnit (f.coeff n) :=
    (isUnit_map_iff ρ (f.coeff n)).mp (isUnit_iff_ne_zero.mpr hcoeff)
  by_cases hdn : d = n
  · refine ⟨1, f, by simp, by simp, by simp, ?_⟩
    simpa [d, hdn, Polynomial.leadingCoeff] using hcoeffUnit
  have hnd : n < d := lt_of_le_of_ne hn (Ne.symm hdn)
  have hhighM (j : ℕ) (hj : n < j) :
      f.coeff j ∈ IsLocalRing.maximalIdeal (normedIntegers K) := by
    apply (IsLocalRing.residue_eq_zero_iff (f.coeff j)).mp
    have hz : (f.map ρ).coeff j = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt hj
    simpa only [Polynomial.coeff_map] using hz
  let s : Finset (normedIntegers K) := (Finset.Ioc n d).image f.coeff
  obtain ⟨t, ht0, ht1, ht⟩ := finite_maximal_elements_in_principal_ideal K s
    (by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact hhighM j (Finset.mem_Ioc.mp hj).1)
    (by
      refine ⟨f.coeff d, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨d, Finset.mem_Ioc.mpr ⟨hnd, le_rfl⟩, rfl⟩
      · have hf0 : f ≠ 0 := by
          intro h
          exact hfbar (by simp [h])
        have hlead := Polynomial.leadingCoeff_ne_zero.mpr hf0
        intro h
        apply hlead
        exact Subtype.ext (by simpa only [d, Polynomial.leadingCoeff] using h))
  let I : Ideal (normedIntegers K) := Ideal.span {t}
  letI : IsAdicComplete I (normedIntegers K) :=
    isAdicComplete_span_singleton K t ht0 ht1
  have hIle : I ≤ IsLocalRing.maximalIdeal (normedIntegers K) :=
    (IsLocalRing.maximalIdeal (normedIntegers K)).span_singleton_le_iff_mem.mpr
      ((mem_maximalIdeal_iff_norm_lt_one K t).mpr ht1)
  have hIne : I ≠ ⊤ := by
    intro h
    have hm : (⊤ : Ideal (normedIntegers K)) ≤
        IsLocalRing.maximalIdeal (normedIntegers K) := by simpa [h] using hIle
    exact (Ideal.IsMaximal.ne_top (inferInstance :
      (IsLocalRing.maximalIdeal (normedIntegers K)).IsMaximal)) (top_le_iff.mp hm)
  haveI : Nontrivial (normedIntegers K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hIne
  have hhighI (j : ℕ) (hj : n < j) : f.coeff j ∈ I := by
    by_cases hjd : j ≤ d
    · exact ht _ (Finset.mem_image.mpr
        ⟨j, Finset.mem_Ioc.mpr ⟨hj, hjd⟩, rfl⟩)
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hjd)]
  have hcoeffI : Ideal.Quotient.mk I (f.coeff n) ≠ 0 :=
    (hcoeffUnit.map (Ideal.Quotient.mk I)).ne_zero
  let R := f.reflect d
  have horderI : (((R : Polynomial (normedIntegers K)) : PowerSeries _).map
      (Ideal.Quotient.mk I)).order.toNat = d - n := by
    simpa [R, d] using reflect_order_map_of_high_coeff_mem f I n hn hhighI hcoeffI
  have horderM : (((R : Polynomial (normedIntegers K)) : PowerSeries _).map ρ).order.toNat =
      d - n := by
    simpa [R, d, ρ] using reflect_order_map_of_high_coeff_mem f
      (IsLocalRing.maximalIdeal (normedIntegers K)) n hn hhighM hcoeff
  have hunitR : IsUnit (PowerSeries.coeff (d - n)
      ((R : Polynomial (normedIntegers K)) : PowerSeries (normedIntegers K))) := by
    simpa [R, d, PowerSeries.coeff_coe, Polynomial.coeff_reflect,
      Polynomial.revAt_le (Nat.sub_le d n), Nat.sub_sub_self hn] using hcoeffUnit
  have hRbar : ((R : Polynomial (normedIntegers K)) : PowerSeries _).map ρ ≠ 0 := by
    apply PowerSeries.exists_coeff_ne_zero_iff_ne_zero.mp
    refine ⟨d - n, ?_⟩
    simpa [R, d, ρ, PowerSeries.coeff_map, Polynomial.coeff_reflect,
      Polynomial.revAt_le (Nat.sub_le d n), Nat.sub_sub_self hn] using hcoeff
  obtain ⟨P, u, H⟩ := weierstrass_factorization_of_adic_order I
    (R : PowerSeries _) (d - n) horderI horderM hunitR hRbar
  have hPdvd : P ∣ R := polynomial_dvd_of_distinguished_power_series_factor
    K R P u H t ht0 ht1
  obtain ⟨Q, hPQ⟩ := hPdvd
  have hPdeg : P.natDegree = d - n := by
    rw [H.natDegree_eq_toNat_order_map]
    exact horderM
  obtain ⟨a, b, hab, habar, hbbar, hble⟩ :=
    reflect_distinguished_factor_to_polynomial_factor K f P Q n hn
      (by simpa [d] using hPdeg) H.isDistinguishedAt (by simpa [R] using hPQ)
  have hbdeg : b.natDegree = n := by
    have hge : n ≤ b.natDegree := by
      calc
        n = (f.map ρ).natDegree := rfl
        _ = (b.map ρ).natDegree := by rw [hbbar]
        _ ≤ b.natDegree := Polynomial.natDegree_map_le
    exact le_antisymm hble hge
  have hbu : IsUnit b.leadingCoeff := by
    apply (isUnit_map_iff ρ b.leadingCoeff).mp
    apply isUnit_iff_ne_zero.mpr
    have hlead : ρ b.leadingCoeff = (f.map ρ).leadingCoeff := by
      have h := congrArg (fun p : Polynomial
          (IsLocalRing.ResidueField (normedIntegers K)) => p.coeff n) hbbar
      simpa only [Polynomial.leadingCoeff, hbdeg, Polynomial.coeff_map] using h
    rw [hlead]
    exact Polynomial.leadingCoeff_ne_zero.mpr hfbar
  exact ⟨a, b, hab, habar, hbbar, hbu⟩

theorem lift_coprime_factorization
    (f : Polynomial (normedIntegers K))
    (hf_prim : f.map (IsLocalRing.residue (normedIntegers K)) ≠ 0)
    (gBar hBar : Polynomial (IsLocalRing.ResidueField (normedIntegers K)))
    (h_factor : f.map (IsLocalRing.residue (normedIntegers K)) = gBar * hBar)
    (h_coprime : IsCoprime gBar hBar) :
    ∃ g h : Polynomial (normedIntegers K),
      f = g * h ∧
      g.natDegree = gBar.natDegree ∧
      g.map (IsLocalRing.residue (normedIntegers K)) = gBar ∧
      h.map (IsLocalRing.residue (normedIntegers K)) = hBar := by
  obtain ⟨a, b, hab, habar, hbbar, hbu⟩ :=
    factor_through_unit_leading_coeff K f hf_prim
  obtain ⟨g, h, hgh, hgdeg, hgbar, hhbar⟩ :=
    lift_coprime_factorization_of_unit_leading_coeff K b hbu gBar hBar
      (hbbar.trans h_factor) h_coprime
  refine ⟨g, a * h, ?_, hgdeg, hgbar, ?_⟩
  · rw [hab, hgh]
    ring
  · rw [Polynomial.map_mul, habar, one_mul, hhbar]

omit [CompleteSpace K] in
theorem initial_coprime_factor_approximation
    (f : Polynomial (normedIntegers K))
    (gBar hBar : Polynomial (IsLocalRing.ResidueField (normedIntegers K)))
    (hfactor : f.map (IsLocalRing.residue (normedIntegers K)) = gBar * hBar)
    (hcoprime : IsCoprime gBar hBar) :
    ∃ g h : Polynomial (normedIntegers K),
      g.natDegree = gBar.natDegree ∧
      h.natDegree = hBar.natDegree ∧
      g.map (IsLocalRing.residue (normedIntegers K)) = gBar ∧
      h.map (IsLocalRing.residue (normedIntegers K)) = hBar ∧
      IsUnit (Polynomial.resultant g h) ∧
      ((f = g * h) ∨
        ∃ t : normedIntegers K, (t : K) ≠ 0 ∧ ‖(t : K)‖ < 1 ∧
          ∀ n : ℕ, (f - g * h).coeff n ∈ Ideal.span {t}) := by
  obtain ⟨g, hgbar, hgdeg⟩ := lift_residue_polynomial_same_degree K gBar
  obtain ⟨h, hhbar, hhdeg⟩ := lift_residue_polynomial_same_degree K hBar
  refine ⟨g, h, hgdeg, hhdeg, hgbar, hhbar, ?_, ?_⟩
  · exact resultant_isUnit_of_coprime_residue K g h
      (by rw [hgbar, hgdeg]) (by rw [hhbar, hhdeg]) (by simpa [hgbar, hhbar] using hcoprime)
  · by_cases hexact : f = g * h
    · exact Or.inl hexact
    · right
      have herr : (f - g * h).map (IsLocalRing.residue (normedIntegers K)) = 0 := by
        rw [Polynomial.map_sub, hfactor, Polynomial.map_mul, hgbar, hhbar, sub_self]
      exact polynomial_residue_zero_in_principal_ideal K (f - g * h)
        (sub_ne_zero.mpr hexact) herr

omit [CompleteSpace K] in
theorem initial_monic_factor_division
    (f : Polynomial (normedIntegers K))
    (gBar hBar : Polynomial (IsLocalRing.ResidueField (normedIntegers K)))
    (hgMonic : gBar.Monic)
    (hfactor : f.map (IsLocalRing.residue (normedIntegers K)) = gBar * hBar) :
    ∃ g q r : Polynomial (normedIntegers K),
      g.Monic ∧
      g.natDegree = gBar.natDegree ∧
      g.map (IsLocalRing.residue (normedIntegers K)) = gBar ∧
      f = g * q + r ∧
      r.degree < g.degree ∧
      r.map (IsLocalRing.residue (normedIntegers K)) = 0 ∧
      q.map (IsLocalRing.residue (normedIntegers K)) = hBar := by
  obtain ⟨g, hgbar, hgdeg, hg⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.map_surjective (IsLocalRing.residue (normedIntegers K))
      Ideal.Quotient.mk_surjective gBar) hgMonic
  refine ⟨g, f /ₘ g, f %ₘ g, hg, hgdeg, hgbar, ?_, ?_, ?_, ?_⟩
  · simpa only [add_comm] using (Polynomial.modByMonic_add_div f g).symm
  · exact Polynomial.degree_modByMonic_lt f hg
  · rw [Polynomial.map_modByMonic _ hg, hfactor, hgbar,
      Polynomial.self_mul_modByMonic hgMonic]
  · rw [Polynomial.map_divByMonic _ hg, hfactor, hgbar,
      Polynomial.mul_divByMonic_cancel_left hBar hgMonic]

theorem lift_simple_root (f : Polynomial (normedIntegers K)) (hf : f.Monic)
    (a₀ : normedIntegers K)
    (hval : f.eval a₀ ∈ IsLocalRing.maximalIdeal (normedIntegers K))
    (hderiv : IsUnit (f.derivative.eval a₀)) :
    ∃ a : normedIntegers K, f.IsRoot a ∧
      a - a₀ ∈ IsLocalRing.maximalIdeal (normedIntegers K) := by
  by_cases ht0 : (↑(f.eval a₀) : K) = 0
  · have heval : f.eval a₀ = 0 := Subtype.ext ht0
    exact ⟨a₀, heval, by simp⟩
  let I : Ideal (normedIntegers K) := Ideal.span {f.eval a₀}
  have ht1 : ‖(↑(f.eval a₀) : K)‖ < 1 :=
    (mem_maximalIdeal_iff_norm_lt_one K (f.eval a₀)).mp hval
  letI : IsAdicComplete I (normedIntegers K) :=
    isAdicComplete_span_singleton K (f.eval a₀) ht0 ht1
  have hroot := HenselianRing.is_henselian f hf a₀
    (Ideal.mem_span_singleton_self (f.eval a₀))
    (hderiv.map (Ideal.Quotient.mk I))
  obtain ⟨a, ha, hcong⟩ := hroot
  refine ⟨a, ha, ?_⟩
  exact ((IsLocalRing.maximalIdeal (normedIntegers K)).span_singleton_le_iff_mem.mpr hval) hcong

instance normedIntegers_henselianLocalRing :
    HenselianLocalRing (normedIntegers K) where
  is_henselian := lift_simple_root K

end Neukirch_ANT_II_4_6.ProofSupport
