import Mathlib

namespace AtiyahMacdonald_Ch4_Ex5.AM_4_ex5

open MvPolynomial
noncomputable section

variable (K : Type*) [Field K]

noncomputable def 𝔭₁ : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {X 0, X 1}
noncomputable def 𝔭₂ : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {X 0, X 2}
noncomputable def 𝔪 : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {X 0, X 1, X 2}
noncomputable def 𝔞 : Ideal (MvPolynomial (Fin 3) K) := 𝔭₁ K * 𝔭₂ K

private def killVars {σ : Type*} (T : Set σ) :
    MvPolynomial σ K →+* MvPolynomial σ K :=
  letI := Classical.decPred (· ∈ T)
  eval₂Hom C (fun i => if i ∈ T then 0 else X i)

private theorem ker_killVars {σ : Type*} (T : Set σ) :
    RingHom.ker (killVars K T) = Ideal.span (X '' T) := by
  classical
  let I : Ideal (MvPolynomial σ K) := Ideal.span (X '' T)
  have hle : I ≤ RingHom.ker (killVars K T) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    simp [killVars, hi]
  have hquot : (Ideal.Quotient.mk I).comp (killVars K T) = Ideal.Quotient.mk I := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [killVars]
    · intro i
      by_cases hi : i ∈ T
      · simp only [RingHom.comp_apply, killVars, eval₂Hom_X', if_pos hi,
          map_zero]
        have hx : X i ∈ I := Ideal.subset_span (Set.mem_image_of_mem X hi)
        exact ((Ideal.Quotient.eq_zero_iff_mem).mpr hx).symm
      · simp [killVars, hi]
  apply le_antisymm ?_ hle
  intro p hp
  have h : Ideal.Quotient.mk I p = 0 := by
    rw [← RingHom.congr_fun hquot p]
    exact map_zero (Ideal.Quotient.mk I) ▸ congrArg (Ideal.Quotient.mk I)
      ((RingHom.mem_ker).mp hp)
  exact (Ideal.Quotient.eq_zero_iff_mem).mp h

private theorem p1_isPrime : (𝔭₁ K).IsPrime := by
  have h : 𝔭₁ K = RingHom.ker (killVars K ({0, 1} : Set (Fin 3))) := by
    rw [ker_killVars]
    simp [𝔭₁, Set.image_insert_eq]
  rw [h]
  exact RingHom.ker_isPrime _

private theorem p2_isPrime : (𝔭₂ K).IsPrime := by
  have h : 𝔭₂ K = RingHom.ker (killVars K ({0, 2} : Set (Fin 3))) := by
    rw [ker_killVars]
    simp [𝔭₂, Set.image_insert_eq]
  rw [h]
  exact RingHom.ker_isPrime _

private theorem m_eq_ker : 𝔪 K = RingHom.ker
    (constantCoeff : MvPolynomial (Fin 3) K →+* K) := by
  have hm : 𝔪 K = Ideal.span (X '' (Set.univ : Set (Fin 3))) := by
    unfold 𝔪
    congr 1
    ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, Set.mem_univ,
      true_and]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
  rw [hm, ← ker_killVars K (Set.univ : Set (Fin 3))]
  have h : killVars K (Set.univ : Set (Fin 3)) =
      (C : K →+* MvPolynomial (Fin 3) K).comp constantCoeff := by
    simp [killVars, eval₂Hom_zero']
  rw [h]
  have hc : Function.Injective (C : K →+* MvPolynomial (Fin 3) K) := by
    intro a b hab
    simpa only [constantCoeff_C] using congrArg constantCoeff hab
  ext p
  simp only [RingHom.mem_ker, RingHom.comp_apply]
  exact ⟨fun hp => hc (by simpa using hp), fun hp => by simp [hp]⟩

private theorem m_isMaximal : (𝔪 K).IsMaximal := by
  rw [m_eq_ker]
  apply RingHom.ker_isMaximal_of_surjective
  intro r
  exact ⟨C r, constantCoeff_C (Fin 3) r⟩

private theorem m2_radical : (𝔪 K ^ 2).radical = 𝔪 K := by
  rw [Ideal.radical_pow (𝔪 K) (by decide : (2 : ℕ) ≠ 0)]
  exact m_isMaximal K |>.isPrime.radical

private theorem m2_isPrimary : (𝔪 K ^ 2).IsPrimary := by
  apply Ideal.isPrimary_of_isMaximal_radical
  rw [m2_radical]
  exact m_isMaximal K

theorem statement_a : (𝔭₁ K).IsPrime ∧ (𝔭₂ K).IsPrime ∧ (𝔪 K).IsMaximal :=
  ⟨p1_isPrime K, p2_isPrime K, m_isMaximal K⟩

private def genExps : Set (Fin 3 →₀ ℕ) :=
  {Finsupp.single 0 1 + Finsupp.single 0 1,
   Finsupp.single 0 1 + Finsupp.single 2 1,
   Finsupp.single 1 1 + Finsupp.single 0 1,
   Finsupp.single 1 1 + Finsupp.single 2 1}

private theorem a_eq_monomial_span :
    𝔞 K = Ideal.span ((fun s => monomial s (1 : K)) '' genExps) := by
  rw [𝔞, 𝔭₁, 𝔭₂, Ideal.span_pair_mul_span_pair]
  simp [genExps, X, monomial_mul, Set.image_insert_eq]

private theorem exp_le_iff (d : Fin 3 →₀ ℕ) :
    (∃ s ∈ genExps, s ≤ d) ↔
      (2 ≤ d 0 ∨ (1 ≤ d 0 ∧ 1 ≤ d 2) ∨
       (1 ≤ d 1 ∧ 1 ≤ d 0) ∨ (1 ≤ d 1 ∧ 1 ≤ d 2)) := by
  simp only [genExps, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨s, (rfl | rfl | rfl | rfl), hs⟩
    · left
      simpa [Finsupp.le_iff] using hs 0
    · right; left
      constructor
      · simpa [Finsupp.le_iff] using hs 0
      · simpa [Finsupp.le_iff] using hs 2
    · right; right; left
      constructor
      · simpa [Finsupp.le_iff] using hs 1
      · simpa [Finsupp.le_iff] using hs 0
    · right; right; right
      constructor
      · simpa [Finsupp.le_iff] using hs 1
      · simpa [Finsupp.le_iff] using hs 2
  · intro h
    rcases h with h | h | h | h
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [Finsupp.le_iff]
      intro i
      fin_cases i <;> simp_all
    · refine ⟨_, Or.inr (Or.inl rfl), ?_⟩
      rw [Finsupp.le_iff]
      intro i
      fin_cases i <;> simp_all
    · refine ⟨_, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
      rw [Finsupp.le_iff]
      intro i
      fin_cases i <;> simp_all
    · refine ⟨_, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
      rw [Finsupp.le_iff]
      intro i
      fin_cases i <;> simp_all

private theorem p1_mem_iff (p : MvPolynomial (Fin 3) K) :
    p ∈ 𝔭₁ K ↔ ∀ d ∈ p.support, d 0 ≠ 0 ∨ d 1 ≠ 0 := by
  simpa [𝔭₁, Set.image_insert_eq] using
    (MvPolynomial.mem_ideal_span_X_image (x := p) (s := ({0, 1} : Set (Fin 3))))

private theorem p2_mem_iff (p : MvPolynomial (Fin 3) K) :
    p ∈ 𝔭₂ K ↔ ∀ d ∈ p.support, d 0 ≠ 0 ∨ d 2 ≠ 0 := by
  simpa [𝔭₂, Set.image_insert_eq] using
    (MvPolynomial.mem_ideal_span_X_image (x := p) (s := ({0, 2} : Set (Fin 3))))

private theorem m2_mem_iff (p : MvPolynomial (Fin 3) K) :
    p ∈ 𝔪 K ^ 2 ↔ ∀ d ∈ p.support, 2 ≤ d 0 + d 1 + d 2 := by
  have hm : 𝔪 K = MvPolynomial.idealOfVars (Fin 3) K := by
    rw [𝔪, MvPolynomial.idealOfVars]
    congr 1
    ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
  rw [hm, MvPolynomial.mem_pow_idealOfVars_iff]
  simp only [Finsupp.degree]
  apply forall₂_congr
  intro d hd
  have hsum : (∑ i ∈ d.support, d i) = d 0 + d 1 + d 2 := by
    classical
    have hu : ∑ i ∈ d.support, d i = ∑ i : Fin 3, d i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i hi hd
      simpa only [Finsupp.mem_support_iff, not_not] using hd
    rw [hu, Fin.sum_univ_three]
  change 2 ≤ (∑ i ∈ d.support, d i) ↔ _
  rw [hsum]

private theorem a_mem_iff (p : MvPolynomial (Fin 3) K) :
    p ∈ 𝔞 K ↔ ∀ d ∈ p.support,
      (2 ≤ d 0 ∨ (1 ≤ d 0 ∧ 1 ≤ d 2) ∨
       (1 ≤ d 1 ∧ 1 ≤ d 0) ∨ (1 ≤ d 1 ∧ 1 ≤ d 2)) := by
  rw [a_eq_monomial_span, MvPolynomial.mem_ideal_span_monomial_image]
  simp only [exp_le_iff]

private theorem a_eq_inter : 𝔞 K = 𝔭₁ K ⊓ 𝔭₂ K ⊓ 𝔪 K ^ 2 := by
  ext p
  rw [a_mem_iff, Ideal.mem_inf, Ideal.mem_inf, p1_mem_iff, p2_mem_iff,
    m2_mem_iff]
  constructor
  · intro h
    constructor
    · constructor
      · intro d hd
        have := h d hd
        omega
      · intro d hd
        have := h d hd
        omega
    · intro d hd
      have := h d hd
      omega
  · rintro ⟨⟨h1, h2⟩, h3⟩ d hd
    have := h1 d hd
    have := h2 d hd
    have := h3 d hd
    omega

private theorem m_mem_iff (p : MvPolynomial (Fin 3) K) :
    p ∈ 𝔪 K ↔ ∀ d ∈ p.support, d 0 ≠ 0 ∨ d 1 ≠ 0 ∨ d 2 ≠ 0 := by
  have hm : 𝔪 K = Ideal.span (X '' (Set.univ : Set (Fin 3))) := by
    unfold 𝔪
    congr 1
    ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, Set.mem_univ,
      true_and]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
  rw [hm, MvPolynomial.mem_ideal_span_X_image]
  apply forall₂_congr
  intro d hd
  constructor
  · rintro ⟨i, -, hi⟩
    fin_cases i <;> simp_all
  · intro h
    rcases h with h | h | h
    · exact ⟨0, Set.mem_univ _, h⟩
    · exact ⟨1, Set.mem_univ _, h⟩
    · exact ⟨2, Set.mem_univ _, h⟩

private theorem X_mem_p1_iff (i : Fin 3) : X i ∈ 𝔭₁ K ↔ i = 0 ∨ i = 1 := by
  rw [p1_mem_iff]
  simp [MvPolynomial.support_X, Finsupp.single_apply]

private theorem X_mem_p2_iff (i : Fin 3) : X i ∈ 𝔭₂ K ↔ i = 0 ∨ i = 2 := by
  rw [p2_mem_iff]
  simp [MvPolynomial.support_X, Finsupp.single_apply]

private theorem X_mem_m_iff (i : Fin 3) : X i ∈ 𝔪 K := by
  rw [m_mem_iff]
  simp [MvPolynomial.support_X, Finsupp.single_apply]
  fin_cases i <;> simp

private theorem p1_lt_m : 𝔭₁ K < 𝔪 K := by
  refine lt_of_le_of_ne ?_ ?_
  · rw [𝔭₁, 𝔪, Ideal.span_le]
    rintro p (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp)
  · intro h
    have hz : X (2 : Fin 3) ∈ 𝔭₁ K := h ▸ X_mem_m_iff K 2
    exact (X_mem_p1_iff K 2).mp hz |>.elim (by decide) (by decide)

private theorem p2_lt_m : 𝔭₂ K < 𝔪 K := by
  refine lt_of_le_of_ne ?_ ?_
  · rw [𝔭₂, 𝔪, Ideal.span_le]
    rintro p (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp)
  · intro h
    have hy : X (1 : Fin 3) ∈ 𝔭₂ K := h ▸ X_mem_m_iff K 1
    exact (X_mem_p2_iff K 1).mp hy |>.elim (by decide) (by decide)

private theorem p1_ne_p2 : 𝔭₁ K ≠ 𝔭₂ K := by
  intro h
  have hy : X (1 : Fin 3) ∈ 𝔭₂ K := h ▸ (X_mem_p1_iff K 1).mpr (Or.inr rfl)
  exact (X_mem_p2_iff K 1).mp hy |>.elim (by decide) (by decide)

private theorem X_not_mem_m2 (i : Fin 3) : X i ∉ 𝔪 K ^ 2 := by
  rw [m2_mem_iff]
  intro h
  have := h (Finsupp.single i 1) (by simp [MvPolynomial.support_X])
  fin_cases i <;> simp at this

private theorem Xsq_mem_m2 (i : Fin 3) : X i ^ 2 ∈ 𝔪 K ^ 2 := by
  rw [m2_mem_iff]
  intro d hd
  have he : d = Finsupp.single i 2 := by
    simpa [MvPolynomial.support_X_pow] using hd
  subst d
  fin_cases i <;> simp

private theorem Xsq_not_mem_p1 : X (2 : Fin 3) ^ 2 ∉ 𝔭₁ K := by
  rw [p1_mem_iff]
  intro h
  have := h (Finsupp.single 2 2) (by simp [MvPolynomial.support_X_pow])
  simp at this

private theorem Xsq_not_mem_p2 : X (1 : Fin 3) ^ 2 ∉ 𝔭₂ K := by
  rw [p2_mem_iff]
  intro h
  have := h (Finsupp.single 1 2) (by simp [MvPolynomial.support_X_pow])
  simp at this

private theorem Xsq_mem_p2 : X (2 : Fin 3) ^ 2 ∈ 𝔭₂ K := by
  exact (𝔭₂ K).mul_mem_left _ ((X_mem_p2_iff K 2).mpr (Or.inr rfl))

private theorem Xsq_mem_p1 : X (1 : Fin 3) ^ 2 ∈ 𝔭₁ K := by
  exact (𝔭₁ K).mul_mem_left _ ((X_mem_p1_iff K 1).mpr (Or.inr rfl))

def IsReducedPrimaryDecomposition {R : Type*} [CommRing R] (𝔟 : Ideal R)
    {n : ℕ} (q : Fin n → Ideal R) : Prop :=
  (∀ i, (q i).IsPrimary) ∧ 𝔟 = ⨅ i, q i ∧
    (Function.Injective fun i => (q i).radical) ∧
    ∀ i, ¬ (⨅ j ≠ i, q j) ≤ q i

def BelongsTo {R : Type*} [CommRing R] {n : ℕ} (q : Fin n → Ideal R) (p : Ideal R) :
    Prop :=
  ∃ i, p = (q i).radical

def IsIsolatedPrime {R : Type*} [CommRing R] {n : ℕ} (q : Fin n → Ideal R)
    (p : Ideal R) : Prop :=
  BelongsTo q p ∧ ∀ p', BelongsTo q p' → ¬ p' < p

def IsEmbeddedPrime {R : Type*} [CommRing R] {n : ℕ} (q : Fin n → Ideal R)
    (p : Ideal R) : Prop :=
  BelongsTo q p ∧ ∃ p', BelongsTo q p' ∧ p' < p

private def q : Fin 3 → Ideal (MvPolynomial (Fin 3) K) :=
  ![𝔭₁ K, 𝔭₂ K, 𝔪 K ^ 2]

private theorem q_radical_zero : (q K 0).radical = 𝔭₁ K :=
  (p1_isPrime K).radical

private theorem q_radical_one : (q K 1).radical = 𝔭₂ K :=
  (p2_isPrime K).radical

private theorem q_radical_two : (q K 2).radical = 𝔪 K :=
  m2_radical K

private theorem q_inf_eq : (⨅ i, q K i) = 𝔞 K := by
  apply Eq.trans ?_ (a_eq_inter K).symm
  apply le_antisymm
  · exact le_inf (le_inf (iInf_le _ 0) (iInf_le _ 1)) (iInf_le _ 2)
  · apply le_iInf
    intro i
    fin_cases i
    · exact inf_le_left.trans inf_le_left
    · exact inf_le_left.trans inf_le_right
    · exact inf_le_right

private theorem q_radical_injective : Function.Injective fun i => (q K i).radical := by
  intro i j hij
  have h0 := q_radical_zero K
  have h1 := q_radical_one K
  have h2 := q_radical_two K
  fin_cases i <;> fin_cases j <;>
    simp_all [q, p1_ne_p2 K, (p1_lt_m K).ne, (p2_lt_m K).ne,
      Ne.symm (p1_ne_p2 K), Ne.symm (p1_lt_m K).ne, Ne.symm (p2_lt_m K).ne]

private theorem q_nonredundant (i : Fin 3) : ¬ (⨅ j ≠ i, q K j) ≤ q K i := by
  intro h
  fin_cases i
  · have hz : X (2 : Fin 3) ^ 2 ∈ ⨅ j ≠ (0 : Fin 3), q K j := by
      rw [Submodule.mem_iInf]
      intro j
      rw [Submodule.mem_iInf]
      intro hj
      fin_cases j
      · exact False.elim (hj rfl)
      · exact Xsq_mem_p2 K
      · exact Xsq_mem_m2 K 2
    exact Xsq_not_mem_p1 K (h hz)
  · have hy : X (1 : Fin 3) ^ 2 ∈ ⨅ j ≠ (1 : Fin 3), q K j := by
      rw [Submodule.mem_iInf]
      intro j
      rw [Submodule.mem_iInf]
      intro hj
      fin_cases j
      · exact Xsq_mem_p1 K
      · exact False.elim (hj rfl)
      · exact Xsq_mem_m2 K 1
    exact Xsq_not_mem_p2 K (h hy)
  · have hx : X (0 : Fin 3) ∈ ⨅ j ≠ (2 : Fin 3), q K j := by
      rw [Submodule.mem_iInf]
      intro j
      rw [Submodule.mem_iInf]
      intro hj
      fin_cases j
      · exact (X_mem_p1_iff K 0).mpr (Or.inl rfl)
      · exact (X_mem_p2_iff K 0).mpr (Or.inl rfl)
      · exact False.elim (hj rfl)
    exact X_not_mem_m2 K 0 (h hx)

theorem statement_b :
    𝔞 K = 𝔭₁ K ⊓ 𝔭₂ K ⊓ 𝔪 K ^ 2 ∧
      IsReducedPrimaryDecomposition (𝔞 K) ![𝔭₁ K, 𝔭₂ K, 𝔪 K ^ 2] := by
  constructor
  · exact a_eq_inter K
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact (p1_isPrime K).isPrimary
      · exact (p2_isPrime K).isPrimary
      · exact m2_isPrimary K
    · exact (q_inf_eq K).symm
    · exact q_radical_injective K
    · exact q_nonredundant K

private theorem p1_not_le_p2 : ¬ 𝔭₁ K ≤ 𝔭₂ K := by
  intro h
  have hy := h ((X_mem_p1_iff K 1).mpr (Or.inr rfl))
  exact (X_mem_p2_iff K 1).mp hy |>.elim (by decide) (by decide)

private theorem p2_not_le_p1 : ¬ 𝔭₂ K ≤ 𝔭₁ K := by
  intro h
  have hz := h ((X_mem_p2_iff K 2).mpr (Or.inr rfl))
  exact (X_mem_p1_iff K 2).mp hz |>.elim (by decide) (by decide)

private theorem belongs_iff (p : Ideal (MvPolynomial (Fin 3) K)) :
    BelongsTo (q K) p ↔ p = 𝔭₁ K ∨ p = 𝔭₂ K ∨ p = 𝔪 K := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (hi.trans (q_radical_zero K))
    · exact Or.inr (Or.inl (hi.trans (q_radical_one K)))
    · exact Or.inr (Or.inr (hi.trans (q_radical_two K)))
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, (q_radical_zero K).symm⟩
    · exact ⟨1, (q_radical_one K).symm⟩
    · exact ⟨2, (q_radical_two K).symm⟩

theorem statement_c :
    IsIsolatedPrime ![𝔭₁ K, 𝔭₂ K, 𝔪 K ^ 2] (𝔭₁ K) ∧
      IsIsolatedPrime ![𝔭₁ K, 𝔭₂ K, 𝔪 K ^ 2] (𝔭₂ K) ∧
      IsEmbeddedPrime ![𝔭₁ K, 𝔭₂ K, 𝔪 K ^ 2] (𝔪 K) := by
  constructor
  · constructor
    · exact (belongs_iff K _).mpr (Or.inl rfl)
    · intro p hp hlt
      rcases (belongs_iff K p).mp hp with h | h | h
      · exact (lt_irrefl _) (h ▸ hlt)
      · exact p2_not_le_p1 K (le_of_lt (h ▸ hlt))
      · exact not_lt_of_ge (le_of_lt (p1_lt_m K)) (h ▸ hlt)
  constructor
  · constructor
    · exact (belongs_iff K _).mpr (Or.inr (Or.inl rfl))
    · intro p hp hlt
      rcases (belongs_iff K p).mp hp with h | h | h
      · exact p1_not_le_p2 K (le_of_lt (h ▸ hlt))
      · exact (lt_irrefl _) (h ▸ hlt)
      · exact not_lt_of_ge (le_of_lt (p2_lt_m K)) (h ▸ hlt)
  · refine ⟨(belongs_iff K _).mpr (Or.inr (Or.inr rfl)), 𝔭₁ K,
      (belongs_iff K _).mpr (Or.inl rfl), p1_lt_m K⟩

end
end AtiyahMacdonald_Ch4_Ex5.AM_4_ex5
