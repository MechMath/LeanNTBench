/- @problem
id:          NT-0370
book:        Neukirch_VII
source:      Neukirch, Algebraic Number Theory, Ch. VII, 6.Ex4
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_VII_6_Ex4.lean
status:      proved
targets:     exercise_6_4
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/379
upstream:
reviewed_by:
defects:
-/
import Mathlib
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false

namespace Neukirch_ANT_VII_6_Ex4
namespace Neukirch.Chapter7.Section6

open scoped Classical nonZeroDivisors Topology
open Filter NumberField IsDedekindDomain

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [NumberField K]
  [Module.Free ℤ R] [Module.Finite ℤ R]

abbrev UnitCircle : Type := Circle

noncomputable def def_6_0_idealsPrimeTo (m : Ideal R) : Subgroup (FractionalIdeal R⁰ K)ˣ where
  carrier := {a | ∀ p : HeightOneSpectrum R, p.asIdeal ∣ m →
    FractionalIdeal.count K p (a : FractionalIdeal R⁰ K) = 0}
  one_mem' := by
    intro p hp
    simpa using FractionalIdeal.count_one (R := R) (K := K) p
  mul_mem' := by
    intro a b ha hb p hp
    rw [Units.val_mul, FractionalIdeal.count_mul K p a.ne_zero b.ne_zero,
      ha p hp, hb p hp, add_zero]
  inv_mem' := by
    intro a ha p hp
    have hia0 : ((a⁻¹ : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) ≠ 0 :=
      (a⁻¹).ne_zero
    have hkey : FractionalIdeal.count K p
        ((a⁻¹ : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) +
        FractionalIdeal.count K p (a : FractionalIdeal R⁰ K) = 0 := by
      rw [← FractionalIdeal.count_mul K p hia0 a.ne_zero, ← Units.val_mul, inv_mul_cancel]
      simpa using FractionalIdeal.count_one (R := R) (K := K) p
    have := ha p hp
    omega

abbrev IdealChar (m : Ideal R) := def_6_0_idealsPrimeTo R K m →* UnitCircle

noncomputable def infiniteUnit (a : R) (ha : a ≠ 0) : (InfiniteAdeleRing K)ˣ :=
  Units.map (algebraMap K (InfiniteAdeleRing K)).toMonoidHom
    (Units.mk0 (algebraMap R K a) (by simpa using (IsFractionRing.injective R K).ne ha))

structure ArchData where
  /-- The finite index set `X` of embeddings `τ : K → ℂ`. -/
  X : Type
  [fin : Fintype X]
  [dec : DecidableEq X]
  /-- The involution `τ ↦ τ̄` (complex conjugation of embeddings). -/
  bar : X → X
  /-- `bar` is an involution. -/
  bar_bar : ∀ τ, bar (bar τ) = τ

namespace ArchData

attribute [instance] ArchData.fin ArchData.dec

variable (A : ArchData)

/-- The `ℝ`-algebra `R = ∏_{τ ∈ X} ℂ` (Neukirch's `R = K ⊗_ℚ ℝ`). -/
abbrev space : Type := A.X → ℂ

/-- The **norm** `N : R → ℂ`, `N(x) = ∏_τ x_τ` (Neukirch p. 445/477). -/
noncomputable def normC (x : A.space) : ℂ := ∏ τ, x τ

variable {A}

/-- The coordinatewise **absolute value** `|x| = (|x_τ|)_τ ∈ R` of `x ∈ R`
(real entries), used in `λ(x) = N(x^p |x|^{-p+iq})` (Neukirch p. 477). -/
noncomputable def absTuple (x : A.space) : A.space := fun τ => (‖x τ‖ : ℂ)

/-- The **power** `x^p = (x_τ^{p_τ})` for an integer exponent tuple `p : X → ℤ`
(principal branch via `Complex.zpow`/`(·)^(·:ℤ)`). -/
noncomputable def powZ (x : A.space) (p : A.X → ℤ) : A.space := fun τ => (x τ) ^ (p τ)

/-- The **complex power** `x^w = (x_τ^{w_τ})` for a real/complex exponent tuple
`w : X → ℂ`, via `Complex.cpow`; used for `|x|^{-p+iq}` (Neukirch p. 477). -/
noncomputable def cpowTuple (x : A.space) (w : A.X → ℂ) : A.space :=
  fun τ => Complex.cpow (x τ) (w τ)

/-- An exponent `p : X → ℤ` is **admissible** when `p_τ ∈ {0,1}` for real places
(`τ = τ̄`) and `p_τ · p_{τ̄} = 0` for complex places (`τ ≠ τ̄`)
(Neukirch §3, p. 448; cited in (6.7)). -/
def Admissible (p : A.X → ℤ) : Prop :=
  (∀ τ, A.bar τ = τ → p τ = 0 ∨ p τ = 1) ∧
  (∀ τ, A.bar τ ≠ τ → p τ * p (A.bar τ) = 0)

/-- **(6.7) data.** The character `λ_{p,q}` of `R*` attached to an admissible
exponent `p : X → ℤ` and a tuple `q : X → ℝ`, defined by
`λ(x) = N(x^p |x|^{-p+iq})`, i.e. `∏_τ x_τ^{p_τ} |x_τ|^{-p_τ + i q_τ}`
(Neukirch p. 477).  This is the explicit form of the characters of `R*`. -/
noncomputable def archChar (p : A.X → ℤ) (q : A.X → ℝ) (x : A.space) : ℂ :=
  A.normC (fun τ =>
    (x τ) ^ (p τ) * Complex.cpow (‖x τ‖ : ℂ) (-(p τ : ℂ) + Complex.I * (q τ : ℂ)))

end ArchData


structure Groessencharakter (m : Ideal R) where
  chi : IdealChar R K m
  chi_f : MulChar (R ⧸ m) ℂ
  chi_inf : (InfiniteAdeleRing K)ˣ →ₜ* UnitCircle
  arch : ArchData
  p : arch.X → ℤ
  q : arch.X → ℝ
  p_admissible : arch.Admissible p
  embeddings : arch.X ≃ (K →+* ℂ)
  bar_spec : ∀ τ : arch.X,
    embeddings (arch.bar τ) = (starRingEnd ℂ).comp (embeddings τ)
  /-- The continuous character agrees with its explicit infinity type on K*. -/
  chi_inf_spec : ∀ a : R, (ha : a ≠ 0) →
    ((chi_inf (infiniteUnit R K a ha) : ℂ)) =
      arch.archChar p q (fun τ => embeddings τ (algebraMap R K a))
  prinIdeal : R → def_6_0_idealsPrimeTo R K m
  compat : ∀ a : R, (ha : a ≠ 0) → IsUnit ((a : R ⧸ m)) →
    ((chi (prinIdeal a) : ℂ)) = chi_f (a : R ⧸ m) * (chi_inf (infiniteUnit R K a ha) : ℂ)
  prinIdeal_spec : ∀ a : R, (ha : a ≠ 0) → IsUnit ((a : R ⧸ m)) →
    ((prinIdeal a : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) =
      FractionalIdeal.spanSingleton R⁰ (algebraMap R K a)

def Groessencharakter.TrivialInfinity {m : Ideal R} (χ : Groessencharakter R K m) : Prop :=
  ∀ x : (InfiniteAdeleRing K)ˣ, χ.chi_inf x = 1

namespace NT0370Proof

private theorem local_small (v : InfinitePlace K) (c : v.Completion) : Tendsto (fun n : ℕ => (1 : v.Completion) / ((n : v.Completion) * c)) atTop (𝓝 0) := by
  by_cases hv : v.IsReal
  · let re := InfinitePlace.Completion.ringEquivRealOfIsReal hv
    let ie := InfinitePlace.Completion.isometryEquivRealOfIsReal hv
    have h0 := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (re c)⁻¹
    have h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (re c)⁻¹) atTop (𝓝 0) := by
      simpa using h0
    have hh := ie.symm.continuous.continuousAt.tendsto.comp h
    have hz : ie.symm 0 = (0 : v.Completion) := by
      change re.symm 0 = 0
      exact re.symm.map_zero
    rw [hz] at hh
    apply hh.congr'
    exact Filter.Eventually.of_forall fun n => by
      simp only [Function.comp_apply]
      change re.symm ((n : ℝ)⁻¹ * (re c)⁻¹) = 1 / ((n : v.Completion) * c)
      apply re.injective
      rw [re.apply_symm_apply]
      have hi := map_inv₀ re.toRingHom ((n : v.Completion) * c)
      have hm := map_mul re.toRingHom (n : v.Completion) c
      have hn := map_natCast re.toRingHom n
      have ho := map_one re.toRingHom
      rw [div_eq_mul_inv]
      conv_rhs => arg 2; exact one_mul ((n : v.Completion) * c)⁻¹
      change ((n : ℝ))⁻¹ * (re c)⁻¹ = re.toRingHom ((n : v.Completion) * c)⁻¹
      rw [hi, hm, hn]
      simp [mul_inv_rev, mul_comm] <;> exact Or.inl rfl
  · have hv' : v.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hv
    let re := InfinitePlace.Completion.ringEquivComplexOfIsComplex hv'
    let ie := InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv'
    have h0 := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).mul_const (re c)⁻¹
    have h : Tendsto (fun n : ℕ => (n : ℂ)⁻¹ * (re c)⁻¹) atTop (𝓝 0) := by
      simpa using h0
    have hh := ie.symm.continuous.continuousAt.tendsto.comp h
    have hz : ie.symm 0 = (0 : v.Completion) := by
      change re.symm 0 = 0
      exact re.symm.map_zero
    rw [hz] at hh
    apply hh.congr'
    exact Filter.Eventually.of_forall fun n => by
      simp only [Function.comp_apply]
      change re.symm ((n : ℂ)⁻¹ * (re c)⁻¹) = 1 / ((n : v.Completion) * c)
      apply re.injective
      rw [re.apply_symm_apply]
      have hi := map_inv₀ re.toRingHom ((n : v.Completion) * c)
      have hm := map_mul re.toRingHom (n : v.Completion) c
      have hn := map_natCast re.toRingHom n
      have ho := map_one re.toRingHom
      rw [div_eq_mul_inv]
      conv_rhs => arg 2; exact one_mul ((n : v.Completion) * c)⁻¹
      change ((n : ℂ))⁻¹ * (re c)⁻¹ = re.toRingHom ((n : v.Completion) * c)⁻¹
      rw [hi, hm, hn]
      simp [mul_inv_rev, mul_comm] <;> exact Or.inl rfl

private theorem ratio_tendsto (a b c : K) (hb : b ≠ 0) (hc : c ≠ 0) :
    Tendsto (fun n : ℕ =>
      algebraMap K (InfiniteAdeleRing K) (((n : K) * c * a + 1) / ((n : K) * c * b + 1)))
      atTop (𝓝 (algebraMap K (InfiniteAdeleRing K) (a / b))) := by
  apply tendsto_pi_nhds.mpr
  intro v
  letI : CharZero v.Completion := ⟨fun m n h => by
    apply Nat.cast_injective (R := K)
    apply (algebraMap K v.Completion).injective
    simpa using h⟩
  have hec : algebraMap K v.Completion c ≠ 0 := by
    simpa using (algebraMap K v.Completion).injective.ne hc
  have heb : algebraMap K v.Completion b ≠ 0 := by
    simpa using (algebraMap K v.Completion).injective.ne hb
  have hsmall : Tendsto (fun n : ℕ => (1 : v.Completion) /
      ((n : v.Completion) * algebraMap K v.Completion c)) atTop (𝓝 0) :=
    local_small (K := K) v (algebraMap K v.Completion c)
  letI : ContinuousMul v.Completion :=
    (inferInstance : IsTopologicalRing v.Completion).toIsTopologicalSemiring.toContinuousMul
  have haT : Tendsto (fun n : ℕ => algebraMap K v.Completion a +
      (1 : v.Completion) / ((n : v.Completion) * algebraMap K v.Completion c))
      atTop (𝓝 (algebraMap K v.Completion a)) := by
    simpa using (tendsto_const_nhds (x := algebraMap K v.Completion a)).add hsmall
  have hbT : Tendsto (fun n : ℕ => algebraMap K v.Completion b +
      (1 : v.Completion) / ((n : v.Completion) * algebraMap K v.Completion c))
      atTop (𝓝 (algebraMap K v.Completion b)) := by
    simpa using (tendsto_const_nhds (x := algebraMap K v.Completion b)).add hsmall
  have hlim := haT.div hbT heb
  have htarget : (algebraMap K (InfiniteAdeleRing K)) (a / b) v =
      (algebraMap K v.Completion) a / (algebraMap K v.Completion) b := by
    simp only [InfiniteAdeleRing.algebraMap_apply]
    exact (map_div₀ (algebraMap K v.Completion) a b)
  rw [htarget]
  apply hlim.congr'
  filter_upwards [eventually_atTop.2 ⟨1, fun n hn => Nat.one_le_iff_ne_zero.mp hn⟩] with n hn
  have hncv : (n : v.Completion) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnc : (n : v.Completion) * (algebraMap K v.Completion) c ≠ 0 := by
    intro h
    rcases mul_eq_zero.mp h with h | h
    · exact hncv h
    · exact hec h
  have hmap : (algebraMap K v.Completion)
      (((n : K) * c * a + 1) / ((n : K) * c * b + 1)) =
      (((n : v.Completion) * (algebraMap K v.Completion) c) *
        (algebraMap K v.Completion) a + 1) /
      (((n : v.Completion) * (algebraMap K v.Completion) c) *
        (algebraMap K v.Completion) b + 1) := by
    simp only [map_div₀, map_add, map_mul, map_one, map_natCast]
  change ((algebraMap K v.Completion) a + 1 / ((n : v.Completion) *
      (algebraMap K v.Completion) c)) /
      ((algebraMap K v.Completion) b + 1 / ((n : v.Completion) *
      (algebraMap K v.Completion) c)) =
      (algebraMap K v.Completion) (((n : K) * c * a + 1) /
        ((n : K) * c * b + 1))
  rw [hmap]
  field_simp [hnc]
  exact congrArg (fun x : v.Completion =>
      (x + 1) / (((n : v.Completion) * (algebraMap K v.Completion) c) *
        (algebraMap K v.Completion) b + 1))
    (mul_comm (algebraMap K v.Completion a)
      ((n : v.Completion) * (algebraMap K v.Completion) c))

private def rayRatios (m : Ideal R) : Set K :=
  {x | ∃ β γ : R, β ≠ 0 ∧ γ ≠ 0 ∧ IsUnit ((γ : R ⧸ m)) ∧ β ≡ γ [SMOD m] ∧
      x = algebraMap R K β / algebraMap R K γ}

private theorem dense_rayRatios (m : Ideal R) (hm : m ≠ ⊥) :
    Dense (algebraMap K (InfiniteAdeleRing K) '' rayRatios R K m) := by
  obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  have htK : algebraMap R K t ≠ 0 := by simpa using (IsFractionRing.injective R K).ne ht0
  have hcontains : Set.range (algebraMap K (InfiniteAdeleRing K)) ⊆
      closure (algebraMap K (InfiniteAdeleRing K) '' rayRatios R K m) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, b, hbreg, hab⟩ := IsFractionRing.div_surjective R x
    have hb0 : b ≠ 0 := by simpa using hbreg
    let β : ℕ → R := fun n => (n : R) * t * a + 1
    let γ : ℕ → R := fun n => (n : R) * t * b + 1
    let f : ℕ → InfiniteAdeleRing K := fun n =>
      algebraMap K _ (algebraMap R K (β n) / algebraMap R K (γ n))
    have hf : Tendsto f atTop (𝓝 (algebraMap K _ x)) := by
      rw [← hab]
      simpa [f, β, γ, map_add, map_mul, map_one, map_natCast] using
        ratio_tendsto (K := K) (a := algebraMap R K a) (b := algebraMap R K b)
          (c := algebraMap R K t) (by simpa using (IsFractionRing.injective R K).ne hb0) htK
    apply mem_closure_of_tendsto hf
    have affine_eventually_ne (d : R) : ∀ᶠ n : ℕ in atTop, (n : R) * d + 1 ≠ 0 := by
      by_cases hex : ∃ n : ℕ, (n : R) * d + 1 = 0
      · obtain ⟨n₀, hn₀⟩ := hex
        filter_upwards [eventually_ge_atTop (n₀ + 1)] with n hn hzero
        have hd : d ≠ 0 := by intro hd; simpa [hd] using hn₀
        have hzeroK := congr_arg (algebraMap R K) hzero
        have hn₀K := congr_arg (algebraMap R K) hn₀
        have hcastK : (n : K) = n₀ := by
          have hdK : algebraMap R K d ≠ 0 := by
            intro h
            apply hd
            apply IsFractionRing.injective R K
            simpa using h
          apply mul_right_cancel₀ hdK
          simpa [map_add, map_mul, map_one, map_natCast] using hzeroK.trans hn₀K.symm
        have : n = n₀ := Nat.cast_injective hcastK
        omega
      · exact Filter.Eventually.of_forall fun n hzero => hex ⟨n, hzero⟩
    have hβ : ∀ᶠ n : ℕ in atTop, β n ≠ 0 := by
      simpa [β, mul_assoc] using affine_eventually_ne (t * a)
    have hγ : ∀ᶠ n : ℕ in atTop, γ n ≠ 0 := by
      simpa [γ, mul_assoc] using affine_eventually_ne (t * b)
    filter_upwards [hβ, hγ] with n hβn hγn
    refine ⟨algebraMap R K (β n) / algebraMap R K (γ n), ?_, rfl⟩
    refine ⟨β n, γ n, hβn, hγn, ?_, ?_, rfl⟩
    · have hγq : (γ n : R ⧸ m) = 1 := by
        apply (Ideal.Quotient.eq).2
        simpa [γ, mul_assoc, mul_comm, mul_left_comm] using m.mul_mem_left ((n : R) * b) ht
      rw [hγq]
      exact isUnit_one
    · change ((β n : R ⧸ m) = (γ n : R ⧸ m))
      apply (Ideal.Quotient.eq).2
      simp only [β, γ, add_sub_add_comm, sub_self, add_zero]
      rw [← mul_sub]
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        m.mul_mem_left ((n : R) * (a - b)) ht
  rw [dense_iff_closure_eq]
  apply Set.eq_univ_of_univ_subset
  rw [← InfiniteAdeleRing.denseRange_algebraMap K |>.closure_range]
  exact closure_minimal hcontains isClosed_closure

private theorem dense_rayRatioUnits (m : Ideal R) (hm : m ≠ ⊥) :
    Dense {u : (InfiniteAdeleRing K)ˣ | (u : InfiniteAdeleRing K) ∈
      algebraMap K (InfiniteAdeleRing K) '' rayRatios R K m} := by
  have hopen : IsOpen (Set.range (Units.val : (InfiniteAdeleRing K)ˣ → InfiniteAdeleRing K)) := by
    rw [show Set.range (Units.val : (InfiniteAdeleRing K)ˣ → InfiniteAdeleRing K) =
      {x | ∀ v, x v ≠ 0} by
        ext x
        constructor
        · rintro ⟨u, rfl⟩ v hv
          have hu : (0 : v.Completion) * (u.inv v) = 1 := hv ▸ congrFun u.val_inv v
          have hzero : (0 : v.Completion) = 1 := by
            calc
              (0 : v.Completion) = 0 * u.inv v := (zero_mul _).symm
              _ = 1 := hu
          have hone : (0 : v.Completion) ≠ 1 :=
            ((map_ne_zero (algebraMap K v.Completion)).2 (one_ne_zero : (1 : K) ≠ 0)).symm
          exact hone hzero
        · intro hx
          refine ⟨Units.mkOfMulEqOne x (fun v => (x v)⁻¹) ?_, rfl⟩
          funext v
          exact mul_inv_cancel₀ (hx v)
      ]
    rw [show {x : InfiniteAdeleRing K | ∀ v, x v ≠ 0} =
      ⋂ v ∈ Set.univ, {x | x v ≠ 0} by ext; simp]
    apply Set.finite_univ.isOpen_biInter
    intro v hv
    exact (isClosed_singleton (x := (0 : v.Completion))).isOpen_compl.preimage
      (continuous_apply v)
  have hopenmap : IsOpenMap (Units.val : (InfiniteAdeleRing K)ˣ → InfiniteAdeleRing K) := by
    intro s hs
    have hcont : ContinuousOn (fun x : InfiniteAdeleRing K => fun v => (x v)⁻¹)
        {x | IsUnit x} := by
      intro x hx
      apply continuousWithinAt_pi.mpr
      intro v
      apply ContinuousWithinAt.inv₀
      · exact (continuous_apply v).continuousWithinAt
      · obtain ⟨u, hu⟩ := hx
        subst x
        intro hv
        have hh := congrFun u.val_inv v
        have hz : (0 : v.Completion) = 1 := by
          calc
            (0 : v.Completion) = (u.val v) * (u.inv v) := by rw [hv]; exact (zero_mul _).symm
            _ = 1 := by simpa only [Pi.mul_apply, Pi.one_apply] using hh
        exact ((map_ne_zero (algebraMap K v.Completion)).2 (one_ne_zero : (1 : K) ≠ 0)).symm hz
    have hInd : Topology.IsInducing
        (Units.val : (InfiniteAdeleRing K)ˣ → InfiniteAdeleRing K) := by
      exact (Units.isEmbedding_val_mk' hcont (fun u => by
        funext v
        have hh := congrFun u.val_inv v
        have hv : (u.val v) ≠ 0 := by
          intro hz
          have ht : (0 : v.Completion) = 1 := by
            calc
              (0 : v.Completion) = (u.val v) * (u.inv v) := by rw [hz]; exact (zero_mul _).symm
              _ = 1 := by simpa only [Pi.mul_apply, Pi.one_apply] using hh
          exact ((map_ne_zero (algebraMap K v.Completion)).2 (one_ne_zero : (1 : K) ≠ 0)).symm ht
        apply inv_eq_of_mul_eq_one_right
        simpa only [Pi.mul_apply, Pi.one_apply] using hh)).isInducing
    obtain ⟨t, ht, hts⟩ := hInd.isOpen_iff.mp hs
    rw [← hts, Set.image_preimage_eq_range_inter]
    exact hopen.inter ht
  exact (dense_rayRatios R K m hm).preimage hopenmap

private theorem quotient_eq_of_smod {m : Ideal R} {a b : R} (h : a ≡ b [SMOD m]) :
    (a : R ⧸ m) = b := h

private theorem prinIdeal_mul_eq {m : Ideal R} (χ : Groessencharakter R K m)
    (a b : R) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : IsUnit ((a : R ⧸ m))) (hb : IsUnit ((b : R ⧸ m)))
    (c : def_6_0_idealsPrimeTo R K m)
    (h : ((c : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) *
        FractionalIdeal.spanSingleton R⁰ (algebraMap R K b) =
      FractionalIdeal.spanSingleton R⁰ (algebraMap R K a)) :
    c * χ.prinIdeal b = χ.prinIdeal a := by
  apply Subtype.ext
  apply Units.ext
  change ((c : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) *
      (((χ.prinIdeal b : def_6_0_idealsPrimeTo R K m) :
        (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) =
    (((χ.prinIdeal a : def_6_0_idealsPrimeTo R K m) :
      (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K)
  rw [χ.prinIdeal_spec b hb0 hb, χ.prinIdeal_spec a ha0 ha]
  exact h

private theorem forward {m : Ideal R} (hm : m ≠ ⊥)
    (Pbarm : Subgroup (def_6_0_idealsPrimeTo R K m))
    (hPbar : ∀ a : def_6_0_idealsPrimeTo R K m, a ∈ Pbarm ↔
      ∃ β γ : R, β ∈ R⁰ ∧ γ ∈ R⁰ ∧ IsUnit ((γ : R ⧸ m)) ∧ β ≡ γ [SMOD m] ∧
        ((a : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) *
            FractionalIdeal.spanSingleton R⁰ (algebraMap R K γ) =
          FractionalIdeal.spanSingleton R⁰ (algebraMap R K β))
    (χ : Groessencharakter R K m)
    (hχ : ∀ a, a ∈ Pbarm → (χ.chi a : ℂ) = 1) : χ.TrivialInfinity := by
  intro u
  apply Subtype.ext
  let S : Set (InfiniteAdeleRing K)ˣ := {u | (u : InfiniteAdeleRing K) ∈
    algebraMap K (InfiniteAdeleRing K) '' rayRatios R K m}
  refine DenseRange.induction_on (dense_rayRatioUnits R K m hm).denseRange_val u
    (isClosed_eq (continuous_subtype_val.comp (map_continuous χ.chi_inf)) continuous_const) ?_
  rintro ⟨v, hvS⟩
  change v ∈ S at hvS
  rcases hvS with ⟨x, ⟨β, γ, hβ0, hγ0, hγ, hβγ, rfl⟩, hv⟩
  have hquot : (β : R ⧸ m) = γ := quotient_eq_of_smod (R := R) hβγ
  have hβ : IsUnit ((β : R ⧸ m)) := by simpa [hquot] using hγ
  let c := χ.prinIdeal β * (χ.prinIdeal γ)⁻¹
  have hcideal : ((c : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) *
      FractionalIdeal.spanSingleton R⁰ (algebraMap R K γ) =
      FractionalIdeal.spanSingleton R⁰ (algebraMap R K β) := by
    dsimp [c]
    change ((((χ.prinIdeal β * (χ.prinIdeal γ)⁻¹) :
      def_6_0_idealsPrimeTo R K m) : (FractionalIdeal R⁰ K)ˣ) :
      FractionalIdeal R⁰ K) * FractionalIdeal.spanSingleton R⁰ (algebraMap R K γ) =
      FractionalIdeal.spanSingleton R⁰ (algebraMap R K β)
    rw [← χ.prinIdeal_spec γ hγ0 hγ, ← Units.val_mul]
    change ((((χ.prinIdeal β * (χ.prinIdeal γ)⁻¹) * χ.prinIdeal γ :
      def_6_0_idealsPrimeTo R K m) : (FractionalIdeal R⁰ K)ˣ) :
      FractionalIdeal R⁰ K) = FractionalIdeal.spanSingleton R⁰ (algebraMap R K β)
    rw [mul_assoc, inv_mul_cancel, mul_one, χ.prinIdeal_spec β hβ0 hβ]
  have hc : c ∈ Pbarm := (hPbar c).2 ⟨β, γ,
    mem_nonZeroDivisors_iff_ne_zero.mpr hβ0, mem_nonZeroDivisors_iff_ne_zero.mpr hγ0,
    hγ, hβγ, hcideal⟩
  have hchar := hχ c hc
  have hβc := χ.compat β hβ0 hβ
  have hγc := χ.compat γ hγ0 hγ
  have huv : infiniteUnit R K β hβ0 * (infiniteUnit R K γ hγ0)⁻¹ = v := by
    apply Units.ext
    rw [← hv]
    apply funext
    intro w
    have hβv : ((infiniteUnit R K β hβ0 : InfiniteAdeleRing K) w) =
        algebraMap K (InfiniteAdeleRing K) (algebraMap R K β) w := by
      simp [infiniteUnit, InfiniteAdeleRing.algebraMap_apply]
    have hγv : ((infiniteUnit R K γ hγ0 : InfiniteAdeleRing K) w) =
        algebraMap K (InfiniteAdeleRing K) (algebraMap R K γ) w := by
      simp [infiniteUnit, InfiniteAdeleRing.algebraMap_apply]
    have hinv := congrFun (infiniteUnit R K γ hγ0).val_inv w
    have hinv' : ((((infiniteUnit R K γ hγ0)⁻¹ : (InfiniteAdeleRing K)ˣ) :
        InfiniteAdeleRing K) w) =
        (algebraMap K (InfiniteAdeleRing K) (algebraMap R K γ) w)⁻¹ := by
      rw [← hγv]
      exact eq_inv_of_mul_eq_one_right (by simpa only [Pi.mul_apply, Pi.one_apply] using hinv)
    change ((infiniteUnit R K β hβ0 : InfiniteAdeleRing K) *
      (((infiniteUnit R K γ hγ0)⁻¹ : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K)) w =
      algebraMap K (InfiniteAdeleRing K)
        (algebraMap R K β / algebraMap R K γ) w
    have hprod : (((infiniteUnit R K β hβ0 : InfiniteAdeleRing K) *
      (((infiniteUnit R K γ hγ0)⁻¹ : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K)) w) =
      ((infiniteUnit R K β hβ0 : InfiniteAdeleRing K) w) *
      ((((infiniteUnit R K γ hγ0)⁻¹ : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K) w) := rfl
    rw [hprod, hβv, hinv']
    simp only [InfiniteAdeleRing.algebraMap_apply]
    exact (map_div₀ (algebraMap K w.Completion) (algebraMap R K β)
      (algebraMap R K γ)).symm
  have hcinf : (χ.chi_inf v : ℂ) = 1 := by
    rw [← huv, map_mul, map_inv]
    change (χ.chi_inf (infiniteUnit R K β hβ0) : ℂ) *
        (χ.chi_inf (infiniteUnit R K γ hγ0) : ℂ)⁻¹ = 1
    have hchar' : (χ.chi (χ.prinIdeal β) : ℂ) *
        (χ.chi (χ.prinIdeal γ) : ℂ)⁻¹ = 1 := by
      simpa [c, map_mul, map_inv] using hchar
    rw [hβc, hγc, hquot] at hchar'
    have hfne : χ.chi_f (γ : R ⧸ m) ≠ 0 := by
      exact (hγ.map χ.chi_f.toMonoidHom).ne_zero
    have heq : (χ.chi_inf (infiniteUnit R K β hβ0) : ℂ) =
        χ.chi_inf (infiniteUnit R K γ hγ0) := by
      field_simp [hfne] at hchar'
      exact hchar'
    rw [heq, mul_inv_cancel₀ (Circle.coe_ne_zero _)]
  exact hcinf

private theorem reverse {m : Ideal R}
    (Pbarm : Subgroup (def_6_0_idealsPrimeTo R K m))
    (hPbar : ∀ a : def_6_0_idealsPrimeTo R K m, a ∈ Pbarm ↔
      ∃ β γ : R, β ∈ R⁰ ∧ γ ∈ R⁰ ∧ IsUnit ((γ : R ⧸ m)) ∧ β ≡ γ [SMOD m] ∧
        ((a : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) *
            FractionalIdeal.spanSingleton R⁰ (algebraMap R K γ) =
          FractionalIdeal.spanSingleton R⁰ (algebraMap R K β))
    (χ : Groessencharakter R K m) (hinf : χ.TrivialInfinity) :
    ∀ a, a ∈ Pbarm → (χ.chi a : ℂ) = 1 := by
  intro a ha
  obtain ⟨β, γ, hβreg, hγreg, hγ, hβγ, hideal⟩ := (hPbar a).mp ha
  have hβ0 : β ≠ 0 := by simpa using hβreg
  have hγ0 : γ ≠ 0 := by simpa using hγreg
  have hquot : (β : R ⧸ m) = γ := quotient_eq_of_smod (R := R) hβγ
  have hβ : IsUnit ((β : R ⧸ m)) := by simpa [hquot] using hγ
  have hprin : a * χ.prinIdeal γ = χ.prinIdeal β :=
    prinIdeal_mul_eq (R := R) (K := K) χ β γ hβ0 hγ0 hβ hγ a hideal
  have hcβ := χ.compat β hβ0 hβ
  have hcγ := χ.compat γ hγ0 hγ
  rw [show χ.chi_inf (infiniteUnit R K β hβ0) = 1 from hinf _, Circle.coe_one, mul_one] at hcβ
  rw [show χ.chi_inf (infiniteUnit R K γ hγ0) = 1 from hinf _, Circle.coe_one, mul_one] at hcγ
  have hchars := congr_arg (fun z => (χ.chi z : ℂ)) hprin
  change (χ.chi (a * χ.prinIdeal γ) : ℂ) = (χ.chi (χ.prinIdeal β) : ℂ) at hchars
  rw [map_mul] at hchars
  have hchars' : (χ.chi a : ℂ) * (χ.chi (χ.prinIdeal γ) : ℂ) =
      (χ.chi (χ.prinIdeal β) : ℂ) := by exact_mod_cast hchars
  rw [hcβ, hcγ, hquot] at hchars'
  have hne : χ.chi_f (γ : R ⧸ m) ≠ 0 := by
    rw [← hcγ]
    exact Circle.coe_ne_zero _
  exact mul_right_cancel₀ hne (by simpa using hchars')

end NT0370Proof

theorem exercise_6_4 {m : Ideal R} (hm : m ≠ ⊥)
    (Pbarm : Subgroup (def_6_0_idealsPrimeTo R K m))
    (hPbar : ∀ a : def_6_0_idealsPrimeTo R K m, a ∈ Pbarm ↔
      ∃ β γ : R, β ∈ R⁰ ∧ γ ∈ R⁰ ∧ IsUnit ((γ : R ⧸ m)) ∧ β ≡ γ [SMOD m] ∧
        ((a : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) *
            FractionalIdeal.spanSingleton R⁰ (algebraMap R K γ) =
          FractionalIdeal.spanSingleton R⁰ (algebraMap R K β))
    (χ : Groessencharakter R K m) :
    (∀ a, a ∈ Pbarm → (χ.chi a : ℂ) = 1) ↔ χ.TrivialInfinity := by
  constructor
  · exact NT0370Proof.forward R K hm Pbarm hPbar χ
  · exact NT0370Proof.reverse R K Pbarm hPbar χ

end Neukirch.Chapter7.Section6
end Neukirch_ANT_VII_6_Ex4
