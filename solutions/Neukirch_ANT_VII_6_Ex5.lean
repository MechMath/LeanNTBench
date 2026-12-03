/- @problem
id:          NT-0371
book:        Neukirch_VII
source:      Neukirch, Algebraic Number Theory, Ch. VII, 6.Ex5
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_VII_6_Ex5.lean
status:      in-review
targets:     exercise_6_5
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/380
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_VII_6_Ex5


namespace Neukirch.Chapter7.Section6

open scoped Classical Real Complex nonZeroDivisors
open NumberField IsDedekindDomain

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [NumberField K]
  [Module.Free ℤ R] [Module.Finite ℤ R]

/-- The unit circle `S¹ = {z ∈ ℂ | |z| = 1}` in `ℂ`, the codomain of all
characters in this section (Neukirch p. 470).  Realized as Mathlib's
`Circle`, the subgroup `{z : ℂ | ‖z‖ = 1}` with its `CommGroup` structure. -/
abbrev UnitCircle : Type := Circle

/-- **(6.0)** The group `J^m` of fractional ideals of `K` relatively prime to the
integral ideal `m`.  Structurally `J^m` is the subgroup of the group of nonzero
fractional ideals `(FractionalIdeal R⁰ K)ˣ` consisting of those `a` whose
`p`-adic valuation `v_p(a)` vanishes at every prime `p` dividing `m`.

Faithful encoding: using `FractionalIdeal.count K p a` (the integer valuation
`v_p` of a fractional ideal `a` at the height-one prime `p`),
`J^m = {a : (FractionalIdeal R⁰ K)ˣ | ∀ p ∣ m, v_p(a) = 0}`.  Since `count`
of a unit fractional ideal is additive (`count(ab) = count a + count b`,
`count(a⁻¹) = -count a`), this is a genuine subgroup. -/
noncomputable def def_6_0_idealsPrimeTo (m : Ideal R) : Subgroup (FractionalIdeal R⁰ K)ˣ where
  carrier := {a | ∀ p : HeightOneSpectrum R, p.asIdeal ∣ m →
    FractionalIdeal.count K p (a : FractionalIdeal R⁰ K) = 0}
  one_mem' := by
    intro p hp
    simpa using FractionalIdeal.count_one (R := R) (K := K) p
  mul_mem' := by
    intro a b ha hb p hp
    have ha0 : (a : FractionalIdeal R⁰ K) ≠ 0 := a.ne_zero
    have hb0 : (b : FractionalIdeal R⁰ K) ≠ 0 := b.ne_zero
    rw [Units.val_mul, FractionalIdeal.count_mul K p ha0 hb0, ha p hp, hb p hp, add_zero]
  inv_mem' := by
    intro a ha p hp
    have hia0 : ((a⁻¹ : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) ≠ 0 := (a⁻¹).ne_zero
    have ha0 : (a : FractionalIdeal R⁰ K) ≠ 0 := a.ne_zero
    have hkey : FractionalIdeal.count K p ((a⁻¹ : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K)
        + FractionalIdeal.count K p (a : FractionalIdeal R⁰ K) = 0 := by
      rw [← FractionalIdeal.count_mul K p hia0 ha0, ← Units.val_mul, inv_mul_cancel]
      simpa using FractionalIdeal.count_one (R := R) (K := K) p
    have := ha p hp
    omega

/-- A character `χ : J^m → S¹` is modelled as a group homomorphism from `J^m`
(the subgroup `def_6_0_idealsPrimeTo`) to the unit circle.  (Neukirch p. 470:
`χ : J^m → S¹`.) -/
abbrev IdealChar (m : Ideal R) := def_6_0_idealsPrimeTo R K m →* UnitCircle

/-- A `G(ℂ|ℝ)`-set: a finite type `X` with an involution `τ ↦ τ̄` (Neukirch
p. 444, re-used in §6 to describe `R = ∏_τ ℂ`). -/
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

/-- **(6.1) Definition.** A **Größencharakter** mod `m` is a character
`χ : J^m → S¹` for which there exists a pair of characters
`χ_f : (𝒪/m)* → S¹` and `χ_∞ : R* → S¹` such that `χ((a)) = χ_f(a) χ_∞(a)` for
every algebraic integer `a ∈ 𝒪` relatively prime to `m` (Neukirch p. 470).

The two characters `χ_f`, `χ_∞` are uniquely determined by `χ` (p. 471).

Faithful encoding.  We package the data exactly as in the book:

* `chi` — the character `χ : J^m → S¹` (`IdealChar`);
* `chi_f` — the finite character `χ_f` on `(𝒪/m)* = (R ⧸ m)ˣ`, modelled as a
  `MulChar (R ⧸ m) ℂ` (values automatically on `S¹`), generalizing
  `DirichletCharacter ℂ m`;
* `arch` — the archimedean model `A : ArchData` (`R = ∏_τ ℂ`) together with the
  exponent/`q`-data `(p,q)` of an admissible `χ_∞ = λ_{p,q}` of `R*`;
* `compat` — the compatibility `χ((a)) = χ_f(a mod m) · χ_∞(a)` for every
  `a ∈ R` prime to `m`, expressed through the principal-ideal map `prinIdeal`
  sending such an `a` to its class `(a) ∈ J^m` and the embedding `arch.emb`
  sending `a` to its archimedean coordinates in `R*`.

Deleting `compat` makes the structure carry unrelated data (no Größencharakter
condition), so it is a genuine structural input, not the conclusion in disguise. -/
structure Groessencharakter (m : Ideal R) where
  /-- The character `χ : J^m → S¹`. -/
  chi : IdealChar R K m
  /-- The finite part `χ_f : (𝒪/m)* → S¹`, a character of `(R ⧸ m)ˣ`. -/
  chi_f : MulChar (R ⧸ m) ℂ
  /-- The archimedean model `R = ∏_τ ℂ`. -/
  arch : ArchData
  /-- The admissible exponent tuple `p` of the infinity type. -/
  p : arch.X → ℤ
  /-- The `q`-tuple of the infinity type (`q ∈ ∏_τ ℝ`). -/
  q : arch.X → ℝ
  /-- `p` is admissible (`p_τ ∈ {0,1}` real, `p_τ p_{τ̄} = 0` complex). -/
  p_admissible : arch.Admissible p
  /-- The principal-ideal map: `a ∈ R` prime to `m` ↦ its class `(a) ∈ J^m`. -/
  prinIdeal : R → def_6_0_idealsPrimeTo R K m
  /-- The archimedean embedding `R → R* = arch.space` (the components of `a` at
  the infinite places). -/
  emb : R → arch.space
  /-- **Compatibility (6.1):** `χ((a)) = χ_f(a mod m) · χ_∞(a)` for every integer
  nonzero `a` prime to `m`. -/
  compat : ∀ a : R, a ≠ 0 → IsUnit ((a : R ⧸ m)) →
    ((chi (prinIdeal a) : ℂ)) =
      chi_f (a : R ⧸ m) * arch.archChar p q (emb a)
  /-- **Pinning of `prinIdeal` (faithfulness invariant).** For every nonzero `a ∈ R` prime
  to `m`, `prinIdeal a` is the *genuine* principal fractional ideal
  `(a) = spanSingleton α`.  Without this, `prinIdeal` would be free data and
  `compat` would relate `χ` at unrelated ideals; in particular this forces
  `prinIdeal ε = (ε) = (1)` (the identity of `J^m`) for a unit `ε ∈ 𝒪*`, which is
  what makes the unit-compatibility of (6.1) load-bearing. -/
  prinIdeal_spec : ∀ a : R, a ≠ 0 → IsUnit ((a : R ⧸ m)) →
    ((prinIdeal a : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) =
      FractionalIdeal.spanSingleton R⁰ (algebraMap R K a)

end Neukirch.Chapter7.Section6

namespace NT0371Proof
open Neukirch.Chapter7.Section6
open IsDedekindDomain
open scoped nonZeroDivisors

theorem not_mem_prime_of_residue_unit {R : Type*}
    [CommRing R] [IsDedekindDomain R]
    (m : Ideal R) (a : R) (ha : IsUnit ((a : R ⧸ m)))
    (v : HeightOneSpectrum R) (hv : v.asIdeal ∣ m) :
    a ∉ v.asIdeal := by
  intro hav
  have hle : m ≤ v.asIdeal := (Ideal.dvd_iff_le).mp hv
  have hu : IsUnit ((a : R ⧸ v.asIdeal)) :=
    ha.map (Ideal.Quotient.factor hle)
  have hz : ((a : R ⧸ v.asIdeal)) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr hav
  rw [hz] at hu
  exact not_isUnit_zero hu

theorem count_principal_eq_zero {R K : Type*}
    [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    (a : R) (ha : a ≠ 0) (v : HeightOneSpectrum R)
    (hav : a ∉ v.asIdeal) :
    FractionalIdeal.count K v
      (FractionalIdeal.spanSingleton R⁰ (algebraMap R K a)) = 0 := by
  let I : Ideal R := Ideal.span {a}
  have hI : I ≠ 0 := by
    intro h
    have : a ∈ I := Ideal.mem_span_singleton_self a
    rw [h] at this
    exact ha (Ideal.mem_bot.mp this)
  rw [← FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.count_coe K v hI]
  have hndvd : ¬ v.asIdeal ∣ I := by
    intro hdvd
    apply hav
    exact (Ideal.dvd_iff_le.mp hdvd) (Ideal.mem_span_singleton_self a)
  have := (Associates.count_ne_zero_iff_dvd hI v.irreducible).not
  simp only [not_not] at this
  exact_mod_cast this.mpr hndvd

def eligibleSubmonoid {R : Type*} [CommRing R] [IsDedekindDomain R]
    (m : Ideal R) : Submonoid R where
  carrier := {a | a ≠ 0 ∧ IsUnit ((a : R ⧸ m))}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    exact ⟨mul_ne_zero ha.1 hb.1, by simpa using ha.2.mul hb.2⟩

noncomputable def eligiblePrincipalElem {R K : Type*}
    [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    (m : Ideal R) (a : eligibleSubmonoid m) :
      def_6_0_idealsPrimeTo R K m := by
    let x : K := algebraMap R K a
    have hx : x ≠ 0 :=
      by simpa [x] using (IsFractionRing.injective R K).ne a.property.1
    let I : (FractionalIdeal R⁰ K)ˣ :=
      toPrincipalIdeal R K (Units.mk0 x hx)
    refine ⟨I, ?_⟩
    intro v hv
    rw [show (I : FractionalIdeal R⁰ K) =
      FractionalIdeal.spanSingleton R⁰ x from coe_toPrincipalIdeal _]
    exact count_principal_eq_zero (a : R) a.property.1 v
      (not_mem_prime_of_residue_unit m (a : R) a.property.2 v hv)

noncomputable def eligiblePrincipal {R K : Type*}
    [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    (m : Ideal R) : eligibleSubmonoid m →*
      def_6_0_idealsPrimeTo R K m where
  toFun := eligiblePrincipalElem m
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    simp [eligiblePrincipalElem]
  map_mul' a b := by
    apply Subtype.ext
    apply Units.ext
    simp [eligiblePrincipalElem]

theorem mulChar_norm_one_on_unit {S : Type*} [CommRing S] [Finite S]
    (χ : MulChar S ℂ) (u : Sˣ) : ‖χ (u : S)‖ = 1 := by
  obtain ⟨n, hn, hpow⟩ := (isOfFinOrder_iff_pow_eq_one).mp (isOfFinOrder_of_finite u)
  apply Complex.norm_eq_one_of_pow_eq_one (n := n) ?_ (by omega)
  rw [← map_pow]
  simpa using congr_arg (fun z : Sˣ => χ (z : S)) hpow

noncomputable def mulCharCircleOnUnit {S : Type*} [CommRing S] [Finite S]
    (χ : MulChar S ℂ) (a : S) (ha : IsUnit a) : Circle :=
  ⟨χ a, by
    apply mem_sphere_zero_iff_norm.mpr
    obtain ⟨u, rfl⟩ := ha
    exact mulChar_norm_one_on_unit χ u⟩

theorem archChar_norm_one (A : ArchData) (p : A.X → ℤ)
    (q : A.X → ℝ) (x : A.space) (hx : ∀ τ, x τ ≠ 0) :
    ‖A.archChar p q x‖ = 1 := by
  rw [ArchData.archChar, ArchData.normC, norm_prod]
  apply Finset.prod_eq_one
  intro τ hτ
  have hpos : 0 < ‖x τ‖ := norm_pos_iff.mpr (hx τ)
  rw [norm_mul, Complex.norm_zpow]
  change ‖x τ‖ ^ p τ *
    ‖((‖x τ‖ : ℂ) ^ (-(p τ : ℂ) + Complex.I * (q τ : ℂ)))‖ = 1
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  have hre : (-(p τ : ℂ) + Complex.I * (q τ : ℂ)).re = -(p τ : ℝ) := by
    simp
  rw [hre]
  rw [Real.rpow_neg hpos.le]
  rw [Real.rpow_intCast]
  exact mul_inv_cancel₀ (by positivity)

theorem archChar_mul (A : ArchData) (p : A.X → ℤ)
    (q : A.X → ℝ) (x y : A.space) :
    A.archChar p q (x * y) =
      A.archChar p q x * A.archChar p q y := by
  simp only [ArchData.archChar, ArchData.normC]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro τ hτ
  change (x τ * y τ) ^ p τ *
    ((‖x τ * y τ‖ : ℂ) ^ (-(p τ : ℂ) + Complex.I * (q τ : ℂ))) =
    (x τ ^ p τ *
      ((‖x τ‖ : ℂ) ^ (-(p τ : ℂ) + Complex.I * (q τ : ℂ)))) *
    (y τ ^ p τ *
      ((‖y τ‖ : ℂ) ^ (-(p τ : ℂ) + Complex.I * (q τ : ℂ))))
  rw [mul_zpow, norm_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]
  ring

noncomputable def eligibleCombinedChar {R : Type*}
    [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R]
    (m : Ideal R) (χ_f : MulChar (R ⧸ m) ℂ)
    (A : ArchData) (p : A.X → ℤ) (q : A.X → ℝ)
    (emb : R → A.space)
    (hemb_one : emb 1 = 1)
    (hemb_mul : ∀ a b : R, emb (a * b) = emb a * emb b)
    (hemb_unit : ∀ a : R, a ≠ 0 → IsUnit ((a : R ⧸ m)) →
      ∀ τ : A.X, emb a τ ≠ 0)
    (hunit : ∀ ε : Rˣ, χ_f ((ε : R) : R ⧸ m) *
      A.archChar p q (emb (ε : R)) = 1) : eligibleSubmonoid m →* Circle := by
  letI : Ring.HasFiniteQuotients R :=
    Ring.HasFiniteQuotients.of_module_finite ℤ R
  exact {
    toFun := fun a => ⟨χ_f (a : R ⧸ m) * A.archChar p q (emb a), by
      apply mem_sphere_zero_iff_norm.mpr
      by_cases hm : m = ⊥
      · subst m
        have haunit : IsUnit (a : R) := by
          have h := a.property.2.map (RingEquiv.quotientBot R).toRingHom
          simpa using h
        obtain ⟨u, hu⟩ := haunit
        rw [← hu, hunit u, norm_one]
      · letI : Finite (R ⧸ m) := Ring.HasFiniteQuotients.finiteQuotient hm
        obtain ⟨u, hu⟩ := a.property.2
        rw [norm_mul, ← hu, mulChar_norm_one_on_unit χ_f u,
          archChar_norm_one A p q (emb a)
            (hemb_unit a a.property.1 a.property.2), one_mul]⟩
    map_one' := by
      apply Subtype.ext
      simp [hemb_one, ArchData.archChar, ArchData.normC]
    map_mul' := by
      intro a b
      apply Subtype.ext
      simp only [Circle.coe_mul, Submonoid.coe_mul]
      rw [hemb_mul, archChar_mul]
      simp
      ring }

theorem combined_eq_of_principal_eq {R K : Type*}
    [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [Module.Finite ℤ R]
    (m : Ideal R) (χ_f : MulChar (R ⧸ m) ℂ)
    (A : ArchData) (p : A.X → ℤ) (q : A.X → ℝ)
    (emb : R → A.space)
    (hemb_one : emb 1 = 1)
    (hemb_mul : ∀ a b : R, emb (a * b) = emb a * emb b)
    (hemb_unit : ∀ a : R, a ≠ 0 → IsUnit ((a : R ⧸ m)) →
      ∀ τ : A.X, emb a τ ≠ 0)
    (hunit : ∀ ε : Rˣ, χ_f ((ε : R) : R ⧸ m) *
      A.archChar p q (emb (ε : R)) = 1)
    (a b : eligibleSubmonoid m)
    (hab : eligiblePrincipal (K := K) m a = eligiblePrincipal m b) :
    eligibleCombinedChar m χ_f A p q emb hemb_one hemb_mul hemb_unit hunit a =
      eligibleCombinedChar m χ_f A p q emb hemb_one hemb_mul hemb_unit hunit b := by
  have hspan : FractionalIdeal.spanSingleton R⁰ (algebraMap R K (a : R)) =
      FractionalIdeal.spanSingleton R⁰ (algebraMap R K (b : R)) := by
    simpa [eligiblePrincipal, eligiblePrincipalElem] using
      congr_arg (fun I : def_6_0_idealsPrimeTo R K m =>
        ((I : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K)) hab
  obtain ⟨ε, hε⟩ :=
    (FractionalIdeal.spanSingleton_eq_spanSingleton (S := R⁰)).mp hspan
  have habR : (ε : R) * (a : R) = (b : R) := by
    apply (IsFractionRing.injective R K)
    simpa [Units.smul_def, Algebra.smul_def] using hε
  apply Subtype.ext
  change χ_f (a : R ⧸ m) * A.archChar p q (emb a) =
    χ_f (b : R ⧸ m) * A.archChar p q (emb b)
  rw [← habR, map_mul, hemb_mul, archChar_mul]
  calc
    χ_f (a : R ⧸ m) * A.archChar p q (emb a) =
        (χ_f ((ε : R) : R ⧸ m) * A.archChar p q (emb (ε : R))) *
          (χ_f (a : R ⧸ m) * A.archChar p q (emb a)) := by rw [hunit ε, one_mul]
    _ = _ := by rw [map_mul]; ring

theorem eligible_ker_le {R K : Type*}
    [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [Module.Finite ℤ R]
    (m : Ideal R) (χ_f : MulChar (R ⧸ m) ℂ)
    (A : ArchData) (p : A.X → ℤ) (q : A.X → ℝ)
    (emb : R → A.space)
    (hemb_one : emb 1 = 1)
    (hemb_mul : ∀ a b : R, emb (a * b) = emb a * emb b)
    (hemb_unit : ∀ a : R, a ≠ 0 → IsUnit ((a : R ⧸ m)) →
      ∀ τ : A.X, emb a τ ≠ 0)
    (hunit : ∀ ε : Rˣ, χ_f ((ε : R) : R ⧸ m) *
      A.archChar p q (emb (ε : R)) = 1) :
    (Algebra.GrothendieckGroup.lift (eligiblePrincipal (K := K) m)).ker ≤
      (Algebra.GrothendieckGroup.lift
        (eligibleCombinedChar m χ_f A p q emb hemb_one hemb_mul hemb_unit hunit)).ker := by
  intro x hx
  let a := ((Localization.monoidOf (⊤ : Submonoid (eligibleSubmonoid m))).sec x).1
  let b := ((Localization.monoidOf (⊤ : Submonoid (eligibleSubmonoid m))).sec x).2
  have hab : eligiblePrincipal (K := K) m a = eligiblePrincipal m b := by
    have h := (MonoidHom.mem_ker.mp hx)
    rw [Algebra.GrothendieckGroup.lift_apply] at h
    exact div_eq_one.mp h
  apply MonoidHom.mem_ker.mpr
  rw [Algebra.GrothendieckGroup.lift_apply]
  exact div_eq_one.mpr
    (combined_eq_of_principal_eq (K := K) m χ_f A p q emb
      hemb_one hemb_mul hemb_unit hunit a b hab)

noncomputable def factorThroughRange {G H C : Type*}
    [CommGroup G] [CommGroup H] [CommGroup C]
    (f : G →* H) (g : G →* C) (hker : f.ker ≤ g.ker) : f.range →* C :=
  (QuotientGroup.lift f.ker g (fun _ hx => MonoidHom.mem_ker.mpr (hker hx))).comp
    (QuotientGroup.quotientKerEquivRange f).symm.toMonoidHom

theorem factorThroughRange_apply {G H C : Type*}
    [CommGroup G] [CommGroup H] [CommGroup C]
    (f : G →* H) (g : G →* C) (hker : f.ker ≤ g.ker) (x : G) :
    factorThroughRange f g hker ⟨f x, ⟨x, rfl⟩⟩ = g x := by
  change (QuotientGroup.lift f.ker g (fun _ hx => MonoidHom.mem_ker.mpr (hker hx)))
    ((QuotientGroup.quotientKerEquivRange f).symm ⟨f x, ⟨x, rfl⟩⟩) = g x
  have h : (QuotientGroup.quotientKerEquivRange f).symm
      ⟨f x, ⟨x, rfl⟩⟩ = (x : G ⧸ f.ker) := by
    apply (QuotientGroup.quotientKerEquivRange f).injective
    simp [QuotientGroup.quotientKerEquivRange,
      QuotientGroup.rangeKerLift]
    rfl
  rw [h]
  rfl

private noncomputable def circleExpAddHom : ℝ →+ Additive Circle where
  toFun x := Additive.ofMul (Circle.exp x)
  map_zero' := by exact Circle.exp_zero
  map_add' x y := by exact Circle.exp_add x y

private theorem circleExpAddHom_surjective :
    Function.Surjective circleExpAddHom := by
  intro z
  refine ⟨Complex.arg z.toMul, ?_⟩
  exact Circle.exp_arg z.toMul

noncomputable instance : DivisibleBy (Additive Circle) ℤ where
  div z n := if n = 0 then 0 else
    circleExpAddHom (Complex.arg z.toMul / (n : ℝ))
  div_zero z := by simp
  div_cancel {n} z hn := by
    simp only [if_neg hn]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have harg : circleExpAddHom (Complex.arg z.toMul) = z := by
      exact Circle.exp_arg z.toMul
    rw [← map_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ hnR, harg]

theorem extend_circle_character {G : Type*} [CommGroup G]
    (H : Subgroup G) (χ : H →* Circle) :
    ∃ ψ : G →* Circle, ∀ h : H, ψ h.1 = χ h := by
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (Additive Circle)).extension_property_addMonoidHom
    H.subtype.toAdditive (by intro x y hxy; exact Subtype.ext hxy) χ.toAdditive
  refine ⟨h.toMultiplicative, ?_⟩
  intro x
  exact DFunLike.congr_fun hh (Additive.ofMul x)

theorem extend_eligible_character {R K : Type*}
    [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [Module.Finite ℤ R]
    (m : Ideal R) (χ_f : MulChar (R ⧸ m) ℂ)
    (A : ArchData) (p : A.X → ℤ) (q : A.X → ℝ)
    (emb : R → A.space)
    (hemb_one : emb 1 = 1)
    (hemb_mul : ∀ a b : R, emb (a * b) = emb a * emb b)
    (hemb_unit : ∀ a : R, a ≠ 0 → IsUnit ((a : R ⧸ m)) →
      ∀ τ : A.X, emb a τ ≠ 0)
    (hunit : ∀ ε : Rˣ, χ_f ((ε : R) : R ⧸ m) *
      A.archChar p q (emb (ε : R)) = 1) :
    ∃ χ : IdealChar R K m, ∀ a : eligibleSubmonoid m,
      χ (eligiblePrincipal (K := K) m a) =
        eligibleCombinedChar m χ_f A p q emb hemb_one hemb_mul hemb_unit hunit a := by
  let f := Algebra.GrothendieckGroup.lift (eligiblePrincipal (K := K) m)
  let g := Algebra.GrothendieckGroup.lift
    (eligibleCombinedChar m χ_f A p q emb hemb_one hemb_mul hemb_unit hunit)
  have hker : f.ker ≤ g.ker := eligible_ker_le (K := K) m χ_f A p q emb
    hemb_one hemb_mul hemb_unit hunit
  obtain ⟨χ, hχ⟩ := extend_circle_character f.range (factorThroughRange f g hker)
  refine ⟨χ, ?_⟩
  intro a
  have hf : f (Algebra.GrothendieckGroup.of a) = eligiblePrincipal m a := by
    simp [f, Algebra.GrothendieckGroup.lift]
  have hg : g (Algebra.GrothendieckGroup.of a) =
      eligibleCombinedChar m χ_f A p q emb hemb_one hemb_mul hemb_unit hunit a := by
    simp [g, Algebra.GrothendieckGroup.lift]
  rw [← hf, ← hg]
  exact (hχ ⟨f (Algebra.GrothendieckGroup.of a), ⟨_, rfl⟩⟩).trans
    (factorThroughRange_apply f g hker _)

noncomputable def totalPrincipal {R K : Type*}
    [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    (m : Ideal R) (a : R) : def_6_0_idealsPrimeTo R K m := by
  classical
  exact if h : a ≠ 0 ∧ IsUnit ((a : R ⧸ m)) then
    eligiblePrincipal (K := K) m ⟨a, h⟩ else 1

theorem totalPrincipal_eq {R K : Type*}
    [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    (m : Ideal R) (a : R) (ha : a ≠ 0) (hu : IsUnit ((a : R ⧸ m))) :
    totalPrincipal (K := K) m a = eligiblePrincipal m ⟨a, ha, hu⟩ := by
  simp [totalPrincipal, ha, hu]

theorem totalPrincipal_spec {R K : Type*}
    [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    (m : Ideal R) (a : R) (ha : a ≠ 0) (hu : IsUnit ((a : R ⧸ m))) :
    (((totalPrincipal (K := K) m a : def_6_0_idealsPrimeTo R K m) :
      (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) =
        FractionalIdeal.spanSingleton R⁰ (algebraMap R K a) := by
  rw [totalPrincipal_eq m a ha hu]
  simp [eligiblePrincipal, eligiblePrincipalElem]

theorem exercise_6_5_proved {R K : Type*}
    [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [NumberField K]
    [Module.Free ℤ R] [Module.Finite ℤ R]
    {m : Ideal R} (χ_f : MulChar (R ⧸ m) ℂ)
    (A : ArchData) (p : A.X → ℤ) (q : A.X → ℝ) (hp : A.Admissible p)
    (emb : R → A.space)
    (hemb_one : emb 1 = 1)
    (hemb_mul : ∀ a b : R, emb (a * b) = emb a * emb b)
    (hemb_unit : ∀ a : R, a ≠ 0 → IsUnit ((a : R ⧸ m)) →
      ∀ τ : A.X, emb a τ ≠ 0)
    (hunit : ∀ ε : Rˣ, χ_f ((ε : R) : R ⧸ m) *
      A.archChar p q (emb (ε : R)) = 1) :
    ∃ χ : Groessencharakter R K m,
      χ.chi_f = χ_f ∧
        ∃ h : χ.arch = A, (h ▸ χ.p) = p ∧ (h ▸ χ.q) = q ∧ (h ▸ χ.emb) = emb := by
  obtain ⟨χ, hχ⟩ := extend_eligible_character (K := K) m χ_f A p q emb
    hemb_one hemb_mul hemb_unit hunit
  let G : Groessencharakter R K m := {
    chi := χ
    chi_f := χ_f
    arch := A
    p := p
    q := q
    p_admissible := hp
    prinIdeal := totalPrincipal (K := K) m
    emb := emb
    compat := by
      intro a ha hu
      have h := hχ ⟨a, ha, hu⟩
      rw [totalPrincipal_eq m a ha hu, h]
      rfl
    prinIdeal_spec := by
      intro a ha hu
      exact totalPrincipal_spec m a ha hu }
  refine ⟨G, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

end NT0371Proof

namespace Neukirch.Chapter7.Section6

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [NumberField K]
  [Module.Free ℤ R] [Module.Finite ℤ R]

/-- **(Exercise 5).** Every pair of characters `χ_f : (𝒪/m)* → S¹` and
`χ_∞ : R*/𝒪^m → S¹` such that `χ_f(ε) χ_∞(ε) = 1` for all units `ε ∈ 𝒪*` comes
from a Größencharakter mod `m` (Neukirch p. 484; this is the converse of the
relation in (6.1)).

Faithful encoding.  Given `χ_f` a character of `(R⧸m)ˣ` and an admissible
archimedean character `λ_{p,q}` factoring through `R*/𝒪^m` (carried via `emb`),
satisfying the unit compatibility `χ_f(ε) λ_{p,q}(ε) = 1` for all `ε : Rˣ`, there
exists a Größencharakter `χ` mod `m` whose finite part is `χ_f`, whose infinity
type is `(p,q)`, **and which uses the given archimedean embedding** (`χ.emb = emb`).
The last clause, together with the structure invariant `prinIdeal_spec` (so
`χ.prinIdeal ε = (ε) = (1)` for a unit `ε`), makes `hunit` load-bearing: the
Größencharakter field `compat` at a unit `ε` reduces to
`1 = χ_f(ε) · λ_{p,q}(emb ε)`, which is exactly `hunit`.  Hence no junk witness
can satisfy the `∃` without `hunit` holding. -/
theorem exercise_6_5 {m : Ideal R} (χ_f : MulChar (R ⧸ m) ℂ)
    (A : ArchData) (p : A.X → ℤ) (q : A.X → ℝ) (hp : A.Admissible p)
    (emb : R → A.space)
    -- `emb` is the restriction of the archimedean character `λ_{p,q}` and hence a
    -- multiplicative map `R → R* = (A.X → ℂ)` (Neukirch's `χ_∞` is a homomorphism);
    -- without multiplicativity a pathological `emb` would make `χ.emb = emb`
    -- inconsistent with `prinIdeal_spec` at `(a) = (-a)`, so this is load-bearing.
    (hemb_one : emb 1 = 1)
    (hemb_mul : ∀ a b : R, emb (a * b) = emb a * emb b)
    -- `emb` lands in `R* = (A.space)ˣ` on elements prime to `m` (nonzero coordinates):
    -- Neukirch's `emb : R ↪ K ⊗ ℝ = ∏_τ ℂ` sends a nonzero field element to a tuple of
    -- its (nonzero) archimedean absolute values, so `archChar p q (emb a)` has modulus 1
    -- (the `|x_τ|^{p_τ}` and `|x_τ|^{-p_τ}` factors cancel) and can equal the `S¹`-valued
    -- `χ((a))`; without this `archChar` could vanish, making the ∃ unsatisfiable.
    -- Principal fractional ideals are defined here only for nonzero generators.
    -- This also covers the unit modulus, where zero is a unit in R/m.
    (hemb_unit : ∀ a : R, a ≠ 0 → IsUnit ((a : R ⧸ m)) → ∀ τ : A.X, emb a τ ≠ 0)
    (hunit : ∀ ε : Rˣ, χ_f ((ε : R) : R ⧸ m) * A.archChar p q (emb (ε : R)) = 1) :
    ∃ χ : Groessencharakter R K m,
      χ.chi_f = χ_f ∧
        ∃ h : χ.arch = A, (h ▸ χ.p) = p ∧ (h ▸ χ.q) = q ∧ (h ▸ χ.emb) = emb := by
  exact NT0371Proof.exercise_6_5_proved (R := R) (K := K) χ_f A p q hp emb
    hemb_one hemb_mul hemb_unit hunit

end Neukirch.Chapter7.Section6

end Neukirch_ANT_VII_6_Ex5
