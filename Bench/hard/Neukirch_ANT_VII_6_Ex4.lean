/- @problem
id:          NT-0370
book:        Neukirch_VII
source:      Neukirch, Algebraic Number Theory, Ch. VII, 6.Ex4
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_VII_6_Ex4.lean
status:      in-review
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


/-- A Größencharakter is trivial on the small ray subgroup exactly when its
intrinsic infinite character is trivial. The exponent data is attached to that character by `chi_inf_spec`; its
nonunique complex-conjugate presentation is not used as the target. -/
theorem exercise_6_4 {m : Ideal R} (hm : m ≠ ⊥)
    (Pbarm : Subgroup (def_6_0_idealsPrimeTo R K m))
    (hPbar : ∀ a : def_6_0_idealsPrimeTo R K m, a ∈ Pbarm ↔
      ∃ β γ : R, β ∈ R⁰ ∧ γ ∈ R⁰ ∧ IsUnit ((γ : R ⧸ m)) ∧ β ≡ γ [SMOD m] ∧
        ((a : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) *
            FractionalIdeal.spanSingleton R⁰ (algebraMap R K γ) =
          FractionalIdeal.spanSingleton R⁰ (algebraMap R K β))
    (χ : Groessencharakter R K m) :
    (∀ a, a ∈ Pbarm → (χ.chi a : ℂ) = 1) ↔ χ.TrivialInfinity := by
  sorry

end Neukirch.Chapter7.Section6
end Neukirch_ANT_VII_6_Ex4
