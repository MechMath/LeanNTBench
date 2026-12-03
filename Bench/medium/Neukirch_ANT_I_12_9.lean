/- @problem
id:          NT-0335
book:        Neukirch_I_II
source:      Neukirch, Algebraic Number Theory, Ch. I-II, 12.9
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_I_12_9.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/344
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_I_12_9


/- ═══════════════ I.(12.9) Proposition — exact sequence 1→𝒪*→𝒪̃*→⊕_p 𝒪̃_p*/𝒪_p*→Pic(𝒪)→Pic(𝒪̃)→1 (hyp ∗) ═══════════════ -/

namespace I_12_9

open scoped Classical

/- Ambient setup for §12: `𝒪` is a one-dimensional noetherian integral domain (an "order"),
`K` is its field of fractions, and `𝒪̃ = integralClosure 𝒪 K` is its normalization (a Dedekind
domain). Hypothesis (∗): `𝒪̃` is a finitely generated `𝒪`-module. -/

/-- The localization `𝒪_p = Localization.AtPrime p` is canonically an `𝒪`-subalgebra of the
fraction field `K`: since `p.primeCompl ≤ nonZeroDivisors 𝒪`, every element of `p.primeCompl`
maps to a unit in `K`. This `Algebra (Localization.AtPrime p) K` lets us form `𝒪̃_p`, the
integral closure of `𝒪_p` in `K`. -/
@[reducible] noncomputable def locAlg
    (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (p : Ideal 𝒪) [p.IsPrime] : Algebra (Localization.AtPrime p) K :=
  (IsLocalization.lift (M := p.primeCompl) (g := algebraMap 𝒪 K)
    (fun y => IsLocalization.map_units (M := nonZeroDivisors 𝒪) K
      ⟨y.1, Ideal.primeCompl_le_nonZeroDivisors p y.2⟩)).toAlgebra

attribute [instance] locAlg

/-- The local quotient group `𝒪̃_p* / 𝒪_p*` attached to a nonzero prime `p` of `𝒪`.
Here `𝒪_p = Localization.AtPrime p` and `𝒪̃_p = integralClosure (Localization.AtPrime p) K`
(the integral closure of `𝒪_p` in `K`); the subgroup `𝒪_p*` of `𝒪̃_p*` is the image of the
unit group of `𝒪_p` under the inclusion `𝒪_p ↪ 𝒪̃_p`. -/
noncomputable def localQuot
    (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (p : Ideal 𝒪) [p.IsPrime] : Type _ :=
  (integralClosure (Localization.AtPrime p) K)ˣ ⧸
    (Units.map (algebraMap (Localization.AtPrime p)
      (integralClosure (Localization.AtPrime p) K)).toMonoidHom).range

noncomputable instance localQuotCommGroup
    (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (p : Ideal 𝒪) [p.IsPrime] : CommGroup (localQuot 𝒪 K p) := by
  unfold localQuot; infer_instance

/-- (12.9) Proposition. Let `𝒪` be a one-dimensional noetherian integral domain whose
normalization `𝒪̃ = integralClosure 𝒪 K` (in its fraction field `K`) is a finitely generated
`𝒪`-module (hypothesis (∗)). Then there is a canonical exact sequence

  `1 ⟶ 𝒪* ⟶ 𝒪̃* ⟶ ⊕_p 𝒪̃_p*/𝒪_p* ⟶ Pic(𝒪) ⟶ Pic(𝒪̃) ⟶ 1`,

where `p` ranges over the nonzero prime ideals of `𝒪`, `Pic` is the Picard group, the leftmost
map `𝒪* → 𝒪̃*` is the inclusion of unit groups induced by `𝒪 ↪ 𝒪̃`, and the rightmost map
`Pic(𝒪) → Pic(𝒪̃)` is the canonical functorial map `M ↦ 𝒪̃ ⊗_𝒪 M`.

Exactness is encoded (additively) as: injectivity at `𝒪*`, `Function.Exact` at the three
interior nodes (`range = kernel`), and surjectivity at `Pic(𝒪̃)`. The two interior maps `φ₂`,
`φ₃` are the canonical maps produced by the snake-lemma construction of the proof. -/
theorem statement
    (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsNoetherianRing 𝒪]
    -- `𝒪` is one-dimensional: every nonzero prime ideal is maximal.
    (h_dim_one : ∀ p : Ideal 𝒪, p ≠ ⊥ → p.IsPrime → p.IsMaximal)
    (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    -- Hypothesis (∗): the normalization `𝒪̃` is a finitely generated `𝒪`-module.
    (h_fg : Module.Finite 𝒪 (integralClosure 𝒪 K)) :
    ∃ (φ₂ : Additive (integralClosure 𝒪 K)ˣ →+
              DirectSum {p : Ideal 𝒪 // p ≠ ⊥ ∧ p.IsPrime}
                (fun p => haveI : p.1.IsPrime := p.2.2; Additive (localQuot 𝒪 K p.1)))
       (φ₃ : DirectSum {p : Ideal 𝒪 // p ≠ ⊥ ∧ p.IsPrime}
                (fun p => haveI : p.1.IsPrime := p.2.2; Additive (localQuot 𝒪 K p.1)) →+
              Additive (CommRing.Pic 𝒪)),
      -- φ₁ : 𝒪* → 𝒪̃* is the inclusion of units; it is injective (exactness at `𝒪*`).
      Function.Injective
        (MonoidHom.toAdditive
          (Units.map (algebraMap 𝒪 (integralClosure 𝒪 K)).toMonoidHom)) ∧
      -- Exactness at `𝒪̃*`: range φ₁ = ker φ₂.
      Function.Exact
        (MonoidHom.toAdditive
          (Units.map (algebraMap 𝒪 (integralClosure 𝒪 K)).toMonoidHom)) φ₂ ∧
      -- Exactness at `⊕_p 𝒪̃_p*/𝒪_p*`: range φ₂ = ker φ₃.
      Function.Exact φ₂ φ₃ ∧
      -- Exactness at `Pic(𝒪)`: range φ₃ = ker φ₄, where φ₄ = Pic(𝒪) → Pic(𝒪̃).
      Function.Exact φ₃
        (MonoidHom.toAdditive (CommRing.Pic.mapAlgebra 𝒪 (integralClosure 𝒪 K))) ∧
      -- Exactness at `Pic(𝒪̃)`: φ₄ is surjective.
      Function.Surjective
        (MonoidHom.toAdditive (CommRing.Pic.mapAlgebra 𝒪 (integralClosure 𝒪 K))) := by
  sorry

end I_12_9

end Neukirch_ANT_I_12_9
