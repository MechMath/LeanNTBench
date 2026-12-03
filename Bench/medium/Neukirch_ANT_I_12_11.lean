/- @problem
id:          NT-0334
book:        Neukirch_I_II
source:      Neukirch, Algebraic Number Theory, Ch. I-II, 12.11
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_I_12_11.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/343
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_I_12_11


/- ═══════════════ I.(12.11) Proposition — ⊕_p 𝒪̃_p*/𝒪_p* ≅ (𝒪̃/𝔣)*/(𝒪/𝔣)* ═══════════════ -/

namespace I_12_11

open scoped Classical
open scoped DirectSum

/-! ### (12.11) Proposition (Neukirch, Algebraic Number Theory)

`⊕_p 𝒪̃_p*/𝒪_p* ≅ (𝒪̃/𝔣)*/(𝒪/𝔣)*`

Conventions used below:
* `𝒪` is a one-dimensional noetherian integral domain (an *order*); one-dimensionality
  is encoded by `h_dim_one`.
* `K` is its field of fractions.
* `𝒪̃ := integralClosure 𝒪 K` is the normalization of `𝒪` in `K`.
* Hypothesis `(∗)`: `𝒪̃` is a finite `𝒪`-module (`Module.Finite 𝒪 𝒪̃`).
* For a nonzero prime `p` of `𝒪`, `𝒪_p := Localization.AtPrime p` and
  `𝒪̃_p :=` localization of `𝒪̃` at the image `𝒪 ∖ p` of `p.primeCompl`, which is the
  integral closure of `𝒪_p` in `K` (the book's stated equivalent description).
-/

variable (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsNoetherianRing 𝒪]
variable (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]

/-- The normalization `𝒪̃` of `𝒪` in `K`. -/
abbrev Otilde : Type _ := integralClosure 𝒪 K

/-- The conductor `𝔣 = {a ∈ 𝒪̃ : a · 𝒪̃ ⊆ 𝒪}`, the biggest ideal of `𝒪̃ = integralClosure 𝒪 K`
contained in (the image of) `𝒪`.  Concretely an element `a ∈ 𝒪̃` lies in `𝔣` iff `a * b` lies
in the image of `𝒪` for every `b ∈ 𝒪̃`. -/
def conductor : Ideal (Otilde 𝒪 K) where
  carrier := {a | ∀ b : Otilde 𝒪 K,
    a * b ∈ (algebraMap 𝒪 (Otilde 𝒪 K)).range}
  add_mem' {a a'} ha ha' := fun b => by
    have := (algebraMap 𝒪 (Otilde 𝒪 K)).range.add_mem (ha b) (ha' b)
    simpa [add_mul] using this
  zero_mem' := fun b => by
    simpa only [zero_mul] using (algebraMap 𝒪 (Otilde 𝒪 K)).range.zero_mem
  smul_mem' c a ha := fun b => by
    have : c * a * b = a * (c * b) := by ring
    simpa [Algebra.smul_def, this] using ha (c * b)

/-- The conductor, viewed as an ideal of `𝒪` (its contraction along `𝒪 → 𝒪̃`).
Since `𝔣 ⊆ 𝒪` this is the honest "`𝒪/𝔣`" appearing in the statement. -/
def conductorContracted : Ideal 𝒪 :=
  (conductor 𝒪 K).comap (algebraMap 𝒪 (Otilde 𝒪 K))

/-- The injective ring hom `𝒪/𝔣 ↪ 𝒪̃/𝔣` induced by `𝒪 → 𝒪̃` (kernel is the contraction of `𝔣`). -/
noncomputable def quotInclusion :
    (𝒪 ⧸ conductorContracted 𝒪 K) →+* ((Otilde 𝒪 K) ⧸ conductor 𝒪 K) :=
  Ideal.quotientMap (conductor 𝒪 K) (algebraMap 𝒪 (Otilde 𝒪 K)) le_rfl

/-- Right-hand side `(𝒪̃/𝔣)* / (𝒪/𝔣)*`: the unit group of `𝒪̃/𝔣` modulo the image of the
unit group of `𝒪/𝔣` (regarded as a subgroup of `(𝒪̃/𝔣)*` via `quotInclusion`). -/
abbrev RHS : Type _ :=
  ((Otilde 𝒪 K) ⧸ conductor 𝒪 K)ˣ ⧸
    (Units.map (quotInclusion 𝒪 K).toMonoidHom).range

/-- `CommGroup` structure on the right-hand side (instance synthesis needs the explicit `G`). -/
noncomputable instance : CommGroup (RHS 𝒪 K) :=
  QuotientGroup.Quotient.commGroup (G := ((Otilde 𝒪 K) ⧸ conductor 𝒪 K)ˣ) _

/-- The localization `𝒪̃_p` of `𝒪̃` at the image `𝒪 ∖ p` of `p.primeCompl`; equivalently the
integral closure of `𝒪_p = Localization.AtPrime p` in `K`. -/
abbrev OtildeLoc (p : Ideal 𝒪) [p.IsPrime] : Type _ :=
  Localization (p.primeCompl.map (algebraMap 𝒪 (Otilde 𝒪 K)))

/-- Canonical ring map `𝒪_p = Localization.AtPrime p → 𝒪̃_p` induced by `𝒪 → 𝒪̃`. -/
noncomputable def locMap (p : Ideal 𝒪) [p.IsPrime] :
    Localization.AtPrime p →+* OtildeLoc 𝒪 K p :=
  IsLocalization.map (OtildeLoc 𝒪 K p) (algebraMap 𝒪 (Otilde 𝒪 K))
    (Submonoid.le_comap_map p.primeCompl)

/-- Local factor `𝒪̃_p* / 𝒪_p*`: the unit group of `𝒪̃_p` modulo the image of the unit group of
`𝒪_p = Localization.AtPrime p`, via the canonical map `locMap`. -/
abbrev localFactor (p : Ideal 𝒪) [p.IsPrime] : Type _ :=
  (OtildeLoc 𝒪 K p)ˣ ⧸ (Units.map (locMap 𝒪 K p).toMonoidHom).range

/-- `CommGroup` structure on each local factor (instance synthesis needs the explicit `G`). -/
noncomputable instance (p : Ideal 𝒪) [p.IsPrime] : CommGroup (localFactor 𝒪 K p) :=
  QuotientGroup.Quotient.commGroup (G := (OtildeLoc 𝒪 K p)ˣ) _

/-- The family of local factors `𝒪̃_p* / 𝒪_p*` indexed by the nonzero primes of `𝒪`,
made into a family of additive abelian groups (the summands of the direct sum). -/
abbrev localFactorFamily (q : {p : Ideal 𝒪 // p ≠ ⊥ ∧ p.IsPrime}) : Type _ :=
  haveI : q.1.IsPrime := q.2.2
  Additive (localFactor 𝒪 K q.1)

/-- **(12.11) Proposition.** For an order `𝒪` (a one-dimensional noetherian integral domain)
whose normalization `𝒪̃` is a finite `𝒪`-module, there is a canonical group isomorphism
`⊕_p 𝒪̃_p*/𝒪_p*  ≅  (𝒪̃/𝔣)*/(𝒪/𝔣)*`,
where the direct sum runs over the nonzero prime ideals `p` of `𝒪` and `𝔣` is the conductor. -/
theorem statement
    (h_dim_one : ∀ p : Ideal 𝒪, p ≠ ⊥ → p.IsPrime → p.IsMaximal)
    (h_fin : Module.Finite 𝒪 (Otilde 𝒪 K)) :
    Nonempty
      ((⨁ q : {p : Ideal 𝒪 // p ≠ ⊥ ∧ p.IsPrime}, localFactorFamily 𝒪 K q)
        ≃+ Additive (RHS 𝒪 K)) :=
  sorry

end I_12_11

end Neukirch_ANT_I_12_11
