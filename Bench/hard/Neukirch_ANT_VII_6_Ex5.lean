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
  sorry

end Neukirch.Chapter7.Section6

end Neukirch_ANT_VII_6_Ex5
