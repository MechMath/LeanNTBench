/- @problem
id:          NT-0291
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 7.Ex3
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_7_Ex3.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/301
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_7_Ex3




namespace Sec7

namespace IV_7_ex3

section HerbrandMachinery

variable (p : ℕ) {A : Type*} [AddCommGroup A] (σ : AddMonoid.End A)

/-- The norm `N_G = 1 + σ + ⋯ + σ^{p−1}` of the cyclic group `G = ⟨σ⟩` of order
`p`, as an element of the endomorphism ring `AddMonoid.End A`. -/
noncomputable def norm : AddMonoid.End A := ∑ i ∈ Finset.range p, σ ^ i

/-- The fixed module `A^G = {a ∈ A | a^σ = a} = ker(σ − 1)`. -/
noncomputable abbrev fixedSubgroup : AddSubgroup A := AddMonoidHom.ker (σ - 1)

/-- `{}_{N_G}A = {a ∈ A | N_G a = 0}`, the kernel of the norm. -/
noncomputable abbrev normKernel : AddSubgroup A := AddMonoidHom.ker (norm p σ)

/-- `H⁰(G,A) = A^G / N_G A`, as a genuine quotient group. (Under `σ ^ p = 1`
one has `N_G A ⊆ A^G`, so `(N_G A).addSubgroupOf A^G` is honestly `N_G A`.) -/
noncomputable abbrev H0 : Type _ :=
  ↥(fixedSubgroup σ) ⧸ ((AddMonoidHom.range (norm p σ)).addSubgroupOf (fixedSubgroup σ))

/-- `H⁻¹(G,A) = {}_{N_G}A / I_G A`, as a genuine quotient group, where
`I_G A = (σ − 1)A`. (Under `σ ^ p = 1` one has `(σ−1)A ⊆ ker N_G`.) -/
noncomputable abbrev Hneg1 : Type _ :=
  ↥(normKernel p σ) ⧸ ((AddMonoidHom.range (σ - 1)).addSubgroupOf (normKernel p σ))

/-- (7.2): the Herbrand quotient `h(G,A)` is **defined**, i.e. both orders
`#H⁰(G,A)` and `#H⁻¹(G,A)` are finite. -/
def HerbrandDefined : Prop := Finite (H0 p σ) ∧ Finite (Hneg1 p σ)

/-- (7.2): the Herbrand quotient `h(G,A) = #H⁰(G,A) / #H⁻¹(G,A)`, as a rational
number (junk value if not defined). -/
noncomputable def herbrand : ℚ :=
  (Nat.card (H0 p σ) : ℚ) / (Nat.card (Hneg1 p σ) : ℚ)

end HerbrandMachinery

section Q0p

variable (p : ℕ)

/-- The subquotient `ker f / (im g ∩ ker f)` of exercise 1 (duplicated locally). -/
abbrev qModule {B : Type*} [AddCommGroup B] (f g : B →+ B) : Type _ :=
  ↥f.ker ⧸ (g.range.addSubgroupOf f.ker)

/-- Multiplication by `p` as an endomorphism of the abelian group `B` (the
endomorphism `p` in the notation `q_{0,p}`). -/
def pmul (B : Type*) [AddCommGroup B] : B →+ B where
  toFun b := p • b
  map_zero' := smul_zero p
  map_add' a b := smul_add p a b

/-- `q_{0,p}(B) = (ker 0 : im p)/(ker p : im 0) = (B : pB) / #B[p]`, the
quotient `q_{f,g}` of exercise 1 with first endomorphism `0` and second
endomorphism multiplication by `p`. -/
noncomputable def q0p (B : Type*) [AddCommGroup B] : ℚ :=
  (Nat.card (qModule (0 : B →+ B) (pmul p B)) : ℚ) /
    (Nat.card (qModule (pmul p B) (0 : B →+ B)) : ℚ)

/-- `q_{0,p}(B)` is defined: both `(B : pB)` and `#B[p]` are finite. -/
def Q0pDefined (B : Type*) [AddCommGroup B] : Prop :=
  Finite (qModule (0 : B →+ B) (pmul p B)) ∧
    Finite (qModule (pmul p B) (0 : B →+ B))

end Q0p

/-- **IV.§7, Exercise 3** (p. 315). "Let `G` be a cyclic group of prime order
`p`, and let `A` be a `G`-module such that `q_{0,p}(A)` is defined. Show that
`h(G,A)^{p−1} = q_{0,p}(A^G)^p / q_{0,p}(A)`."

(The book's hint: use the exact sequence `0 → A^G → A → A^{σ−1} → 0`, and show
that `ℤ[G]/ℤN ≅ ℤ[ζ]` for `ζ` a primitive `p`-th root of unity, in which
`p = (σ−1)^{p−1}ε` for a unit `ε`.)

The `G`-module `A` is encoded by the generator's action `σ : AddMonoid.End A`
with `σ ^ p = 1`. Implicit in the displayed equation — and asserted here — is
that `h(G,A)` and `q_{0,p}(A^G)` are also defined. -/
theorem statement (p : ℕ) (hp : p.Prime)
    {A : Type*} [AddCommGroup A] (σ : AddMonoid.End A) (hσ : σ ^ p = 1)
    (hqA : Q0pDefined p A) :
    HerbrandDefined p σ ∧
    Q0pDefined p ↥(fixedSubgroup σ) ∧
    herbrand p σ ^ (p - 1) = q0p p ↥(fixedSubgroup σ) ^ p / q0p p A := by
  sorry

end IV_7_ex3

end Sec7

end Neukirch_ANT_IV_7_Ex3
