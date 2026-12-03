/- @problem
id:          NT-0206
book:        Greenberg
source:      Greenberg, Iwasawa Theory for Elliptic Curves, Exercise 1.14
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Greenberg_Ex_1_14.lean
status:      in-review
targets:     ex_1_14
interface:   conditional
issue:       https://github.com/EonMath/LeanNTBench/issues/216
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Greenberg_Ex_1_14


set_option autoImplicit false

namespace Greenberg.IwasawaBenchmark

open scoped Classical TensorProduct WeierstrassCurve.Affine Pointwise

/-- NOTE: `IsZpExtension p F K` asserts that `K/F` is a `ℤ_p`-extension: `K/F`
is Galois and `Gal(K/F)` is (topologically) isomorphic, as an additive/profinite
group, to `ℤ_p`.  `Mathlib` has the multiplicative `≃*`/`≃ₜ*` machinery but no
packaged "is a `ℤ_p`-extension"; we record that `K/F` is Galois together with
the group isomorphism `(K ≃ₐ[F] K) ≃* Multiplicative ℤ_[p]`. -/
structure IsZpExtension (p : ℕ) [Fact p.Prime] (F K : Type*) [Field F] [Field K]
    [Algebra F K] : Prop where
  galois : IsGalois F K
  /-- `Gal(K/F) ≅ ℤ_p` as topological groups (here: as abstract groups via the
  multiplicative encoding `Multiplicative ℤ_[p]`). -/
  galZp : Nonempty ((K ≃ₐ[F] K) ≃* Multiplicative ℤ_[p])

section Greenberg_1_14

/-- **Exercise 1.14.** Let `F_∞/F` be a `ℤ_p`-extension and `λ` a prime of `F`
with `λ ∤ p`.  Then `λ` is unramified in `F_∞/F`: every inertia subgroup of
`Gal(F_∞/F)` above `λ` is trivial.

Formalized with genuine objects.  A prime of `F_∞` above `λ` is a valuation
subring `A` of `F_∞` whose residue field has characteristic `ℓ`, where `ℓ` is
the rational prime under `λ`; the condition `λ ∤ p` is `ℓ ≠ p` (`hres` and
`hℓp`).  Its inertia subgroup is Mathlib's `ValuationSubring.inertiaSubgroup`:
the kernel of the action of the decomposition group (the stabilizer of `A` in
`Gal(F_∞/F)`) on the residue field of `A`, viewed inside `Gal(F_∞/F)` via
`Subgroup.map`; the hypothesis `hI` pins `I` to it.  The conclusion `I = ⊥`
says exactly that `λ` is unramified in `F_∞/F`.  (Book hint: for `λ` tamely
ramified in a finite abelian extension `L/F` the ramification index divides
`N(λ) - 1`, which is prime to `p` in the layers `F_n/F`, while a nontrivial
closed subgroup of `Gal(F_∞/F) ≅ ℤ_p` is infinite and torsion-free.) -/
theorem ex_1_14 (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra ℚ F]
    [NumberField F] (Finf : Type) [Field Finf] [Algebra F Finf]
    (hZp : IsZpExtension p F Finf)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (A : ValuationSubring Finf)
    (hres : ringChar (IsLocalRing.ResidueField A) = ℓ)
    (I : Subgroup (Finf ≃ₐ[F] Finf))
    (hI : I = (ValuationSubring.inertiaSubgroup F A).map
      (ValuationSubring.decompositionSubgroup F A).subtype) :
    I = ⊥ := by
  sorry

end Greenberg_1_14

end Greenberg.IwasawaBenchmark

end Greenberg_Ex_1_14
