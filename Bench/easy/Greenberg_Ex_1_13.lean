/- @problem
id:          NT-0205
book:        Greenberg
source:      Greenberg, Iwasawa Theory for Elliptic Curves, Exercise 1.13
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Greenberg_Ex_1_13.lean
status:      in-review
targets:     ex_1_13
interface:   conditional
issue:       https://github.com/EonMath/LeanNTBench/issues/215
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Greenberg_Ex_1_13


set_option autoImplicit false

namespace Greenberg.IwasawaBenchmark

open scoped Classical TensorProduct WeierstrassCurve.Affine

/-- NOTE: `IsZpExtension p F K` asserts that `K/F` is a `ℤ_p`-extension: `K/F`
is Galois and `Gal(K/F)` is (topologically) isomorphic, as an additive/profinite
group, to `ℤ_p`.  `Mathlib` has the multiplicative `≃*`/`≃ₜ*` machinery but no
packaged "is a `ℤ_p`-extension"; we record the group isomorphism
`(K ≃ₐ[F] K) ≃* Multiplicative ℤ_[p]` together with the layer filtration
`F_n` (cyclic of degree `p^n`, increasing, with union `K`). -/
structure IsZpExtension (p : ℕ) [Fact p.Prime] (F K : Type*) [Field F] [Field K]
    [Algebra F K] : Prop where
  galois : IsGalois F K
  /-- `Gal(K/F) ≅ ℤ_p` as topological groups (here: as abstract groups via the
  multiplicative encoding `Multiplicative ℤ_[p]`). -/
  galZp : Nonempty ((K ≃ₐ[F] K) ≃* Multiplicative ℤ_[p])

section Greenberg_1_13

/-- **Exercise 1.13.** Let `F_∞/F` be a `ℤ_p`-extension and `E` an elliptic curve
over `F`.  Prove that if `E(F)_{p-prim} = 0` then `E(F_∞)_{p-prim} = 0`.

The `p`-primary subgroup is `AddCommGroup.primaryComponent (E⟮·⟯) p` (the
subgroup of points of `p`-power additive order), so "`E(·)_{p-prim} = 0`" is
`AddCommGroup.primaryComponent (E⟮·⟯) p = ⊥`.  This is faithful to the
quantifier form `∀ P, (∃ n, p^n • P = 0) → P = 0`: membership in
`primaryComponent` is `∃ n, addOrderOf P = p^n`, which by
`exists_addOrderOf_eq_prime_pow_iff` is exactly `∃ n, p^n • P = 0`, and `= ⊥`
forces every such `P` to be `0` (`addOrderOf 0 = 1 = p^0`).  Following the source
("`E` is an elliptic curve defined over `F`"), `E` is taken over `F` directly. -/
theorem ex_1_13 (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Algebra ℚ F] [NumberField F]
    (E : WeierstrassCurve F) [E.IsElliptic]
    (Finf : Type) [Field Finf] [Algebra F Finf]
    (hZp : IsZpExtension p F Finf)
    (hF : AddCommGroup.primaryComponent (E⟮F⟯) p = ⊥) :
    AddCommGroup.primaryComponent (E⟮Finf⟯) p = ⊥ := by
  sorry

end Greenberg_1_13

end Greenberg.IwasawaBenchmark

end Greenberg_Ex_1_13
