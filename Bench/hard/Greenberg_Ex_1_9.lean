/- @problem
id:          NT-0222
book:        Greenberg
source:      Greenberg, Iwasawa Theory for Elliptic Curves, Exercise 1.9
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Greenberg_Ex_1_9.lean
status:      in-review
targets:     ex_1_9
interface:   conditional
issue:       https://github.com/EonMath/LeanNTBench/issues/232
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Greenberg_Ex_1_9


set_option autoImplicit false

namespace Greenberg.IwasawaBenchmark

open scoped Classical TensorProduct WeierstrassCurve.Affine

/-- NOTE: `IsZpExtension p F K` asserts that `K/F` is a `ℤ_p`-extension: `K/F`
is Galois and `Gal(K/F)` is (topologically) isomorphic, as an additive/profinite
group, to `ℤ_p`.  `Mathlib` has the multiplicative `≃*`/`≃ₜ*` machinery but no
packaged "is a `ℤ_p`-extension"; we record that `K/F` is Galois together with
the group isomorphism `(K ≃ₐ[F] K) ≃* Multiplicative ℤ_[p]`.  The layer
filtration `F_n` (cyclic of degree `p^n`, increasing, with union `K`) is
supplied separately as explicit hypotheses of `ex_1_9`. -/
structure IsZpExtension (p : ℕ) [Fact p.Prime] (F K : Type*) [Field F] [Field K]
    [Algebra F K] : Prop where
  galois : IsGalois F K
  /-- `Gal(K/F) ≅ ℤ_p` as topological groups (here: as abstract groups via the
  multiplicative encoding `Multiplicative ℤ_[p]`). -/
  galZp : Nonempty ((K ≃ₐ[F] K) ≃* Multiplicative ℤ_[p])

section Greenberg_1_9

/-- **Exercise 1.9.** Let `F_∞` be any `ℤ_p`-extension of a number field `F` with
`n`-th layer `Fₙ` (so `Gal(Fₙ/F)` is cyclic of order `p^n`).  Prove the
congruence `rank_ℤ(E(Fₙ)) ≡ rank_ℤ(E(F_{n-1})) (mod φ(p^n))`.

Following the source (which takes `F` a number field and only refers to `E(Fₙ)`),
`E` is taken over `F` directly (`E : WeierstrassCurve F` with `[E.IsElliptic]`).

The layer filtration `layer n = F_n` is pinned by explicit readable
hypotheses: each `F_n/F` is Galois
(`hgalois`), `Gal(F_n/F)` is cyclic of order `p^n` (`hcyclic`, via the
multiplicative encoding `≃* Multiplicative (ZMod (p^n))`, matching
`IsZpExtension.galZp`), the layers are increasing (`hmono`) and exhaust `F_∞`
(`hexhaust : ⨆ n, layer n = ⊤`). -/
theorem ex_1_9 (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Algebra ℚ F] [NumberField F]
    (E : WeierstrassCurve F) [E.IsElliptic]
    (Finf : Type) [Field Finf] [Algebra F Finf]
    (hZp : IsZpExtension p F Finf)
    (layer : ℕ → IntermediateField F Finf)
    (hgalois : ∀ n, IsGalois F (layer n))
    (hcyclic : ∀ n, Nonempty ((layer n ≃ₐ[F] layer n) ≃* Multiplicative (ZMod (p ^ n))))
    (hmono : Monotone layer)
    (hexhaust : ⨆ n, layer n = ⊤)
    (n : ℕ) (hn : 1 ≤ n) :
    (Module.finrank ℤ (E⟮layer n⟯) : ZMod (Nat.totient (p ^ n)))
      = (Module.finrank ℤ (E⟮layer (n - 1)⟯) : ZMod (Nat.totient (p ^ n))) := by
  sorry

end Greenberg_1_9

end Greenberg.IwasawaBenchmark

end Greenberg_Ex_1_9
