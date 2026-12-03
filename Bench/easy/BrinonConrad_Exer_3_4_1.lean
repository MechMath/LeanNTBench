/- @problem
id:          NT-0108
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Exer.3.4.1
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/BrinonConrad_Exer_3_4_1.lean
status:      in-review
targets:     exer_3_4_1, exer_3_4_1_6
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/117
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Exer_3_4_1


namespace PAdicHodge.Section03

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped TensorProduct

/-- A `φ`-semilinear endomorphism of an `R`-module `M`, where `φ : R → R` is a ring
endomorphism: an additive map `T : M → M` with `T (c • m) = φ c • T m`. This is the
basic notion used throughout §3 (Definition 3.1.1 and the Cohen-ring analogues). -/
structure SemilinearEnd (R : Type*) [CommRing R] (φ : R →+* R)
    (M : Type*) [AddCommGroup M] [Module R M] where
  toFun : M → M
  map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul' : ∀ (c : R) (m : M), toFun (c • m) = φ c • toFun m

section pTorsion

variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]

/-- `φ_E : E → E`, the `p`-power Frobenius endomorphism `x ↦ x^p`. -/
noncomputable def frobE : E →+* E := frobenius E p

end pTorsion

section Exercises

section BrinonConrad_3_4_1

/-- [exer:3.4.1] (Twisted matrix transformation law.) Let `R` be a ring with an
endomorphism `φ : R → R`. For `R`-modules `M', M`, a `φ`-semilinear `T : M' → M`
satisfies `T (c • m') = φ c • T m'`; linearization gives `Hom^φ_R(M', M) ≃
Hom_R(φ^*(M'), M)`, and on free modules the associated matrix transforms under a change
of bases `P` by the twisted law `[T]_new = P · [T]_old · φ(P)⁻¹` (apply `φ` to entries).
In particular `det([T])` is well-defined only up to a factor `u/φ(u)` for `u ∈ R^×`
(so characteristic polynomial / trace / determinant are not invariant when `φ ≠ id`).
We state the well-definedness up to `u/φ(u)`: matrices `A`, `B` of a single
`φ`-semilinear endomorphism in two bases (`B = P · A · φ(P)⁻¹`) have determinants
differing by such a unit factor. -/
theorem exer_3_4_1
    (R : Type*) [CommRing R] (φ : R →+* R) (d : ℕ)
    (A B : Matrix (Fin d) (Fin d) R)
    (P : Matrix (Fin d) (Fin d) R) (hP : IsUnit P.det)
    (hrel : B = P * A * (P.map φ)⁻¹) :
    -- det is well-defined up to a factor `u / φ(u)`: there is a unit `u` with
    -- `φ(u) · det B = u · det A`.
    ∃ u : Rˣ, φ (u : R) * B.det = (u : R) * A.det := by
  sorry

/-- [exer:3.4.1(6)] For `E = k((u))` with `k` perfect of characteristic `p`, and
`(M, φ_M)` a `φ`-module of dimension `d` over `E`: (a) there is *always* a
`φ_M`-stable `k[[u]]`-lattice in `M` — a finitely generated `k[[u]]`-submodule,
stable under `φ_M`, spanning `M` over `E` (equivalently, a basis whose matrix for
`φ_M` lies in `Mat_d(k[[u]])`); and (b) assuming `φ_M ≠ 0`, there is also a
`k[[u]]`-lattice that is NOT `φ_M`-stable (the book: a basis whose matrix does not
lie in `Mat_d(k[[u]])`). Concretely `E := LaurentSeries k` with its standard
`PowerSeries k`-algebra structure; the `PowerSeries k`-module structure on `M` is
restriction of scalars, carried as an instance with `IsScalarTower`; the
`CharP (LaurentSeries k) p` instance is carried as a hypothesis. -/
theorem exer_3_4_1_6
    (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
    [CharP (LaurentSeries k) p]
    (M : Type*) [AddCommGroup M] [Module (LaurentSeries k) M]
    [Module.Finite (LaurentSeries k) M]
    [Module (PowerSeries k) M] [IsScalarTower (PowerSeries k) (LaurentSeries k) M]
    (φM : SemilinearEnd (LaurentSeries k) (frobE p (LaurentSeries k)) M) :
    (∃ L : Submodule (PowerSeries k) M, L.FG ∧ (∀ x ∈ L, φM.toFun x ∈ L) ∧
      Submodule.span (LaurentSeries k) (L : Set M) = ⊤) ∧
    ((∃ m : M, φM.toFun m ≠ 0) →
      ∃ L' : Submodule (PowerSeries k) M, L'.FG ∧
        Submodule.span (LaurentSeries k) (L' : Set M) = ⊤ ∧
        ¬ (∀ x ∈ L', φM.toFun x ∈ L')) := by
  sorry

end BrinonConrad_3_4_1

end Exercises

end PAdicHodge.Section03

end BrinonConrad_Exer_3_4_1
