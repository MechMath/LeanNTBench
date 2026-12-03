/- @problem
id:          NT-0408
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, P239.lemma.6.21
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_P239_lemma_6_21.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/408
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_P239_lemma_6_21



/- ═══════════════ P239, Lemma 6.21 — the centralizer of a nowhere-scalar matrix in GL₂(ℤ/nℤ) is abelian ═══════════════ -/

namespace P239_lemma_6_21

/-- **Silverman–Tate, Lemma 6.21.** Let `A ∈ GL₂(ℤ/nℤ)` be a matrix that is not a scalar matrix
modulo `ℓ` for every prime `ℓ` dividing `n`. Then `{B ∈ GL₂(ℤ/nℤ) : AB = BA}` is an abelian
subgroup of `GL₂(ℤ/nℤ)`: the matrices that commute with `A` also commute with each other.

FIDELITY: "not a scalar matrix modulo `ℓ`" is encoded by reducing the entries of `A` along
`ZMod.castHom : ZMod n →+* ZMod ℓ` (for `ℓ ∣ n`) and requiring the reduced matrix to differ from
every scalar matrix `c • 1`; the set `{B : AB = BA}` is `Subgroup.centralizer {A}` — a subgroup
of `GL₂(ℤ/nℤ)` by construction — and "abelian" is the asserted commutativity of its elements. -/
theorem statement (n : ℕ) (hn : 1 ≤ n) (A : GL (Fin 2) (ZMod n))
    (hA : ∀ (ℓ : ℕ), ℓ.Prime → ∀ hdvd : ℓ ∣ n,
      ¬∃ c : ZMod ℓ,
        (A : Matrix (Fin 2) (Fin 2) (ZMod n)).map (ZMod.castHom hdvd (ZMod ℓ)) =
          c • (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ))) :
    ∀ B₁ ∈ Subgroup.centralizer ({A} : Set (GL (Fin 2) (ZMod n))),
      ∀ B₂ ∈ Subgroup.centralizer ({A} : Set (GL (Fin 2) (ZMod n))),
        B₁ * B₂ = B₂ * B₁ := by
  sorry

end P239_lemma_6_21

end SilvermanTate_P239_lemma_6_21
