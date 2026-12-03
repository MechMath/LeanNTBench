/- @problem
id:          NT-0126
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Lem.8.2.4
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Lem_8_2_4.lean
status:      in-review
targets:     lem_8_2_4
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/136
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Lem_8_2_4


namespace PAdicHodge.Section08

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

universe u

open scoped TensorProduct

section BrinonConrad_8_2_4

/-- [lem:8.2.4] **Grothendieck's monodromy theorem (unipotence of tame inertia).** For a
continuous `ℓ`-adic representation of `G_K` (`ℓ ≠ p`, residue field of size `q`), after
restriction to a sufficiently ramified `K'/K` the pro-`ℓ` part of tame inertia acts
unipotently, hence is the exponential of a single *nilpotent* monodromy operator `N`
(`act t = ∑_k (t^k/k!) N^k`, a finite sum since `N^k = 0` for `k > dim W`); a *geometric*
`q`-Frobenius `φ` acts by the conjugation formula (8.2.2): `φ ∘ act (q·t) = act t ∘ φ`. The
lemma's structural conclusion is the commutation `N φ = q · φ N`.

The unipotent exponential shape (`hN`, `hact_exp`) IS Grothendieck's theorem — the deep
arithmetic input (it needs the ℓ-adic continuity of the representation and a sufficiently
ramified `K'`, neither expressible in Mathlib v4.29.1), so it is carried as hypothesis data;
the commutation `N φ = q · φ N` is then a genuine, non-vacuous consequence of the (8.2.2)
conjugation `hconj822` (derived, not re-asserted). (Repaired twice: an earlier version
hypothesized AND re-asserted the exp shape — vacuous; a subsequent version tried to *derive*
the exp shape from `act` being merely an additive one-parameter group — that is FALSE, since
over a field with a wild additive self-map `λ` one can take `act t = 1 + λ(t)·M`
(`M` nilpotent, `M² = 0`), satisfying the group law and the (8.2.2) conjugation for a
suitable `φ` yet not any exponential `exp(t·N)`. Carrying unipotence as input and concluding
the commutation is the faithful, non-vacuous, non-refutable formulation.) -/
theorem lem_8_2_4 {ℚℓ : Type*} [Field ℚℓ] [CharZero ℚℓ]
    (W : Type*) [AddCommGroup W] [Module ℚℓ W] [Module.Finite ℚℓ W]
    (q : ℚℓ)
    -- `q` is the size of the residue field, in particular not a root of unity:
    (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    -- Grothendieck unipotence: a nilpotent monodromy operator `N` whose exponential is the
    -- tame-inertia one-parameter group `act`:
    (N : W →ₗ[ℚℓ] W) (hN : IsNilpotent N)
    (act : ℚℓ → (W ≃ₗ[ℚℓ] W))
    (hact_exp : ∀ (t : ℚℓ) (x : W),
        act t x = ∑ k ∈ Finset.range (Module.finrank ℚℓ W + 1),
          ((t ^ k / (k.factorial : ℚℓ)) • (N ^ k)) x)
    -- a `q`-Frobenius acting on `W`:
    (φ : W ≃ₗ[ℚℓ] W)
    -- the conjugation relation (8.2.2) for the *geometric* Frobenius:
    (hconj822 : ∀ (t : ℚℓ) (x : W), φ (act (q * t) x) = act t (φ x)) :
    -- the monodromy commutation relation `N φ = q · φ N`:
    (∀ x : W, N (φ x) = q • φ (N x)) := by
  sorry

end BrinonConrad_8_2_4

end PAdicHodge.Section08

end BrinonConrad_Lem_8_2_4
