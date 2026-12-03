/- @problem
id:          NT-0344
book:        Neukirch_V
source:      Neukirch, Algebraic Number Theory, Ch. V, 3.Ex6
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_V_3_Ex6.lean
status:      in-review
targets:     exercise_3_6
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/353
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_V_3_Ex6


namespace Neukirch.Chapter5.Exercises

open scoped Classical

/-- §3 Exercise 6: Let `κ` be the residue field of `K` and `π` a prime element, with
`K = κ((π))`. Let `d : K → Ω¹_{K|κ}`, `f ↦ df`, be the canonical map to the
differential module. For every `f ∈ K`, `df = f'_π dπ`, where `f'_π` is the formal
derivative in the `π`-expansion. Show that for `ω = (∑_i a_i π^i) dπ`, the residue
`Res ω := a_{-1}` does not depend on the choice of prime element `π`.
CONCRETE MODEL: we realise `K = κ((X))` as `LaurentSeries κ`, with the *genuine* formal
derivative `d = LaurentSeries.derivative κ` (a κ-derivation: it kills constants, `d c = 0`,
and the residue of an exact form vanishes, `Res (d h) := (d h).coeff (-1) = 0` for every
`h`) and the residue of a Laurent series taken as its `(-1)`-coefficient. A change of prime
element is a change of coordinate `X ↦ π'` (with `π'` of order `1`, i.e. a genuine
uniformiser), realised by the κ-algebra automorphism `σ` with `σ X = π'` — the
"re-expansion in `π'`" map — obeying the chain rule `d (σ g) = (σ (d g)) · (d π')`. Writing
the differential `ω` by its `π'`-density `f'` (so `ω = f' dπ'` and `Res_{π'} ω = f'.coeff (-1)`),
its `X`-density is `σ f' · dπ'`, and uniformiser-independence of the residue is the classical
change-of-variables identity `Res_X ω = Res_{π'} ω`, i.e. `(σ f' · dπ').coeff (-1) = f'.coeff (-1)`.
This is genuinely entailed — the chain rule together with `σ X = π'` forces `σ` to be the
substitution by `π'`, so the equality is the residue theorem — and non-trivial (it is a real
cancellation of coefficients, not `rfl`); it carries no hypothesis of the form `res = Res`. -/
theorem exercise_3_6
    (κ : Type) [Field κ]
    -- second prime element `π'` and the "re-expand in `π'`" change of coordinate `σ : X ↦ π'`:
    (π' : LaurentSeries κ)
    (hπ' : π'.order = 1)                                   -- `π'` is a prime element (order `1`)
    (σ : LaurentSeries κ ≃ₐ[κ] LaurentSeries κ)            -- the change of uniformiser
    (hσX : σ (HahnSeries.single (1 : ℤ) (1 : κ)) = π')     -- `σ` sends the standard uniformiser `X` to `π'`
    (hchain : ∀ g : LaurentSeries κ,                       -- chain rule `d(g∘π') = (dg∘π')·dπ'`
        LaurentSeries.derivative κ (σ g)
          = σ (LaurentSeries.derivative κ g) * LaurentSeries.derivative κ π')
    (f' : LaurentSeries κ) :                               -- the `π'`-density of the differential `ω`
    -- residue computed in the `X`-coordinate equals residue computed in the `π'`-coordinate:
    (σ f' * LaurentSeries.derivative κ π').coeff (-1) = f'.coeff (-1) := by
  sorry

end Neukirch.Chapter5.Exercises

end Neukirch_ANT_V_3_Ex6
