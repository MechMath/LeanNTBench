/- @problem
id:          NT-0368
book:        Neukirch_VII
source:      Neukirch, Algebraic Number Theory, Ch. VII, 1.Ex5
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_VII_1_Ex5.lean
status:      in-review
targets:     exercise_1_5
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/377
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_VII_1_Ex5




namespace Neukirch.Chapter7.Section1

open scoped Classical Real Complex BigOperators
open Complex MeasureTheory

/-- The automorphy factor `j(γ, z) = (c/d)·ε_d⁻¹·(cz + d)^{1/2}` for
`γ = (a b; c d) ∈ Γ₀(4)`, used in Exercise 5.  Here `(c/d)` is the (generalized)
Legendre symbol — `−(c/|d|)` if `c < 0, d < 0`, else `(c/|d|)` — and
`ε_d = 1` if `d ≡ 1 mod 4`, `ε_d = i` if `d ≡ 3 mod 4`.  We package the magnitude
`(cz + d)^{1/2}` together with the sign/unit data as an explicit complex factor;
`legendreFactor` holds the discrete `(c/d)·ε_d⁻¹` part. -/
noncomputable def def_exercise_5_legendreFactor (c d : ℤ) : ℂ :=
  (if c < 0 ∧ d < 0 then -1 else 1) *
    ((jacobiSym c d.natAbs : ℂ)) *
    (if d % 4 = 1 then 1 else (Complex.I)⁻¹)

/-- The full weight-`1/2` automorphy factor `j(γ,z) = (c/d)·ε_d⁻¹·(cz+d)^{1/2}`. -/
noncomputable def def_exercise_5_automorphy (c d : ℤ) (z : ℂ) : ℂ :=
  def_exercise_5_legendreFactor c d * ((c : ℂ) * z + d) ^ (1 / 2 : ℂ)

/-- Exercise 5.  Let `ϑ(z) = θ(2z) = ∑_{n∈ℤ} e^{2π i n² z}`.  Then for every
matrix `γ = (a b; c d) ∈ Γ₀(4) = {(a b; c d) ∈ SL₂(ℤ) | c ≡ 0 mod 4}` one has the
transformation `ϑ((az + b)/(cz + d)) = j(γ,z)·ϑ(z)` for `z ∈ ℍ`, with the
automorphy factor `j(γ,z)` above; i.e. `ϑ` is a modular form of weight `1/2` for
`Γ₀(4)`.  We state the transformation law with `γ ∈ SL₂(ℤ)` and the congruence
`4 ∣ c` as an explicit hypothesis. -/
theorem exercise_1_5
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hc : (4 : ℤ) ∣ γ.1 1 0)
    (z : UpperHalfPlane) :
    jacobiTheta (2 * (↑(γ • z) : ℂ)) =
      def_exercise_5_automorphy (γ.1 1 0) (γ.1 1 1) (z : ℂ) * jacobiTheta (2 * (z : ℂ)) := by
  sorry

end Neukirch.Chapter7.Section1

end Neukirch_ANT_VII_1_Ex5
