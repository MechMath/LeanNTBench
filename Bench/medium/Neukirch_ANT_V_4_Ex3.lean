/- @problem
id:          NT-0346
book:        Neukirch_V
source:      Neukirch, Algebraic Number Theory, Ch. V, 4.Ex3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_V_4_Ex3.lean
status:      in-review
targets:     exercise_4_3
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/355
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_V_4_Ex3


namespace Neukirch.Chapter5.Exercises

open scoped Classical

/-- One–dimensional formal group law over `R`: a two–variable power series `F(X,Y)`
with `F(X,Y) ≡ X + Y (mod deg 2)`, zero constant term, and formal associativity. -/
structure FormalGroupLaw (R : Type*) [CommRing R] where
  /-- The series `F(X, Y)`. -/
  toPowerSeries : MvPowerSeries (Fin 2) R
  /-- Zero constant coefficient. -/
  zero_constantCoeff : MvPowerSeries.coeff (0 : Fin 2 →₀ ℕ) toPowerSeries = 0
  /-- Coefficient of `X` is `1`. -/
  lin_coeff_X : MvPowerSeries.coeff (Finsupp.single 0 1) toPowerSeries = 1
  /-- Coefficient of `Y` is `1`. -/
  lin_coeff_Y : MvPowerSeries.coeff (Finsupp.single 1 1) toPowerSeries = 1
  /-- Formal associativity `F(F(X,Y),Z) = F(X,F(Y,Z))`. -/
  assoc :
    (MvPowerSeries.subst
        ![MvPowerSeries.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1] toPowerSeries,
          MvPowerSeries.X 2] toPowerSeries : MvPowerSeries (Fin 3) R)
      = MvPowerSeries.subst
        ![MvPowerSeries.X 0,
          MvPowerSeries.subst ![MvPowerSeries.X 1, MvPowerSeries.X 2] toPowerSeries]
        toPowerSeries

/-- §4 Exercise 3: `log_{𝔾_m}(X) = ∑_{n=1}^∞ (-1)^{n+1} Xⁿ/n = log(1 + X)`, the
logarithm of the multiplicative formal group `𝔾_m(X,Y) = X + Y + XY`. We state the
coefficientwise identity: the `n`-th coefficient of `log_{𝔾_m}` is `(-1)^{n+1}/n`. -/
theorem exercise_4_3
    {R : Type*} [CommRing R] [Algebra ℚ R]
    (logGm : PowerSeries R)
    -- `logGm` is the logarithm of the multiplicative formal group `𝔾_m`:
    (Gm : FormalGroupLaw R)
    (hGm : Gm.toPowerSeries
      = MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1)
    (hlog : PowerSeries.subst Gm.toPowerSeries logGm
      = (PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) logGm)
        + (PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) logGm))
    (hnorm : PowerSeries.coeff 1 logGm = 1) :
    ∀ n : ℕ, 1 ≤ n →
      PowerSeries.coeff n logGm = (-1) ^ (n + 1) * (algebraMap ℚ R) (1 / n) := by
  sorry

end Neukirch.Chapter5.Exercises

end Neukirch_ANT_V_4_Ex3
