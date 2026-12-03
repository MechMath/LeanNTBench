/- @problem
id:          NT-0367
book:        Neukirch_VII
source:      Neukirch, Algebraic Number Theory, Ch. VII, 7.Ex4
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_VII_7_Ex4.lean
status:      in-review
targets:     exercise_7_4
interface:   Common.NumberField.IdealNumbers
issue:       https://github.com/EonMath/LeanNTBench/issues/376
upstream:
reviewed_by:
defects:
-/
import Common.NumberField.IdealNumbers

namespace Neukirch_ANT_VII_7_Ex4

open NumberField.IdealNumbers

/-- Neukirch VII.7, Exercise 4. A finite system of ideal-number congruences
with pairwise coprime integral moduli has a common solution when its individual
integral solutions can be chosen in the same similarity class.

Source check: printed page 493 uses the semigroup of ideal integers introduced
in Exercise 2. Coefficients and moduli are integral ideal numbers. Exercise 4
places equivalence of the individual
solutions in the hypothesis. It does not require all simultaneous solutions to
be equivalent. The NTbenchmark TeX summary misplaced that clause. -/
theorem exercise_7_4
    (K : Type*) [Field K] [NumberField K] {ι : Type*}
    (R : ClassRootChoice K ι) {n : ℕ}
    (m a b : Fin n → IdealNumber K R)
    (hmod : ∀ i, IsIntegral K R (m i))
    (ha : ∀ i, IsIntegral K R (a i))
    (hb : ∀ i, IsIntegral K R (b i))
    (hcop : ∀ i j, i ≠ j → Coprime K R (m i) (m j))
    (hsolv : ∃ x : Fin n → IdealNumber K R,
      (∀ i, IsIntegral K R (x i) ∧
        Congruent K R (m i) (a i * x i) (b i)) ∧
      (∀ i j, Similar K R (x i) (x j))) :
    ∃ x : IdealNumber K R,
      IsIntegral K R x ∧
      (∀ i, Congruent K R (m i) (a i * x) (b i)) := by
  sorry

end Neukirch_ANT_VII_7_Ex4
