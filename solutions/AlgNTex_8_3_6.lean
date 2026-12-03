/- @problem
id:          NT-9042
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 8.3.6
difficulty:  unrated
origin:      LeanANT@043bb01:LeanANT/AlgNTex_8_3_6.lean
status:      accepted
targets:     algNTex_8_3_6
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/48 https://github.com/ahhwuhu/LeanANT/pull/172
reviewed_by: @Multramate @ryfeng78
defects:
-/
import solutions.ProofSupport.FltRegular.ClassNumberTransport

namespace AlgNTex_8_3_6

open NumberField

/-- Let $p$ be an odd prime $> 3$ and suppose that it does not divide the class number of
$\mathbb{Q}(\zeta_p)$, where $\zeta_p$ denotes the primitive $p$-th root of unity.
Show that $x^p + y^p + z^p = 0$ is impossible for integers $x, y, z$ such that $p \nmid xyz$. -/
theorem algNTex_8_3_6 (p : ℕ) [Fact p.Prime] (hp_gt3 : 3 < p) {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] (hp_classnum : ¬ p ∣ classNumber K) :
    ¬ ∃ (x y z : ℤ), (¬ (p : ℤ) ∣ x * y * z) ∧ (x ^ p + y ^ p + z ^ p = 0) := by
  rintro ⟨x, y, z, hprod, hsum⟩
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hprod' : ¬ (p : ℤ) ∣ x * y * (-z) := by
    simpa only [mul_neg, dvd_neg] using hprod
  have hcase := FltRegular.caseI
    (NT9042Bridge.regular_of_classNumber p hp_classnum) hprod'
  apply hcase
  rw [hodd.neg_pow]
  omega


end AlgNTex_8_3_6
