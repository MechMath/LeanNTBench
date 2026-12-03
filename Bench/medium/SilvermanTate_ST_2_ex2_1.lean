/- @problem
id:          NT-0414
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, ST.2.ex2.1
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_ST_2_ex2_1.lean
status:      in-review
targets:     statement_a, statement_b, statement_b'
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/414
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_ST_2_ex2_1



/- ═══════════════ [P58] Ex 2.1(a,b,b′) — A_m = {P : mP = O}; #A = M^d and #A_m = m^d for all m ∣ M ⟹ A ≅ (ℤ/M)^d ═══════════════ -/

namespace ST_2_ex2_1

/-- [P58] Ex 2.1(a): for an abelian group `A` and an integer `m ≥ 1`, the set
`A_m = {P ∈ A : mP = O}` of elements of order dividing `m` is a subgroup of `A`. -/
theorem statement_a (A : Type*) [AddCommGroup A] (m : ℕ) (hm : 1 ≤ m) :
    ∃ H : AddSubgroup A, ∀ P : A, P ∈ H ↔ m • P = 0 := by
  sorry

/-- [P58] Ex 2.1(b): suppose the abelian group `A` has order `M²` and that for
every integer `m` dividing `M` the subgroup `A_m` has order `m²`. Then `A` is the
direct product of two cyclic groups of order `M`.

FIDELITY: the source text says "of order m", an evident typo for `M` (the orders
must multiply to `#A = M²`). Finiteness of `A` ("`A` has order `M²`") is carried
by `[Finite A]` together with `Nat.card A = M ^ 2`. -/
theorem statement_b (A : Type*) [AddCommGroup A] [Finite A] (M : ℕ)
    (hA : Nat.card A = M ^ 2)
    (hAm : ∀ m : ℕ, m ∣ M → Nat.card {P : A // m • P = 0} = m ^ 2) :
    Nonempty (A ≃+ ZMod M × ZMod M) := by
  sorry

/-- [P58] Ex 2.1(b′): more generally, for any integer `d ≥ 2`, if `A` has order
`M^d` and `A_m` has order `m^d` for every `m` dividing `M`, then `A` is the direct
product of `d` cyclic groups of order `M`. -/
theorem statement_b' (A : Type*) [AddCommGroup A] [Finite A] (d : ℕ) (hd : 2 ≤ d)
    (M : ℕ) (hA : Nat.card A = M ^ d)
    (hAm : ∀ m : ℕ, m ∣ M → Nat.card {P : A // m • P = 0} = m ^ d) :
    Nonempty (A ≃+ (Fin d → ZMod M)) := by
  sorry

end ST_2_ex2_1

end SilvermanTate_ST_2_ex2_1
