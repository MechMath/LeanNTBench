/- @problem
id:          NT-0416
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, ST.2.ex2.4b
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_ST_2_ex2_4b.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/416
upstream:
reviewed_by:
defects:
-/
import Mathlib


/- ═══════════════ [P59] Ex 2.4b — y² = x³ + 1 over 𝔽_p, p ≡ 2 (mod 3): M_p = p + 1 ═══════════════ -/

namespace ST_2_ex2_4b

/-- [P59] Ex 2.4b: let `C` be the cubic curve `y² = x³ + 1` and, for a prime `p`,
let `M_p` be the number of points of `C` with coordinates in the field `𝔽_p`,
including the point at infinity. For every prime `p > 2` with `p ≡ 2 (mod 3)`,
`M_p = p + 1`.

(`M_p` is encoded as the number of affine solutions `(x, y) ∈ 𝔽_p²` of
`y² = x³ + 1`, plus `1` for the point at infinity.) -/
theorem statement (p : ℕ) [Fact p.Prime] (hp2 : 2 < p) (hp3 : p % 3 = 2) :
    Nat.card {P : ZMod p × ZMod p // P.2 ^ 2 = P.1 ^ 3 + 1} + 1 = p + 1 := by
  let k := p / 3
  have hpdiv : p = 3 * k + 2 := by
    dsimp [k]
    have h := Nat.mod_add_div p 3
    omega
  let n := 2 * k + 1
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hexp : 3 * n = (p - 1) + (p - 1) + 1 := by
    dsimp [n]
    omega
  have hinv (a : ZMod p) : a ^ (3 * n) = a := by
    by_cases ha : a = 0
    · simp [ha, hn]
    · calc
        a ^ (3 * n) = a ^ ((p - 1) + (p - 1) + 1) := by rw [hexp]
        _ = (a ^ (p - 1)) * (a ^ (p - 1)) * a := by rw [pow_add, pow_add]; simp
        _ = a := by rw [ZMod.pow_card_sub_one_eq_one ha]; simp
  have hleft (a : ZMod p) : (a ^ 3) ^ n = a := by
    rw [← pow_mul]
    exact hinv a
  have hright (a : ZMod p) : (a ^ n) ^ 3 = a := by
    rw [← pow_mul, Nat.mul_comm n 3]
    exact hinv a
  let e : {P : ZMod p × ZMod p // P.2 ^ 2 = P.1 ^ 3 + 1} ≃ ZMod p :=
    { toFun := fun P => P.val.2
      invFun := fun y => ⟨⟨(y ^ 2 - 1) ^ n, y⟩, by
        have h := hright (y ^ 2 - 1)
        change y ^ 2 = ((y ^ 2 - 1) ^ n) ^ 3 + 1
        rw [h]
        ring⟩
      left_inv := by
        intro P
        apply Subtype.ext
        apply Prod.ext
        · have hc : P.val.2 ^ 2 - 1 = P.val.1 ^ 3 := by
            calc
              P.val.2 ^ 2 - 1 = (P.val.1 ^ 3 + 1) - 1 := by rw [P.property]
              _ = P.val.1 ^ 3 := by ring
          change (P.val.2 ^ 2 - 1) ^ n = P.val.1
          rw [hc]
          exact hleft P.val.1
        · rfl
      right_inv := by intro y; rfl }
  have hc : Nat.card {P : ZMod p × ZMod p // P.2 ^ 2 = P.1 ^ 3 + 1} = p := by
    calc
      Nat.card {P : ZMod p × ZMod p // P.2 ^ 2 = P.1 ^ 3 + 1} = Nat.card (ZMod p) := Nat.card_congr e
      _ = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
  omega

end ST_2_ex2_4b
