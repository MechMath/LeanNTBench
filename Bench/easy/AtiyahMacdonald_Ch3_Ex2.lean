/- @problem
id:          NT-0073
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex2
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/AtiyahMacdonald_Ch3_Ex2.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/82
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch3_Ex2




/- ═══════════════ [AM 3.2] S = 1 + 𝔞: S⁻¹𝔞 ⊆ Jacobson radical of S⁻¹A; proof of (2.5) ═══════════════ -/

namespace AM_3_ex2

variable {A : Type*} [CommRing A]

/-- The multiplicatively closed set `S = 1 + 𝔞 = {1 + x : x ∈ 𝔞}` of A&M Ch 3, Ex 2. -/
def oneAdd (𝔞 : Ideal A) : Submonoid A where
  carrier := {s | ∃ x ∈ 𝔞, s = 1 + x}
  one_mem' := ⟨0, 𝔞.zero_mem, (add_zero 1).symm⟩
  mul_mem' := by
    rintro a b ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y + x * y,
      𝔞.add_mem (𝔞.add_mem hx hy) (Ideal.mul_mem_right y 𝔞 hx), by ring⟩

/-- **A&M Ch 3, Ex 2 (first part).** "Let `𝔞` be an ideal of a ring `A`, and let
`S = 1 + 𝔞`.  Show that `S⁻¹𝔞` is contained in the Jacobson radical of `S⁻¹A`."

`S⁻¹𝔞` is the extension of `𝔞` in `S⁻¹A`, i.e. `𝔞.map (algebraMap A (Localization S))`;
the Jacobson radical of the ring `S⁻¹A` is `(⊥).jacobson`. -/
theorem statement_a (𝔞 : Ideal A) :
    𝔞.map (algebraMap A (Localization (oneAdd 𝔞))) ≤
      (⊥ : Ideal (Localization (oneAdd 𝔞))).jacobson := by
  sorry

/-- **A&M Ch 3, Ex 2 (second part).** "Use this result and Nakayama's lemma to give a
proof of (2.5) which does not depend on determinants."  Corollary (2.5) states: "let `M`
be a finitely generated `A`-module and let `𝔞` be an ideal of `A` such that `𝔞M = M`;
then there exists `x ≡ 1 (mod 𝔞)` such that `xM = 0`." -/
theorem statement_b {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (𝔞 : Ideal A) (h : (𝔞 • ⊤ : Submodule A M) = ⊤) :
    ∃ x : A, x - 1 ∈ 𝔞 ∧ ∀ m : M, x • m = 0 := by
  sorry

end AM_3_ex2

end AtiyahMacdonald_Ch3_Ex2
