import Mathlib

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
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  change algebraMap A (Localization (oneAdd 𝔞)) a ∈
    (⊥ : Ideal (Localization (oneAdd 𝔞))).jacobson
  rw [Ideal.mem_jacobson_bot]
  intro y
  obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq (oneAdd 𝔞) y
  obtain ⟨b, hb, hs⟩ := s.2
  have hnum : (s : A) + a * x ∈ oneAdd 𝔞 := by
    refine ⟨b + a * x, 𝔞.add_mem hb (𝔞.mul_mem_right x ha), ?_⟩
    rw [hs]
    ring
  have hnumunit : IsUnit (algebraMap A (Localization (oneAdd 𝔞)) ((s : A) + a * x)) :=
    IsLocalization.map_units (Localization (oneAdd 𝔞)) ⟨(s : A) + a * x, hnum⟩
  rcases hnumunit with ⟨u, hu⟩
  let uinv : Localization (oneAdd 𝔞) := ↑(u⁻¹)
  apply isUnit_iff_exists_inv.mpr
  refine ⟨algebraMap A (Localization (oneAdd 𝔞)) (s : A) * uinv, ?_⟩
  calc
    (algebraMap A (Localization (oneAdd 𝔞)) a * IsLocalization.mk' (Localization (oneAdd 𝔞)) x s + 1) *
        (algebraMap A (Localization (oneAdd 𝔞)) (s : A) *
          uinv)
        = (algebraMap A (Localization (oneAdd 𝔞)) (s : A) +
          algebraMap A (Localization (oneAdd 𝔞)) a *
            (IsLocalization.mk' (Localization (oneAdd 𝔞)) x s *
              algebraMap A (Localization (oneAdd 𝔞)) (s : A))) *
            uinv := by ring
    _ = (algebraMap A (Localization (oneAdd 𝔞)) (s : A) +
          algebraMap A (Localization (oneAdd 𝔞)) a * algebraMap A (Localization (oneAdd 𝔞)) x) *
            uinv := by
          rw [IsLocalization.mk'_spec]
    _ = algebraMap A (Localization (oneAdd 𝔞)) ((s : A) + a * x) * uinv := by
          rw [map_add, map_mul]
    _ = (u : Localization (oneAdd 𝔞)) * uinv := by rw [← hu]
    _ = 1 := u.val_inv

/-- **A&M Ch 3, Ex 2 (second part).** "Use this result and Nakayama's lemma to give a
proof of (2.5) which does not depend on determinants."  Corollary (2.5) states: "let `M`
be a finitely generated `A`-module and let `𝔞` be an ideal of `A` such that `𝔞M = M`;
then there exists `x ≡ 1 (mod 𝔞)` such that `xM = 0`." -/
theorem statement_b {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (𝔞 : Ideal A) (h : (𝔞 • ⊤ : Submodule A M) = ⊤) :
    ∃ x : A, x - 1 ∈ 𝔞 ∧ ∀ m : M, x • m = 0 := by
  obtain ⟨x, hx, hzero⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul 𝔞 ⊤
      Module.Finite.fg_top (le_of_eq h.symm)
  refine ⟨x, hx, ?_⟩
  intro m
  exact hzero m (Submodule.mem_top)

end AM_3_ex2
