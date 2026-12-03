import Mathlib

/- ═══════════════ [AM 2.10] 𝔞 ⊆ Jacobson radical, M/𝔞M → N/𝔞N onto ⇒ u onto ═══════════════ -/

namespace AM_2_ex10

/-- **A&M Ch 2, Ex 10.** "Let `A` be a ring, `𝔞` an ideal contained in the Jacobson
radical of `A`; let `M` be an `A`-module and `N` a finitely generated `A`-module, and let
`u : M → N` be a homomorphism.  If the induced homomorphism `M/𝔞M → N/𝔞N` is surjective,
then `u` is surjective."

The Jacobson radical of `A` is `(⊥ : Ideal A).jacobson`; the submodule `𝔞M` is
`𝔞 • (⊤ : Submodule A M)`, and the induced homomorphism is `Submodule.mapQ`. -/
theorem statement {A : Type*} [CommRing A] (𝔞 : Ideal A)
    (h𝔞 : 𝔞 ≤ (⊥ : Ideal A).jacobson)
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module.Finite A N] (u : M →ₗ[A] N)
    (hu : Function.Surjective
      (Submodule.mapQ (𝔞 • (⊤ : Submodule A M)) (𝔞 • (⊤ : Submodule A N)) u
        (Submodule.map_le_iff_le_comap.mp
          (by rw [Submodule.map_smul'']; exact Submodule.smul_mono le_rfl le_top)))) :
    Function.Surjective u := by
  classical
  let J : Submodule A N := 𝔞 • (⊤ : Submodule A N)
  have htop : (⊤ : Submodule A N).FG := Module.Finite.fg_top
  have hcover : (⊤ : Submodule A N) ≤ LinearMap.range u ⊔ J := by
    intro n hn
    obtain ⟨q, hq⟩ := hu (J.mkQ n)
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← hm, Submodule.mapQ_apply] at hq
    have hr : n - u m ∈ J := (Submodule.Quotient.eq J).mp hq.symm
    rw [Submodule.mem_sup]
    exact ⟨u m, LinearMap.mem_range_self u m, n - u m, hr, by abel⟩
  have hrange : (⊤ : Submodule A N) ≤ LinearMap.range u :=
    Submodule.le_of_le_smul_of_le_jacobson_bot htop h𝔞 hcover
  intro n
  obtain ⟨m, hm⟩ := LinearMap.mem_range.mp (hrange (Submodule.mem_top))
  exact ⟨m, hm⟩

end AM_2_ex10
