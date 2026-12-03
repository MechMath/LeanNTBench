/- @problem
id:          NT-0147
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Lem.8.2.8
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/BrinonConrad_Lem_8_2_8.lean
status:      staging
targets:     lem_8_2_8
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/157
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace PAdicHodge.Section08

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

universe u

open scoped TensorProduct

/-! ### Isocrystals and the Newton number -/

/-- An **isocrystal** over `K₀ = W(k)[1/p]` (object of `Mod^φ_{K₀}`): a finite-dimensional
`K₀`-vector space `D` with a *bijective* `σ`-semilinear Frobenius `φ`. By Exercise 7.4.10
injectivity already forces bijectivity, but we record the bijectivity hypothesis. -/
structure Isocrystal (K0 : Type*) [Field K0] (σ : K0 ≃+* K0) where
  /-- underlying vector space -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module K0 carrier]
  [finite : Module.Finite K0 carrier]
  /-- the `σ`-semilinear Frobenius -/
  φ : carrier →ₛₗ[(σ : K0 →+* K0)] carrier
  /-- `φ` is bijective -/
  bij : Function.Bijective φ

attribute [instance] Isocrystal.addCommGroup Isocrystal.module Isocrystal.finite

/-- [def:8.2.5] A **`(φ, N)`-module** over `K₀`: an isocrystal `D` over `K₀` together with a
`K₀`-*linear* endomorphism `N : D → D` (the monodromy operator) satisfying the literal
commutation `N ∘ φ = p · (φ ∘ N)`, i.e. `N (φ d) = p • φ (N d)` for all `d`. (Here `p` is
the residue characteristic, supplied as a scalar `p : K₀`.) Nilpotence of `N` is *not*
assumed; it is deduced in Lemma 8.2.8. -/
structure PhiNModule (K0 : Type*) [Field K0] (σ : K0 ≃+* K0) (p : K0) where
  /-- underlying isocrystal -/
  iso : Isocrystal.{u, _} K0 σ
  /-- the `K₀`-linear monodromy operator -/
  N : iso.carrier →ₗ[K0] iso.carrier
  /-- the commutation `N φ = p φ N` -/
  comm : ∀ d : iso.carrier, N (iso.φ d) = p • iso.φ (N d)

section BrinonConrad_8_2_8

/-- [lem:8.2.8] For any `(φ, N)`-module `D` over `K₀`, the monodromy operator `N_D` is
**nilpotent**; in particular, if `dim D = 1` then `N_D = 0`. The proof goes through the
isoclinic (slope) decomposition `D = ⊕_{α} D(α)` of Lemma 8.1.11 together with the shift
`N(D(α)) ⊆ D(α-1)` of Example 8.2.7; we carry exactly this decomposition data — a finite
slope set `S`, independent spanning φ-pieces `Dα`, and the `N`-shift — and DERIVE the
nilpotence. (Repaired: the previous version carried no decomposition; over an arbitrary
abstract `(φ,N)`-parameterization with e.g. `p`-multiplication trivial, `N = id` satisfies
the commutation and the statement was false.) -/
theorem lem_8_2_8 {K0 : Type*} [Field K0] (σ : K0 ≃+* K0) (p : K0)
    (D : PhiNModule K0 σ p)
    -- the isoclinic decomposition of Lemma 8.1.11, with the shift of Example 8.2.7:
    (S : Finset ℚ) (Dα : ℚ → Submodule K0 D.iso.carrier)
    (hspan : (⨆ α ∈ S, Dα α) = ⊤)
    (hindep : iSupIndep Dα)
    (hshift : ∀ α : ℚ, Submodule.map D.N (Dα α) ≤ Dα (α - 1))
    (hsupp : ∀ α : ℚ, α ∉ S → Dα α = ⊥) :
    IsNilpotent D.N ∧ (Module.finrank K0 D.iso.carrier = 1 → D.N = 0) := by
  classical
  have hnil : IsNilpotent D.N := by
    by_cases hS : S.Nonempty
    · let lo : ℚ := S.min' hS
      let hi : ℚ := S.max' hS
      obtain ⟨k, hk⟩ := exists_nat_gt (hi - lo)
      let m := k + 1
      refine ⟨m, ?_⟩
      have hbelow : ∀ α ∈ S, α - (m : ℚ) < lo := by
        intro α hα
        have hle : α ≤ hi := Finset.le_max' S α hα
        have hm : hi - lo < (m : ℚ) := by
          dsimp [m]
          exact lt_trans hk (by exact_mod_cast Nat.lt_succ_self k)
        linarith
      have hiter : ∀ (n : ℕ) (α : ℚ) (x : D.iso.carrier), x ∈ Dα α →
          ((⇑D.N)^[n]) x ∈ Dα (α - (n : ℚ)) := by
        intro n
        induction n with
        | zero => intro α x hx; simpa using hx
        | succ n ih =>
            intro α x hx
            rw [Function.iterate_succ_apply']
            have hmem := ih α x hx
            have hstep := hshift (α - (n : ℚ))
            have hmem' : D.N (((⇑D.N)^[n]) x) ∈
                Dα (α - (n : ℚ) - 1) :=
              hstep ⟨((⇑D.N)^[n]) x, hmem, rfl⟩
            have heq : α - (↑n : ℚ) - 1 = α - ↑(n + 1) := by push_cast; ring
            rw [heq] at hmem'
            exact hmem'
      have hzero : ∀ α ∈ S, ∀ x ∈ Dα α, ((⇑D.N)^[m]) x = 0 := by
        intro α hα x hx
        have hmem := hiter m α x hx
        have hout : α - (m : ℚ) ∉ S := by
          intro hh
          have hmin : lo ≤ α - (m : ℚ) := Finset.min'_le S _ hh
          exact (not_le_of_gt (hbelow α hα)) hmin
        rw [hsupp _ hout] at hmem
        rw [Submodule.mem_bot] at hmem
        exact hmem
      have hker : ⨆ α ∈ S, Dα α ≤ LinearMap.ker (D.N ^ m) := by
        refine iSup_le fun α => iSup_le fun hα => ?_
        intro x hx
        rw [LinearMap.mem_ker]
        have hp : ∀ n : ℕ, ∀ y : D.iso.carrier, (D.N ^ n) y = ((⇑D.N)^[n]) y := by
          intro n
          induction n with
          | zero => intro y; simp
          | succ n ih =>
              intro y
              rw [pow_succ, Function.iterate_succ_apply']
              change (D.N ^ n) (D.N y) = D.N (((⇑D.N)^[n]) y)
              rw [ih]
              calc
                ((⇑D.N)^[n]) (D.N y) = ((⇑D.N)^[n + 1]) y := by
                  rw [Function.iterate_succ_apply]
                _ = D.N (((⇑D.N)^[n]) y) := by
                  rw [Function.iterate_succ_apply']
        rw [hp m x]
        exact hzero α hα x hx
      have htop : ⨆ α ∈ S, Dα α = ⊤ := hspan
      have : LinearMap.ker (D.N ^ m) = ⊤ := top_unique (htop ▸ hker)
      exact LinearMap.ker_eq_top.mp this
    · have htop : (⊥ : Submodule K0 D.iso.carrier) = ⊤ := by
        simpa [Finset.not_nonempty_iff_eq_empty.mp hS] using hspan
      haveI : Subsingleton D.iso.carrier := by
        refine ⟨fun x y => ?_⟩
        have hx : x - y ∈ (⊥ : Submodule K0 D.iso.carrier) := by rw [htop]; exact Submodule.mem_top
        exact sub_eq_zero.mp (by simpa using hx)
      exact ⟨1, LinearMap.ext fun x => by exact Subsingleton.elim _ _⟩
  refine ⟨hnil, ?_⟩
  intro hdim
  obtain ⟨m, hm⟩ := hnil
  obtain ⟨c, hc, hcu⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hdim D.N
  have hpow : ∀ n : ℕ, (D.N ^ n) = (c ^ n) • LinearMap.id := by
    intro n
    induction n with
    | zero => ext x; simp
    | succ n ih =>
        rw [pow_succ, ih, hc]
        ext x
        simp [pow_succ, smul_smul, mul_comm]
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hdim
  let x : D.iso.carrier := e (1 : K0)
  have hxn : x ≠ 0 := by
    intro hx
    have h1 : (1 : K0) = 0 := e.injective (by simpa [x, hx])
    exact one_ne_zero h1
  have hcpow : c ^ m = 0 := by
    have hzero := congrArg (fun f : D.iso.carrier →ₗ[K0] D.iso.carrier => f x) hm
    rw [hpow m] at hzero
    rcases smul_eq_zero.mp hzero with hz | hz
    · exact hz
    · exact (hxn hz).elim
  have hc0 : c = 0 := eq_zero_of_pow_eq_zero hcpow
  rw [hc, hc0]
  simp

end BrinonConrad_8_2_8

end PAdicHodge.Section08
