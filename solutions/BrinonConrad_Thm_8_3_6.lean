/- @problem
id:          NT-0157
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Thm.8.3.6
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/BrinonConrad_Thm_8_3_6.lean
status:      in-review
targets:     thm_8_3_6
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/167
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Thm_8_3_6


namespace PAdicHodge.Section08

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

universe u

open scoped TensorProduct

/-- A `Fil_F`-object: a finite-dimensional `F`-vector space `D` with a decreasing,
exhaustive, separated `ℤ`-indexed filtration by `F`-subspaces. (`Fil^i ⊇ Fil^{i+1}`;
`Fil^i = ⊤` for `i ≪ 0`; `Fil^i = ⊥` for `i ≫ 0`.) -/
structure FilVS (F : Type*) [Field F] where
  /-- underlying vector space -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module F carrier]
  [finite : Module.Finite F carrier]
  /-- the filtration `Fil^i` -/
  Fil : ℤ → Submodule F carrier
  /-- decreasing -/
  antitone : Antitone Fil
  /-- exhaustive: `Fil^i = ⊤` for small `i` -/
  exhaustive : ∃ a : ℤ, Fil a = ⊤
  /-- separated: `Fil^i = ⊥` for large `i` -/
  separated : ∃ b : ℤ, Fil b = ⊥

attribute [instance] FilVS.addCommGroup FilVS.module FilVS.finite

/-- The `i`-th graded piece `gr^i(D) = Fil^i(D) / Fil^{i+1}(D)`. -/
abbrev FilVS.gr {F : Type*} [Field F] (D : FilVS F) (i : ℤ) : Type _ :=
  (D.Fil i) ⧸ (Submodule.comap (D.Fil i).subtype (D.Fil (i + 1)))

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

/-- [def:8.2.5] A **filtered `(φ, N)`-module** over `K`: a `(φ, N)`-module `D` over `K₀`
whose scalar extension `D_K` carries a `Fil_K`-structure. -/
structure FilPhiNModule (K0 : Type*) [Field K0] (σ : K0 ≃+* K0) (p : K0)
    (K : Type*) [Field K] [Algebra K0 K] where
  /-- underlying `(φ, N)`-module -/
  phiN : PhiNModule.{u, _} K0 σ p
  /-- `Fil_K` structure on `D_K` -/
  filt : FilVS.{u, _} K
  /-- the filtered carrier *is* `D_K = K ⊗_{K₀} D` -/
  scalarExt : filt.carrier ≃ₗ[K] (K ⊗[K0] phiN.iso.carrier)

section TwoDim

variable {K0 : Type*} [Field K0] (σ : K0 ≃+* K0) (p : K0)
variable {K : Type*} [Field K] [Algebra K0 K]

section BrinonConrad_8_3_6

private lemma tensor_eq_one_tmul_of_surjective
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    {V : Type*} [AddCommGroup V] [Module F V]
    (hs : Function.Surjective (algebraMap F E)) (z : E ⊗[F] V) :
    ∃ v : V, z = (1 : E) ⊗ₜ[F] v := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul x v =>
      obtain ⟨c, rfl⟩ := hs x
      exact ⟨c • v, by rw [TensorProduct.tmul_smul]; congr 1; simp only [Algebra.smul_def]; rw [mul_one]⟩
  | add x y hx hy =>
      obtain ⟨v, rfl⟩ := hx
      obtain ⟨w, rfl⟩ := hy
      exact ⟨v + w, by simp [TensorProduct.tmul_add]⟩

private lemma proper_submodule_eq_span_of_finrank_two
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
    (hdim : Module.finrank F V = 2) (L : Submodule F V) (hL : L ≠ ⊤)
    {v : V} (hvL : v ∈ L) (hv0 : v ≠ 0) :
    L = Submodule.span F {v} := by
  apply le_antisymm
  · intro w hw
    by_contra hwspan
    have hli : LinearIndependent F ![v, w] := by
      rw [LinearIndependent.pair_iff' hv0]
      intro c hcw
      apply hwspan
      rw [← hcw]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
    have htop : Submodule.span F (Set.range ![v, w]) = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank (by simp [hdim])
    apply hL
    apply top_unique
    rw [← htop]
    apply Submodule.span_le.2
    rintro x ⟨i, rfl⟩
    fin_cases i
    · exact hvL
    · exact hw
  · exact Submodule.span_le.2 (by simpa using hvL)

/-- [thm:8.3.6] **Classification of 2-dimensional crystalline representations of
`G_{ℚ_p}`** with Hodge–Tate weights `{0, r}` (`r > 0`), not a direct sum of two
characters. Setting: `K = K₀ = ℚ_p` (`hQp`, `hσid`), `N = 0` (crystalline), valuation
`ordp` pinned by multiplicativity and `ordp p = 1`, characteristic polynomial
`f(X) = X² + aX + b` pinned to `φ` by Cayley–Hamilton (`hcp`), with `a` integral and
`ordp b = r` (the weak-admissibility endpoint equality `t_N = t_H = r`). The filtration is
pinned to jump exactly at `{0, r}` with `Fil¹ = ⋯ = Fil^r` a line; weak admissibility over
the full family of φ-stable lines is carried as `hwa_int`/`hwa_fil`; non-decomposability
says the filtration line is not (the `K`-extension of) a φ-eigenline. Conclusions: the
three matrix normal forms (irreducible/companion, distinct roots/eigenbasis with
`Fil`-line `span(e₁+e₂)`, repeated root/Jordan), `φ` non-scalar, and: the associated
Galois representation is reducible — i.e. `D` has a weakly admissible φ-stable line,
which by `t_H = 0 < r` means a unit-eigenvalue eigenline — iff `f` has a unit root.
(Repaired: removed the duplicate `ordp` binder, the unconditional irreducible-case matrix
hypotheses, and the free predicates; `a, b` are now pinned to `φ`.) -/
theorem thm_8_3_6
    (D : FilPhiNModule K0 σ p K)
    (hdim : Module.finrank K0 D.phiN.iso.carrier = 2)
    (hQp : Function.Bijective (algebraMap K0 K))           -- `K = K₀ = ℚ_p`
    (hσid : ∀ x : K0, σ x = x)                              -- Frobenius of `ℚ_p` is `id`
    (ordp : K0 → ℤ)
    (hord_mul : ∀ x y : K0, x ≠ 0 → y ≠ 0 → ordp (x * y) = ordp x + ordp y)
    (hord_p : ordp p = 1) (hp : p ≠ 0)
    (r : ℤ) (hr : 0 < r)
    (a b : K0) (hb0 : b ≠ 0) (hb : ordp b = r) (ha : a ≠ 0 → 0 ≤ ordp a)
    -- Cayley–Hamilton: `f(φ) = 0` for `f(X) = X² + aX + b`:
    (hcp : ∀ x : D.phiN.iso.carrier,
        D.phiN.iso.φ (D.phiN.iso.φ x) + a • D.phiN.iso.φ x + b • x = 0)
    -- crystalline:
    (hN : D.phiN.N = 0)
    -- filtration pinned: jumps exactly `{0, r}` with `Fil¹` a proper nonzero line:
    (hFil0 : D.filt.Fil 0 = ⊤) (hFilr : D.filt.Fil (r + 1) = ⊥)
    (hFilLine : ∀ j : ℤ, 1 ≤ j → j ≤ r → D.filt.Fil j = D.filt.Fil 1)
    (hFilbot : D.filt.Fil 1 ≠ ⊥) (hFiltop : D.filt.Fil 1 ≠ ⊤)
    -- weak admissibility over the φ-stable lines (the full subobject family):
    -- every φ-eigenvalue is integral (`t_H ≥ 0` on lines), and an eigenline carrying the
    -- filtration line has `t_N ≥ t_H = r`:
    (hwa_int : ∀ (μ : K0) (v : D.phiN.iso.carrier), v ≠ 0 → D.phiN.iso.φ v = μ • v →
        0 ≤ ordp μ)
    (hwa_fil : ∀ (μ : K0) (v : D.phiN.iso.carrier), v ≠ 0 → D.phiN.iso.φ v = μ • v →
        D.filt.Fil 1 = Submodule.span K {D.scalarExt.symm ((1 : K) ⊗ₜ[K0] v)} →
        r ≤ ordp μ)
    -- `V` is not a direct sum of two characters: the filtration line is not the
    -- `K`-extension of a φ-stable line:
    (hnotsplit : ¬ ∃ (μ : K0) (v : D.phiN.iso.carrier), v ≠ 0 ∧
        D.phiN.iso.φ v = μ • v ∧
        D.filt.Fil 1 = Submodule.span K {D.scalarExt.symm ((1 : K) ⊗ₜ[K0] v)}) :
    -- (1) irreducible case: companion basis adapted to the filtration line
    ((¬ ∃ μ : K0, μ * μ + a * μ + b = 0) →
      ∃ e1 e2 : D.phiN.iso.carrier, LinearIndependent K0 ![e1, e2] ∧
        D.phiN.iso.φ e1 = e2 ∧ D.phiN.iso.φ e2 = (-b) • e1 + (-a) • e2 ∧
        D.filt.Fil 1 = Submodule.span K {D.scalarExt.symm ((1 : K) ⊗ₜ[K0] e1)}) ∧
    -- (2) distinct roots: eigenbasis, filtration line spanned by `e₁ + e₂`
    (∀ μ1 μ2 : K0, μ1 * μ1 + a * μ1 + b = 0 → μ2 * μ2 + a * μ2 + b = 0 → μ1 ≠ μ2 →
      ∃ e1 e2 : D.phiN.iso.carrier, LinearIndependent K0 ![e1, e2] ∧
        D.phiN.iso.φ e1 = μ1 • e1 ∧ D.phiN.iso.φ e2 = μ2 • e2 ∧
        D.filt.Fil 1 = Submodule.span K {D.scalarExt.symm ((1 : K) ⊗ₜ[K0] (e1 + e2))}) ∧
    -- (3) repeated root: Jordan block, filtration line spanned by `e₁ + e₂`
    (∀ μ : K0, μ * μ + a * μ + b = 0 → (∀ x : K0, x * x + a * x + b = 0 → x = μ) →
      ∃ e1 e2 : D.phiN.iso.carrier, LinearIndependent K0 ![e1, e2] ∧
        D.phiN.iso.φ e1 = μ • e1 ∧ D.phiN.iso.φ e2 = e1 + μ • e2 ∧
        D.filt.Fil 1 = Submodule.span K {D.scalarExt.symm ((1 : K) ⊗ₜ[K0] (e1 + e2))}) ∧
    -- (4) `φ` is not scalar on `D`:
    (¬ ∃ c : K0, ∀ x : D.phiN.iso.carrier, D.phiN.iso.φ x = c • x) ∧
    -- (5) `V*_cris(D)` reducible (a weakly admissible φ-stable line exists, i.e. a
    --     unit-eigenvalue eigenline) ⇔ `f` has a unit root:
    ((∃ (μ : K0) (v : D.phiN.iso.carrier), v ≠ 0 ∧ D.phiN.iso.φ v = μ • v ∧ ordp μ = 0)
      ↔ (∃ μ : K0, μ * μ + a * μ + b = 0 ∧ ordp μ = 0)) := by
  let V := D.phiN.iso.carrier
  let φ := D.phiN.iso.φ
  have hφ_smul (c : K0) (x : V) : φ (c • x) = c • φ x := by
    rw [map_smulₛₗ]
    change σ c • φ x = c • φ x
    rw [hσid]
  have hdimT : Module.finrank K (K ⊗[K0] V) = 2 := by
    rw [Module.finrank_tensorProduct]
    simp [V, hdim]
  have hdimF : Module.finrank K D.filt.carrier = 2 := by
    rw [D.scalarExt.finrank_eq]
    exact hdimT
  obtain ⟨z, hzL, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hFilbot
  obtain ⟨v, hv⟩ := tensor_eq_one_tmul_of_surjective hQp.2 (D.scalarExt z)
  have hv0 : v ≠ 0 := by
    intro hvz
    subst v
    apply hz0
    apply D.scalarExt.injective
    simpa using hv
  have hz : z = D.scalarExt.symm ((1 : K) ⊗ₜ[K0] v) := by
    apply D.scalarExt.injective
    simpa using hv
  have hFil : D.filt.Fil 1 =
      Submodule.span K {D.scalarExt.symm ((1 : K) ⊗ₜ[K0] v)} := by
    rw [← hz]
    exact proper_submodule_eq_span_of_finrank_two hdimF _ hFiltop hzL hz0
  have hli : LinearIndependent K0 ![v, φ v] := by
    rw [LinearIndependent.pair_iff' hv0]
    intro c hc
    apply hnotsplit
    exact ⟨c, v, hv0, hc.symm, hFil⟩
  have hcomp : φ (φ v) = (-b) • v + (-a) • φ v := by
    have hc := hcp v
    change φ (φ v) + a • φ v + b • v = 0 at hc
    have hc' : φ (φ v) + (a • φ v + b • v) = 0 := by
      simpa [add_assoc] using hc
    calc
      φ (φ v) = -(a • φ v + b • v) := eq_neg_of_add_eq_zero_left hc'
      _ = (-b) • v + (-a) • φ v := by module
  have hφv0 : φ v ≠ 0 := by
    intro h
    exact hli.ne_zero 1 (by simpa using h)
  have hnotScalar : ¬ ∃ c : K0, ∀ x : V, φ x = c • x := by
    rintro ⟨c, hc⟩
    exact hnotsplit ⟨c, v, hv0, hc v, hFil⟩
  constructor
  · intro _
    exact ⟨v, φ v, hli, rfl, hcomp, hFil⟩
  constructor
  · intro μ1 μ2 hμ1 hμ2 hne
    let q : K0 → V := fun μ ↦ φ v + (a + μ) • v
    have hqφ (μ : K0) (hμ : μ * μ + a * μ + b = 0) : φ (q μ) = μ • q μ := by
      dsimp [q]
      rw [map_add, hφ_smul, hcomp]
      have hbμ : -b = μ * a + μ * μ := by linear_combination -hμ
      rw [hbμ]
      module
    have hq0 (μ : K0) : q μ ≠ 0 := by
      intro h
      have hc := hli.eq_zero_of_pair (s := a + μ) (t := 1) (by
        simpa [q, add_comm] using h)
      simp at hc
    have hqLI : LinearIndependent K0 ![q μ1, q μ2] := by
      rw [LinearIndependent.pair_iff' (hq0 μ1)]
      intro c hc
      have heq : c • (φ v + (a + μ1) • v) = φ v + (a + μ2) • v := by
        simpa [q] using hc
      have hcoef := hli.eq_of_pair (x := v) (y := φ v)
        (s := c * (a + μ1)) (t := c) (s' := a + μ2) (t' := 1) (by
          simpa [smul_add, smul_smul, add_comm, add_left_comm, add_assoc] using heq)
      have hc1 : c = 1 := hcoef.2
      apply hne
      have := hcoef.1
      rw [hc1, one_mul] at this
      linear_combination this
    let d : K0 := μ2 - μ1
    have hd : d ≠ 0 := sub_ne_zero.mpr hne.symm
    let e1 : V := (-d⁻¹) • q μ1
    let e2 : V := d⁻¹ • q μ2
    have heLI : LinearIndependent K0 ![e1, e2] := by
      dsimp [e1, e2]
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have hz := hqLI.eq_zero_of_pair (s := s * (-d⁻¹)) (t := t * d⁻¹) (by
        simpa [smul_smul] using hst)
      constructor
      · have hn : -d⁻¹ ≠ 0 := by simp [hd]
        exact (mul_eq_zero.mp hz.1).resolve_right hn
      · have hn : d⁻¹ ≠ 0 := inv_ne_zero hd
        exact (mul_eq_zero.mp hz.2).resolve_right hn
    have he1 : φ e1 = μ1 • e1 := by
      dsimp [e1]
      rw [hφ_smul, hqφ μ1 hμ1]
      simp [smul_smul, mul_comm]
    have he2 : φ e2 = μ2 • e2 := by
      dsimp [e2]
      rw [hφ_smul, hqφ μ2 hμ2]
      simp [smul_smul, mul_comm]
    have hesum : e1 + e2 = v := by
      dsimp [e1, e2, q, d]
      rw [smul_add, smul_add]
      have hinv : (μ2 - μ1)⁻¹ * (μ2 - μ1) = 1 := inv_mul_cancel₀ hd
      have hinv' : (μ2 - μ1) * (μ2 - μ1)⁻¹ = 1 := mul_inv_cancel₀ hd
      have hcoef : μ2 * (μ2 - μ1)⁻¹ - μ1 * (μ2 - μ1)⁻¹ = 1 := by
        calc
          _ = (μ2 - μ1) * (μ2 - μ1)⁻¹ := by ring
          _ = 1 := hinv'
      have hcoef' : -(μ2 - μ1)⁻¹ * (a + μ1) + (μ2 - μ1)⁻¹ * (a + μ2) = 1 := by
        calc
          _ = μ2 * (μ2 - μ1)⁻¹ - μ1 * (μ2 - μ1)⁻¹ := by ring
          _ = 1 := hcoef
      calc
        _ = (-(μ2 - μ1)⁻¹ * (a + μ1) + (μ2 - μ1)⁻¹ * (a + μ2)) • v := by module
        _ = v := by rw [hcoef', one_smul]
    refine ⟨e1, e2, heLI, he1, he2, ?_⟩
    simpa [hesum] using hFil
  constructor
  · intro μ hμ huniq
    have hother : (-a - μ) * (-a - μ) + a * (-a - μ) + b = 0 := by
      linear_combination hμ
    have hdouble : -a - μ = μ := huniq _ hother
    have haμ : a + μ = -μ := by linear_combination -hdouble
    let q : V := φ v + (a + μ) • v
    have hqφ : φ q = μ • q := by
      dsimp [q]
      rw [map_add, hφ_smul, hcomp]
      have hbμ : -b = μ * a + μ * μ := by linear_combination -hμ
      rw [hbμ]
      module
    have hq0 : q ≠ 0 := by
      intro h
      have hc := hli.eq_zero_of_pair (s := a + μ) (t := 1) (by
        simpa [q, add_comm] using h)
      simp at hc
    have hqv : LinearIndependent K0 ![q, v] := by
      rw [LinearIndependent.pair_iff' hq0]
      intro c hc
      have heq : c • (φ v + (a + μ) • v) = v := by simpa [q] using hc
      have hcoef := hli.eq_of_pair (x := v) (y := φ v)
        (s := c * (a + μ)) (t := c) (s' := 1) (t' := 0) (by
          simpa [smul_add, smul_smul, add_comm, add_left_comm, add_assoc] using heq)
      apply hv0
      rw [← hc, hcoef.2, zero_smul]
    let e1 : V := q
    let e2 : V := v - q
    have heLI : LinearIndependent K0 ![e1, e2] := by
      dsimp [e1, e2]
      rw [show v - q = (-1 : K0) • q + v by module]
      rw [LinearIndependent.pair_add_smul_right_iff]
      exact hqv
    have he1 : φ e1 = μ • e1 := hqφ
    have hev : φ v = q + μ • v := by
      dsimp [q]
      rw [haμ]
      module
    have he2 : φ e2 = e1 + μ • e2 := by
      dsimp [e1, e2]
      rw [map_sub, hqφ, hev]
      module
    refine ⟨e1, e2, heLI, he1, he2, ?_⟩
    have hesum : e1 + e2 = v := by dsimp [e1, e2]; abel
    simpa [hesum] using hFil
  constructor
  · exact hnotScalar
  constructor
  · rintro ⟨μ, w, hw0, hφw, hord⟩
    refine ⟨μ, ?_, hord⟩
    have hc := hcp w
    rw [hφw, hφ_smul, hφw] at hc
    have : (μ * μ + a * μ + b) • w = 0 := by
      simpa [add_smul, smul_smul, add_assoc] using hc
    exact (smul_eq_zero.mp this).resolve_right hw0
  · rintro ⟨μ, hμ, hord⟩
    let w : V := φ v + (a + μ) • v
    have hw0 : w ≠ 0 := by
      intro h
      have hc := hli.eq_zero_of_pair (s := a + μ) (t := 1) (by
        simpa [w, add_comm] using h)
      simp at hc
    have hφw : φ w = μ • w := by
      dsimp [w]
      rw [map_add, hφ_smul, hcomp]
      have hbμ : -b = μ * a + μ * μ := by linear_combination -hμ
      rw [hbμ]
      module
    exact ⟨μ, w, hw0, hφw, hord⟩

end BrinonConrad_8_3_6

end TwoDim

end PAdicHodge.Section08

end BrinonConrad_Thm_8_3_6
