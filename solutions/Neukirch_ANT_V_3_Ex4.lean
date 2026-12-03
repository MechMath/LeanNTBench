/- @problem
id:          NT-0348
book:        Neukirch_V
source:      Neukirch, Algebraic Number Theory, Ch. V, 3.Ex4
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_V_3_Ex4.lean
status:      in-review
targets:     exercise_3_4
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/357
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Common.LocalField.ArtinSchreierWitt

namespace Neukirch_ANT_V_3_Ex4


namespace Neukirch.Chapter5.Exercises

open scoped Classical
set_option maxHeartbeats 1000000

open LeanNTBench.LocalField

private theorem map_mk {p n : ℕ} [Fact p.Prime]
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : TruncatedWittVector p n R) :
    truncatedWittMap f x = TruncatedWittVector.mk p (fun i => f (x i)) := by
  ext i
  exact truncatedWittMap_coeff f x i

private theorem frob_mk {p n : ℕ} [Fact p.Prime]
    {R : Type*} [CommRing R] [CharP R p] (x : TruncatedWittVector p n R) :
    truncatedArtinSchreierWitt p n R x = TruncatedWittVector.mk p (fun i => x i ^ p) - x := by
  change truncatedWittFrobenius p n R x - x = _
  congr 1
  ext i
  exact truncatedWittFrobenius_coeff p n R x i

private theorem galois_descent {p n : ℕ} [Fact p.Prime]
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (x : TruncatedWittVector p n L)
    (hx : ∀ σ : L ≃ₐ[K] L, truncatedWittMap σ.toRingHom x = x) :
    ∃ y : TruncatedWittVector p n K, truncatedWittMap (algebraMap K L) y = x := by
  classical
  have hcoord (i : Fin n) : ∃ a : K, algebraMap K L a = x i := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (x i)).mpr
    intro σ
    simpa only [truncatedWittMap_coeff] using congrArg (TruncatedWittVector.coeff i) (hx σ)
  choose y hy using hcoord
  refine ⟨TruncatedWittVector.mk p y, ?_⟩
  ext i
  simpa only [truncatedWittMap_coeff, TruncatedWittVector.coeff_mk] using hy i

private theorem fixes_base {p n : ℕ} [Fact p.Prime]
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (x : TruncatedWittVector p n K) :
    truncatedWittMap σ.toRingHom (truncatedWittMap (algebraMap K L) x) =
      truncatedWittMap (algebraMap K L) x := by
  ext i
  simp only [truncatedWittMap_coeff]
  exact σ.commutes _

private theorem fixes_constants {p n : ℕ} [Fact p.Prime]
    {K L : Type*} [Field K] [Field L] [Algebra K L] [CharP L p]
    (σ : L ≃ₐ[K] L) (x : primeFieldTruncatedWitt p n) :
    truncatedWittMap σ.toRingHom (primeFieldTruncatedWittMap p n L x) =
      primeFieldTruncatedWittMap p n L x := by
  have h : σ.toRingHom.comp (ZMod.castHom (dvd_refl p) L) =
      ZMod.castHom (dvd_refl p) L := Subsingleton.elim _ _
  ext i
  simp only [primeFieldTruncatedWittMap, truncatedWittMap_coeff]
  exact RingHom.congr_fun h _

/-- §3 Exercise 4: Abstract Kummer theory (chap. IV (3.3)) yields, for the maximal
abelian extension `L|K` of exponent `n`,
`W_n(K) → Hom(G(L|K), W_n(𝔽_p))`,  `x ↦ χ_x`,
where `χ_x(σ) = σξ - ξ` for `σ ∈ G(L|K)` and any `ξ ∈ W_n(L)` with `℘ξ = x`. Show that
`x ↦ χ_x` has kernel `℘ W_n(K)`. The operator is pinned to Frobenius
minus identity, while `χ_x` is pinned by a Witt-vector lift in a Galois
extension and the formula `χ_x(σ) = σξ - ξ`. -/
theorem exercise_3_4
    {K : Type} {p : ℕ} [Field K] [CharP K p] (n : ℕ) (hn : 1 ≤ n) [hp : Fact p.Prime]
    (L : Type) [Field L] [Algebra K L] [CharP L p]
    [Algebra (ZMod p) L] [IsGalois K L]
    -- `χ_• : W_n(K) → Hom(G(L/K), W_n(𝔽_p))`, with the Galois group
    -- written additively in the target hom type:
    (χ : (TruncatedWittVector p n K) →+
      (Additive (L ≃ₐ[K] L) →+ TruncatedWittVector p n (ZMod p)))
    -- the Artin–Schreier–Witt operator `℘` on `W_n(K)`:
    (wp : (TruncatedWittVector p n K) →+ (TruncatedWittVector p n K))
    (hwp : ∀ x, wp x = TruncatedWittVector.mk p (fun i => x i ^ p) - x)
    -- Every `x` has a lift `ξ` in `W_n(L)` and `χ_x(σ) = σξ - ξ`.
    (hχ : ∀ x : TruncatedWittVector p n K,
      ∃ ξ : TruncatedWittVector p n L,
        TruncatedWittVector.mk p (fun i => ξ i ^ p) - ξ =
          TruncatedWittVector.mk p (fun i => algebraMap K L (x i)) ∧
        ∀ σ : L ≃ₐ[K] L,
          TruncatedWittVector.mk p
              (fun i => algebraMap (ZMod p) L ((χ x (Additive.ofMul σ)) i)) =
            TruncatedWittVector.mk p (fun i => σ (ξ i)) - ξ) :
    (χ.ker : AddSubgroup _) = wp.range := by
  classical
  have hw (x : TruncatedWittVector p n K) : wp x = truncatedArtinSchreierWitt p n K x :=
    (hwp x).trans (frob_mk x).symm
  have hc (x : TruncatedWittVector p n K) :
      ∃ ξ : TruncatedWittVector p n L,
        truncatedArtinSchreierWitt p n L ξ = truncatedWittMap (algebraMap K L) x ∧
        ∀ σ : L ≃ₐ[K] L,
          truncatedWittMap (algebraMap (ZMod p) L) (χ x (Additive.ofMul σ)) =
            truncatedWittMap σ.toRingHom ξ - ξ := by
    obtain ⟨ξ, hξ, hchar⟩ := hχ x
    refine ⟨ξ, ?_, ?_⟩
    · simpa only [frob_mk, map_mk] using hξ
    · intro σ
      simpa only [map_mk] using hchar σ
  ext x
  change χ x = 0 ↔ ∃ y, wp y = x
  constructor
  · intro hx
    obtain ⟨ξ, hξ, hchar⟩ := hc x
    have hfix (σ : L ≃ₐ[K] L) : truncatedWittMap σ.toRingHom ξ = ξ := by
      apply sub_eq_zero.mp
      rw [← hchar σ, hx, AddMonoidHom.zero_apply, map_zero]
    obtain ⟨y, hy⟩ := galois_descent ξ hfix
    refine ⟨y, ?_⟩
    apply truncatedWittMap_injective (algebraMap K L) (algebraMap K L).injective
    rw [hw, truncatedWittMap_artinSchreierWitt, hy, hξ]
  · rintro ⟨y, rfl⟩
    obtain ⟨ξ, hξ, hchar⟩ := hc (wp y)
    let z := ξ - truncatedWittMap (algebraMap K L) y
    have hz : truncatedArtinSchreierWitt p n L z = 0 := by
      rw [map_sub, hξ, hw, truncatedWittMap_artinSchreierWitt, sub_self]
    have hzrange : z ∈ Set.range (primeFieldTruncatedWittMap p n L) := by
      rw [primeFieldTruncatedWittMap_range_eq_ker]
      exact hz
    obtain ⟨c, hcz⟩ := hzrange
    have hfixed (σ : L ≃ₐ[K] L) : truncatedWittMap σ.toRingHom z = z := by
      rw [← hcz]
      exact fixes_constants σ c
    apply AddMonoidHom.ext
    intro σ
    apply truncatedWittMap_injective (algebraMap (ZMod p) L) (algebraMap (ZMod p) L).injective
    rw [AddMonoidHom.zero_apply, map_zero]
    have hσ : truncatedWittMap (algebraMap (ZMod p) L) (χ (wp y) σ) =
        truncatedWittMap (Additive.toMul σ).toRingHom ξ - ξ := by
      simpa using hchar (Additive.toMul σ)
    rw [hσ]
    have hf := hfixed (Additive.toMul σ)
    change truncatedWittMap _ (ξ - truncatedWittMap (algebraMap K L) y) =
      ξ - truncatedWittMap (algebraMap K L) y at hf
    rw [map_sub, fixes_base (Additive.toMul σ) y] at hf
    exact sub_eq_zero.mpr (sub_left_inj.mp hf)

end Neukirch.Chapter5.Exercises

end Neukirch_ANT_V_3_Ex4
