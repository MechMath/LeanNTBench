/- @problem
id:          NT-0283
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 3.Ex1
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_3_Ex1.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/293
upstream:
reviewed_by:
defects:
-/
import Mathlib



namespace Sec3

namespace IV_3_ex1

/-- **Neukirch IV.§3, Exercise 1** (p. 283).
"Show that Hilbert 90 in Noether's formulation also holds for the additive group `L`
of a Galois extension `L|K`.  Hint: use the normal basis theorem."

Noether's formulation is proposition (3.8) (p. 283): for a *finite* Galois field
extension `L|K` one has `H¹(G(L|K), L*) = 1`; accordingly `L|K` is taken finite
Galois here (the infinite multiplicative case is Exercise 7).  For the additive
group of `L` the claim reads `H¹(G(L|K), L) = 0`, i.e.: every 1-cocycle
`f : G(L|K) → L` (satisfying, in left notation, `f(στ) = f(σ) + σ(f(τ))`) is a
1-coboundary `f(σ) = σ(a) - a` for some `a ∈ L`.  `G(L|K)` is finite, so no
continuity condition intervenes.  (The hint — the normal basis theorem — is a proof
device and is not formalized.) -/
theorem statement (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (f : (L ≃ₐ[K] L) → L)
    (hf : ∀ σ τ : L ≃ₐ[K] L, f (σ * τ) = f σ + σ (f τ)) :
    ∃ a : L, ∀ σ : L ≃ₐ[K] L, f σ = σ a - a := by
  classical
  let G := L ≃ₐ[K] L
  let tr (x : L) : L := ∑ σ : G, σ x
  let aux (x : L) : L := ∑ σ : G, f σ * σ x
  have hLI : LinearIndependent L (fun σ : G => (σ : L → L)) := by
    apply LinearIndependent.comp (ι' := G) (linearIndependent_monoidHom L L)
      (fun σ => σ)
    intro σ τ h
    ext x
    exact DFunLike.ext_iff.mp h x
  obtain ⟨x, hx⟩ : ∃ x : L, tr x ≠ 0 := by
    by_contra h
    push Not at h
    have hzero : (∑ σ : G, (σ : L → L)) = 0 := by
      ext x
      simpa [tr] using h x
    have hrel := (linearIndependent_iff'.mp hLI) Finset.univ (fun _ : G => (1 : L)) ?_
    · have h1 := hrel 1 (Finset.mem_univ _)
      simpa using h1
    · simpa only [one_smul, Finset.sum_attach, hzero, Finset.sum_const_zero]
  let a : L := -(aux x) / tr x
  refine ⟨a, ?_⟩
  intro σ
  have htr : σ (tr x) = tr x := by
    simp only [tr, map_sum]
    exact Fintype.sum_bijective (fun τ : G => σ * τ)
      (Group.mulLeft_bijective σ) _ _ (fun τ => AlgEquiv.mul_apply σ τ x)
  have haux : σ (aux x) = aux x - f σ * tr x := by
    simp only [aux, map_sum, map_mul]
    calc
      (∑ τ : G, σ (f τ) * (σ * τ) x)
          = ∑ τ : G, (f (σ * τ) - f σ) * (σ * τ) x := by
              apply Finset.sum_congr rfl
              intro τ _
              have hmap : σ (f τ) = f (σ * τ) - f σ := by
                rw [hf σ τ]
                ring
              have hcomp : σ (τ x) = (σ * τ) x := (AlgEquiv.mul_apply σ τ x).symm
              calc
                σ (f τ) * σ (τ x) = (f (σ * τ) - f σ) * σ (τ x) := by rw [hmap]
                _ = (f (σ * τ) - f σ) * (σ * τ) x := by rw [hcomp]
      _ = (∑ τ : G, f (σ * τ) * (σ * τ) x) -
            ∑ τ : G, f σ * (σ * τ) x := by
              change (∑ τ ∈ (Finset.univ : Finset G),
                (f (σ * τ) - f σ) * (σ * τ) x) = _
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro τ _
              ring
      _ = aux x - f σ * tr x := by
            have hfirst : (∑ τ : G, f (σ * τ) * (σ * τ) x) = aux x := by
              unfold aux
              exact (Fintype.sum_bijective (fun τ : G => σ * τ)
                (Group.mulLeft_bijective σ) _ _ (fun τ => rfl))
            have hsecond : (∑ τ : G, f σ * (σ * τ) x) = f σ * tr x := by
              have htrace : (∑ τ : G, (σ * τ) x) = tr x := by
                unfold tr
                exact Fintype.sum_bijective (fun τ : G => σ * τ)
                  (Group.mulLeft_bijective σ) _ _ (fun τ => rfl)
              rw [← Finset.mul_sum, htrace]
            rw [hfirst, hsecond]
  dsimp [a]
  rw [map_div₀, map_neg, haux, htr]
  field_simp
  <;> ring

end IV_3_ex1

end Sec3
