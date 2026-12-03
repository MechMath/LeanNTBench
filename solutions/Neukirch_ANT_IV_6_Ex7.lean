/- @problem
id:          NT-0320
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex7
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_IV_6_Ex7.lean
status:      staging
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/330
upstream:
reviewed_by:
defects:
-/
import Mathlib


namespace Sec6A

open scoped BigOperators

universe u v

/- ═══════════════ IV.6 Exercise 7 — connected finite G-sets are the G/G_K with G_K open ═══════════════ -/

namespace IV_6_ex7

/-- **Neukirch IV.§6, Exercise 7, first direction** (book p. 306).

"Let `G` be a profinite group and `B(G)` the category of finite `G`-sets,
i.e., of finite sets `X` with a continuous `G`-operation.  Show that the
*connected*, i.e., transitive `G`-sets in `B(G)` are, up to isomorphism, the
sets `G/G_K`, where `G_K` is an open subgroup of `G`, and `G` operates via
multiplication on the left."

This direction: every connected (nonempty transitive) finite `G`-set with
continuous action (all stabilizers open) is `G`-equivariantly isomorphic to
some `G/U` with `U` open. -/
theorem statement_a
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (X : Type v) [Finite X] [MulAction G X]
    (hcont : ∀ x : X, IsOpen {σ : G | σ • x = x})
    (htrans : ∀ x y : X, ∃ σ : G, σ • x = y)
    (hne : Nonempty X) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧
      ∃ e : X ≃ (G ⧸ U), ∀ (σ : G) (x : X), e (σ • x) = σ • e x := by
  classical
  obtain ⟨x₀⟩ := hne
  let U := MulAction.stabilizer G x₀
  have hU : IsOpen (U : Set G) := by
    simpa [U, MulAction.mem_stabilizer_iff] using hcont x₀
  let φ : G ⧸ U → X := MulAction.ofQuotientStabilizer G x₀
  have hφinj : Function.Injective φ := MulAction.injective_ofQuotientStabilizer G x₀
  have hφsurj : Function.Surjective φ := by
    intro y
    obtain ⟨σ, hσ⟩ := htrans x₀ y
    exact ⟨QuotientGroup.mk σ, by simpa [φ] using hσ⟩
  let E : G ⧸ U ≃ X := Equiv.ofBijective φ ⟨hφinj, hφsurj⟩
  let e : X ≃ G ⧸ U := E.symm
  refine ⟨U, hU, e, ?_⟩
  intro σ x
  apply hφinj
  calc
    φ (e (σ • x)) = σ • x := by
      change E (E.symm (σ • x)) = σ • x
      exact E.apply_symm_apply _
    _ = σ • φ (e x) := by
      rw [show φ (e x) = x by
        change E (E.symm x) = x
        exact E.apply_symm_apply _]
    _ = φ (σ • e x) := by
      simpa [φ] using (MulAction.ofQuotientStabilizer_smul G x₀ σ (e x)).symm

/-- **Neukirch IV.§6, Exercise 7, converse direction** (book p. 306).

Conversely, for every open subgroup `U ≤ G` the left coset space `G/U`
with the left-multiplication action is a finite `G`-set (finiteness uses
compactness of `G`) with continuous action (open stabilizers), and it is
connected (transitive). -/
theorem statement_b
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (U : Subgroup G) (hU : IsOpen (U : Set G)) :
    Finite (G ⧸ U) ∧
    (∀ c : G ⧸ U, IsOpen {σ : G | σ • c = c}) ∧
    (∀ c c' : G ⧸ U, ∃ σ : G, σ • c = c') := by
  refine ⟨Subgroup.quotient_finite_of_isOpen U hU, ?_, ?_⟩
  · intro c
    refine QuotientGroup.induction_on c fun τ => ?_
    have hset : {σ : G | σ • (QuotientGroup.mk τ : G ⧸ U) = QuotientGroup.mk τ}
        = (fun σ : G => (σ * τ)⁻¹ * τ) ⁻¹' (U : Set G) := by
      ext σ
      simp only [Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe,
        MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
    rw [hset]
    exact hU.preimage (by fun_prop)
  · intro c c'
    refine QuotientGroup.induction_on c fun a => ?_
    refine QuotientGroup.induction_on c' fun b => ?_
    exact ⟨b * a⁻¹, by
      show (QuotientGroup.mk (b * a⁻¹ * a) : G ⧸ U) = QuotientGroup.mk b
      rw [inv_mul_cancel_right]⟩

end IV_6_ex7

end Sec6A
