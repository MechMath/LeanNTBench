/- @problem
id:          NT-0295
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 3.Ex3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_IV_3_Ex3.lean
status:      in-review
targets:     statement_a, statement_b, statement_c, statement_d
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/305
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_3_Ex3



namespace Sec3

namespace IV_3_ex3

variable (p n : ℕ) [Fact p.Prime]

/-- Coordinatewise induced ring homomorphism on truncated Witt vectors (same
construction as in `IV_3_ex2.wittMap`; duplicated so that the namespace is
self-contained). -/
noncomputable def wittMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    TruncatedWittVector p n R →+* TruncatedWittVector p n S :=
  RingHom.liftOfRightInverse (WittVector.truncate n) TruncatedWittVector.out
    TruncatedWittVector.truncateFun_out
    ⟨(WittVector.truncate n).comp (WittVector.map f), by
      intro x hx
      rw [WittVector.mem_ker_truncate] at hx
      rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker,
        WittVector.mem_ker_truncate]
      intro i hi
      rw [WittVector.map_coeff, hx i hi, map_zero]⟩

variable (k kbar : Type*) [Field k] [Field kbar] [Algebra k kbar]
  [IsSepClosure k kbar] [CharP k p] [CharP kbar p]

/-- The operator `℘ : W_n(k̄) → W_n(k̄)`, `℘a = Fa - a`.  Here `F` is the Frobenius
on Witt vectors; over a ring of characteristic `p` the Witt Frobenius is the
coordinatewise `p`-th-power map (`WittVector.frobenius_eq_map_frobenius`), so we
encode `F` as `wittMap (frobenius kbar p)`. -/
noncomputable def wp :
    TruncatedWittVector p n kbar → TruncatedWittVector p n kbar :=
  fun a => wittMap p n (frobenius kbar p) a - a

/-- `μ_℘ = ker ℘`, as an additive subgroup of `W_n(k̄)` (the subgroup axioms are
proved honestly from `F` being a ring homomorphism). -/
noncomputable def muWp : AddSubgroup (TruncatedWittVector p n kbar) where
  carrier := {a | wp p n kbar a = 0}
  zero_mem' := by simp [wp]
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, wp, map_add] at ha hb ⊢
    linear_combination ha + hb
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, wp, map_neg] at ha ⊢
    linear_combination -ha

/-- **Neukirch IV.§3, Exercise 3, first claim** (p. 283).
"Show that the operator `℘ : W_n(k̄) → W_n(k̄)`, `℘a = Fa - a`, is a homomorphism …"

I.e. `℘` is (the underlying function of) a homomorphism of the additive group
`W_n(k̄)`. -/
theorem statement_a (hn : 1 ≤ n) :
    ∃ h : TruncatedWittVector p n kbar →+ TruncatedWittVector p n kbar,
      ∀ a, h a = wp p n kbar a := by
  sorry

/-- **Neukirch IV.§3, Exercise 3, second claim** (p. 283).
"… with cyclic kernel `μ_℘` of order `pⁿ`."  The kernel `μ_℘ = ker ℘ ⊆ W_n(k̄)` is a
cyclic group of order `pⁿ` (indeed `μ_℘ = W_n(𝔽_p) ≅ ℤ/pⁿℤ`). -/
theorem statement_b (hn : 1 ≤ n) :
    IsAddCyclic (muWp p n kbar) ∧ Nat.card (muWp p n kbar) = p ^ n := by
  sorry

/-- `℘` on the base level `W_n(k)`, bundled as an additive homomorphism (the
homomorphism property is immediate from `F` being a ring homomorphism, so it can be
supplied honestly here; the *exercise's* claim about `℘` is `statement_a`). -/
noncomputable def wpBase :
    TruncatedWittVector p n k →+ TruncatedWittVector p n k :=
  AddMonoidHom.mk' (fun a => wittMap p n (frobenius k p) a - a) (fun a b => by
    simp only [map_add]; ring)

/-- The set of coordinates of all Witt vectors in `℘⁻¹(Δ) ⊆ W_n(k̄)`, for a subgroup
`Δ ⊆ W_n(k)`.  Adjoining this set to `k` produces the field `k(℘⁻¹(Δ))` of the
Kummer correspondence (a Witt vector is fixed by an automorphism iff all its
coordinates are, so adjoining the coordinates is exactly the book's `K(℘⁻¹(Δ))`,
the fixed field of `{σ ∈ G_k | βᵒ = β for all β ∈ ℘⁻¹(Δ)}`). -/
def wpPreimageCoords (Δ : AddSubgroup (TruncatedWittVector p n k)) : Set kbar :=
  {c | ∃ α : TruncatedWittVector p n kbar,
    (∃ d ∈ Δ, wp p n kbar α = wittMap p n (algebraMap k kbar) d) ∧
    ∃ i : Fin n, α.coeff i = c}

/-- **Neukirch IV.§3, Exercise 3, third claim** (p. 283).
"Discuss the corresponding Kummer theory for the abelian extensions of exponent `pⁿ`."

Main Kummer correspondence (the analogue of theorem (3.3) for the operator `℘` on
`A = W_n(k̄)`, `A_k = W_n(k)`): the assignment `Δ ↦ L = k(℘⁻¹(Δ))` is a 1-1
correspondence between the subgroups `Δ` with `℘W_n(k) ⊆ Δ ⊆ W_n(k)` and the
abelian extensions `L|k` of exponent `pⁿ` inside `k̄` (Galois extensions with
abelian Galois group killed by `pⁿ`). -/
theorem statement_c (hn : 1 ≤ n) :
    ∃ e : {Δ : AddSubgroup (TruncatedWittVector p n k) // (wpBase p n k).range ≤ Δ} ≃
          {L : IntermediateField k kbar //
            IsGalois k L ∧ (∀ σ τ : L ≃ₐ[k] L, σ * τ = τ * σ) ∧
            ∀ σ : L ≃ₐ[k] L, σ ^ p ^ n = 1},
      ∀ Δ, (e Δ : IntermediateField k kbar) =
        IntermediateField.adjoin k (wpPreimageCoords p n k kbar Δ.1) := by
  sorry

/-- **Neukirch IV.§3, Exercise 3, Kummer duality** (p. 283, "discuss …"; the analogue
of the second half of theorem (3.3)).
If `Δ` (with `℘W_n(k) ⊆ Δ ⊆ W_n(k)`) and `L = k(℘⁻¹(Δ))` correspond to each other
under `statement_c`, and `L|k` is finite, then there is a canonical isomorphism
`Δ/℘W_n(k) ≅ Hom(G(L|k), μ_℘)`, `a mod ℘W_n(k) ↦ χ_a`, where `χ_a(σ) = σα - α` for
any `α ∈ ℘⁻¹(a)`.  (For infinite `L|k` the right-hand side would consist of the
*continuous* homomorphisms — book, Remark 1, p. 280; we state the finite-degree
case, where every homomorphism is continuous.  The isomorphism is stated in
existence form; the canonical map is the character map just described.) -/
theorem statement_d (hn : 1 ≤ n)
    (Δ : AddSubgroup (TruncatedWittVector p n k))
    (hΔ : (wpBase p n k).range ≤ Δ)
    (L : IntermediateField k kbar)
    (hL : L = IntermediateField.adjoin k (wpPreimageCoords p n k kbar Δ))
    [FiniteDimensional k L] :
    Nonempty ((↥Δ ⧸ ((wpBase p n k).range.addSubgroupOf Δ)) ≃+
      (Additive (L ≃ₐ[k] L) →+ (muWp p n kbar))) := by
  sorry

end IV_3_ex3

end Sec3

end Neukirch_ANT_IV_3_Ex3
