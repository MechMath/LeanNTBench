/- @problem
id:          NT-0282
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 2.Ex6
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_2_Ex6.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/292
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_2_Ex6




namespace Sec2

open Filter Topology

namespace IV_2_ex6

variable (I : Type*) [Preorder I] [IsDirected I (· ≤ ·)]
variable (G : I → Type*) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, CompactSpace (G i)] [∀ i, T2Space (G i)]
  [∀ i, TotallyDisconnectedSpace (G i)]
variable (φ : ∀ i j, i ≤ j → G j →ₜ* G i)

/-- The projective limit `G = lim_i G_i`, realized concretely as the subgroup of
`Π i, G i` of families compatible under the transition maps `φ`. -/
def limitSubgroup : Subgroup (Π i, G i) where
  carrier := {x | ∀ (i j : I) (h : i ≤ j), φ i j h (x j) = x i}
  one_mem' := by intro i j h; simp
  mul_mem' := fun {a b} ha hb => by
    intro i j h
    simp only [Pi.mul_apply, map_mul, ha i j h, hb i j h]
  inv_mem' := fun {a} ha => by
    intro i j h
    simp only [Pi.inv_apply, map_inv, ha i j h]

/-- The transition map `φ i j h : G j → G i` descends to the topological abelianizations
`G_j^ab = G_j / closure [G_j, G_j] → G_i^ab` (§1 Exercise 5: `(-)^ab` is the maximal
abelian Hausdorff quotient), since a continuous homomorphism maps the closure of the
commutator subgroup into the closure of the commutator subgroup. -/
def abTransition (i j : I) (h : i ≤ j) :
    TopologicalAbelianization (G j) →* TopologicalAbelianization (G i) :=
  QuotientGroup.map _ _ (φ i j h).toMonoidHom (by
    refine Subgroup.topologicalClosure_minimal _ ?_ ?_
    · rw [← Subgroup.map_le_iff_le_comap]
      refine le_trans ?_ (Subgroup.le_topologicalClosure _)
      calc Subgroup.map (φ i j h).toMonoidHom (commutator (G j))
          = ⁅Subgroup.map (φ i j h).toMonoidHom ⊤, Subgroup.map (φ i j h).toMonoidHom ⊤⁆ :=
            Subgroup.map_commutator ⊤ ⊤ _
        _ ≤ ⁅(⊤ : Subgroup (G i)), (⊤ : Subgroup (G i))⁆ :=
            Subgroup.commutator_mono le_top le_top
        _ = commutator (G i) := rfl
    · exact (Subgroup.isClosed_topologicalClosure _).preimage (map_continuous (φ i j h)))

/-- The projective limit `lim_i G_i^ab` of the topological abelianizations, realized
concretely as the subgroup of `Π i, G_i^ab` of families compatible under the descended
transition maps. -/
def limitAbSubgroup : Subgroup (Π i, TopologicalAbelianization (G i)) where
  carrier := {y | ∀ (i j : I) (h : i ≤ j), abTransition I G φ i j h (y j) = y i}
  one_mem' := by intro i j h; simp
  mul_mem' := fun {a b} ha hb => by
    intro i j h
    simp only [Pi.mul_apply, map_mul, ha i j h, hb i j h]
  inv_mem' := fun {a} ha => by
    intro i j h
    simp only [Pi.inv_apply, map_inv, ha i j h]

/-- **Neukirch IV.§2, Exercise 6.** "If `{G_i}` is a projective system of profinite groups
and `G = lim_i G_i`, then `G^ab = lim_i G_i^ab` (see §1, exercise 5)."

Here `(-)^ab` is the maximal abelian Hausdorff quotient (quotient by the closure of the
commutator subgroup, Mathlib's `TopologicalAbelianization`), the projective system runs
over a directed preorder with transition maps `φ` satisfying the system identities, and
the identification is the isomorphism of topological groups induced by the projections:
`e` sends the class of `x = (x_i)_i ∈ G ⊆ Π_i G_i` to the family of the classes of the
`x_i`. -/
theorem statement
    (hφ_id : ∀ (i : I) (x : G i), φ i i le_rfl x = x)
    (hφ_comp : ∀ (i j k : I) (hij : i ≤ j) (hjk : j ≤ k) (x : G k),
      φ i j hij (φ j k hjk x) = φ i k (hij.trans hjk) x) :
    ∃ e : TopologicalAbelianization (limitSubgroup I G φ) ≃ₜ* limitAbSubgroup I G φ,
      ∀ (x : limitSubgroup I G φ) (i : I),
        (e (QuotientGroup.mk x) : Π i, TopologicalAbelianization (G i)) i =
          QuotientGroup.mk ((x : Π i, G i) i) := by
  sorry

end IV_2_ex6

end Sec2

end Neukirch_ANT_IV_2_Ex6
