/- @problem
id:          NT-0321
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex8
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_IV_6_Ex8.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/331
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_6_Ex8



namespace Sec6A

open scoped BigOperators

universe u v

/- ═══════════════ IV.6 Exercise 8 — f Galois ⟺ π₁(X,x) ⊴ π₁(Y,y); G(X|Y) ≅ π₁(Y,y)/π₁(X,x) ═══════════════ -/

namespace IV_6_ex8

variable (G : Type u) [Group G] (X Y : Type v) [MulAction G X] [MulAction G Y]

/-- `G(X|Y) = Aut_Y(X)`: the group of `G`-equivariant automorphisms of `X`
over `Y` (bijections `e : X ≃ X` commuting with the `G`-action and satisfying
`f ∘ e = f`), as a subgroup of `Equiv.Perm X`.  This is the bracketed
definition folded into the exercise. -/
def deck (f : X → Y) : Subgroup (Equiv.Perm X) where
  carrier := {e : Equiv.Perm X |
    (∀ (σ : G) (a : X), e (σ • a) = σ • e a) ∧ ∀ a : X, f (e a) = f a}
  one_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  mul_mem' := fun {e₁ e₂} h₁ h₂ => ⟨fun σ a => by
      simp only [Equiv.Perm.mul_apply, h₂.1, h₁.1], fun a => by
      simp only [Equiv.Perm.mul_apply, h₂.2, h₁.2]⟩
  inv_mem' := fun {e} h => by
    refine ⟨fun σ a => e.injective ?_, fun a => ?_⟩
    · rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, h.1, Equiv.apply_symm_apply]
    · have hthis := h.2 (e⁻¹ a)
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hthis
      rw [Equiv.Perm.inv_def]
      exact hthis.symm

/-- `f` is **Galois** (bracketed definition folded into the exercise): the
group `G(X|Y) = Aut_Y(X)` operates transitively on the fibres `f⁻¹(y)`.
(The bracketed definition also requires `X`, `Y` connected; connectivity is
carried as an explicit hypothesis of `statement_a`/`statement_b` below.) -/
def IsGaloisMap (f : X → Y) : Prop :=
  ∀ a b : X, f a = f b → ∃ e ∈ deck G X Y f, e a = b

/-- **Neukirch IV.§6, Exercise 8, first claim** (book p. 307).

"[If `X` is a finite `G`-set and `x ∈ X`, then
`π₁(X, x) = G_x = {σ ∈ G | σx = x}` is called the *fundamental group* of `X`
with base point `x`.  For a map `f : X → Y` in `B(G)`, one puts
`G(X|Y) = Aut_Y(X)`; `f` is called *Galois* if `X` and `Y` are connected and
`G(X|Y)` operates transitively on the fibres `f⁻¹(y)`.]
Let `f : X → Y` be a map of connected finite `G`-sets, and let `x ∈ X`,
`y = f(x) ∈ Y`.  Show that `f` is Galois if and only if `π₁(X, x)` is a
normal subgroup of `π₁(Y, y)`."

Here `π₁(X,x) = MulAction.stabilizer G x`, viewed inside
`π₁(Y,y) = MulAction.stabilizer G (f x)` via `subgroupOf` (note
`G_x ≤ G_{f x}` automatically, by equivariance of `f`). -/
theorem statement_a
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (X Y : Type v) [Finite X] [Finite Y] [MulAction G X] [MulAction G Y]
    (hcontX : ∀ x : X, IsOpen {σ : G | σ • x = x})
    (hcontY : ∀ y : Y, IsOpen {σ : G | σ • y = y})
    (htransX : ∀ a b : X, ∃ σ : G, σ • a = b)
    (htransY : ∀ a b : Y, ∃ σ : G, σ • a = b)
    (f : X → Y) (hf : ∀ (σ : G) (a : X), f (σ • a) = σ • f a)
    (x : X) :
    IsGaloisMap G X Y f ↔
      ((MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f x))).Normal := by
  sorry

/-- **Neukirch IV.§6, Exercise 8, second claim** (book p. 307).

"In this case, one has a canonical isomorphism
`G(X|Y) ≅ π₁(Y, y)/π₁(X, x)`."

The normality (equivalent to Galois by `statement_a`) is carried as an
instance so that the quotient group exists.  The isomorphism is pinned to be
the canonical one: the class of `σ ∈ π₁(Y,y)` maps to the unique deck
transformation sending the base point `x` to `σ⁻¹ • x` (the inverse makes
`σ ↦ e_σ` a homomorphism). -/
theorem statement_b
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (X Y : Type v) [Finite X] [Finite Y] [MulAction G X] [MulAction G Y]
    (hcontX : ∀ x : X, IsOpen {σ : G | σ • x = x})
    (hcontY : ∀ y : Y, IsOpen {σ : G | σ • y = y})
    (htransX : ∀ a b : X, ∃ σ : G, σ • a = b)
    (htransY : ∀ a b : Y, ∃ σ : G, σ • a = b)
    (f : X → Y) (hf : ∀ (σ : G) (a : X), f (σ • a) = σ • f a)
    (x : X) (hGal : IsGaloisMap G X Y f)
    [((MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f x))).Normal] :
    ∃ φ : (↥(MulAction.stabilizer G (f x)) ⧸
        (MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f x))) ≃*
        ↥(deck G X Y f),
      ∀ σ : ↥(MulAction.stabilizer G (f x)),
        ((φ (QuotientGroup.mk σ) : ↥(deck G X Y f)) : Equiv.Perm X) x = (σ : G)⁻¹ • x := by
  sorry

end IV_6_ex8

end Sec6A

end Neukirch_ANT_IV_6_Ex8
