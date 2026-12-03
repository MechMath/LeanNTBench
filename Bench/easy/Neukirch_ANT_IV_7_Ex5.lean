/- @problem
id:          NT-0293
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 7.Ex5
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_7_Ex5.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/303
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_7_Ex5




namespace Sec7

namespace IV_7_ex5

section Cohomology

variable (Γ : Type*) [Group Γ] (M : Type*) [AddCommGroup M] (α : Γ →* AddAut M)

/-- The group `Z¹(Γ, M)` of 1-cocycles (crossed homomorphisms)
`u : Γ → M`, `u(st) = u(s) + s·u(t)`, for the action `α`. -/
def Z1 : AddSubgroup (Γ → M) where
  carrier := {u | ∀ s t : Γ, u (s * t) = u s + α s (u t)}
  zero_mem' := by intro s t; simp
  add_mem' := by
    intro u v hu hv s t
    simp only [Pi.add_apply, hu s t, hv s t, map_add]
    abel
  neg_mem' := by
    intro u hu s t
    simp only [Pi.neg_apply, hu s t, map_neg]
    abel

/-- The group `B¹(Γ, M)` of 1-coboundaries `u(s) = s·m − m`. -/
def B1 : AddSubgroup (Γ → M) where
  carrier := {u | ∃ m : M, ∀ s : Γ, u s = α s m - m}
  zero_mem' := ⟨0, by intro s; simp⟩
  add_mem' := by
    rintro u v ⟨m, hm⟩ ⟨m', hm'⟩
    exact ⟨m + m', by intro s; simp only [Pi.add_apply, hm s, hm' s, map_add]; abel⟩
  neg_mem' := by
    rintro u ⟨m, hm⟩
    exact ⟨-m, by intro s; simp only [Pi.neg_apply, hm s, map_neg]; abel⟩

/-- `H¹(Γ, M) = Z¹(Γ, M) / B¹(Γ, M)`, as a genuine quotient group. -/
abbrev H1 : Type _ := ↥(Z1 Γ M α) ⧸ ((B1 Γ M α).addSubgroupOf (Z1 Γ M α))

end Cohomology

section Induced

variable (G : Type*) [Group G] (g : Subgroup G)
  (A : Type*) [AddCommGroup A] (ρ : ↥g →* AddAut A)

/-- The underlying additive group of the induced `G`-module `Ind_G^g(A)`
(book p. 313): all functions `f : G → A` with `f(xτ) = f(x)^τ` for `τ ∈ g` —
in left-action translation, `f(x·τ) = τ⁻¹ • f(x)`. -/
def IndSub : AddSubgroup (G → A) where
  carrier := {f | ∀ (x : G) (τ : ↥g), f (x * τ) = ρ τ⁻¹ (f x)}
  zero_mem' := by intro x τ; simp
  add_mem' := by
    intro u v hu hv x τ
    simp only [Pi.add_apply, hu x τ, hv x τ, map_add]
  neg_mem' := by
    intro u hu x τ
    simp only [Pi.neg_apply, hu x τ, map_neg]

/-- The action of `σ ∈ G` on `Ind_G^g(A)`: the book's `f^σ(x) = f(σx)`, in
left-action translation `(σ • f)(x) = f(σ⁻¹x)`. -/
noncomputable def indAut (σ : G) : AddAut ↥(IndSub G g A ρ) where
  toFun f := ⟨fun x => f.1 (σ⁻¹ * x), by
    intro x τ
    have h := f.2 (σ⁻¹ * x) τ
    simpa [mul_assoc] using h⟩
  invFun f := ⟨fun x => f.1 (σ * x), by
    intro x τ
    have h := f.2 (σ * x) τ
    simpa [mul_assoc] using h⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    simp
  right_inv f := by
    apply Subtype.ext
    funext x
    simp
  map_add' f h := rfl

/-- The induced `G`-module structure on `Ind_G^g(A)`, as a homomorphism
`G →* AddAut (Ind_G^g(A))`. -/
noncomputable def indAction : G →* AddAut ↥(IndSub G g A ρ) where
  toFun := indAut G g A ρ
  map_one' := by
    apply AddEquiv.ext
    intro f
    apply Subtype.ext
    funext x
    simp [indAut]
  map_mul' σ τ := by
    apply AddEquiv.ext
    intro f
    apply Subtype.ext
    funext x
    simp [indAut, mul_assoc]

end Induced

/-- **IV.§7, Exercise 5** (p. 315). "If `G` is a group, `g` a normal subgroup
and `A` a `g`-module, then `H¹(G, Ind_G^g(A)) ≅ H¹(g, A)`."

The `g`-module structure on `A` is the homomorphism `ρ : g →* AddAut A`;
`Ind_G^g(A)` carries the `G`-action `indAction` defined above (the book's
`f^σ(x) = f(σx)`, translated to left actions). The asserted isomorphism is
induced by restriction to `g` followed by evaluation at `1 ∈ G`
(Shapiro's lemma in degree 1). -/
theorem statement (G : Type*) [Group G] (g : Subgroup G) [g.Normal]
    (A : Type*) [AddCommGroup A] (ρ : ↥g →* AddAut A) :
    Nonempty (H1 G ↥(IndSub G g A ρ) (indAction G g A ρ) ≃+ H1 ↥g A ρ) := by
  sorry

end IV_7_ex5

end Sec7

end Neukirch_ANT_IV_7_Ex5
