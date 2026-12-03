import Mathlib

/-! Finite sums along a map of index sets, used to assemble the covariant
maps on orbitwise stabilizer abelianizations. -/
namespace LeanNTBench.ClassField
open scoped BigOperators

noncomputable def finiteDependentPush {I J : Type*} [Fintype I]
    (A : I → Type*) (B : J → Type*) [∀ i, AddCommMonoid (A i)]
    [∀ j, AddCommMonoid (B j)] (f : I → J) (p : ∀ i, A i →+ B (f i)) :
    (∀ i, A i) →+ ∀ j, B j := by
  classical
  exact
    { toFun := fun a j => ∑ i, if h : f i = j then h ▸ p i (a i) else 0
      map_zero' := by
        funext j
        apply Finset.sum_eq_zero
        intro i _
        split_ifs with h
        · subst j; exact map_zero _
        · rfl
      map_add' := by
        intro a b
        funext j
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs with h
        · subst j; exact map_add _ _ _
        · simp }

theorem finiteDependentPush_at_of_injective {I J : Type*} [Fintype I]
    (A : I → Type*) (B : J → Type*) [∀ i, AddCommMonoid (A i)]
    [∀ j, AddCommMonoid (B j)] (f : I → J) (hf : Function.Injective f)
    (p : ∀ i, A i →+ B (f i)) (a : ∀ i, A i) (i : I) :
    finiteDependentPush A B f p a (f i) = p i (a i) := by
  classical
  unfold finiteDependentPush
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact dif_neg (fun h => hji (hf h))
  · simp

theorem finiteDependentPush_eq_zero {I J : Type*} [Fintype I]
    (A : I → Type*) (B : J → Type*) [∀ i, AddCommMonoid (A i)]
    [∀ j, AddCommMonoid (B j)] (f : I → J)
    (p : ∀ i, A i →+ B (f i)) (a : ∀ i, A i) (j : J)
    (h : ∀ i, f i ≠ j) : finiteDependentPush A B f p a j = 0 := by
  classical
  unfold finiteDependentPush
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  apply Finset.sum_eq_zero
  intro i _
  exact dif_neg (h i)

theorem finiteDependentPush_congr {I J : Type*} [Fintype I]
    (A : I → Type*) (B : J → Type*) [∀ i, AddCommMonoid (A i)]
    [∀ j, AddCommMonoid (B j)] (f g : I → J)
    {p : ∀ i, A i →+ B (f i)} {q : ∀ i, A i →+ B (g i)}
    (h : f = g) (hp : HEq p q) :
    finiteDependentPush A B f p = finiteDependentPush A B g q := by
  subst g
  cases hp
  rfl

theorem finiteDependentPush_comp {I J K : Type*} [Fintype I] [Fintype J]
    (A : I → Type*) (B : J → Type*) (C : K → Type*)
    [∀ i, AddCommMonoid (A i)] [∀ j, AddCommMonoid (B j)] [∀ k, AddCommMonoid (C k)]
    (f : I → J) (g : J → K) (p : ∀ i, A i →+ B (f i)) (q : ∀ j, B j →+ C (g j)) :
    (finiteDependentPush B C g q).comp (finiteDependentPush A B f p) =
      finiteDependentPush A C (g ∘ f) (fun i => (q (f i)).comp (p i)) := by
  classical
  apply AddMonoidHom.ext
  intro a
  funext k
  simp only [finiteDependentPush, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, Function.comp_apply]
  have hs (j : J) :
      (if h : g j = k then h ▸ q j (∑ i, if h : f i = j then h ▸ p i (a i) else 0) else 0) =
      ∑ i, if h : g j = k then h ▸ q j (if h : f i = j then h ▸ p i (a i) else 0) else 0 := by
    split_ifs with h
    · subst k; exact map_sum _ _ _
    · simp
  simp_rw [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (f i)]
  · by_cases h : g (f i) = k
    · subst k
      simp only
      rfl
    · simp [h]
  · intro j _ hji
    by_cases h : g j = k
    · subst k; simp [Ne.symm hji]
    · simp [h]
  · simp

end LeanNTBench.ClassField
