import Common.Iwasawa.CyclotomicCohomology

set_option autoImplicit false
noncomputable section

/-!
# Actual character coefficients and Tate-dual invariants

A character acts on Q_p/Z_p by its scalar values. Its Tate dual is realized
as additive maps into the actual cyclotomic torsion, with Z_p acting by
precomposition. The invariant submodule is cut out by Galois equivariance.
No local duality or Euler-characteristic formula is assumed.
-/
namespace LeanNTBench.Iwasawa

variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]

/-- Additive maps to cyclotomic torsion, a concrete model for the Tate dual
of the discrete coefficient Q_p/Z_p. -/
abbrev CyclotomicDual := QpZp p →+ CyclotomicTorsion p K

instance : SMul ℤ_[p] (CyclotomicDual p K) where
  smul r f :=
    { toFun := fun a => f (r • a)
      map_zero' := by rw [smul_zero, map_zero]
      map_add' := by intro a b; rw [smul_add, map_add] }

instance : Module ℤ_[p] (CyclotomicDual p K) where
  one_smul := by
    intro f; apply AddMonoidHom.ext; intro a
    change f ((1 : ℤ_[p]) • a) = f a
    rw [one_smul]
  mul_smul := by
    intro r s f; apply AddMonoidHom.ext; intro a
    change f ((r * s) • a) = f (s • (r • a))
    rw [mul_comm r s, mul_smul]
  smul_zero := by intro r; apply AddMonoidHom.ext; intro a; rfl
  smul_add := by intro r f g; apply AddMonoidHom.ext; intro a; rfl
  add_smul := by
    intro r s f; apply AddMonoidHom.ext; intro a
    change f ((r + s) • a) = f (r • a) + f (s • a)
    rw [add_smul, map_add]
  zero_smul := by
    intro f; apply AddMonoidHom.ext; intro a
    change f ((0 : ℤ_[p]) • a) = 0
    exact (congrArg f (zero_smul ℤ_[p] a)).trans (map_zero f)

variable (ψ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* ℤ_[p]ˣ)

/-- Scalar action of the actual character on Q_p/Z_p. -/
def characterAction (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    QpZp p →+ QpZp p where
  toFun a := (ψ g : ℤ_[p]) • a
  map_zero' := smul_zero _
  map_add' := smul_add _

/-- The Galois-invariant part of the Tate dual, expressed as the actual
submodule of equivariant maps Q_p/Z_p -> mu_{p^infinity}. -/
def tateDualInvariants : Submodule ℤ_[p] (CyclotomicDual p K) where
  carrier := {f | ∀ g a, f (characterAction p K ψ g a) = cyclotomicAction p K g (f a)}
  zero_mem' := by intro g a; exact (map_zero _).symm
  add_mem' := by
    intro f h hf hh g a
    change f _ + h _ = _
    rw [hf, hh, AddMonoidHom.add_apply, map_add]
  smul_mem' := by
    intro r f hf g a
    change f (r • ((ψ g : ℤ_[p]) • a)) = cyclotomicAction p K g (f (r • a))
    rw [smul_comm]
    exact hf g (r • a)

abbrev CharacterH0 := fixedSubgroup (characterAction p K ψ)
abbrev CharacterH1 := ContinuousH1 (characterAction p K ψ)

end LeanNTBench.Iwasawa
