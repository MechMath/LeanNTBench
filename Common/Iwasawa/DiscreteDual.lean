import Common.Iwasawa.PPrimaryDual

set_option autoImplicit false

/-!
# Discrete p-primary duals and corank

The scalar action on Q_p/Z_p is induced by multiplication in Q_p.
For a discrete abelian group every additive map to Q_p/Z_p is continuous,
so its dual module is the actual additive-hom group with pointwise scalars.
Corank is the rank of this module, with infinite cardinals sent to infinity.
No duality, exactness, or corank identities are assumed here.
-/
namespace LeanNTBench.Iwasawa

/-- The p-adic integers inside Q_p, as a Z_p-submodule. -/
def integerSubmodule (p : ℕ) [Fact p.Prime] : Submodule ℤ_[p] ℚ_[p] where
  carrier := (PadicInt.Coe.ringHom (p := p)).range
  add_mem' := (PadicInt.Coe.ringHom (p := p)).range.add_mem
  zero_mem' := (PadicInt.Coe.ringHom (p := p)).range.zero_mem
  smul_mem' := by
    intro a x hx
    change ∃ b : ℤ_[p], (b : ℚ_[p]) = x at hx
    obtain ⟨b, rfl⟩ := hx
    exact ⟨a * b, by simp [Algebra.smul_def]⟩

/-- Scalar multiplication on the genuine additive quotient Q_p/Z_p. -/
noncomputable instance (p : ℕ) [Fact p.Prime] : Module ℤ_[p] (QpZp p) :=
  inferInstanceAs (Module ℤ_[p] (ℚ_[p] ⧸ integerSubmodule p))

/-- The dual module of a discrete abelian group. -/
abbrev DiscreteDual (p : ℕ) [Fact p.Prime] (A : Type*) [AddCommGroup A] :=
  A →+ QpZp p

/-- The Z_p-corank, defined from the actual dual module. -/
noncomputable def zpCorank (p : ℕ) [Fact p.Prime] (A : Type*) [AddCommGroup A] : ℕ∞ :=
  Cardinal.toENat (Module.rank ℤ_[p] (DiscreteDual p A))

/-- Cofinite generation means finite generation of the actual dual module. -/
def IsZpCofinitelyGenerated (p : ℕ) [Fact p.Prime] (A : Type*) [AddCommGroup A] : Prop :=
  Module.Finite ℤ_[p] (DiscreteDual p A)

/-- An action of the topological group Z_p on a discrete abelian group.
Continuity is required on every orbit, with the discrete topology on A. -/
structure ZpAction (p : ℕ) [Fact p.Prime] (A : Type*) [AddCommGroup A] where
  toHom : Multiplicative ℤ_[p] →* AddAut A
  continuous_orbit : ∀ a : A,
    @Continuous ℤ_[p] A inferInstance ⊥ (fun z => toHom (Multiplicative.ofAdd z) a)

/-- The action of the standard topological generator 1 of Z_p. -/
noncomputable def ZpAction.generator {p : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A]
    (ρ : ZpAction p A) : A ≃+ A :=
  ρ.toHom (Multiplicative.ofAdd 1)

end LeanNTBench.Iwasawa
