import solutions.ProofSupport.NT9027QuadraticBasis

namespace NT9028Equiv

open NumberField Polynomial

variable (d : ℕ) [NeZero d]

noncomputable abbrev K := NT9027QuadraticBasis.K d
noncomputable abbrev θ := NT9027QuadraticBasis.θ d

noncomputable def rootO : 𝓞 (K d) := ⟨θ d, NT9027QuadraticBasis.theta_integral d⟩

private theorem rootO_sq : (rootO d) ^ 2 = -(d : 𝓞 (K d)) := by
  apply NumberField.RingOfIntegers.coe_injective
  have h := NT9027QuadraticBasis.root_relation d
  change (θ d) ^ 2 + (d : K d) = 0 at h
  simpa [rootO] using eq_neg_of_add_eq_zero_left h

noncomputable def toO : ℤ√(-(d : ℤ)) →+* 𝓞 (K d) :=
  Zsqrtd.lift ⟨rootO d, by
    rw [← pow_two]
    simpa using rootO_sq d⟩

private theorem toO_injective : Function.Injective (toO d) := by
  apply Zsqrtd.lift_injective
  intro n hn
  have hd : 0 < (d : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  nlinarith [sq_nonneg n]

theorem toO_surjective (hsq : Squarefree d) (hmod : d % 4 = 1 ∨ d % 4 = 2) :
    Function.Surjective (toO d) := by
  intro z
  obtain ⟨a,b,h⟩ := NT9027QuadraticBasis.integral_coordinates d hsq hmod
    (z : K d) z.property
  refine ⟨⟨a,b⟩, ?_⟩
  apply NumberField.RingOfIntegers.coe_injective
  change (a : K d) + (b : K d) * θ d = (z : K d)
  exact h.symm

noncomputable def equivO (hsq : Squarefree d) (hmod : d % 4 = 1 ∨ d % 4 = 2) :
    ℤ√(-(d : ℤ)) ≃+* 𝓞 (K d) :=
  RingEquiv.ofBijective (toO d) ⟨toO_injective d, toO_surjective d hsq hmod⟩

end NT9028Equiv
