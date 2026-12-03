import Mathlib

namespace Neukirch_ANT_VI_1_Ex6

open scoped Classical
open NumberField

namespace Neukirch.Chapter6.Exercises

instance instFactPrimeCoe (p : Nat.Primes) : Fact (Nat.Prime (p : ℕ)) := ⟨p.2⟩

abbrev ZHat : Type := (p : Nat.Primes) → ℤ_[(p : ℕ)]

noncomputable def intToZHat : ℤ →+* ZHat :=
  Pi.ringHom (fun p => Int.castRingHom ℤ_[(p : ℕ)])

private def counterNorm : Unit →* ℝ where
  toFun _ := 1
  map_one' := by simp
  map_mul' _ _ := by simp

private def counterPrincipal : Subgroup Unit := ⊤

private def counterF
    : ((Fin 0 → ZHat × ℝ) × (Fin 1 → ℝ)) → Unit := fun _ => ()

private theorem counterF_hom : ∀ x y, counterF (x + y) = counterF x * counterF y := by
  intro x y
  rfl

private theorem counterNorm_one : ∀ x, counterNorm (counterF x) = 1 := by
  intro x
  rfl

private noncomputable def nonintegralParameter
    : (Fin 0 → ZHat × ℝ) × (Fin 1 → ℝ) :=
  (fun i => Fin.elim0 i, fun _ => (1 / 2 : ℝ))

private theorem nonintegralParameter_not_lattice :
    ¬ ((∀ i : Fin 0,
          nonintegralParameter.1 i ∈
            Set.range (fun n : ℤ => (intToZHat n, (n : ℝ)))) ∧
       (∀ j : Fin 1,
          nonintegralParameter.2 j ∈ Set.range (fun n : ℤ => (n : ℝ)))) := by
  rintro ⟨_, hreal⟩
  obtain ⟨n, hn⟩ := hreal 0
  change (n : ℝ) = (1 / 2 : ℝ) at hn
  have hcast : (1 : ℝ) = 2 * (n : ℝ) := by nlinarith [hn]
  have hint : (1 : ℤ) = 2 * n := by exact_mod_cast hcast
  omega

/-- The conclusion of the Bench theorem fails for `I = Unit`, `P = ⊤`,
and the constant homomorphism, at the non-lattice parameter `1/2`. -/
theorem counterexample_to_exercise_1_6 :
    ¬ ((∀ x y, counterF (x + y) = counterF x * counterF y) →
      ((∀ x, counterNorm (counterF x) = 1) ∧
       (∀ p, counterF p ∈ counterPrincipal ↔
         (∀ i, p.1 i ∈ Set.range (fun n : ℤ => (intToZHat n, (n : ℝ)))) ∧
         (∀ j, p.2 j ∈ Set.range (fun n : ℤ => (n : ℝ)))))) := by
  intro h
  have hresult := h counterF_hom
  have hmem : counterF nonintegralParameter ∈ counterPrincipal := by
    simp [counterF, counterPrincipal]
  have hlattice := (hresult.2 nonintegralParameter).mp hmem
  exact nonintegralParameter_not_lattice hlattice

#print axioms counterexample_to_exercise_1_6

/- Round 2: independently refute the norm assertion, using a nonconstant
   homomorphism into the additive reals written multiplicatively. -/
private noncomputable def exponentialNorm : Multiplicative ℝ →* ℝ where
  toFun x := Real.exp x.toAdd
  map_one' := Real.exp_zero
  map_mul' x y := Real.exp_add x.toAdd y.toAdd

private def realProjection
    : ((Fin 0 → ZHat × ℝ) × (Fin 1 → ℝ)) → Multiplicative ℝ :=
  fun x => Multiplicative.ofAdd (x.2 0)

private theorem realProjection_hom :
    ∀ x y, realProjection (x + y) = realProjection x * realProjection y := by
  intro x y
  rfl

/-- The homomorphism assumption alone does not even imply the first conjunct. -/
theorem counterexample_to_norm_assertion :
    ¬ (∀ x, exponentialNorm (realProjection x) = 1) := by
  intro h
  have h1 := h (fun i => Fin.elim0 i, fun _ => (1 : ℝ))
  change Real.exp (1 : ℝ) = 1 at h1
  have hlt : (1 : ℝ) < Real.exp 1 := by
    simpa only [Real.exp_zero] using Real.exp_strictMono (show (0 : ℝ) < 1 by norm_num)
  exact (ne_of_gt hlt) h1

/-- Negation of the entire universally quantified Bench signature, including
    its homomorphism hypothesis and both asserted conclusions. -/
theorem refutation_of_exact_bench_statement :
    ¬ (∀ (s t : ℕ) (I : Type) [CommGroup I]
      (absNorm : I →* ℝ) (P : Subgroup I)
      (f : ((Fin t → ZHat × ℝ) × (Fin s → ℝ)) → I),
      (∀ x y, f (x + y) = f x * f y) →
      (∀ x, absNorm (f x) = 1) ∧
      (∀ p, f p ∈ P ↔
        (∀ i, (p.1 i) ∈ (Set.range fun n : ℤ =>
            (intToZHat n, (n : ℝ)))) ∧
        (∀ j, p.2 j ∈ (Set.range fun n : ℤ => (n : ℝ))))) := by
  intro h
  exact counterexample_to_norm_assertion
    (h 1 0 (Multiplicative ℝ) exponentialNorm ⊥ realProjection realProjection_hom).1

#print axioms counterexample_to_norm_assertion
#print axioms refutation_of_exact_bench_statement

/- Round 3: use one nonconstant homomorphism and the trivial subgroup to
   contradict both conclusion clauses in the same model. -/
private def trivialPrincipal : Subgroup (Multiplicative ℝ) := ⊥

private noncomputable def integerParameter
    : (Fin 0 → ZHat × ℝ) × (Fin 1 → ℝ) :=
  (fun i => Fin.elim0 i, fun _ => (1 : ℝ))

private theorem integerParameter_lattice :
    (∀ i : Fin 0,
      integerParameter.1 i ∈
        Set.range (fun n : ℤ => (intToZHat n, (n : ℝ)))) ∧
    (∀ j : Fin 1,
      integerParameter.2 j ∈ Set.range (fun n : ℤ => (n : ℝ))) := by
  constructor
  · intro i
    exact Fin.elim0 i
  · intro j
    refine ⟨1, ?_⟩
    simp [integerParameter]

private theorem integerParameter_not_principal :
    realProjection integerParameter ∉ trivialPrincipal := by
  change realProjection integerParameter ∉ (⊥ : Subgroup (Multiplicative ℝ))
  simp [realProjection, integerParameter, Subgroup.mem_bot]

/-- For a nonconstant coordinate homomorphism, even the equivalence with the
    integer lattice fails when the principal subgroup is trivial. -/
theorem counterexample_to_principal_lattice_clause :
    ¬ (∀ p, realProjection p ∈ trivialPrincipal ↔
      (∀ i, p.1 i ∈ Set.range (fun n : ℤ => (intToZHat n, (n : ℝ)))) ∧
      (∀ j, p.2 j ∈ Set.range (fun n : ℤ => (n : ℝ)))) := by
  intro h
  have hiff := h integerParameter
  have hmem : realProjection integerParameter ∈ trivialPrincipal :=
    hiff.mpr integerParameter_lattice
  exact integerParameter_not_principal hmem

#print axioms counterexample_to_principal_lattice_clause

/-- In a single model, the norm-one and principal-lattice clauses each fail. -/
theorem same_model_refutes_both_conclusions :
    (¬ (∀ x, exponentialNorm (realProjection x) = 1)) ∧
    (¬ (∀ p, realProjection p ∈ trivialPrincipal ↔
      (∀ i, p.1 i ∈ Set.range (fun n : ℤ => (intToZHat n, (n : ℝ)))) ∧
      (∀ j, p.2 j ∈ Set.range (fun n : ℤ => (n : ℝ))))) :=
  ⟨counterexample_to_norm_assertion, counterexample_to_principal_lattice_clause⟩

#print axioms same_model_refutes_both_conclusions

/- Round 4: reduce the finite profinite coordinate modulo 2, with no real
   coordinates, to obtain an independent principal-lattice obstruction. -/
private noncomputable def twoAdicResidue : ℤ_[2] →+* ZMod 2 := by
  simpa using (PadicInt.toZModPow (p := 2) 1)

private noncomputable def profiniteResidue
    : ZHat →+* ZMod 2 :=
  (twoAdicResidue).comp
    (Pi.evalRingHom (fun p : Nat.Primes => ℤ_[(p : ℕ)])
      (⟨2, by norm_num⟩ : Nat.Primes))

private noncomputable def profiniteResidueProjection
    : ((Fin 1 → ZHat × ℝ) × (Fin 0 → ℝ)) → Multiplicative (ZMod 2) :=
  fun x => Multiplicative.ofAdd (profiniteResidue (x.1 0).1)

private theorem profiniteResidueProjection_hom :
    ∀ x y, profiniteResidueProjection (x + y) =
      profiniteResidueProjection x * profiniteResidueProjection y := by
  intro x y
  simp [profiniteResidueProjection, profiniteResidue]

private def profiniteTrivialPrincipal : Subgroup (Multiplicative (ZMod 2)) := ⊥

private noncomputable def profiniteIntegerParameter
    : (Fin 1 → ZHat × ℝ) × (Fin 0 → ℝ) :=
  (fun _ => (intToZHat 1, (1 : ℝ)), fun i => Fin.elim0 i)

private theorem profiniteIntegerParameter_lattice :
    (∀ i : Fin 1,
      profiniteIntegerParameter.1 i ∈
        Set.range (fun n : ℤ => (intToZHat n, (n : ℝ)))) ∧
    (∀ j : Fin 0,
      profiniteIntegerParameter.2 j ∈ Set.range (fun n : ℤ => (n : ℝ))) := by
  constructor
  · intro i
    refine ⟨1, ?_⟩
    simp [profiniteIntegerParameter]
  · intro j
    exact Fin.elim0 j

private theorem profiniteIntegerParameter_not_principal :
    profiniteResidueProjection profiniteIntegerParameter ∉
      profiniteTrivialPrincipal := by
  change profiniteResidueProjection profiniteIntegerParameter ∉
    (⊥ : Subgroup (Multiplicative (ZMod 2)))
  simp only [Subgroup.mem_bot]
  change Multiplicative.ofAdd
      (profiniteResidue (profiniteIntegerParameter.1 0).1) ≠ 1
  simp only [profiniteIntegerParameter, profiniteResidue, RingHom.coe_comp,
    Function.comp_apply, Pi.evalRingHom_apply]
  change Multiplicative.ofAdd
      (twoAdicResidue (intToZHat 1 (⟨2, by norm_num⟩))) ≠ 1
  have hres : twoAdicResidue (intToZHat 1 (⟨2, by norm_num⟩)) =
      (1 : ZMod 2) := by
    simp [twoAdicResidue, intToZHat]
  rw [hres]
  change Multiplicative.ofAdd (1 : ZMod 2) ≠ Multiplicative.ofAdd (0 : ZMod 2)
  simp

/-- The principal-lattice implication also fails using only a finite
    profinite coordinate, independently of the real-coordinate witness. -/
theorem counterexample_to_profinite_principal_clause :
    ¬ (∀ p, profiniteResidueProjection p ∈ profiniteTrivialPrincipal ↔
      (∀ i, p.1 i ∈ Set.range (fun n : ℤ => (intToZHat n, (n : ℝ)))) ∧
      (∀ j, p.2 j ∈ Set.range (fun n : ℤ => (n : ℝ)))) := by
  intro h
  have hiff := h profiniteIntegerParameter
  have hmem : profiniteResidueProjection profiniteIntegerParameter ∈
      profiniteTrivialPrincipal := hiff.mpr profiniteIntegerParameter_lattice
  exact profiniteIntegerParameter_not_principal hmem

#print axioms counterexample_to_profinite_principal_clause

end Neukirch.Chapter6.Exercises

end Neukirch_ANT_VI_1_Ex6
