import Common.ClassField.InfiniteNormModule

/-!
Round 2: test the algebraic replacement for the failed compactness argument.

This is NOT a class formation or a countermodel to all the Bench hypotheses.
It refutes the intermediate inference from finite cyclic norm quotients,
injective norm transitions and surjective finite-level valuations to
surjectivity of the valuation on an inverse limit.

The final namespace gives a character obstruction for the ACTUAL AHatSub.
All definitions and proofs are local to this file.
-/

namespace NT0306AlgebraicLimitObstruction

abbrev B := ℤ × ℤ

def step : B →+ B where
  toFun x := (x.1, 4 * x.2 + x.1)
  map_zero' := by simp
  map_add' x y := by ext <;> simp <;> ring

def weight (x : B) : ℤ := x.1 + 3 * x.2

@[simp] theorem step_fst (x : B) : (step x).1 = x.1 := rfl

theorem weight_step (x : B) : weight (step x) = 4 * weight x := by
  simp [weight, step]
  ring

theorem step_injective : Function.Injective step := by
  intro x y h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [step, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h1 h2
  ext
  · exact h1
  · omega

def residue : B →+ ZMod 4 where
  toFun x := (x.2 : ZMod 4) - x.1
  map_zero' := by simp
  map_add' x y := by simp; ring

theorem residue_surjective : Function.Surjective residue := by
  intro z
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
  exact ⟨(0, k), by simp [residue]⟩

theorem step_range_eq_residue_kernel : step.range = residue.ker := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change ((4 * y.2 + y.1 : ℤ) : ZMod 4) - y.1 = 0
    push_cast
    simp only [show (4 : ZMod 4) = 0 by decide, zero_mul, zero_add, sub_self]
  · intro hx
    have hz : ((x.2 - x.1 : ℤ) : ZMod 4) = 0 := by
      simpa [residue] using hx
    have hd : (4 : ℤ) ∣ x.2 - x.1 := by
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    obtain ⟨k, hk⟩ := hd
    refine ⟨(x.1, k), ?_⟩
    ext
    · rfl
    · change 4 * k + x.1 = x.2
      omega

/-- Every successive norm quotient is the cyclic group of order four. -/
theorem step_range_index : step.range.index = 4 := by
  rw [step_range_eq_residue_kernel, AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.mpr residue_surjective]
  simp

theorem iterate_fst (n : ℕ) (x : B) : ((step : B → B)^[n] x).1 = x.1 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [Function.iterate_succ_apply', step_fst] using ih

/-- Every finite list of consecutive norm equations is solvable, at every
specified integer valuation. -/
theorem finite_chains_exist (N : ℕ) (m : ℤ) :
    ∃ s : ℕ → B, (∀ n, (s n).1 = m) ∧
      ∀ n, n < N → step (s (n + 1)) = s n := by
  let s : ℕ → B := fun n => (step : B → B)^[N - n] (m, 0)
  refine ⟨s, fun n => iterate_fst _ _, ?_⟩
  intro n hn
  have he : N - n = (N - (n + 1)) + 1 := by omega
  change step ((step : B → B)^[N - (n + 1)] (m, 0)) =
    (step : B → B)^[N - n] (m, 0)
  rw [he, Function.iterate_succ_apply']

def Compatible (s : ℕ → B) : Prop := ∀ n, step (s (n + 1)) = s n

theorem compatible_weight (s : ℕ → B) (hs : Compatible s) (n : ℕ) :
    weight (s 0) = 4 ^ n * weight (s n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      weight (s 0) = 4 ^ n * weight (s n) := ih
      _ = 4 ^ n * weight (step (s (n + 1))) := by rw [hs n]
      _ = 4 ^ (n + 1) * weight (s (n + 1)) := by rw [weight_step, pow_succ]; ring

theorem int_eq_zero_of_all_four_powers_dvd (z : ℤ)
    (hz : ∀ n : ℕ, (4 : ℤ) ^ n ∣ z) : z = 0 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt z.natAbs (by norm_num : (1 : ℕ) < 4)
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hz n)
  simpa using hn

theorem compatible_weight_zero (s : ℕ → B) (hs : Compatible s) :
    weight (s 0) = 0 := by
  apply int_eq_zero_of_all_four_powers_dvd
  intro n
  exact ⟨weight (s n), compatible_weight s hs n⟩

/-- The inverse-limit valuation has image exactly 3ℤ, although each
finite-level valuation and every finite-chain valuation is onto ℤ. -/
theorem completed_valuation_range (m : ℤ) :
    (∃ s : ℕ → B, Compatible s ∧ (s 0).1 = m) ↔ (3 : ℤ) ∣ m := by
  constructor
  · rintro ⟨s, hs, hm⟩
    have hw := compatible_weight_zero s hs
    refine ⟨-(s 0).2, ?_⟩
    dsimp [weight] at hw
    omega
  · rintro ⟨k, rfl⟩
    refine ⟨fun _ => (3 * k, -k), ?_, rfl⟩
    intro n
    ext
    · rfl
    · change 4 * -k + 3 * k = -k
      ring

theorem no_completed_uniformizer :
    ¬ ∃ s : ℕ → B, Compatible s ∧ (s 0).1 = 1 := by
  rw [completed_valuation_range]
  norm_num

end NT0306AlgebraicLimitObstruction

namespace NT0306CharacterParameter

variable {p : ℕ} [Fact p.Prime]

/-- A countable set of unit-character values cannot obstruct all choices of
the uniformizer-character parameter. This is the diagonal step in the
henselian-subfield counterexample described in the companion report. -/
theorem exists_parameter (U : Type*) [Countable U] (ell : U → ℤ_[p]) :
    ∃ α : ℤ_[p], ∀ u : U, α + ell u ≠ 0 := by
  let S : Set ℚ_[p] := Set.range (fun u : U => -(ell u : ℚ_[p]))
  have hS : S.Countable := Set.countable_range _
  have hd : Dense (Sᶜ) := hS.dense_compl ℚ_[p]
  obtain ⟨x, hxball, hxS⟩ := hd.inter_open_nonempty (Metric.ball (0 : ℚ_[p]) 1)
    Metric.isOpen_ball
    (Metric.nonempty_ball.mpr (by norm_num : (0 : ℝ) < 1))
  have hnorm : ‖x‖ ≤ 1 := by
    exact le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hxball)
  refine ⟨⟨x, hnorm⟩, ?_⟩
  intro u heq
  apply hxS
  refine ⟨u, ?_⟩
  have h := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) heq
  change x + (ell u : ℚ_[p]) = 0 at h
  exact (eq_neg_of_add_eq_zero_left h).symm

end NT0306CharacterParameter

namespace NT0306ActualCharacterObstruction

open LeanNTBench.ClassField.InfiniteNormModule

variable (G A : Type*) [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- Every completed family's base component is a norm from EVERY finite
level. This uses the actual authority definitions, with no topology on A. -/
theorem base_in_all_finite_norm_images (H : Subgroup G)
    (s : AHatSub G A H) (U : Lev G H) :
    ∃ a ∈ fixedSub G A U.1,
      transNorm G A ⊤ U.1 a =
        s.1 ⟨⊤, by rw [Subgroup.coe_top]; exact isOpen_univ, le_top⟩ := by
  exact ⟨s.1 U, s.2.1 U,
    s.2.2 ⟨⊤, by rw [Subgroup.coe_top]; exact isOpen_univ, le_top⟩ U le_top⟩

variable {p : ℕ} [Fact p.Prime]

theorem padic_eq_zero_of_all_reductions_zero (z : ℤ_[p])
    (hz : ∀ n, PadicInt.toZModPow n z = 0) : z = 0 := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  simpa using hz n

/-- A character detected modulo arbitrarily high p-powers at finite norm
levels annihilates every completed family's base component. -/
theorem completed_base_character_zero
    (H : Subgroup G) (χ : A → ℤ_[p])
    (hfinite : ∀ n : ℕ, ∃ U : Lev G H,
      ∀ a ∈ fixedSub G A U.1,
        PadicInt.toZModPow n (χ (transNorm G A ⊤ U.1 a)) = 0)
    (s : AHatSub G A H) :
    χ (s.1 ⟨⊤, by rw [Subgroup.coe_top]; exact isOpen_univ, le_top⟩) = 0 := by
  apply padic_eq_zero_of_all_reductions_zero
  intro n
  obtain ⟨U, hU⟩ := hfinite n
  obtain ⟨a, ha, hnorm⟩ := base_in_all_finite_norm_images G A H s U
  rw [← hnorm]
  exact hU a ha

/-- Exact obstruction to the pinning plus integer-values clause of
statement_b. The character need only be a function: finite norm vanishing
and nonvanishing on the prescribed value fiber suffice. -/
theorem no_pinned_integer_valuation_of_character
    (H : Subgroup G) (d : G → ZHatModel) (v : A → ZHatModel)
    (χ : A → ℤ_[p])
    (hfinite : ∀ n : ℕ, ∃ U : Lev G H,
      ∀ a ∈ fixedSub G A U.1,
        PadicInt.toZModPow n (χ (transNorm G A ⊤ U.1 a)) = 0)
    (hprime : ∀ a ∈ fixedSub G A (⊤ : Subgroup G),
      v a = dIndex G d H • (1 : ZHatModel) → χ a ≠ 0) :
    ¬ ∃ vH : AHatSub G A H → ZHatModel,
      (∀ s : AHatSub G A H, dIndex G d H • vH s =
        v (s.1 ⟨⊤, by rw [Subgroup.coe_top]; exact isOpen_univ, le_top⟩)) ∧
      (∀ m : ℤ, ∃ s : AHatSub G A H, vH s = (m : ZHatModel)) := by
  rintro ⟨vH, hpin, hvalues⟩
  obtain ⟨s, hs⟩ := hvalues 1
  let T : Lev G H := ⟨⊤, by rw [Subgroup.coe_top]; exact isOpen_univ, le_top⟩
  have hv : v (s.1 T) = dIndex G d H • (1 : ZHatModel) := by
    simpa only [Int.cast_one, hs] using (hpin s).symm
  exact (hprime _ (s.2.1 T) hv) (completed_base_character_zero G A H χ hfinite s)

end NT0306ActualCharacterObstruction

#print axioms NT0306AlgebraicLimitObstruction.step_range_index
#print axioms NT0306AlgebraicLimitObstruction.step_injective
#print axioms NT0306AlgebraicLimitObstruction.finite_chains_exist
#print axioms NT0306AlgebraicLimitObstruction.completed_valuation_range
#print axioms NT0306AlgebraicLimitObstruction.no_completed_uniformizer
#print axioms NT0306CharacterParameter.exists_parameter
#print axioms NT0306ActualCharacterObstruction.completed_base_character_zero
#print axioms NT0306ActualCharacterObstruction.no_pinned_integer_valuation_of_character
