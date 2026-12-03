/- @problem
id:          NT-0328
book:        Neukirch_I_II
source:      Neukirch, Algebraic Number Theory, Ch. I-II, 2.Ex4
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_II_2_Ex4.lean
status:      in-review
targets:     statement_i, statement_ii
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/338
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Mathlib.NumberTheory.Padics.AddChar

namespace Neukirch_ANT_II_2_Ex4


/- ═══════════════ II.§2 Exercise 4 — ε^{s_n}→ε^α makes 1+pℤ_p a (multiplicative) ℤ_p-module ═══════════════ -/

namespace II_2_ex4

open Filter Topology

variable (p : ℕ) [Fact p.Prime]

/-- Membership in the principal-unit set `1 + pℤ_p`: those `x : ℤ_[p]` with
`x - 1 ∈ pℤ_p`, i.e. `x ≡ 1 mod p`. -/
def IsPrincipalUnit (x : ℤ_[p]) : Prop := (p : ℤ_[p]) ∣ (x - 1)

/-- The set `1 + pℤ_p` as a subtype of `ℤ_[p]`. -/
abbrev U : Type := {x : ℤ_[p] // IsPrincipalUnit p x}

/-- `s_n = appr α n` is exactly the `n`-th partial sum `a₀ + a₁p + ⋯ + a_{n-1}p^{n-1}`
of the `p`-adic expansion of `α`, as an ordinary natural number; it satisfies
`α ≡ s_n mod p^n`, so `(s_n : ℤ_[p]) → α`. -/
noncomputable def partialSum (α : ℤ_[p]) (n : ℕ) : ℕ := PadicInt.appr α n

/-- The integer-exponent power sequence `n ↦ ε ^ s_n` from the book (`εˢⁿ`). -/
noncomputable def powSeq (ε : ℤ_[p]) (α : ℤ_[p]) (n : ℕ) : ℤ_[p] :=
    ε ^ (partialSum p α n)

private theorem appr_tendsto (α : ℤ_[p]) :
    Tendsto (fun n : ℕ => (α.appr n : ℤ_[p])) atTop (𝓝 α) := by
  apply Metric.tendsto_atTop.mpr
  intro δ hδ
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hδ
  refine ⟨k, fun n hn => ?_⟩
  have hnorm : ‖α - (α.appr n : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr (PadicInt.appr_spec n α)
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have hpow : (p : ℝ) ^ (-(n : ℤ)) ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    exact zpow_le_zpow_right₀ (le_of_lt hp) (by omega)
  simpa [dist_eq_norm, norm_sub_rev] using lt_of_le_of_lt (hnorm.trans hpow) hk

private theorem principal_norm (ε : ℤ_[p]) (hε : IsPrincipalUnit p ε) :
    ‖ε - 1‖ < 1 := (PadicInt.norm_lt_one_iff_dvd _).2 hε

private noncomputable def powerChar (ε : ℤ_[p]) (hε : IsPrincipalUnit p ε) :
    AddChar ℤ_[p] ℤ_[p] :=
  PadicInt.addChar_of_value_at_one (ε - 1)
    (tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr (principal_norm p ε hε))

private theorem powerChar_continuous (ε : ℤ_[p]) (hε : IsPrincipalUnit p ε) :
    Continuous (powerChar p ε hε : ℤ_[p] → ℤ_[p]) :=
  PadicInt.continuous_addChar_of_value_at_one _

private theorem powerChar_one (ε : ℤ_[p]) (hε : IsPrincipalUnit p ε) :
    powerChar p ε hε 1 = ε := by
  simp [powerChar, PadicInt.addChar_of_value_at_one_def]

private theorem powerChar_nat (ε : ℤ_[p]) (hε : IsPrincipalUnit p ε) (n : ℕ) :
    powerChar p ε hε n = ε ^ n := by
  rw [← nsmul_one, AddChar.map_nsmul_eq_pow, powerChar_one]

private def continuousChars : AddSubgroup (AddChar ℤ_[p] ℤ_[p]) where
  carrier := {κ | Continuous (κ : ℤ_[p] → ℤ_[p])}
  zero_mem' := continuous_const
  add_mem' := by
    intro κ ψ hκ hψ
    simpa only [Set.mem_setOf_eq, AddChar.add_apply] using hκ.mul hψ
  neg_mem' := by
    intro κ hκ
    simpa only [Set.mem_setOf_eq, AddChar.neg_apply] using hκ.comp continuous_neg

private abbrev CChar := continuousChars p

@[reducible] private noncomputable def charModule : Module ℤ_[p] (CChar p) where
  smul α κ := ⟨κ.1.mulShift α, κ.2.comp (continuous_const.mul continuous_id)⟩
  one_smul κ := by
    apply Subtype.ext
    exact AddChar.mulShift_one κ.1
  mul_smul α β κ := by
    apply Subtype.ext
    change κ.1.mulShift (α * β) = (κ.1.mulShift β).mulShift α
    rw [AddChar.mulShift_mulShift, mul_comm]
  smul_zero α := by
    apply Subtype.ext
    ext t
    change (0 : AddChar ℤ_[p] ℤ_[p]).mulShift α t = 1
    simp
  smul_add α κ ψ := by
    apply Subtype.ext
    ext t
    change (κ.1 + ψ.1).mulShift α t = κ.1.mulShift α t * ψ.1.mulShift α t
    simp
  zero_smul κ := by
    apply Subtype.ext
    exact AddChar.mulShift_zero κ.1
  add_smul α β κ := by
    apply Subtype.ext
    exact (AddChar.mulShift_mul κ.1 α β).symm

private noncomputable def principalCharEquiv : U p ≃ CChar p :=
  (Equiv.subtypeEquiv (Equiv.refl ℤ_[p]) (q := fun x => ‖x - 1‖ < 1)
    (by intro x; exact (PadicInt.norm_lt_one_iff_dvd _).symm)).trans
  ((Equiv.subtypeEquiv (Equiv.addRight (-1)) (by
    intro x
    change (‖x - 1‖ < 1 ↔ ‖x + (-1)‖ < 1)
    rw [sub_eq_add_neg])).trans (PadicInt.continuousAddCharEquiv_of_norm_mul p ℤ_[p]).symm)

private theorem principalCharEquiv_one (x : U p) :
    (principalCharEquiv p x : AddChar ℤ_[p] ℤ_[p]) 1 = (x : ℤ_[p]) := by
  simp only [principalCharEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply]
  dsimp [PadicInt.continuousAddCharEquiv_of_norm_mul,
    PadicInt.continuousAddCharEquiv, Equiv.subtypeEquivProp]
  have hr : Tendsto ((x.1 + -1) ^ ·) atTop (𝓝 0) := by
    apply tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr
    simpa [sub_eq_add_neg] using principal_norm p x.1 x.2
  change (PadicInt.addChar_of_value_at_one (x.1 + -1) hr : AddChar ℤ_[p] ℤ_[p]) 1 = x.1
  rw [PadicInt.addChar_of_value_at_one_def]
  ring

private theorem principalCharEquiv_apply (x : U p) (α : ℤ_[p]) :
    (principalCharEquiv p x : AddChar ℤ_[p] ℤ_[p]) α =
      powerChar p x.1 x.2 α := by
  have h := DenseRange.addChar_eq_of_eval_one_eq PadicInt.denseRange_natCast
    (principalCharEquiv p x).2 (powerChar_continuous p x.1 x.2)
    (by rw [principalCharEquiv_one, powerChar_one])
  exact congrArg (fun κ : AddChar ℤ_[p] ℤ_[p] => κ α) h

/-- **Part (i).** For `ε ∈ 1 + pℤ_p` and any `α : ℤ_[p]` with partial sums
`s_n`, the sequence `εˢⁿ = ε ^ s_n` converges to a number `εᵅ` which again lies
in `1 + pℤ_p`. -/
theorem statement_i (ε : ℤ_[p]) (hε : IsPrincipalUnit p ε) (α : ℤ_[p]) :
    ∃ L : ℤ_[p], IsPrincipalUnit p L ∧
      Tendsto (powSeq p ε α) atTop (𝓝 L) := by
  refine ⟨powerChar p ε hε α, ?_, ?_⟩
  · have hcont : Continuous ((powerChar p ε hε).mulShift α : ℤ_[p] → ℤ_[p]) :=
      (powerChar_continuous p ε hε).comp (continuous_const.mul continuous_id)
    have hlim := AddChar.tendsto_eval_one_sub_pow hcont
    have hnorm := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hlim
    simpa [IsPrincipalUnit, AddChar.mulShift_apply] using
      (PadicInt.norm_lt_one_iff_dvd ((powerChar p ε hε).mulShift α 1 - 1)).mp hnorm
  · have h := (powerChar_continuous p ε hε).continuousAt.tendsto.comp (appr_tendsto p α)
    convert h using 1
    funext n
    exact (powerChar_nat p ε hε (partialSum p α n)).symm

/-- **Part (ii).** The exponentiation `(ε, α) ↦ εᵅ` makes `1 + pℤ_p` into a
multiplicative `ℤ_[p]`-module: there is an additive-commutative-group structure
on `U = 1 + pℤ_p` together with a `ℤ_[p]`-module structure such that

* the additive group operation is the multiplication of `ℤ_[p]` (`+ ↔ ·`,
  `0 ↔ 1`), so the underlying group is the multiplicative group `1 + pℤ_p`;
* the scalar action by a `p`-adic integer `α` is the exponentiation `ε ↦ εᵅ`,
  i.e. `α • ε` is the limit of `ε ^ s_n` from Part (i).

We package the second clause via continuity/compatibility: for every `α` the
action `α • x` is the limit of the integer-power actions `(s_n) • x = x ^ s_n`. -/
theorem statement_ii :
    ∃ (_ : AddCommGroup (U p)) (_ : Module ℤ_[p] (U p)),
      -- the additive group is the multiplicative group `1 + pℤ_p`:
      (∀ x y : U p, ((x + y : U p) : ℤ_[p]) = (x : ℤ_[p]) * (y : ℤ_[p])) ∧
      ((0 : U p) : ℤ_[p]) = 1 ∧
      (∀ x : U p, ((-x : U p) : ℤ_[p]) * (x : ℤ_[p]) = 1) ∧
      -- the scalar action by `α : ℤ_[p]` is exponentiation `ε ↦ εᵅ`, characterized
      -- as the limit of the partial integer powers `ε ^ s_n`:
      (∀ (α : ℤ_[p]) (x : U p),
        Tendsto (fun n => ((x : ℤ_[p]) ^ (partialSum p α n)))
          atTop (𝓝 ((α • x : U p) : ℤ_[p]))) := by
  letI : Module ℤ_[p] (CChar p) := charModule p
  letI : AddCommGroup (U p) := (principalCharEquiv p).addCommGroup
  letI : Module ℤ_[p] (U p) := (principalCharEquiv p).module ℤ_[p]
  let e : U p ≃ₗ[ℤ_[p]] CChar p := (principalCharEquiv p).linearEquiv ℤ_[p]
  refine ⟨inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro x y
    have h := principalCharEquiv_one p (x + y)
    rw [show principalCharEquiv p (x + y) = principalCharEquiv p x + principalCharEquiv p y
      from e.map_add x y] at h
    simpa [principalCharEquiv_one] using h.symm
  · have h := principalCharEquiv_one p (0 : U p)
    change (e 0).1 1 = (0 : U p).1 at h
    rw [e.map_zero] at h
    simpa using h.symm
  · intro x
    have h := principalCharEquiv_one p (-x)
    change (e (-x)).1 1 = (-x).1 at h
    have he : e (-x) = -e x := e.map_neg x
    rw [he] at h
    have hcancel := (principalCharEquiv p x).1.map_add_eq_mul (-1 : ℤ_[p]) 1
    have hzero : (principalCharEquiv p x).1 (-1) * (principalCharEquiv p x).1 1 = 1 := by
      simpa using hcancel.symm
    calc
      ((-x : U p) : ℤ_[p]) * (x : ℤ_[p]) =
          (principalCharEquiv p x).1 (-1) * (principalCharEquiv p x).1 1 := by
            rw [← h, principalCharEquiv_one]
            rfl
      _ = 1 := hzero
  · intro α x
    have h := (powerChar_continuous p x.1 x.2).continuousAt.tendsto.comp
      (appr_tendsto p α)
    convert h using 1
    · funext n
      exact (powerChar_nat p x.1 x.2 (partialSum p α n)).symm
    · have hχ := principalCharEquiv_one p (α • x)
      rw [show principalCharEquiv p (α • x) = α • principalCharEquiv p x
        from e.map_smul α x] at hχ
      change ((principalCharEquiv p x).1.mulShift α) 1 = (α • x).1 at hχ
      simpa [AddChar.mulShift_apply, principalCharEquiv_apply] using hχ.symm

end II_2_ex4

end Neukirch_ANT_II_2_Ex4
