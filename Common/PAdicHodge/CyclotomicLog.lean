import Common.PAdicHodge.CyclotomicPeriodInput
import Common.PAdicHodge.FontaineScalars

/-! The cyclotomic logarithm in the actual theta-adic completion.
Its finite logarithm sums form an adic Cauchy sequence, so the definition is
an actual inverse-limit element. No nonvanishing or uniformizer property is
assumed; those require further mathematical work. -/
namespace LeanNTBench.PAdicHodge.Fontaine

noncomputable section
open scoped BigOperators
variable (p : ℕ) [Fact p.Prime]

/-- The actual element [epsilon]-1, after inverting p. -/
def cyclotomicLogArgument : ValuedFontaine.AInfInvertP ℂ_[p] p :=
  algebraMap (AInf p) (ValuedFontaine.AInfInvertP ℂ_[p] p)
    (cyclotomicTeichmuller p - 1)

theorem cyclotomicLogArgument_mem :
    cyclotomicLogArgument p ∈ RingHom.ker (ValuedFontaine.thetaQ ℂ_[p] p) := by
  change ValuedFontaine.thetaQ ℂ_[p] p (cyclotomicLogArgument p) = 0
  unfold ValuedFontaine.thetaQ cyclotomicLogArgument
  rw [IsLocalization.Away.lift_eq]
  change ((theta p (cyclotomicTeichmuller p - 1) : Integers p) : ℂ_[p]) = 0
  rw [map_sub,theta_cyclotomicTeichmuller,map_one,sub_self]
  rfl

/-- The first n terms of log(1+([epsilon]-1)), with canonical rational coefficients. -/
def cyclotomicLogPartial (n : ℕ) : ValuedFontaine.AInfInvertP ℂ_[p] p :=
  ∑ k ∈ Finset.range n,
    rationalToAInfInvertP p ((-1 : ℚ)^k / (k+1)) * cyclotomicLogArgument p^(k+1)

/-- Successive partial sums agree modulo successive powers of the theta kernel. -/
def cyclotomicLogCauchy :
    AdicCompletion.AdicCauchySequence (RingHom.ker (ValuedFontaine.thetaQ ℂ_[p] p))
      (ValuedFontaine.AInfInvertP ℂ_[p] p) :=
  AdicCompletion.AdicCauchySequence.mk _ _ (cyclotomicLogPartial p) (by
    intro n
    let I := RingHom.ker (ValuedFontaine.thetaQ ℂ_[p] p)
    have hpow : cyclotomicLogArgument p^(n+1) ∈ I^n :=
      Ideal.pow_le_pow_right (Nat.le_succ n) (Ideal.pow_mem_pow (cyclotomicLogArgument_mem p) _)
    have hmem := (I^n).mul_mem_left
      (rationalToAInfInvertP p ((-1 : ℚ)^n / (n+1))) hpow
    simpa [SModEq.sub_mem,cyclotomicLogPartial,Finset.sum_range_succ,I] using (I^n).neg_mem hmem)

/-- The actual cyclotomic period t=log([epsilon]) in B_dR^+.
The construction proves convergence as an adic inverse limit. -/
def cyclotomicPeriod : ValuedFontaine.deRhamPlus ℂ_[p] p :=
  AdicCompletion.mk _ _ (cyclotomicLogCauchy p)

/-- Every finite projection is exactly the corresponding truncated logarithm. -/
theorem cyclotomicPeriod_projection (n : ℕ) :
    ValuedFontaine.deRhamProjection ℂ_[p] p n (cyclotomicPeriod p) =
      Ideal.Quotient.mk ((RingHom.ker (ValuedFontaine.thetaQ ℂ_[p] p))^n)
        (cyclotomicLogPartial p n) := rfl

end
end LeanNTBench.PAdicHodge.Fontaine
