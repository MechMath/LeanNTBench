import Common.PAdicHodge.FontaineObjects
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Compatible primitive p-power roots of unity in the actual C_p and their
image in Fontaine's tilt. These are the defining inputs for log([epsilon]);
no nonvanishing, uniformizer or comparison conclusion is assumed. -/
namespace LeanNTBench.PAdicHodge.Fontaine

noncomputable section
open scoped NNReal
variable (p : ℕ) [Fact p.Prime]

private theorem primitive_pth_root {n : ℕ} {z w : ℂ_[p]}
    (hz : IsPrimitiveRoot z (p^(n+1))) (hw : w^p=z) :
    IsPrimitiveRoot w (p^(n+2)) := by
  have hp : p.Prime := Fact.out
  have hw1 : w^(p^(n+2))=1 := by
    rw [show p^(n+2)=p*p^(n+1) by ring, pow_mul,hw,hz.pow_eq_one]
  have hd := orderOf_dvd_of_pow_eq_one hw1
  obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hnj : n+1 < j := by
    by_contra! h
    have hpow : w^(p^(n+1))=1 :=
      orderOf_dvd_iff_pow_eq_one.mp (he ▸ Nat.pow_dvd_pow p h)
    have hzpow : z^(p^n)=1 := by
      rw [←hw,←pow_mul,←pow_succ']
      exact hpow
    exact hz.pow_ne_one_of_pos_of_lt (pow_ne_zero _ hp.ne_zero)
      (Nat.pow_lt_pow_right hp.one_lt (by omega)) hzpow
  have hj' : j=n+2 := by omega
  exact IsPrimitiveRoot.iff_orderOf.mpr (he.trans (by rw [hj']))

/-- A compatible tower starting at a primitive p-th root of unity.
Choice only selects among actual roots in the algebraically closed field. -/
def primitiveCyclotomicTower : (n : ℕ) → {z : ℂ_[p] // IsPrimitiveRoot z (p^(n+1))}
  | 0 => by
    haveI : NeZero (p : ℂ_[p]) := ⟨by exact_mod_cast (Fact.out : p.Prime).ne_zero⟩
    let h := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] p
    exact ⟨h.choose,by simpa using h.choose_spec⟩
  | n+1 =>
    let h := IsAlgClosed.exists_pow_nat_eq (primitiveCyclotomicTower n).val
      (Fact.out : p.Prime).pos
    ⟨h.choose, primitive_pth_root p (primitiveCyclotomicTower n).property h.choose_spec⟩

/-- The standard compatible root system, with epsilon_0=1. -/
def cyclotomicRoot : ℕ → ℂ_[p]
  | 0 => 1
  | n+1 => (primitiveCyclotomicTower p n).val

@[simp] theorem cyclotomicRoot_zero : cyclotomicRoot p 0=1 := rfl

theorem cyclotomicRoot_primitive (n : ℕ) : IsPrimitiveRoot (cyclotomicRoot p n) (p^n) := by
  cases n with
  | zero => simp [cyclotomicRoot]
  | succ n => exact (primitiveCyclotomicTower p n).property

theorem cyclotomicRoot_compatible (n : ℕ) : cyclotomicRoot p (n+1)^p=cyclotomicRoot p n := by
  cases n with
  | zero => simpa [cyclotomicRoot] using (primitiveCyclotomicTower p 0).property.pow_eq_one
  | succ n =>
    exact (IsAlgClosed.exists_pow_nat_eq (primitiveCyclotomicTower p n).val
      (Fact.out : p.Prime).pos).choose_spec

theorem cyclotomicRoot_valuation (n : ℕ) : Valued.v (cyclotomicRoot p n)=1 := by
  have he : (Valued.v (cyclotomicRoot p n) : ℝ≥0)^(p^n)=1 := by
    rw [←map_pow,(cyclotomicRoot_primitive p n).pow_eq_one,map_one]
  exact (pow_eq_one_iff_of_nonneg (zero_le _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).mp he

/-- Each root lies in the actual integer ring O_Cp. -/
def cyclotomicIntegerRoot (n : ℕ) : Integers p :=
  ⟨cyclotomicRoot p n, by change Valued.v (cyclotomicRoot p n) ≤ 1; rw [cyclotomicRoot_valuation]⟩

theorem cyclotomicIntegerRoot_compatible (n : ℕ) :
    cyclotomicIntegerRoot p (n+1)^p=cyclotomicIntegerRoot p n :=
  Subtype.ext (cyclotomicRoot_compatible p n)

/-- The actual tilt element epsilon, represented by the root system reduced modulo p. -/
def cyclotomicEpsilon : Tilt p :=
  ⟨fun n => Ideal.Quotient.mk (Ideal.span {(p : Integers p)}) (cyclotomicIntegerRoot p n), by
    intro n
    rw [←map_pow, cyclotomicIntegerRoot_compatible]⟩

/-- The Teichmuller lift used to define the cyclotomic period. -/
def cyclotomicTeichmuller : AInf p := WittVector.teichmuller p (cyclotomicEpsilon p)

/-- The chosen compatible root system untilts to 1. -/
@[simp] theorem sharp_cyclotomicEpsilon : sharp p (cyclotomicEpsilon p)=1 := by
  apply Perfection.teichmuller_spec
  intro n
  refine ⟨cyclotomicIntegerRoot p n, rfl, ?_⟩
  have he : cyclotomicIntegerRoot p n ^ p^n = 1 :=
    Subtype.ext (cyclotomicRoot_primitive p n).pow_eq_one
  rw [he]
  rfl

/-- Hence [epsilon]-1 lies in the actual theta kernel, the input for the
convergent logarithm in the theta-adic completion. -/
@[simp] theorem theta_cyclotomicTeichmuller : theta p (cyclotomicTeichmuller p)=1 := by
  exact (ValuedFontaine.theta_teichmuller ℂ_[p] p (cyclotomicEpsilon p)).trans
    (sharp_cyclotomicEpsilon p)

end
end LeanNTBench.PAdicHodge.Fontaine
