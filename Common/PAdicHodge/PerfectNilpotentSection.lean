import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.CharP.Lemmas

/-! A perfect characteristic-p ring has a canonical section across a
nilpotent thickening in characteristic p. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable (R k : Type*) [CommRing R] [CharP R p]
variable [CommRing k] [CharP k p] [PerfectRing k p]

/-- If the kernel of a surjection is killed by one Frobenius power, lift
inverse Frobenius images and then take that Frobenius power. -/
def perfectNilpotentSection (q : R →+* k) (hq : Function.Surjective q)
    (n : ℕ) (hker : ∀ x : R, q x = 0 → x ^ (p ^ n) = 0) : k →+* R := by
  let F : k ≃+* k := (iterateFrobeniusEquiv k p n).symm
  let z (x : k) : R := Classical.choose (hq (F x))
  have hz (x : k) : q (z x) = F x := Classical.choose_spec (hq (F x))
  have heq (a b : R) (hab : q a = q b) : a ^ (p ^ n) = b ^ (p ^ n) := by
    have hzero : q (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have h := hker (a - b) hzero
    rw [sub_pow_char_pow] at h
    exact sub_eq_zero.mp h
  have hF (x : k) : (F x) ^ (p ^ n) = x := by
    change iterateFrobeniusEquiv k p n (F x) = x
    exact RingEquiv.apply_symm_apply _ x
  exact {
    toFun := fun x => (z x) ^ (p ^ n)
    map_zero' := by
      have h := heq (z 0) 0 (by simp [hz])
      have hp : p ^ n ≠ 0 := pow_ne_zero n (Fact.out : Nat.Prime p).ne_zero
      simpa [zero_pow hp] using h
    map_one' := by
      have h := heq (z 1) 1 (by simp [hz])
      simpa using h
    map_add' := by
      intro x y
      have h := heq (z (x + y)) (z x + z y) (by simp [hz])
      simpa only [add_pow_char_pow] using h
    map_mul' := by
      intro x y
      have h := heq (z (x * y)) (z x * z y) (by simp [hz])
      simpa only [mul_pow] using h }

theorem perfectNilpotentSection_rightInverse (q : R →+* k)
    (hq : Function.Surjective q) (n : ℕ)
    (hker : ∀ x : R, q x = 0 → x ^ (p ^ n) = 0) (x : k) :
    q (perfectNilpotentSection p R k q hq n hker x) = x := by
  let F : k ≃+* k := (iterateFrobeniusEquiv k p n).symm
  change q ((Classical.choose (hq (F x))) ^ (p ^ n)) = x
  rw [map_pow, Classical.choose_spec (hq (F x))]
  change iterateFrobeniusEquiv k p n (F x) = x
  exact RingEquiv.apply_symm_apply _ x

/-- The section is independent of representatives: a perfect ring has at
most one ring section across a uniformly nilpotent characteristic-p kernel. -/
theorem perfectNilpotentSection_unique (q : R →+* k)
    (hq : Function.Surjective q) (n : ℕ)
    (hker : ∀ x : R, q x = 0 → x ^ (p ^ n) = 0)
    (s : k →+* R) (hs : q.comp s = RingHom.id k) :
    s = perfectNilpotentSection p R k q hq n hker := by
  let t := perfectNilpotentSection p R k q hq n hker
  apply RingHom.ext
  intro x
  let F : k ≃+* k := (iterateFrobeniusEquiv k p n).symm
  have hF : (F x) ^ (p ^ n) = x := by
    change iterateFrobeniusEquiv k p n (F x) = x
    exact RingEquiv.apply_symm_apply _ x
  have hqeq : q (s (F x)) = q (t (F x)) := by
    have hsrc := congrArg (fun f : k →+* k => f (F x)) hs
    have htgt := perfectNilpotentSection_rightInverse p R k q hq n hker (F x)
    exact hsrc.trans htgt.symm
  have heq : (s (F x)) ^ (p ^ n) = (t (F x)) ^ (p ^ n) := by
    have hzero : q (s (F x) - t (F x)) = 0 := by
      rw [map_sub, hqeq, sub_self]
    have h := hker _ hzero
    rw [sub_pow_char_pow] at h
    exact sub_eq_zero.mp h
  calc
    s x = s ((F x) ^ (p ^ n)) := congrArg s hF.symm
    _ = (s (F x)) ^ (p ^ n) := map_pow _ _ _
    _ = (t (F x)) ^ (p ^ n) := heq
    _ = t ((F x) ^ (p ^ n)) := (map_pow t _ _).symm
    _ = t x := congrArg t hF

/-- Nilpotence of the kernel supplies the uniform Frobenius bound. -/
theorem exists_perfectNilpotentSection (p : ℕ) [Fact p.Prime]
    [CharP R p] [CharP k p] [PerfectRing k p] (q : R →+* k)
    (hq : Function.Surjective q) (hnil : IsNilpotent (RingHom.ker q)) :
    ∃ s : k →+* R, q.comp s = RingHom.id k := by
  obtain ⟨n, hn⟩ := hnil
  have hpow : ∀ x : R, q x = 0 → x ^ (p ^ n) = 0 := by
    intro x hx
    have hmem : x ∈ RingHom.ker q := hx
    have hle : n ≤ p ^ n :=
      (Nat.lt_pow_self (Nat.Prime.one_lt (Fact.out : Nat.Prime p))).le
    have hm : x ^ (p ^ n) ∈ (RingHom.ker q) ^ n :=
      (Ideal.pow_le_pow_right hle) (Ideal.pow_mem_pow hmem _)
    rw [hn] at hm
    simpa using hm
  refine ⟨perfectNilpotentSection p R k q hq n hpow, ?_⟩
  ext x
  exact perfectNilpotentSection_rightInverse p R k q hq n hpow x

end
end LeanNTBench.PAdicHodge
