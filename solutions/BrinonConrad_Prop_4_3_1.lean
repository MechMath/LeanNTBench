/- @problem
id:          NT-0130
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Prop.4.3.1
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Prop_4_3_1.lean
status:      in-review
targets:     prop_4_3_1, prop_4_3_1'
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/140
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Prop_4_3_1


namespace PAdicHodge.Section04

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped BigOperators Pointwise

/-- The tilt / inverse-perfection `R(A) = lim_{x ↦ xᵖ} A` of an `F_p`-algebra `A`:
sequences `(x₀, x₁, …)` with `x_{i+1}^p = x_i`. This is a perfect `F_p`-algebra,
final among perfect `F_p`-algebras mapping to `A`. (4.2.1 in the source.)

This is exactly Mathlib's `Perfection A p` (`Mathlib.RingTheory.Perfection`,
`{ f : ℕ → A // ∀ n, f (n + 1) ^ p = f n }` with its canonical `CommRing` structure);
we keep the book name `Tilt` as a (reducible) alias. -/
abbrev Tilt (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [CharP A p] : Type _ :=
  Perfection A p

/-- The canonical projection `R(A) → A`, `(xᵢ) ↦ x₀`. -/
def Tilt.proj (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [CharP A p] :
    Tilt p A → A := fun f => f.1 0

/-! ## §4.3 Properties of R -/

section BrinonConrad_4_3_1

private theorem adicComplete_of_power_le {O : Type*} [CommRing O]
    (I J : Ideal O) [IsAdicComplete I O] (hIJ : I ≤ J) (N : ℕ) (hN : J ^ N ≤ I) :
    IsAdicComplete J O := by
  have hpow (n : ℕ) : J ^ (N * n) ≤ I ^ n := by
    rw [pow_mul]
    exact pow_le_pow_left' hN n
  haveI : IsHausdorff J O := by
    constructor
    intro x hx
    apply IsHausdorff.haus (I := I) (M := O) inferInstance x
    intro n
    have h := hx (N * n)
    simp only [smul_eq_mul, Ideal.mul_top] at h ⊢
    exact h.mono (hpow n)
  haveI : IsPrecomplete J O := by
    constructor
    intro f hf
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) (M := O) inferInstance
      (f := fun n => f (N * n)) (fun {m n} hmn => by
        have h := hf (Nat.mul_le_mul_left N hmn)
        simp only [smul_eq_mul, Ideal.mul_top] at h ⊢
        exact h.mono (hpow m))
    refine ⟨L, fun n => ?_⟩
    have hL' := hL n
    simp only [smul_eq_mul, Ideal.mul_top] at hL' ⊢
    have hlarge : n ≤ N * n ∨ N = 0 := by
      by_cases h : N = 0
      · exact Or.inr h
      · exact Or.inl (by simpa using Nat.mul_le_mul_right n (Nat.one_le_iff_ne_zero.mpr h))
    rcases hlarge with hn | hzero
    · have hfn := hf hn
      simp only [smul_eq_mul, Ideal.mul_top] at hfn
      exact hfn.trans (hL'.mono (pow_le_pow_left' hIJ n))
    · have hItop : I = ⊤ := by apply top_unique; simpa [hzero] using hN
      haveI : Subsingleton O := by
        have hh : IsHausdorff (⊤ : Ideal O) O := hItop ▸ inferInstance
        exact hh.subsingleton
      rw [Subsingleton.elim (f n) L]
  exact IsAdicComplete.mk

set_option backward.isDefEq.respectTransparency false in
private theorem perfection_reduction_bijective (p : ℕ) [Fact p.Prime]
    (O : Type*) [CommRing O] (I : Ideal O) [CharP (O ⧸ I) p]
    [IsAdicComplete I O] :
    Function.Bijective (Perfection.mapMonoidHom p (Ideal.Quotient.mk I).toMonoidHom) := by
  constructor
  · intro x y hxy
    apply Perfection.extMonoid
    intro n
    apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
    intro m
    simp only [smul_eq_mul, Ideal.mul_top]
    have hc : (Ideal.Quotient.mk I) (x.1 (n + m)) =
        (Ideal.Quotient.mk I) (y.1 (n + m)) := congrArg (fun z => z.1 (n + m)) hxy
    have hp := (SModEq.pow_pow_add_one (I.natCast_mem_of_charP_quotient p)
      (SModEq.idealQuotientMk.mpr hc) m).mono (Ideal.pow_le_pow_right (show m ≤ m + 1 by omega))
    change (Perfection.coeffMonoidHom O p (n + m) x) ^ p ^ m ≡
      (Perfection.coeffMonoidHom O p (n + m) y) ^ p ^ m [SMOD I ^ m] at hp
    simpa only [Perfection.coeffMonoidHom_pow_p_pow'] using hp
  · intro x
    let b : ℕ → O := fun n => Perfection.teichmuller₀ p I
      ((frobeniusEquiv (Perfection (O ⧸ I) p) p).symm^[n] x)
    have hb (n : ℕ) : b (n + 1) ^ p = b n := by
      simp only [b, Function.iterate_succ_apply']
      rw [← map_pow, frobeniusEquiv_symm_pow_p]
    refine ⟨⟨b, hb⟩, ?_⟩
    apply Perfection.ext
    intro n
    change Ideal.Quotient.mk I (b n) = _
    simp [b, Perfection.mk_teichmuller₀]

set_option backward.isDefEq.respectTransparency false in
private theorem teich_zero_iff (p : ℕ) [Fact p.Prime]
    (O : Type*) [CommRing O] [IsDomain O] (I : Ideal O) [CharP (O ⧸ I) p]
    [IsAdicComplete I O] (x : Perfection (O ⧸ I) p) :
    Perfection.teichmuller₀ p I x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    apply Perfection.ext
    intro n
    let y := (frobeniusEquiv (Perfection (O ⧸ I) p) p).symm^[n] x
    have hpow : y ^ p ^ n = x :=
      iterate_frobeniusEquiv_symm_pow_p_pow _ p x n
    have hy : Perfection.teichmuller₀ p I y = 0 := by
      apply eq_zero_of_pow_eq_zero
      rw [← map_pow, hpow, hx]
    have hc := congrArg (Ideal.Quotient.mk I) hy
    simpa [y] using hc
  · rintro rfl
    exact map_zero _

set_option backward.isDefEq.respectTransparency false in
private theorem perfection_quotient_isDomain (p : ℕ) [Fact p.Prime]
    (O : Type*) [CommRing O] [IsDomain O] (I : Ideal O) [CharP (O ⧸ I) p]
    [IsAdicComplete I O] : IsDomain (Perfection (O ⧸ I) p) := by
  haveI : Nontrivial (Perfection (O ⧸ I) p) :=
    CharP.nontrivial_of_char_ne_one (Fact.out : Nat.Prime p).ne_one
  haveI : NoZeroDivisors (Perfection (O ⧸ I) p) := ⟨by
    intro x y hxy
    have hz := congrArg (Perfection.teichmuller₀ p I) hxy
    simp only [map_mul, map_zero, mul_eq_zero, teich_zero_iff p O I] at hz
    exact hz⟩
  exact NoZeroDivisors.to_isDomain _

/-- [prop:4.3.1] Let `𝒪` be `p`-adically separated and complete, and `𝔞 ⊇ p𝒪` an
ideal with `𝔞^N ⊆ p𝒪` for some `N` (so the `𝔞`-adic and `p`-adic topologies agree).
The multiplicative map `lim_{x ↦ xᵖ} 𝒪 → R(𝒪/𝔞)`, `(x^{(n)}) ↦ (x^{(n)} mod 𝔞)`, is
bijective, with explicit inverse via the limits `ℓ_n(x) = lim_m x̂_{n+m}^{p^m}`. In
particular `R(𝒪/p𝒪) → R(𝒪/𝔞)` is an isomorphism, a domain if `𝒪` is. -/
theorem prop_4_3_1 (p : ℕ) [Fact p.Prime] (𝒪 : Type*) [CommRing 𝒪]
    [IsAdicComplete (Ideal.span {(p : 𝒪)}) 𝒪]
    (𝔞 : Ideal 𝒪) (hpa : Ideal.span {(p : 𝒪)} ≤ 𝔞)
    (N : ℕ) (haN : 𝔞 ^ N ≤ Ideal.span {(p : 𝒪)})
    [CharP (𝒪 ⧸ 𝔞) p]
    -- the multiplicative limit-map `lim_{x↦xᵖ} 𝒪 → R(𝒪/𝔞)`.
    (Φ : {f : ℕ → 𝒪 // ∀ i, f (i + 1) ^ p = f i} → (Tilt p (𝒪 ⧸ 𝔞)))
    (hΦ : ∀ x n, (Φ x).1 n = Ideal.Quotient.mk 𝔞 (x.1 n)) :
    Function.Bijective Φ := by
  haveI := adicComplete_of_power_le (Ideal.span {(p : 𝒪)}) 𝔞 hpa N haN
  have heq : Φ = Perfection.mapMonoidHom p (Ideal.Quotient.mk 𝔞).toMonoidHom := by
    funext x
    exact Subtype.ext (funext (hΦ x))
  rw [heq]
  exact perfection_reduction_bijective p 𝒪 𝔞

/-- [prop:4.3.1'] The induced map `Ψ : R(𝒪/p𝒪) → R(𝒪/𝔞)` is a ring isomorphism, and
the common ring is a domain if `𝒪` is. `Ψ` is *pinned* as the natural componentwise
reduction map (each component reduces along `p𝒪 ≤ 𝔞`), rather than asserting a bare
`Nonempty` of ring isomorphisms as in the earlier formalization. -/
theorem prop_4_3_1' (p : ℕ) [Fact p.Prime] (𝒪 : Type*) [CommRing 𝒪]
    [IsAdicComplete (Ideal.span {(p : 𝒪)}) 𝒪]
    (𝔞 : Ideal 𝒪) (hpa : Ideal.span {(p : 𝒪)} ≤ 𝔞)
    (N : ℕ) (haN : 𝔞 ^ N ≤ Ideal.span {(p : 𝒪)})
    [CharP (𝒪 ⧸ Ideal.span {(p : 𝒪)}) p] [CharP (𝒪 ⧸ 𝔞) p]
    -- `Ψ` is the natural componentwise map: on each component it is the canonical
    -- factor map `𝒪/p𝒪 → 𝒪/𝔞` (pinned on representatives).
    (Ψ : Tilt p (𝒪 ⧸ Ideal.span {(p : 𝒪)}) → Tilt p (𝒪 ⧸ 𝔞))
    (hΨ : ∀ (x : Tilt p (𝒪 ⧸ Ideal.span {(p : 𝒪)})) (n : ℕ) (y : 𝒪),
      x.1 n = Ideal.Quotient.mk (Ideal.span {(p : 𝒪)}) y →
      (Ψ x).1 n = Ideal.Quotient.mk 𝔞 y) :
    Function.Bijective Ψ ∧ (IsDomain 𝒪 → IsDomain (Tilt p (𝒪 ⧸ 𝔞))) := by
  haveI := adicComplete_of_power_le (Ideal.span {(p : 𝒪)}) 𝔞 hpa N haN
  let F := Perfection.mapMonoidHom p
    (Ideal.Quotient.mk (Ideal.span {(p : 𝒪)})).toMonoidHom
  let G := Perfection.mapMonoidHom p (Ideal.Quotient.mk 𝔞).toMonoidHom
  have hF := perfection_reduction_bijective p 𝒪 (Ideal.span {(p : 𝒪)})
  have hG := perfection_reduction_bijective p 𝒪 𝔞
  have hcomp (x : Perfection 𝒪 p) : Ψ (F x) = G x := by
    apply Subtype.ext
    funext n
    exact hΨ (F x) n (x.1 n) rfl
  constructor
  · constructor
    · intro x y hxy
      obtain ⟨a, rfl⟩ := hF.surjective x
      obtain ⟨b, rfl⟩ := hF.surjective y
      rw [hcomp, hcomp] at hxy
      exact congrArg F (hG.injective hxy)
    · intro y
      obtain ⟨a, ha⟩ := hG.surjective y
      exact ⟨F a, (hcomp a).trans ha⟩
  · intro hO
    letI := hO
    exact perfection_quotient_isDomain p 𝒪 𝔞

end BrinonConrad_4_3_1

end PAdicHodge.Section04

end BrinonConrad_Prop_4_3_1
