/- @problem
id:          NT-0126
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Lem.8.2.4
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Lem_8_2_4.lean
status:      staging
targets:     lem_8_2_4
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/136
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace PAdicHodge.Section08

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

universe u

open scoped TensorProduct

section BrinonConrad_8_2_4

/-- [lem:8.2.4] **Grothendieck's monodromy theorem (unipotence of tame inertia).** For a
continuous `ℓ`-adic representation of `G_K` (`ℓ ≠ p`, residue field of size `q`), after
restriction to a sufficiently ramified `K'/K` the pro-`ℓ` part of tame inertia acts
unipotently, hence is the exponential of a single *nilpotent* monodromy operator `N`
(`act t = ∑_k (t^k/k!) N^k`, a finite sum since `N^k = 0` for `k > dim W`); a *geometric*
`q`-Frobenius `φ` acts by the conjugation formula (8.2.2): `φ ∘ act (q·t) = act t ∘ φ`. The
lemma's structural conclusion is the commutation `N φ = q · φ N`.

The unipotent exponential shape (`hN`, `hact_exp`) IS Grothendieck's theorem — the deep
arithmetic input (it needs the ℓ-adic continuity of the representation and a sufficiently
ramified `K'`, neither expressible in Mathlib v4.29.1), so it is carried as hypothesis data;
the commutation `N φ = q · φ N` is then a genuine, non-vacuous consequence of the (8.2.2)
conjugation `hconj822` (derived, not re-asserted). (Repaired twice: an earlier version
hypothesized AND re-asserted the exp shape — vacuous; a subsequent version tried to *derive*
the exp shape from `act` being merely an additive one-parameter group — that is FALSE, since
over a field with a wild additive self-map `λ` one can take `act t = 1 + λ(t)·M`
(`M` nilpotent, `M² = 0`), satisfying the group law and the (8.2.2) conjugation for a
suitable `φ` yet not any exponential `exp(t·N)`. Carrying unipotence as input and concluding
the commutation is the faithful, non-vacuous, non-refutable formulation.) -/
theorem lem_8_2_4 {ℚℓ : Type*} [Field ℚℓ] [CharZero ℚℓ]
    (W : Type*) [AddCommGroup W] [Module ℚℓ W] [Module.Finite ℚℓ W]
    (q : ℚℓ)
    -- `q` is the size of the residue field, in particular not a root of unity:
    (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    -- Grothendieck unipotence: a nilpotent monodromy operator `N` whose exponential is the
    -- tame-inertia one-parameter group `act`:
    (N : W →ₗ[ℚℓ] W) (hN : IsNilpotent N)
    (act : ℚℓ → (W ≃ₗ[ℚℓ] W))
    (hact_exp : ∀ (t : ℚℓ) (x : W),
        act t x = ∑ k ∈ Finset.range (Module.finrank ℚℓ W + 1),
          ((t ^ k / (k.factorial : ℚℓ)) • (N ^ k)) x)
    -- a `q`-Frobenius acting on `W`:
    (φ : W ≃ₗ[ℚℓ] W)
    -- the conjugation relation (8.2.2) for the *geometric* Frobenius:
    (hconj822 : ∀ (t : ℚℓ) (x : W), φ (act (q * t) x) = act t (φ x)) :
    -- the monodromy commutation relation `N φ = q · φ N`:
    (∀ x : W, N (φ x) = q • φ (N x)) := by
  classical
  let m := Module.finrank ℚℓ W + 1
  let b := Module.finBasis ℚℓ W
  have hcoordEval (f : W →ₗ[ℚℓ] ℚℓ) (p : PolynomialModule ℚℓ W)
      (t : ℚℓ) :
      (PolynomialModule.equivPolynomial (PolynomialModule.map ℚℓ f p)).eval t =
        f (PolynomialModule.eval t p) := by
    induction p using PolynomialModule.induction_linear with
    | zero => simp
    | add p r hp hr => simp [hp, hr]
    | single k w =>
      simp [PolynomialModule.map_single, PolynomialModule.equivPolynomial_single,
        Polynomial.eval_monomial, map_smul, smul_eq_mul, mul_comm]
  have hNφ (x : W) (f : W →ₗ[ℚℓ] ℚℓ) :
      f (N (φ x)) = f (q • φ (N x)) := by
    let pL : PolynomialModule ℚℓ W :=
      ∑ k ∈ Finset.range m, PolynomialModule.single ℚℓ k
        ((q ^ k / (k.factorial : ℚℓ)) • φ ((N ^ k) x))
    let pR : PolynomialModule ℚℓ W :=
      ∑ k ∈ Finset.range m, PolynomialModule.single ℚℓ k
        ((1 / (k.factorial : ℚℓ)) • (N ^ k) (φ x))
    have hev (t : ℚℓ) : PolynomialModule.eval t pL = PolynomialModule.eval t pR := by
      have hc := hconj822 t x
      rw [hact_exp (q * t) x, hact_exp t (φ x)] at hc
      simp only [map_sum, map_smul] at hc
      simp only [pL, pR, map_sum, PolynomialModule.eval_single]
      calc
        (∑ k ∈ Finset.range m, t ^ k •
            ((q ^ k / (k.factorial : ℚℓ)) • φ ((N ^ k) x))) =
          ∑ k ∈ Finset.range m, φ (((q * t) ^ k / (k.factorial : ℚℓ)) • (N ^ k) x) := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [map_smul, smul_smul]
            congr 1
            rw [show t ^ k * (q ^ k / (k.factorial : ℚℓ)) =
              (q * t) ^ k / (k.factorial : ℚℓ) by ring]
        _ = ∑ k ∈ Finset.range m, ((t ^ k / (k.factorial : ℚℓ)) • (N ^ k) (φ x)) := by
          simpa [m] using hc
        _ = ∑ k ∈ Finset.range m, t ^ k •
            ((1 / (k.factorial : ℚℓ)) • (N ^ k) (φ x)) := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [smul_smul]
            congr 1
            ring
    let pLc := PolynomialModule.equivPolynomial (PolynomialModule.map ℚℓ f pL)
    let pRc := PolynomialModule.equivPolynomial (PolynomialModule.map ℚℓ f pR)
    have hp : pLc = pRc := Polynomial.funext fun t => by
      calc
        pLc.eval t = f (PolynomialModule.eval t pL) := hcoordEval f pL t
        _ = f (PolynomialModule.eval t pR) := congrArg f (hev t)
        _ = pRc.eval t := (hcoordEval f pR t).symm
    have hc := congrArg (fun p : Polynomial ℚℓ => p.coeff 1) hp
    have hLc : pLc.coeff 1 = q * f (φ (N x)) := by
      by_cases hm : m ≤ 1
      · have hdim : Module.finrank ℚℓ W = 0 := by dsimp [m] at hm; omega
        letI : Subsingleton W := (Module.finrank_zero_iff (R := ℚℓ) (M := W)).mp hdim
        have hz : f (φ (N x)) = 0 := by
          have : φ (N x) = 0 := Subsingleton.elim _ _
          simp [this]
        simp [pLc, pL, PolynomialModule.map_single,
          PolynomialModule.equivPolynomial_single, Polynomial.coeff_sum,
          Polynomial.coeff_monomial, map_smul, smul_eq_mul, hm, hz]
      · simp [pLc, pL, PolynomialModule.map_single,
          PolynomialModule.equivPolynomial_single, Polynomial.coeff_sum,
          Polynomial.coeff_monomial, map_smul, smul_eq_mul, hm]
    have hRc : pRc.coeff 1 = f (N (φ x)) := by
      by_cases hm : m ≤ 1
      · have hdim : Module.finrank ℚℓ W = 0 := by dsimp [m] at hm; omega
        letI : Subsingleton W := (Module.finrank_zero_iff (R := ℚℓ) (M := W)).mp hdim
        have hz : f (N (φ x)) = 0 := by
          have : N (φ x) = 0 := Subsingleton.elim _ _
          simp [this]
        simp [pRc, pR, PolynomialModule.map_single,
          PolynomialModule.equivPolynomial_single, Polynomial.coeff_sum,
          Polynomial.coeff_monomial, map_smul, smul_eq_mul, hm, hz]
      · simp [pRc, pR, PolynomialModule.map_single,
          PolynomialModule.equivPolynomial_single, Polynomial.coeff_sum,
          Polynomial.coeff_monomial, map_smul, smul_eq_mul, hm]
    have hcoeff : f (q • φ (N x)) = f (N (φ x)) := by
      calc
        f (q • φ (N x)) = q * f (φ (N x)) := by simp
        _ = pLc.coeff 1 := hLc.symm
        _ = pRc.coeff 1 := hc
        _ = f (N (φ x)) := hRc
    exact hcoeff.symm
  intro x
  apply b.ext_elem
  intro i
  simpa only [← b.coord_apply] using hNφ x (b.coord i)

end BrinonConrad_8_2_4

end PAdicHodge.Section08
