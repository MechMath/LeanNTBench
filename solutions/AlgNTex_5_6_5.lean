/- @problem
id:          NT-9026
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 5.6.5
difficulty:  unrated
origin:      LeanANT@043bb01:LeanANT/AlgNTex_5_6_5.lean
status:      accepted
targets:     instance#1, root_integral, algNTex_5_6_5
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/22 https://github.com/ahhwuhu/LeanANT/pull/117
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_5_6_5

set_option backward.isDefEq.respectTransparency false

open NumberField Polynomial

/-- The minimal polynomial of $\sqrt{-3}$ we are studying in this problem. -/
noncomputable abbrev f : ℚ[X] := X ^ 2 + 3

instance : Fact (Irreducible f) where
  out := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · have hd : f.natDegree = 2 := by
        rw [f, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by norm_num)]
        simp
      simp [hd]
    · intro x hx
      simp [f, Polynomial.IsRoot.def] at hx
      nlinarith [sq_nonneg x]

/-- The field of $\mathbb{Q} (\sqrt{-3})$, consturcted by adjoining a root of $f$. -/
noncomputable abbrev K := AdjoinRoot f

/-- Any root of $f$ is in the ring of integers $\mathcal{O}_{K}$. -/
private theorem root_relation : (AdjoinRoot.root f) ^ 2 + 3 = 0 := by
  have h := AdjoinRoot.eval₂_root f
  simpa [f] using h

lemma root_integral : IsIntegral ℤ (AdjoinRoot.root f) := by
  refine ⟨X^2+3, ?_, ?_⟩
  · monicity; norm_num
  · simpa using root_relation

private noncomputable def ζ : K := (AdjoinRoot.root f - 1) / 2

private theorem zeta_relation : ζ^2+ζ+1=0 := by
  dsimp [ζ]
  linear_combination (1/4 : K) * root_relation

private theorem zeta_primitive : IsPrimitiveRoot ζ 3 := by
  have hp : ζ^3=1 := by linear_combination (ζ-1)*zeta_relation
  have hn : ζ ≠ 1 := by intro h; have hh := zeta_relation; rw [h] at hh; norm_num at hh
  apply IsPrimitiveRoot.iff_orderOf.mpr
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one hp) with h | h
  · exact (hn (orderOf_eq_one_iff.mp h)).elim
  · exact h

private instance cyclotomic : IsCyclotomicExtension {3} ℚ K := by
  apply (IsCyclotomicExtension.iff_adjoin_eq_top {3} ℚ K).mpr
  refine ⟨?_, ?_⟩
  · intro n hn _
    have hn3 : n=3 := by simpa using hn
    subst n
    exact ⟨ζ,zeta_primitive⟩
  · apply top_unique
    apply le_trans (le_of_eq (AdjoinRoot.adjoinRoot_eq_top (f := f)).symm)
    apply Algebra.adjoin_le
    intro x hx
    have hxroot : x = AdjoinRoot.root f := by simpa using hx
    subst x
    let S := Algebra.adjoin ℚ {b : K | ∃ n : ℕ, n ∈ ({3} : Set ℕ) ∧ n ≠ 0 ∧ b ^ n = 1}
    have hz : ζ ∈ S := Algebra.subset_adjoin ⟨3, by simp, by norm_num, zeta_primitive.pow_eq_one⟩
    have hh : (2 : K) * ζ + 1 ∈ S := S.add_mem
      (S.mul_mem (by exact S.algebraMap_mem (2 : ℚ)) hz)
      (by exact S.algebraMap_mem (1 : ℚ))
    convert hh using 1
    dsimp [ζ]
    field_simp
    ring

/--
Compute the different $\mathcal{D}$ of $K=\mathbb{Q}(\sqrt{-3})$.
The answer is $(√{-3})$.
-/
theorem algNTex_5_6_5 :
    differentIdeal ℤ (𝓞 K) = Ideal.span {⟨AdjoinRoot.root f, root_integral⟩} := by
  letI : IsScalarTower ℤ (𝓞 K) K := IsScalarTower.of_algebraMap_eq fun x => by simp
  let ω : 𝓞 K := zeta_primitive.toInteger
  have hint : Algebra.adjoin ℤ {ω} = ⊤ := by
    simpa [ω] using zeta_primitive.integralPowerBasis.adjoin_gen_eq_top
  have hfield : Algebra.adjoin ℚ {algebraMap (𝓞 K) K ω} = ⊤ := by
    simpa [ω] using IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := ℚ) zeta_primitive
  have hh := conductor_mul_differentIdeal ℤ ℚ K ω hfield
  rw [conductor_eq_top_of_adjoin_eq_top hint, Ideal.top_mul] at hh
  have hmin : minpoly ℤ ω = X^2+X+1 := by
    have h := Polynomial.cyclotomic_eq_minpoly zeta_primitive (by norm_num : 0<3)
    have hm := minpoly.algHom_eq (IsScalarTower.toAlgHom ℤ (𝓞 K) K) (by exact Subtype.val_injective) ω
    simpa [ω] using hm.symm.trans h.symm
  rw [hmin] at hh
  have he : aeval ω (derivative (X^2+X+1 : ℤ[X])) =
      (⟨AdjoinRoot.root f, root_integral⟩ : 𝓞 K) := by
    have hd : derivative (X^2+X+1 : ℤ[X]) = C 2 * X + 1 := by
      simp [Polynomial.derivative_pow]
    rw [hd]
    simp only [Polynomial.aeval_add, Polynomial.aeval_mul, Polynomial.aeval_C,
      Polynomial.aeval_X, map_one]
    apply RingOfIntegers.ext
    simp [ω, ζ, map_ofNat]
    field_simp
    ring
  rw [he] at hh
  exact hh

end AlgNTex_5_6_5
