/- @problem
id:          NT-9027
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 6.3.2
difficulty:  unrated
origin:      LeanANT@043bb01:LeanANT/AlgNTex_6_3_2.lean
status:      accepted
targets:     instance#1, algNTex_6_3_2
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/11 https://github.com/ahhwuhu/LeanANT/pull/119
reviewed_by: @Multramate @ryfeng78
defects:
-/
import solutions.ProofSupport.NT9028QuadraticEquiv
import solutions.ProofSupport.NT9027PrincipalPower
import solutions.ProofSupport.NT9027MordellArithmetic

namespace AlgNTex_6_3_2

open NumberField Polynomial

variable (k : ℕ) [NeZero k]

instance : Fact (Irreducible (X ^ 2 + C (k : ℚ))) := by infer_instance

/-- Let $k > 0$ be a squarefree positive integer. Suppose that $k \equiv 1, 2 \pmod{4}$,
and $k$ does not have the form $k = 3a^2 \pm 1$ for an integer $a$. Consider the equation
\begin{equation}
x^2 + k = y^3.
\end{equation}
Show that if $3$ does not divide the class number of $\mathbb{Q}(\sqrt{-k})$,
then this equation has no integral solution.
-/
theorem algNTex_6_3_2
  (hk_squarefree : Squarefree k)
  (hk_mod4 : k % 4 = 1 ∨ k % 4 = 2)
  (hk_not_form : ¬∃ a : ℤ, (k : ℤ) = 3 * a ^ 2 + 1 ∨ (k : ℤ) = 3 * a ^ 2 - 1)
  (h_class_number : ¬(3 ∣ (classNumber <| AdjoinRoot (X ^ 2 + C (k : ℚ)) ))) :
  ¬∃ x y : ℤ, x ^ 2 + (k : ℤ) = y ^ 3 := by
  rintro ⟨x,y,hxy⟩
  have hk1 : 1<k := by
    have hkpos := Nat.pos_of_ne_zero (NeZero.ne k)
    by_contra hle
    have hk : k=1 := by omega
    apply hk_not_form
    exact ⟨0,Or.inl (by simp [hk])⟩
  have hki : (1:ℤ)<k := by exact_mod_cast hk1
  have hsqi : Squarefree (k:ℤ) := Int.squarefree_natCast.mpr hk_squarefree
  have hmodi : (k:ℤ)%4=1 ∨ (k:ℤ)%4=2 := by exact_mod_cast hk_mod4
  let e := NT9028Equiv.equivO k hk_squarefree hk_mod4
  let a := NT9027MordellArithmetic.alpha (k:ℤ) x
  have hab : IsCoprime (e a) (e (star a)) :=
    (NT9027MordellArithmetic.alpha_coprime hsqi hmodi hxy).map e.toRingHom
  have hp : e a * e (star a) = (y : 𝓞 (NT9028Equiv.K k))^3 := by
    rw [← map_mul,NT9027MordellArithmetic.alpha_mul_star,hxy,map_intCast,Int.cast_pow]
  have hu (u : 𝓞 (NT9028Equiv.K k)) (hunit : IsUnit u) : u^3=u := by
    apply e.symm.injective
    rw [map_pow]
    exact NT9027MordellArithmetic.unit_cube hki (e.symm u) (hunit.map e.symm.toRingHom)
  obtain ⟨z,hz⟩ := NT9027PrincipalPower.cube_of_coprime_product h_class_number hu hab hp
  apply hk_not_form
  apply NT9027MordellArithmetic.cube_alpha_implies_form (e.symm z)
  apply e.injective
  simpa [map_pow] using hz


end AlgNTex_6_3_2
