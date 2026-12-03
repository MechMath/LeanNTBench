/- @problem
id:          NT-0369
book:        Neukirch_VII
source:      Neukirch, Algebraic Number Theory, Ch. VII, 6.Ex1
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_VII_6_Ex1.lean
status:      in-review
targets:     exercise_6_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/378
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_VII_6_Ex1




namespace Neukirch.Chapter7.Section6

open scoped Classical Real Complex nonZeroDivisors
open NumberField IsDedekindDomain

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [NumberField K]
  [Module.Free ℤ R] [Module.Finite ℤ R]

/-- **(6.3) Definition.** Let `χ_f` be a character of `(𝒪/m)*` and `y ∈ m⁻¹𝔡⁻¹`,
where `𝔡` is the different of `K|ℚ`.  The **Gauss sum** of `χ_f` is
`τ_m(χ_f, y) = ∑_{x mod m, (x,m)=1} χ_f(x) e^{2πi Tr(xy)}`, where `x` ranges over
a system of representatives of `(𝒪/m)*` (Neukirch p. 473).

Faithful encoding.  The trace `Tr : K → ℚ` of the element `x·y` evaluated to a
real number is carried as a parameter `trace : R → (R ⧸ m) → ℝ` returning
`Tr(x y)` for the representative `x` and a class; the sum is over the units of
`R ⧸ m`.  The well-definedness (independence of representatives and of `y` mod
`𝔡⁻¹`) is the content of the surrounding remark and is recorded separately.
We expose the literal finite sum over `(R⧸m)ˣ`. -/
noncomputable def def_6_3_gaussSum {m : Ideal R} [Fintype (R ⧸ m)ˣ]
    (χ_f : MulChar (R ⧸ m) ℂ)
    (traceXY : (R ⧸ m)ˣ → ℝ) : ℂ :=
  ∑ x : (R ⧸ m)ˣ, χ_f (x : R ⧸ m) * Complex.exp (2 * Real.pi * Complex.I * (traceXY x : ℂ))

/-- **(Exercise 1).** Let `m = ∏_{i=1}^r m_i` be a decomposition of `m` into
pairwise relatively prime integral ideals.  Then there are decompositions
`(𝒪/m)* ≅ ∏_{i=1}^r (𝒪/m_i)*` and `m⁻¹𝔡⁻¹ ≅ ⊕_{i=1}^r m_i⁻¹𝔡⁻¹`; and for a
character `χ_f` of `(𝒪/m)*` decomposing as `χ_f = ∏_i χ_{f,i}` with `χ_{f,i}` a
character of `(𝒪/m_i)*`, and `y ∈ m⁻¹𝔡⁻¹` with components `y_i`, one has
`τ_m(χ_f, y) = ∏_{i=1}^r τ_{m_i}(χ_{f,i}, y_i)` (Neukirch p. 484).

Faithful encoding.  For a finite family `mfac : Fin r → Ideal R` of pairwise
coprime ideals with product `m`, the CRT isomorphism
`e : (R⧸m)ˣ ≃* ∏_i (R⧸m_i)ˣ` is supplied as data, together with the
**compatibility** of the global character/trace with the components under `e`:
`χ_f(x) = ∏_i χ_{f,i}(e(x)_i)` and `Tr_Y(x) = ∑_i Tr_{I,i}(e(x)_i)`.  These two
hypotheses are load-bearing (they pin `χ_f` and `tracerY` to the CRT components);
without them the two sides of the identity would relate unrelated Gauss sums.
The Gauss sum then factors as `τ_m(χ_f) = ∏_i τ_{m_i}(χ_{f,i})` by reindexing the
finite sum along `e`. -/
theorem exercise_6_1 {r : ℕ} (mfac : Fin r → Ideal R)
    (m : Ideal R) [Fintype (R ⧸ m)ˣ] [∀ i, Fintype (R ⧸ mfac i)ˣ]
    (hm : m = ∏ i, mfac i)
    (hcop : ∀ i j, i ≠ j → IsCoprime (mfac i) (mfac j))
    (e : (R ⧸ m)ˣ ≃* ((i : Fin r) → (R ⧸ mfac i)ˣ))
    (χi : (i : Fin r) → MulChar (R ⧸ mfac i) ℂ)
    (tracerI : (i : Fin r) → (R ⧸ mfac i)ˣ → ℝ)
    (χ_f : MulChar (R ⧸ m) ℂ) (tracerY : (R ⧸ m)ˣ → ℝ)
    (hχ : ∀ x : (R ⧸ m)ˣ, χ_f (x : R ⧸ m) = ∏ i, χi i ((e x i : R ⧸ mfac i)))
    (htrace : ∀ x : (R ⧸ m)ˣ, tracerY x = ∑ i, tracerI i (e x i)) :
    def_6_3_gaussSum R χ_f tracerY =
      ∏ i, def_6_3_gaussSum R (χi i) (tracerI i) := by sorry

end Neukirch.Chapter7.Section6

end Neukirch_ANT_VII_6_Ex1
