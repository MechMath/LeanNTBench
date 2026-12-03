/- @problem
id:          NT-0078
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex5
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/AtiyahMacdonald_Ch4_Ex5.lean
status:      in-review
targets:     statement_a, statement_b, statement_c
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/87
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch4_Ex5




/- ═══════════════ [AM 4.5] K[x,y,z]: 𝔭₁𝔭₂ = 𝔭₁ ∩ 𝔭₂ ∩ 𝔪² reduced primary decomposition ═══════════════ -/

namespace AM_4_ex5

open MvPolynomial

variable (K : Type*) [Field K]

/- The polynomial ring `K[x, y, z]` is `MvPolynomial (Fin 3) K`, with
`x = X 0`, `y = X 1`, `z = X 2`. -/

/-- `𝔭₁ = (x, y)`. -/
noncomputable def 𝔭₁ : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {X 0, X 1}

/-- `𝔭₂ = (x, z)`. -/
noncomputable def 𝔭₂ : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {X 0, X 2}

/-- `𝔪 = (x, y, z)`. -/
noncomputable def 𝔪 : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {X 0, X 1, X 2}

/-- `𝔞 = 𝔭₁𝔭₂` (product of ideals). -/
noncomputable def 𝔞 : Ideal (MvPolynomial (Fin 3) K) := 𝔭₁ K * 𝔭₂ K

/-- A *reduced* primary decomposition `𝔞 = q₁ ∩ ⋯ ∩ qₙ` (A&M p. 51–52): each `q i` is
primary, the radicals `r(q i)` are all distinct, and no `q i` contains the intersection
of the others. -/
def IsReducedPrimaryDecomposition {R : Type*} [CommRing R] (𝔟 : Ideal R)
    {n : ℕ} (q : Fin n → Ideal R) : Prop :=
  (∀ i, (q i).IsPrimary) ∧ 𝔟 = ⨅ i, q i ∧
    (Function.Injective fun i => (q i).radical) ∧
    ∀ i, ¬ (⨅ j ≠ i, q j) ≤ q i

/-- A prime `p` *belongs to* the decomposed ideal (w.r.t. the decomposition `q`) if
`p = r(q i)` for some `i`. -/
def BelongsTo {R : Type*} [CommRing R] {n : ℕ} (q : Fin n → Ideal R) (p : Ideal R) :
    Prop :=
  ∃ i, p = (q i).radical

/-- `p` is an *isolated* prime: it belongs and is a minimal element of the set of
belonging primes (A&M p. 52). -/
def IsIsolatedPrime {R : Type*} [CommRing R] {n : ℕ} (q : Fin n → Ideal R)
    (p : Ideal R) : Prop :=
  BelongsTo q p ∧ ∀ p', BelongsTo q p' → ¬ p' < p

/-- `p` is an *embedded* prime: it belongs and is not minimal (A&M p. 52). -/
def IsEmbeddedPrime {R : Type*} [CommRing R] {n : ℕ} (q : Fin n → Ideal R)
    (p : Ideal R) : Prop :=
  BelongsTo q p ∧ ∃ p', BelongsTo q p' ∧ p' < p

/-- **A&M Ch 4, Ex 5 (preliminary claims).** "In the polynomial ring `K[x, y, z]` where
`K` is a field and `x, y, z` are independent indeterminates, let `𝔭₁ = (x, y)`,
`𝔭₂ = (x, z)`, `𝔪 = (x, y, z)`; `𝔭₁` and `𝔭₂` are prime, and `𝔪` is maximal." -/
theorem statement_a : (𝔭₁ K).IsPrime ∧ (𝔭₂ K).IsPrime ∧ (𝔪 K).IsMaximal := by
  sorry

/-- **A&M Ch 4, Ex 5 (main claim).** "Let `𝔞 = 𝔭₁𝔭₂`.  Show that
`𝔞 = 𝔭₁ ∩ 𝔭₂ ∩ 𝔪²` is a reduced primary decomposition of `𝔞`." -/
theorem statement_b :
    𝔞 K = 𝔭₁ K ⊓ 𝔭₂ K ⊓ 𝔪 K ^ 2 ∧
      IsReducedPrimaryDecomposition (𝔞 K) ![𝔭₁ K, 𝔭₂ K, 𝔪 K ^ 2] := by
  sorry

/-- **A&M Ch 4, Ex 5 (final question).** "Which components are isolated and which are
embedded?"  Answer: the primes belonging to `𝔞` are `r(𝔭₁) = 𝔭₁`, `r(𝔭₂) = 𝔭₂` and
`r(𝔪²) = 𝔪`; the components `𝔭₁`, `𝔭₂` are isolated and `𝔪²` (with prime `𝔪`) is
embedded. -/
theorem statement_c :
    IsIsolatedPrime ![𝔭₁ K, 𝔭₂ K, 𝔪 K ^ 2] (𝔭₁ K) ∧
      IsIsolatedPrime ![𝔭₁ K, 𝔭₂ K, 𝔪 K ^ 2] (𝔭₂ K) ∧
      IsEmbeddedPrime ![𝔭₁ K, 𝔭₂ K, 𝔪 K ^ 2] (𝔪 K) := by
  sorry

end AM_4_ex5

end AtiyahMacdonald_Ch4_Ex5
