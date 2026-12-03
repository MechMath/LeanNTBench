/- @problem
id:          NT-0076
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex2
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/AtiyahMacdonald_Ch4_Ex2.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/85
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch4_Ex2




/- ═══════════════ [AM 4.2] 𝔞 = r(𝔞) ⇒ no embedded primes ═══════════════ -/

namespace AM_4_ex2

variable {A : Type*} [CommRing A]

/-- A *reduced* (minimal) primary decomposition `𝔞 = q₁ ∩ ⋯ ∩ qₙ` (A&M p. 51–52): each
`q i` is primary, the radicals `r(q i)` are all distinct, and no `q i` contains the
intersection of the others (`q i ⊉ ⋂_{j ≠ i} q j`). -/
def IsReducedPrimaryDecomposition (𝔞 : Ideal A) {n : ℕ} (q : Fin n → Ideal A) : Prop :=
  (∀ i, (q i).IsPrimary) ∧ 𝔞 = ⨅ i, q i ∧
    (Function.Injective fun i => (q i).radical) ∧
    ∀ i, ¬ (⨅ j ≠ i, q j) ≤ q i

/-- A prime `p` *belongs to* `𝔞` (with respect to the given reduced primary
decomposition `q`) if `p = r(q i)` for some `i` (A&M p. 52; by the 1st uniqueness
theorem (4.5) this set of primes is independent of the decomposition). -/
def BelongsTo {n : ℕ} (q : Fin n → Ideal A) (p : Ideal A) : Prop :=
  ∃ i, p = (q i).radical

/-- `p` is an *embedded* prime ideal of `𝔞` (w.r.t. the decomposition `q`): `p` belongs
to `𝔞` and is not a minimal element of the set of primes belonging to `𝔞` (A&M p. 52). -/
def IsEmbeddedPrime {n : ℕ} (q : Fin n → Ideal A) (p : Ideal A) : Prop :=
  BelongsTo q p ∧ ∃ p', BelongsTo q p' ∧ p' < p

/-- **A&M Ch 4, Ex 2.** "If `𝔞 = r(𝔞)`, then `𝔞` has no embedded prime ideals."
(Implicitly `𝔞` is decomposable, i.e. has a (reduced) primary decomposition, so that
the primes belonging to `𝔞` — and among them the embedded ones — are defined.) -/
theorem statement (𝔞 : Ideal A) (hrad : 𝔞.radical = 𝔞)
    {n : ℕ} (q : Fin n → Ideal A) (hq : IsReducedPrimaryDecomposition 𝔞 q)
    (p : Ideal A) : ¬ IsEmbeddedPrime q p := by
  sorry

end AM_4_ex2

end AtiyahMacdonald_Ch4_Ex2
