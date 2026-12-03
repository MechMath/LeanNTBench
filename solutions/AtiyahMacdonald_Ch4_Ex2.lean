/- @problem
id:          NT-0076
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex2
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/AtiyahMacdonald_Ch4_Ex2.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/85
upstream:
reviewed_by:
defects:
-/
import Mathlib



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
  intro hp
  rcases hq with ⟨hprimary, hdecomp, hinj, hirred⟩
  rcases hp.1 with ⟨i, hpi⟩
  rcases hp.2 with ⟨p', ⟨j, hpj⟩, hp'lt⟩
  have hp'le : (q j).radical ≤ (q i).radical := by
    rw [← hpj, ← hpi]
    exact hp'lt.le
  have hji : j ≠ i := by
    intro hEq
    apply (ne_of_lt hp'lt)
    subst j
    simp [hpj, hpi]
  have hqj_le : q j ≤ (q i).radical :=
    (Ideal.le_radical).trans hp'le
  have hnot : ¬ (⨅ k ≠ i, q k) ≤ q i := hirred i
  have hnot' : ¬ ∀ y, y ∈ (⨅ k ≠ i, q k) → y ∈ q i := by
    simpa only [SetLike.le_def] using hnot
  push Not at hnot'
  obtain ⟨x, hxothers, hxnot⟩ := hnot'
  have hxrad : x ∈ (q i).radical := hqj_le (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hxothers j) hji)
  obtain ⟨m, hxm⟩ := (Ideal.mem_radical_iff).mp hxrad
  have hmpos : m ≠ 0 := by
    intro hm
    subst m
    have hone : (1 : A) ∈ q i := by simpa using hxm
    have htop : q i = ⊤ := (Ideal.eq_top_iff_one (q i)).2 hone
    exact (hprimary i).1 htop
  have hpow_mem (J : Ideal A) (hxJ : x ∈ J) (k : ℕ) : x ^ (k + 1) ∈ J := by
    induction k with
    | zero => simpa using hxJ
    | succ k ih =>
        rw [pow_succ]
        exact mul_mem ih hxJ
  let N := m - 1
  have hpowi : x ^ (N + 1) ∈ q i := by
    have heq : N + 1 = m := by simp [N, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hmpos)]
    simpa [heq] using hxm
  have hpowall : ∀ k, x ^ (N + 1) ∈ q k := by
    intro k
    by_cases hki : k = i
    · simpa [hki] using hpowi
    · exact hpow_mem (q k) (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hxothers k) hki) N
  have hpowA : x ^ (N + 1) ∈ 𝔞 := by
    rw [hdecomp]
    exact Ideal.mem_iInf.mpr hpowall
  have hxinrad : x ∈ 𝔞.radical := (Ideal.mem_radical_iff).mpr ⟨N + 1, hpowA⟩
  have hxA : x ∈ 𝔞 := by simpa [hrad] using hxinrad
  rw [hdecomp] at hxA
  exact hxnot (Ideal.mem_iInf.mp hxA i)

end AM_4_ex2
