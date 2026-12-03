/- @problem
id:          NT-0408
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, P239.lemma.6.21
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_P239_lemma_6_21.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/408
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_P239_lemma_6_21



/- ═══════════════ P239, Lemma 6.21 — the centralizer of a nowhere-scalar matrix in GL₂(ℤ/nℤ) is abelian ═══════════════ -/

namespace P239_lemma_6_21

private lemma entry_span_top (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin 2) (Fin 2) (ZMod n))
    (hA : ∀ (ℓ : ℕ), ℓ.Prime → ∀ hdvd : ℓ ∣ n,
      ¬∃ c : ZMod ℓ, A.map (ZMod.castHom hdvd (ZMod ℓ)) = c • 1) :
    Ideal.span ({A 0 1, A 1 0, A 0 0 - A 1 1} : Set (ZMod n)) = ⊤ := by
  letI : NeZero n := ⟨by omega⟩
  by_contra h
  obtain ⟨M,hM,hSM⟩ := Ideal.exists_le_maximal _ h
  letI := hM
  let K := ZMod n ⧸ M
  let ℓ := ringChar K
  have hℓ : ℓ.Prime := (CharP.char_is_prime_or_zero K ℓ).resolve_right
    (CharP.char_ne_zero_of_finite K ℓ)
  have hdvd : ℓ ∣ n := ringChar.dvd (show (n : K) = 0 by
    rw [← map_natCast (Ideal.Quotient.mk M) n]; simp)
  let ρ : ZMod n →+* ZMod ℓ := ZMod.castHom hdvd (ZMod ℓ)
  let ι : ZMod ℓ →+* K := ZMod.castHom (dvd_refl ℓ) K
  have hcomp : ι.comp ρ = Ideal.Quotient.mk M := by
    ext x
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
    simp
  have zero_entry (a : ZMod n) (ha : a ∈ M) : ρ a = 0 := by
    apply ZMod.castHom_injective K
    change ι (ρ a) = ι 0
    simpa only [map_zero, ← RingHom.comp_apply, hcomp] using
      (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  have h01 : ρ (A 0 1) = 0 := zero_entry _ (hSM (Ideal.subset_span (by simp)))
  have h10 : ρ (A 1 0) = 0 := zero_entry _ (hSM (Ideal.subset_span (by simp)))
  have hd : ρ (A 0 0) = ρ (A 1 1) := sub_eq_zero.mp
    (by simpa using zero_entry _ (hSM (Ideal.subset_span (by simp : A 0 0 - A 1 1 ∈ ({A 0 1, A 1 0, A 0 0 - A 1 1} : Set (ZMod n))))))
  apply hA ℓ hℓ hdvd
  refine ⟨ρ (A 0 0), ?_⟩
  change A.map ρ = ρ (A 0 0) • 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply] <;>
    first | exact h01 | exact h10 | exact hd.symm
private lemma centralizer_commutative {R : Type*} [CommRing R]
    (A B C : Matrix (Fin 2) (Fin 2) R)
    (hspan : Ideal.span ({A 0 1, A 1 0, A 0 0 - A 1 1} : Set R) = ⊤)
    (hB : A * B = B * A) (hC : A * C = C * A) : B * C = C * B := by
  have hB' (i j : Fin 2) := congrArg (fun X : Matrix (Fin 2) (Fin 2) R => X i j) hB
  have hC' (i j : Fin 2) := congrArg (fun X : Matrix (Fin 2) (Fin 2) R => X i j) hC
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hB' hC'
  have hgen (i j : Fin 2) (a : R)
      (ha : a ∈ ({A 0 1, A 1 0, A 0 0 - A 1 1} : Set R)) :
      a * ((B * C - C * B) i j) = 0 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl <;>
      fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
      grind [hB' 0 0, hB' 0 1, hB' 1 0, hC' 0 0, hC' 0 1, hC' 1 0]
  ext i j
  have ht : (1 : R) ∈ Ideal.span ({A 0 1, A 1 0, A 0 0 - A 1 1} : Set R) := by
    rw [hspan]; trivial
  let J : Ideal R :=
    { carrier := {a | a * ((B * C - C * B) i j) = 0}
      zero_mem' := by simp
      add_mem' := by intro a b ha hb; simp_all [add_mul]
      smul_mem' := by intro a b hb; simpa [mul_assoc] using congrArg (a * ·) hb }
  have hj : Ideal.span ({A 0 1, A 1 0, A 0 0 - A 1 1} : Set R) ≤ J :=
    Ideal.span_le.mpr (hgen i j)
  have hx := hj ht
  change 1 * ((B * C - C * B) i j) = 0 at hx
  simpa only [one_mul, Matrix.sub_apply, sub_eq_zero] using hx

/-- **Silverman–Tate, Lemma 6.21.** Let `A ∈ GL₂(ℤ/nℤ)` be a matrix that is not a scalar matrix
modulo `ℓ` for every prime `ℓ` dividing `n`. Then `{B ∈ GL₂(ℤ/nℤ) : AB = BA}` is an abelian
subgroup of `GL₂(ℤ/nℤ)`: the matrices that commute with `A` also commute with each other.

FIDELITY: "not a scalar matrix modulo `ℓ`" is encoded by reducing the entries of `A` along
`ZMod.castHom : ZMod n →+* ZMod ℓ` (for `ℓ ∣ n`) and requiring the reduced matrix to differ from
every scalar matrix `c • 1`; the set `{B : AB = BA}` is `Subgroup.centralizer {A}` — a subgroup
of `GL₂(ℤ/nℤ)` by construction — and "abelian" is the asserted commutativity of its elements. -/
theorem statement (n : ℕ) (hn : 1 ≤ n) (A : GL (Fin 2) (ZMod n))
    (hA : ∀ (ℓ : ℕ), ℓ.Prime → ∀ hdvd : ℓ ∣ n,
      ¬∃ c : ZMod ℓ,
        (A : Matrix (Fin 2) (Fin 2) (ZMod n)).map (ZMod.castHom hdvd (ZMod ℓ)) =
          c • (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ))) :
    ∀ B₁ ∈ Subgroup.centralizer ({A} : Set (GL (Fin 2) (ZMod n))),
      ∀ B₂ ∈ Subgroup.centralizer ({A} : Set (GL (Fin 2) (ZMod n))),
        B₁ * B₂ = B₂ * B₁ := by
  intro B₁ hB₁ B₂ hB₂
  apply Units.ext
  apply centralizer_commutative (A : Matrix (Fin 2) (Fin 2) (ZMod n))
  · exact entry_span_top n hn _ hA
  · have h := (Subgroup.mem_centralizer_iff.mp hB₁) A (Set.mem_singleton A)
    exact congrArg (fun U : GL (Fin 2) (ZMod n) => (U : Matrix (Fin 2) (Fin 2) (ZMod n))) h
  · have h := (Subgroup.mem_centralizer_iff.mp hB₂) A (Set.mem_singleton A)
    exact congrArg (fun U : GL (Fin 2) (ZMod n) => (U : Matrix (Fin 2) (Fin 2) (ZMod n))) h

end P239_lemma_6_21

end SilvermanTate_P239_lemma_6_21
