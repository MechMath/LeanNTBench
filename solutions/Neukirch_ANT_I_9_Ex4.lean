/- @problem
id:          NT-0326
book:        Neukirch_I_II
source:      Neukirch, Algebraic Number Theory, Ch. I-II, 9.Ex4
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_I_9_Ex4.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/336
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_I_9_Ex4

/- ═══════════════ I.§9 Exercise 4 — p totally split in L ⟺ totally split in the normal closure N ═══════════════ -/

namespace I_9_ex4

open NumberField
open scoped Pointwise

/-- A nonzero prime ideal `p` of `𝓞 K` is **totally split** in the extension whose
ring of integers is `𝓞 M` when every prime ideal `P` of `𝓞 M` lying over `p` is
unramified (ramification index `1`) with residue/inertia degree `1`.  Via the
fundamental identity `Σ eᵢ fᵢ = [M : K]`, this is equivalent to: `p` decomposes
into exactly `[M : K]` distinct prime factors, each of inertia degree `1`. -/
def IsTotallySplit (K M : Type*) [Field K] [Field M] [NumberField K] [NumberField M]
    [Algebra K M] (p : Ideal (𝓞 K)) : Prop :=
  ∀ P : Ideal (𝓞 M), P.IsPrime → P.LiesOver p →
    Ideal.ramificationIdx p P = 1 ∧ Ideal.inertiaDeg p P = 1

private theorem split_iff_card
    (K M : Type*) [Field K] [Field M] [NumberField K] [NumberField M]
    [Algebra K M] (p : Ideal (𝓞 K)) (hp : p.IsPrime) (hp0 : p ≠ ⊥) :
    IsTotallySplit K M p ↔
      (primesOverFinset p (𝓞 M)).card = Module.finrank K M := by
  classical
  letI : p.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hp0 hp
  let s := primesOverFinset p (𝓞 M)
  have hsum := Ideal.sum_ramification_inertia (S := 𝓞 M) K M hp0
  constructor
  · intro hsplit
    have hterms : ∀ P ∈ s, p.ramificationIdx P * p.inertiaDeg P = 1 := by
      intro P hP
      obtain ⟨hprime, hover⟩ := (mem_primesOverFinset_iff hp0 (𝓞 M)).mp hP
      obtain ⟨he, hf⟩ := hsplit P hprime hover
      rw [he, hf, one_mul]
    calc
      s.card = ∑ P ∈ s, (1 : ℕ) := by simp
      _ = ∑ P ∈ s, p.ramificationIdx P * p.inertiaDeg P := by
        exact Finset.sum_congr rfl (fun P hP => (hterms P hP).symm)
      _ = Module.finrank K M := hsum
  · intro hcard P hP hPp
    letI : P.IsPrime := hP
    letI : P.LiesOver p := hPp
    have hmem : P ∈ s :=
      (mem_primesOverFinset_iff hp0 (𝓞 M)).mpr ⟨hP, hPp⟩
    have hle : ∀ Q ∈ s, (1 : ℕ) ≤ p.ramificationIdx Q * p.inertiaDeg Q := by
      intro Q hQ
      obtain ⟨hqprime, hqover⟩ := (mem_primesOverFinset_iff hp0 (𝓞 M)).mp hQ
      letI : Q.IsPrime := hqprime
      letI : Q.LiesOver p := hqover
      exact Nat.one_le_iff_ne_zero.mpr <|
        mul_ne_zero
          (Ideal.IsDedekindDomain.ramificationIdx_ne_zero_of_liesOver Q hp0)
          (Ideal.inertiaDeg_ne_zero p Q)
    have heqsum : (∑ Q ∈ s, (1 : ℕ)) =
        ∑ Q ∈ s, p.ramificationIdx Q * p.inertiaDeg Q := by
      calc
        (∑ Q ∈ s, (1 : ℕ)) = s.card := by simp
        _ = Module.finrank K M := hcard
        _ = ∑ Q ∈ s, p.ramificationIdx Q * p.inertiaDeg Q := hsum.symm
    have heq := (Finset.sum_eq_sum_iff_of_le hle).mp heqsum P hmem
    have he : p.ramificationIdx P = 1 :=
      Nat.eq_one_of_dvd_one ⟨p.inertiaDeg P, heq⟩
    have hf : p.inertiaDeg P = 1 :=
      Nat.eq_one_of_dvd_one ⟨p.ramificationIdx P, by simpa [mul_comm] using heq⟩
    exact ⟨he, hf⟩

private def primeOfEmbedding
    (K L N : Type*) [Field K] [Field L] [Field N]
    [NumberField K] [NumberField L] [NumberField N]
    [Algebra K L] [Algebra K N] [Algebra L N]
    [IsScalarTower K L N]
    (p : Ideal (𝓞 K)) (Q : Ideal (𝓞 N)) [Q.IsPrime] [Q.LiesOver p]
    (f : L →ₐ[K] N) : Ideal.primesOver p (𝓞 L) :=
  ⟨Q.comap (RingOfIntegers.mapAlgHom f), inferInstance, inferInstance⟩

private theorem embedding_card
    (K L N : Type*) [Field K] [Field L] [Field N]
    [NumberField K] [NumberField L] [NumberField N]
    [Algebra K L] [Algebra K N] [Algebra L N]
    [IsScalarTower K L N] [IsNormalClosure K L N] :
    Nat.card (L →ₐ[K] N) = Module.finrank K L := by
  exact AlgHom.natCard_of_splits K L N IsNormalClosure.splits

private theorem embedding_surjective
    (K L N : Type*) [Field K] [Field L] [Field N]
    [NumberField K] [NumberField L] [NumberField N]
    [Algebra K L] [Algebra K N] [Algebra L N]
    [IsScalarTower K L N] [IsNormalClosure K L N]
    (p : Ideal (𝓞 K)) (Q : Ideal (𝓞 N)) [Q.IsPrime] [Q.LiesOver p] :
    Function.Surjective (primeOfEmbedding K L N p Q) := by
  letI : Normal K N := IsNormalClosure.normal (K := L)
  letI : IsGalois K N := (isGalois_iff).mpr ⟨inferInstance, inferInstance⟩
  letI : MulSemiringAction Gal(N/K) (𝓞 N) := inferInstance
  rintro ⟨P, hP, hPp⟩
  letI : P.IsPrime := hP
  letI : P.LiesOver p := hPp
  obtain ⟨⟨R, hR, hRP⟩⟩ := P.nonempty_primesOver (S := 𝓞 N)
  have hRp : R.LiesOver p := Ideal.LiesOver.trans R P p
  letI : R.IsPrime := hR
  letI : R.LiesOver p := hRp
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p Q R Gal(N/K)
  let f : L →ₐ[K] N := σ.symm.toAlgHom.comp (IsScalarTower.toAlgHom K L N)
  refine ⟨f, ?_⟩
  apply Subtype.ext
  change Q.comap (RingOfIntegers.mapAlgHom f) = P
  rw [Ideal.over_def R P, ← hσ]
  apply Ideal.ext
  intro x
  change RingOfIntegers.mapAlgHom f x ∈ Q ↔
    algebraMap (𝓞 L) (𝓞 N) x ∈ (σ • Q : Ideal (𝓞 N))
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have hmap : RingOfIntegers.mapAlgHom f x =
      σ⁻¹ • algebraMap (𝓞 L) (𝓞 N) x := by
    apply RingOfIntegers.ext
    change σ.symm (algebraMap L N (x : L)) =
      σ⁻¹ • (algebraMap (𝓞 N) N (algebraMap (𝓞 L) (𝓞 N) x))
    rw [← IsScalarTower.algebraMap_apply (𝓞 L) (𝓞 N) N x]
    rw [IsScalarTower.algebraMap_apply (𝓞 L) L N x]
    rfl
  rw [hmap]

private theorem embedding_injective_of_split
    (K L N : Type*) [Field K] [Field L] [Field N]
    [NumberField K] [NumberField L] [NumberField N]
    [Algebra K L] [Algebra K N] [Algebra L N]
    [IsScalarTower K L N] [IsNormalClosure K L N]
    (p : Ideal (𝓞 K)) (hp : p.IsPrime) (hp0 : p ≠ ⊥)
    (Q : Ideal (𝓞 N)) [Q.IsPrime] [Q.LiesOver p]
    (hsplit : IsTotallySplit K L p) :
    Function.Injective (primeOfEmbedding K L N p Q) := by
  classical
  letI : p.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hp0 hp
  have hc : Nat.card (L →ₐ[K] N) =
      Nat.card (Ideal.primesOver p (𝓞 L)) := by
    rw [embedding_card K L N, Nat.card_coe_set_eq,
      ← coe_primesOverFinset hp0 (𝓞 L), Set.ncard_coe_finset]
    exact (split_iff_card K L p hp hp0).mp hsplit |>.symm
  exact ((embedding_surjective K L N p Q).bijective_of_nat_card_le hc.le).1

private theorem primeOfEmbedding_comp_of_stabilizes
    (K L N : Type*) [Field K] [Field L] [Field N]
    [NumberField K] [NumberField L] [NumberField N]
    [Algebra K L] [Algebra K N] [Algebra L N]
    [IsScalarTower K L N]
    (p : Ideal (𝓞 K)) (Q : Ideal (𝓞 N)) [Q.IsPrime] [Q.LiesOver p]
    (σ : Gal(N/K)) (hσ : σ • Q = Q) (f : L →ₐ[K] N) :
    primeOfEmbedding K L N p Q (σ.toAlgHom.comp f) =
      primeOfEmbedding K L N p Q f := by
  apply Subtype.ext
  change Q.comap (RingOfIntegers.mapAlgHom (σ.toAlgHom.comp f)) =
    Q.comap (RingOfIntegers.mapAlgHom f)
  apply Ideal.ext
  intro x
  change RingOfIntegers.mapAlgHom (σ.toAlgHom.comp f) x ∈ Q ↔
    RingOfIntegers.mapAlgHom f x ∈ Q
  have hmap : RingOfIntegers.mapAlgHom (σ.toAlgHom.comp f) x =
      σ • RingOfIntegers.mapAlgHom f x := by
    apply RingOfIntegers.ext
    rfl
  rw [hmap]
  conv_lhs => rw [← hσ]
  exact Ideal.smul_mem_pointwise_smul_iff (a := σ)
    (S := Q) (x := RingOfIntegers.mapAlgHom f x)

private theorem stabilizer_trivial_of_split
    (K L N : Type*) [Field K] [Field L] [Field N]
    [NumberField K] [NumberField L] [NumberField N]
    [Algebra K L] [Algebra K N] [Algebra L N]
    [IsScalarTower K L N] [IsNormalClosure K L N]
    (p : Ideal (𝓞 K)) (hp : p.IsPrime) (hp0 : p ≠ ⊥)
    (Q : Ideal (𝓞 N)) [Q.IsPrime] [Q.LiesOver p]
    (hsplit : IsTotallySplit K L p)
    (σ : Gal(N/K)) (hσ : σ • Q = Q) : σ = 1 := by
  let H : Subgroup Gal(N/K) := Subgroup.closure {σ}
  have hfix_embedding (f : L →ₐ[K] N) : σ.toAlgHom.comp f = f :=
    embedding_injective_of_split K L N p hp hp0 Q hsplit
      (primeOfEmbedding_comp_of_stabilizes K L N p Q σ hσ f)
  have hrange (f : L →ₐ[K] N) :
      f.fieldRange ≤ IntermediateField.fixedField H := by
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    rw [IntermediateField.mem_fixedField_iff]
    intro τ hτ
    have hσfix : σ (f y) = f y := congrArg (fun g : L →ₐ[K] N => g y) (hfix_embedding f)
    have hstab : σ ∈ MulAction.stabilizer Gal(N/K) (f y) := hσfix
    have hsub : H ≤ MulAction.stabilizer Gal(N/K) (f y) := by
      apply (Subgroup.closure_le _).2
      simpa [H] using hstab
    exact hsub hτ
  have htop : IntermediateField.normalClosure K L N = ⊤ :=
    ((Algebra.IsAlgebraic.isNormalClosure_iff (F := K) (K := L) (L := N)).1
      (inferInstance : IsNormalClosure K L N)).2
  have hle : IntermediateField.normalClosure K L N ≤
      IntermediateField.fixedField H :=
    (normalClosure_le_iff).2 hrange
  apply AlgEquiv.ext
  intro x
  have hx : x ∈ IntermediateField.fixedField H := by
    apply hle
    rw [htop]
    trivial
  exact (IntermediateField.mem_fixedField_iff (H := H) x).mp hx σ
    (Subgroup.subset_closure (Set.mem_singleton σ))

private theorem split_descends
    (K L N : Type*) [Field K] [Field L] [Field N]
    [NumberField K] [NumberField L] [NumberField N]
    [Algebra K L] [Algebra K N] [Algebra L N]
    [IsScalarTower K L N]
    (p : Ideal (𝓞 K)) (hp : p.IsPrime) (hp0 : p ≠ ⊥)
    (hN : IsTotallySplit K N p) : IsTotallySplit K L p := by
  intro P hP hPp
  letI : P.IsPrime := hP
  letI : P.LiesOver p := hPp
  letI : p.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hp0 hp
  obtain ⟨⟨Q, hQ, hQP⟩⟩ := P.nonempty_primesOver (S := 𝓞 N)
  have hQp : Q.LiesOver p := Ideal.LiesOver.trans Q P p
  have hsplit := hN Q hQ hQp
  letI : Q.IsPrime := hQ
  letI : Q.LiesOver P := hQP
  letI : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime
    (Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P) hP
  constructor
  · have he := Ideal.ramificationIdx_algebra_tower' p P Q
    rw [hsplit.1] at he
    exact Nat.eq_one_of_dvd_one ⟨Ideal.ramificationIdx P Q, he⟩
  · have hf := Ideal.inertiaDeg_algebra_tower p P Q
    rw [hsplit.2] at hf
    exact Nat.eq_one_of_dvd_one ⟨Ideal.inertiaDeg P Q, hf⟩

/-- §9 Exercise 4 (Neukirch, p. 58). Let `L | K` be a finite (not necessarily
Galois) extension of algebraic number fields and `N | K` the normal closure of
`L | K`. Then a (nonzero) prime ideal `p` of `K` is totally split in `L` if and
only if it is totally split in `N`. -/
theorem statement
    (K L N : Type*) [Field K] [Field L] [Field N]
    [NumberField K] [NumberField L] [NumberField N]
    [Algebra K L] [Algebra K N] [Algebra L N]
    [IsScalarTower K L N]
    -- `N` is the normal closure of `L | K`
    [IsNormalClosure K L N]
    (p : Ideal (𝓞 K)) (hp : p.IsPrime) (hp0 : p ≠ ⊥) :
    IsTotallySplit K L p ↔ IsTotallySplit K N p := by
  constructor
  · intro hsplit Q hQ hQp
    letI : Normal K N := IsNormalClosure.normal (K := L)
    letI : IsGalois K N := (isGalois_iff).mpr ⟨inferInstance, inferInstance⟩
    letI : Q.IsPrime := hQ
    letI : Q.LiesOver p := hQp
    letI : p.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hp0 hp
    letI : Q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime
      (Ideal.ne_bot_of_liesOver_of_ne_bot hp0 Q) hQ
    have hstab : MulAction.stabilizer Gal(N/K) Q = ⊥ := by
      apply (Subgroup.eq_bot_iff_forall _).2
      intro σ hσ
      exact stabilizer_trivial_of_split K L N p hp hp0 Q hsplit σ
        (MulAction.mem_stabilizer_iff.mp hσ)
    letI : Field (𝓞 K ⧸ p) := Ideal.Quotient.field p
    letI : Field (𝓞 N ⧸ Q) := Ideal.Quotient.field Q
    letI : Finite (𝓞 K ⧸ p) := Ring.HasFiniteQuotients.finiteQuotient hp0
    letI : PerfectField (𝓞 K ⧸ p) := inferInstance
    letI : Finite (𝓞 N ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient
      (Ideal.ne_bot_of_liesOver_of_ne_bot hp0 Q)
    letI : FiniteDimensional (𝓞 K ⧸ p) (𝓞 N ⧸ Q) := inferInstance
    letI : Algebra.IsAlgebraic (𝓞 K ⧸ p) (𝓞 N ⧸ Q) :=
      Algebra.IsAlgebraic.of_finite _ _
    letI : Algebra.IsSeparable (𝓞 K ⧸ p) (𝓞 N ⧸ Q) :=
      Algebra.IsAlgebraic.isSeparable_of_perfectField
    have hcard := Ideal.card_stabilizer_eq (G := Gal(N/K)) p hp0 Q
    rw [hstab, Subgroup.card_bot,
      Ideal.ramificationIdxIn_eq_ramificationIdx p Q Gal(N/K),
      Ideal.inertiaDegIn_eq_inertiaDeg p Q Gal(N/K)] at hcard
    constructor
    · exact Nat.eq_one_of_dvd_one ⟨p.inertiaDeg Q, hcard⟩
    · exact Nat.eq_one_of_dvd_one ⟨p.ramificationIdx Q,
        by simpa [mul_comm] using hcard⟩
  · exact split_descends K L N p hp hp0

end I_9_ex4
end Neukirch_ANT_I_9_Ex4
