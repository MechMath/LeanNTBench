/- @problem
id:          NT-0325
book:        Neukirch_I_II
source:      Neukirch, Algebraic Number Theory, Ch. I-II, 9.Ex3
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_I_9_Ex3.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/335
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_I_9_Ex3


/- ═══════════════ I.§9 Exercise 3 — F.K. Schmidt: solvable prime-degree ext, unramified p with two deg-1 factors ⇒ totally split ═══════════════ -/

namespace I_9_ex3

open NumberField Ideal

open MulAction
open scoped Pointwise commutatorElement

private theorem fixed_eq_one_of_comm_transitive
    (G X : Type*) [Group G] [MulAction G X] [FaithfulSMul G X]
    [IsMulCommutative G] [IsPretransitive G X]
    (g : G) (x : X) (hg : g • x = x) : g = 1 := by
  apply eq_of_smul_eq_smul (α := X)
  intro y
  obtain ⟨h, rfl⟩ := exists_smul_eq G x y
  calc
    g • (h • x) = h • (g • x) := by rw [← mul_smul, ← mul_smul, mul_comm g h]
    _ = h • x := by rw [hg]
    _ = (1 : G) • (h • x) := by simp

example (G X : Type*) [Group G] [MulAction G X] [FaithfulSMul G X]
    (N : Subgroup G) : FaithfulSMul N X := inferInstance

private theorem nontrivial_normal_transitive
    (G X : Type*) [Group G] [MulAction G X] [FaithfulSMul G X]
    [IsPretransitive G X] (hp : Nat.Prime (Nat.card X))
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) : IsPretransitive N X := by
  letI : IsPreprimitive G X := IsPreprimitive.of_prime_card hp
  apply IsQuasiPreprimitive.isPretransitive_of_normal
  intro hfixed
  apply hN
  apply N.eq_bot_iff_forall.mpr
  intro n hn
  apply eq_of_smul_eq_smul (α := X)
  intro x
  have hx : x ∈ fixedPoints N X := by rw [hfixed]; trivial
  simpa using (mem_fixedPoints.mp hx) ⟨n, hn⟩

private theorem exists_abelian_normal_transitive
    (G X : Type*) [Group G] [MulAction G X] [FaithfulSMul G X]
    [IsPretransitive G X] [IsSolvable G]
    (hp : Nat.Prime (Nat.card X)) :
    ∃ N : Subgroup G, N ≠ ⊥ ∧ N.Normal ∧ IsPretransitive N X ∧
      ∀ a b : N, a * b = b * a := by
  classical
  obtain ⟨n, hn⟩ := (inferInstance : IsSolvable G).solvable
  have hzero : derivedSeries G 0 ≠ ⊥ := by
    rw [derivedSeries_zero]
    intro h
    have hG : ∀ g : G, g = 1 := by
      intro g
      have : g ∈ (⊥ : Subgroup G) := h ▸ (show g ∈ (⊤ : Subgroup G) by trivial)
      simpa using this
    haveI : Finite X := (Nat.card_ne_zero.mp hp.ne_zero).2
    have hX : Subsingleton X := by
      constructor
      intro x y
      obtain ⟨g, rfl⟩ := exists_smul_eq G x y
      simp [hG g]
    exact (not_lt_of_ge (Finite.card_le_one_iff_subsingleton.mpr hX)) hp.one_lt
  let hsol : ∃ i : ℕ, derivedSeries G i = ⊥ := ⟨n, hn⟩
  let m := Nat.find hsol
  have hm : derivedSeries G m = ⊥ := Nat.find_spec hsol
  have hm0 : m ≠ 0 := by
    intro h; exact hzero (h ▸ hm)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  let N := derivedSeries G k
  have hN : N ≠ ⊥ := by
    intro h
    exact Nat.find_min hsol (by change k < m; rw [hk]; exact Nat.lt_succ_self k) h
  haveI : N.Normal := derivedSeries_normal G k
  have hcomm : ⁅N, N⁆ = ⊥ := by
    simpa only [hk, N, derivedSeries_succ] using hm
  refine ⟨N, hN, inferInstance, nontrivial_normal_transitive G X hp N hN, ?_⟩
  intro a b
  apply Subtype.ext
  apply commutatorElement_eq_one_iff_mul_comm.mp
  have : ⁅(a : G), (b : G)⁆ ∈ (⊥ : Subgroup G) := by
    rw [← hcomm]
    exact Subgroup.commutator_mem_commutator a.property b.property
  simpa using this

private theorem solvable_prime_action_two_fixed
    (G X : Type*) [Group G] [MulAction G X] [FaithfulSMul G X]
    [IsPretransitive G X] [IsSolvable G]
    (hp : Nat.Prime (Nat.card X)) (g : G) (x y : X)
    (hxy : x ≠ y) (hx : g • x = x) (hy : g • y = y) : g = 1 := by
  classical
  obtain ⟨N, hN, hnormal, htrans, hcomm⟩ := exists_abelian_normal_transitive G X hp
  letI : N.Normal := hnormal
  letI : IsPretransitive N X := htrans
  letI : IsMulCommutative N := ⟨⟨hcomm⟩⟩
  have hfree (n m : N) (heq : n • x = m • x) : n = m := by
    have hh : (n⁻¹ * m) • x = x := by
      rw [mul_smul, ← heq, inv_smul_smul]
    have h := fixed_eq_one_of_comm_transitive N X (n⁻¹ * m) x hh
    exact inv_mul_eq_one.mp h
  obtain ⟨n, hn⟩ := exists_smul_eq N x y
  have hn1 : n ≠ 1 := by
    intro h
    apply hxy
    simpa [h] using hn
  let n' : N := ⟨g * n * g⁻¹, hnormal.conj_mem (n : G) n.property g⟩
  have hn' : n' • x = y := by
    change (g * n * g⁻¹) • x = y
    have hix : g⁻¹ • x = x := inv_smul_eq_iff.mpr hx.symm
    rw [mul_smul, mul_smul, hix]
    change g • (n • x) = y
    rw [hn, hy]
  have heq : n' = n := hfree n' n (hn'.trans hn.symm)
  have hgn : Commute g (n : G) := by
    have h : g * n * g⁻¹ = n := congrArg Subtype.val heq
    exact (mul_inv_eq_iff_eq_mul.mp (by simpa [mul_assoc] using h))
  have hcardN : Nat.card N = Nat.card X := by
    let e : N ≃ X := Equiv.ofBijective (fun a : N => a • x) ⟨
      (fun _ _ h => hfree _ _ h), (fun z => exists_smul_eq N x z)⟩
    exact Nat.card_congr e
  haveI : Fact (Nat.card X).Prime := ⟨hp⟩
  have hcyclic : Subgroup.zpowers n = ⊤ :=
    zpowers_eq_top_of_prime_card hcardN hn1
  apply eq_of_smul_eq_smul (α := X)
  intro z
  obtain ⟨m, rfl⟩ := exists_smul_eq N x z
  have hm : m ∈ Subgroup.zpowers n := hcyclic ▸ (Subgroup.mem_top m)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hm
  have hgm : Commute g (m : G) := by
    rw [← hk]
    exact hgn.zpow_right k
  calc
    g • (m • x) = (m : G) • (g • x) := by
      change g • ((m : G) • x) = (m : G) • (g • x)
      rw [← mul_smul, ← mul_smul, hgm.eq]
    _ = m • x := by change (m : G) • (g • x) = (m : G) • x; rw [hx]
    _ = (1 : G) • (m • x) := by simp

private theorem solvable_prime_action_two_fixed_of_nonfaithful
    (G X : Type*) [Group G] [MulAction G X] [IsPretransitive G X]
    [IsSolvable G]
    (hp : Nat.Prime (Nat.card X)) (g : G) (x y : X)
    (hxy : x ≠ y) (hx : g • x = x) (hy : g • y = y) :
    ∀ z : X, g • z = z := by
  let H : Subgroup (Equiv.Perm X) := (MulAction.toPermHom G X).range
  haveI : IsSolvable H :=
    solvable_of_surjective (MulAction.toPermHom G X).rangeRestrict_surjective
  haveI : IsPretransitive H X := by
    constructor
    intro a b
    obtain ⟨t, ht⟩ := MulAction.exists_smul_eq G a b
    refine ⟨⟨MulAction.toPermHom G X t, ⟨t, rfl⟩⟩, ?_⟩
    exact ht
  let gh : H := ⟨MulAction.toPermHom G X g, ⟨g, rfl⟩⟩
  have hgh : gh = 1 := solvable_prime_action_two_fixed H X hp gh x y hxy hx hy
  intro z
  have := congrArg (fun f : H => f • z) hgh
  simpa [gh] using this

@[reducible] private def embeddingsAction (K L N : Type*) [Field K] [Field L] [Field N]
    [Algebra K L] [Algebra K N] : MulAction Gal(N/K) (L →ₐ[K] N) where
  smul σ f := σ.toAlgHom.comp f
  one_smul f := by ext x; rfl
  mul_smul σ τ f := by ext x; rfl
private theorem embeddingsTransitive (K L N : Type*) [Field K] [Field L] [Field N]
    [Algebra K L] [Algebra K N] [Normal K N] :
    letI := embeddingsAction K L N
    IsPretransitive Gal(N/K) (L →ₐ[K] N) := by
  letI := embeddingsAction K L N
  constructor
  intro f g
  let e : L ≃ₐ[K] f.fieldRange := AlgEquiv.ofInjectiveField f
  let φ : f.fieldRange →ₐ[K] N := g.comp e.symm.toAlgHom
  let ψ : N →ₐ[K] N := φ.liftNormal N
  let σ : Gal(N/K) := AlgEquiv.ofBijective ψ (AlgHom.normal_bijective K N N ψ)
  refine ⟨σ, ?_⟩
  apply AlgHom.ext
  intro x
  change ψ (f x) = g x
  have h := φ.liftNormal_commutes N (e x)
  change ψ (f x) = g (e.symm (e x)) at h
  simpa using h

private theorem fixed_of_degree_one
    (K L N : Type*) [Field K] [Field L] [Field N]
    [NumberField K] [NumberField L] [NumberField N]
    [Algebra K L] [Algebra K N] [IsGalois K N]
    (f : L →ₐ[K] N)
    (p : Ideal (𝓞 K)) (hp : p.IsPrime) (hp0 : p ≠ ⊥)
    (P : Ideal (𝓞 L)) (hP : P.IsPrime) (hPp : P.LiesOver p)
    (he : p.ramificationIdx P = 1) (hf : p.inertiaDeg P = 1)
    (Q : Ideal (𝓞 N)) (hQ : Q.IsPrime)
    (hQP : Q.comap (RingOfIntegers.mapAlgHom f) = P)
    (σ : Gal(N/K))
    (hσ : Ideal.map (RingOfIntegers.mapAlgHom σ).toRingHom Q = Q) :
    ∀ x : L, σ (f x) = f x := by
  letI : Algebra L N := f.toRingHom.toAlgebra
  letI : IsScalarTower K L N := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    exact (f.commutes x).symm
  letI : IsGalois L N := by
    letI : Normal L N := Normal.tower_top_of_normal K L N
    exact (isGalois_iff).mpr ⟨inferInstance, inferInstance⟩
  letI : p.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hp0 hp
  letI : P.IsPrime := hP
  letI : P.LiesOver p := hPp
  letI : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime
    (Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P) hP
  letI : Q.IsPrime := hQ
  letI : Q.LiesOver P := ⟨hQP.symm⟩
  letI : Q.LiesOver p := Ideal.LiesOver.trans Q P p
  letI : Q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime
    (Ideal.ne_bot_of_liesOver_of_ne_bot hp0 Q) hQ
  letI : MulSemiringAction Gal(N/K) (𝓞 N) := inferInstance
  letI : MulSemiringAction Gal(N/L) (𝓞 N) := inferInstance
  letI : IsGaloisGroup Gal(N/K) (𝓞 K) (𝓞 N) :=
    IsGaloisGroup.of_isFractionRing _ _ _ K N
  letI : IsGaloisGroup Gal(N/L) (𝓞 L) (𝓞 N) :=
    IsGaloisGroup.of_isFractionRing _ _ _ L N
  letI : Field (𝓞 K ⧸ p) := Ideal.Quotient.field p
  letI : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
  letI : Field (𝓞 N ⧸ Q) := Ideal.Quotient.field Q
  letI : Finite (𝓞 K ⧸ p) := Ring.HasFiniteQuotients.finiteQuotient hp0
  letI : Finite (𝓞 L ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient
    (Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P)
  letI : Finite (𝓞 N ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient
    (Ideal.ne_bot_of_liesOver_of_ne_bot hp0 Q)
  letI : PerfectField (𝓞 K ⧸ p) := inferInstance
  letI : PerfectField (𝓞 L ⧸ P) := inferInstance
  letI : Algebra.IsSeparable (𝓞 K ⧸ p) (𝓞 N ⧸ Q) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  letI : Algebra.IsSeparable (𝓞 L ⧸ P) (𝓞 N ⧸ Q) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hfixcardK : Nat.card (MulAction.stabilizer Gal(N/K) Q) =
      p.ramificationIdx Q * p.inertiaDeg Q := by
    simpa [Ideal.ramificationIdxIn_eq_ramificationIdx p Q Gal(N/K),
      Ideal.inertiaDegIn_eq_inertiaDeg p Q Gal(N/K)] using
      Ideal.card_stabilizer_eq (G := Gal(N/K)) p hp0 Q
  have hfixcardL : Nat.card (MulAction.stabilizer Gal(N/L) Q) =
      P.ramificationIdx Q * P.inertiaDeg Q := by
    simpa [Ideal.ramificationIdxIn_eq_ramificationIdx P Q Gal(N/L),
      Ideal.inertiaDegIn_eq_inertiaDeg P Q Gal(N/L)] using
      Ideal.card_stabilizer_eq (G := Gal(N/L)) P
        (Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P) Q
  have hcards : Nat.card (MulAction.stabilizer Gal(N/K) Q) =
      Nat.card (MulAction.stabilizer Gal(N/L) Q) := by
    rw [hfixcardK, hfixcardL, Ideal.ramificationIdx_algebra_tower' p P Q,
      Ideal.inertiaDeg_algebra_tower p P Q, he, hf, one_mul, one_mul]
  let incl : MulAction.stabilizer Gal(N/L) Q →
      MulAction.stabilizer Gal(N/K) Q := fun τ =>
    ⟨τ.1.restrictScalars K, by
      have hsame : (τ.1.restrictScalars K) • Q = τ.1 • Q := by
        rfl
      exact hsame.trans τ.property⟩
  have hinj : Function.Injective incl := by
    intro a b hab
    apply Subtype.ext
    exact AlgEquiv.restrictScalars_injective K (congrArg Subtype.val hab)
  have hsurj : Function.Surjective incl := by
    haveI : Finite (MulAction.stabilizer Gal(N/K) Q) := inferInstance
    exact (hinj.bijective_of_nat_card_le hcards.le).2
  obtain ⟨τ, hτ⟩ := hsurj ⟨σ, by simpa only [] using hσ⟩
  intro x
  have hστ : τ.1.restrictScalars K = σ := congrArg Subtype.val hτ
  rw [← hστ]
  exact τ.1.commutes x


/- The embedding-to-prime and tower arguments are adapted from the standalone proof of NT-0326. -/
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

private theorem split_descends
    (K L N : Type*) [Field K] [Field L] [Field N]
    [NumberField K] [NumberField L] [NumberField N]
    [Algebra K L] [Algebra K N] [Algebra L N]
    [IsScalarTower K L N]
    (p : Ideal (𝓞 K)) (hp : p.IsPrime) (hp0 : p ≠ ⊥)
    (hN : (∀ Q : Ideal (𝓞 N), Q.IsPrime → Q.LiesOver p → p.ramificationIdx Q = 1 ∧ p.inertiaDeg Q = 1)) : (∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver p → p.ramificationIdx Q = 1 ∧ p.inertiaDeg Q = 1) := by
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


private theorem closure_split
    (K L N : Type*) [Field K] [Field L] [Field N]
    [NumberField K] [NumberField L] [NumberField N]
    [Algebra K L] [Algebra K N] [Algebra L N]
    [IsScalarTower K L N] [IsNormalClosure K L N] [IsSolvable Gal(N/K)]
    (n : ℕ) (hn : n.Prime) (hdeg : Module.finrank K L = n)
    (p : Ideal (𝓞 K)) (hp : p.IsPrime) (hp0 : p ≠ ⊥)
    (P P' : Ideal (𝓞 L)) (hne : P ≠ P')
    (hP : P.IsPrime) (hPp : P.LiesOver p)
    (he : p.ramificationIdx P = 1) (hf : p.inertiaDeg P = 1)
    (hP' : P'.IsPrime) (hP'p : P'.LiesOver p)
    (he' : p.ramificationIdx P' = 1) (hf' : p.inertiaDeg P' = 1) :
    ∀ Q : Ideal (𝓞 N), Q.IsPrime → Q.LiesOver p →
      p.ramificationIdx Q = 1 ∧ p.inertiaDeg Q = 1 := by
  classical
  letI : Normal K N := IsNormalClosure.normal (K := L)
  letI : IsGalois K N := (isGalois_iff).mpr ⟨inferInstance, inferInstance⟩
  letI : MulAction Gal(N/K) (L →ₐ[K] N) := embeddingsAction K L N
  letI : IsPretransitive Gal(N/K) (L →ₐ[K] N) := embeddingsTransitive K L N
  intro Q hQ hQp
  letI : Q.IsPrime := hQ
  letI : Q.LiesOver p := hQp
  letI : MulSemiringAction Gal(N/K) (𝓞 N) := inferInstance
  obtain ⟨f, hfP⟩ := embedding_surjective K L N p Q ⟨P,hP,hPp⟩
  obtain ⟨g, hgP⟩ := embedding_surjective K L N p Q ⟨P',hP',hP'p⟩
  have hfg : f ≠ g := by
    intro h
    apply hne
    have heq := hfP.symm.trans ((congrArg (primeOfEmbedding K L N p Q) h).trans hgP)
    exact congrArg Subtype.val heq
  have hstab : MulAction.stabilizer Gal(N/K) Q = ⊥ := by
    apply (Subgroup.eq_bot_iff_forall _).2
    intro σ hσ
    have hσQ : σ • Q = Q := MulAction.mem_stabilizer_iff.mp hσ
    have hfixf : σ • f = f := by
      apply AlgHom.ext
      exact fixed_of_degree_one K L N f p hp hp0 P hP hPp he hf Q hQ
        (congrArg Subtype.val hfP) σ hσQ
    have hfixg : σ • g = g := by
      apply AlgHom.ext
      exact fixed_of_degree_one K L N g p hp hp0 P' hP' hP'p he' hf' Q hQ
        (congrArg Subtype.val hgP) σ hσQ
    have hprime : Nat.Prime (Nat.card (L →ₐ[K] N)) := by
      rw [embedding_card K L N, hdeg]
      exact hn
    have hfix_embedding : ∀ a : L →ₐ[K] N, σ.toAlgHom.comp a = a :=
      solvable_prime_action_two_fixed_of_nonfaithful Gal(N/K) (L →ₐ[K] N)
        hprime σ f g hfg hfixf hfixg
    let H : Subgroup Gal(N/K) := Subgroup.closure {σ}
    have hrange (a : L →ₐ[K] N) :
        a.fieldRange ≤ IntermediateField.fixedField H := by
      intro x hx
      obtain ⟨y, rfl⟩ := hx
      rw [IntermediateField.mem_fixedField_iff]
      intro τ hτ
      have hσfix : σ (a y) = a y := congrArg (fun b : L →ₐ[K] N => b y) (hfix_embedding a)
      have hstab : σ ∈ MulAction.stabilizer Gal(N/K) (a y) := hσfix
      have hsub : H ≤ MulAction.stabilizer Gal(N/K) (a y) := by
        apply (Subgroup.closure_le _).2
        simpa [H] using hstab
      exact hsub hτ
    have htop : IntermediateField.normalClosure K L N = ⊤ :=
      ((Algebra.IsAlgebraic.isNormalClosure_iff (F := K) (K := L) (L := N)).1
        (inferInstance : IsNormalClosure K L N)).2
    have hle : IntermediateField.normalClosure K L N ≤ IntermediateField.fixedField H :=
      (normalClosure_le_iff).2 hrange
    apply AlgEquiv.ext
    intro x
    have hx : x ∈ IntermediateField.fixedField H := by
      apply hle
      rw [htop]
      trivial
    exact (IntermediateField.mem_fixedField_iff (H := H) x).mp hx σ
      (Subgroup.subset_closure (Set.mem_singleton σ))
  letI : p.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hp0 hp
  letI : Q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime
    (Ideal.ne_bot_of_liesOver_of_ne_bot hp0 Q) hQ
  letI : Field (𝓞 K ⧸ p) := Ideal.Quotient.field p
  letI : Field (𝓞 N ⧸ Q) := Ideal.Quotient.field Q
  letI : Finite (𝓞 K ⧸ p) := Ring.HasFiniteQuotients.finiteQuotient hp0
  letI : Finite (𝓞 N ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient
    (Ideal.ne_bot_of_liesOver_of_ne_bot hp0 Q)
  letI : PerfectField (𝓞 K ⧸ p) := inferInstance
  letI : Algebra.IsSeparable (𝓞 K ⧸ p) (𝓞 N ⧸ Q) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hc := Ideal.card_stabilizer_eq (G := Gal(N/K)) p hp0 Q
  rw [hstab, Subgroup.card_bot,
    Ideal.ramificationIdxIn_eq_ramificationIdx p Q Gal(N/K),
    Ideal.inertiaDegIn_eq_inertiaDeg p Q Gal(N/K)] at hc
  exact ⟨Nat.eq_one_of_dvd_one ⟨p.inertiaDeg Q, hc⟩,
    Nat.eq_one_of_dvd_one ⟨p.ramificationIdx Q, by simpa [mul_comm] using hc⟩⟩

/-- §9 Exercise 3 (theorem of F. K. Schmidt).

Let `L|K` be an extension of number fields of prime degree `p` (NOT assumed
Galois). Assume it is *solvable*: the Galois group of its Galois closure is a
solvable group. Here we realize the Galois closure as the normal closure of `L`
over `K` inside an algebraic closure of `K`, and require its automorphism group
to be `IsSolvable`.

If the prime ideal `𝔭` of `O_K` is *unramified* in `L` (every prime of `O_L`
above `𝔭` has ramification index `1`) and has two *distinct* prime factors
`P` and `P'` in `O_L` *of degree `1`* (inertia/residue degree `1`), then `𝔭` is
*totally split* in `L`: it has exactly `p = [L:K]` prime factors in `O_L`, each
with ramification index `1` and inertia degree `1`. -/
theorem statement
    (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L]
    -- `p` is the (prime) degree of the extension `L|K`
    (p : ℕ) (hp : p.Prime) (hdeg : Module.finrank K L = p)
    -- solvability: the normal (Galois) closure of `L|K` has a solvable Galois group
    [IsSolvable
      (IntermediateField.normalClosure K L (AlgebraicClosure K) ≃ₐ[K]
       IntermediateField.normalClosure K L (AlgebraicClosure K))]
    -- a prime `𝔭` of `O_K`
    (𝔭 : Ideal (𝓞 K)) (h𝔭 : 𝔭.IsPrime) (h𝔭0 : 𝔭 ≠ ⊥)
    -- `𝔭` is unramified in `L`: every prime above it has ramification index `1`
    (hunram : ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver 𝔭 →
      Ideal.ramificationIdx 𝔭 Q = 1)
    -- two distinct degree-1 primes `P`, `P'` above `𝔭`
    (P P' : Ideal (𝓞 L)) (hPne : P ≠ P')
    (hP : P.IsPrime) (hPlies : P.LiesOver 𝔭) (hPdeg : Ideal.inertiaDeg 𝔭 P = 1)
    (hP' : P'.IsPrime) (hP'lies : P'.LiesOver 𝔭) (hP'deg : Ideal.inertiaDeg 𝔭 P' = 1) :
    -- conclusion: `𝔭` is totally split — exactly `p` primes above it, all with
    -- ramification index `1` and inertia degree `1`
    (𝔭.primesOver (𝓞 L)).ncard = p ∧
      (∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver 𝔭 →
        Ideal.ramificationIdx 𝔭 Q = 1 ∧ Ideal.inertiaDeg 𝔭 Q = 1) := by
  classical
  let N := IntermediateField.normalClosure K L (AlgebraicClosure K)
  let f₀ : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let f : L →ₐ[K] N := f₀.codRestrict N.toSubalgebra
    (fun x => f₀.fieldRange_le_normalClosure ⟨x, rfl⟩)
  letI : Algebra L N := f.toRingHom.toAlgebra
  letI : IsScalarTower K L N := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    exact (f.commutes x).symm
  letI : FiniteDimensional K N :=
    normalClosure.is_finiteDimensional K L (AlgebraicClosure K)
  letI : NumberField N := NumberField.of_module_finite K N
  letI : Nonempty (L →ₐ[K] AlgebraicClosure K) := ⟨f₀⟩
  letI : IsNormalClosure K L N := inferInstance
  have hN := closure_split K L N p hp hdeg 𝔭 h𝔭 h𝔭0 P P' hPne
    hP hPlies (hunram P hP hPlies) hPdeg
    hP' hP'lies (hunram P' hP' hP'lies) hP'deg
  have hsplit := split_descends K L N 𝔭 h𝔭 h𝔭0 hN
  refine ⟨?_, hsplit⟩
  letI : 𝔭.IsMaximal := Ring.DimensionLEOne.maximalOfPrime h𝔭0 h𝔭
  have hsum := Ideal.sum_ramification_inertia (S := 𝓞 L) K L h𝔭0
  have hterms : ∀ Q ∈ primesOverFinset 𝔭 (𝓞 L),
      𝔭.ramificationIdx Q * 𝔭.inertiaDeg Q = 1 := by
    intro Q hQ
    obtain ⟨hq, hov⟩ := (mem_primesOverFinset_iff h𝔭0 (𝓞 L)).mp hQ
    obtain ⟨he, hf⟩ := hsplit Q hq hov
    rw [he, hf, one_mul]
  have hc : (primesOverFinset 𝔭 (𝓞 L)).card = p := by
    calc
      _ = ∑ Q ∈ primesOverFinset 𝔭 (𝓞 L), (1 : ℕ) := by simp
      _ = ∑ Q ∈ primesOverFinset 𝔭 (𝓞 L),
          𝔭.ramificationIdx Q * 𝔭.inertiaDeg Q :=
        Finset.sum_congr rfl (fun Q hQ => (hterms Q hQ).symm)
      _ = Module.finrank K L := hsum
      _ = p := hdeg
  rw [← coe_primesOverFinset h𝔭0 (𝓞 L), Set.ncard_coe_finset]
  exact hc

end I_9_ex3

end Neukirch_ANT_I_9_Ex3
