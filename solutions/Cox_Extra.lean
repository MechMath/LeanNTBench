import Mathlib

/- Proof-only auxiliary material for Cox, Extra.
   The integral-coordinate argument is adapted from `NT9031IntegralBasis` in
   `solutions/AlgNTex_6_5_16.lean`; original authors and benchmark contributors
   retain attribution. -/


namespace NT0167PrimeFamily

open Finset

abbrev primeProduct (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

theorem exists_odd_prime_set (k : ℕ) :
    ∃ s : Finset ℕ, s.card = k ∧ ∀ p ∈ s, Nat.Prime p ∧ p ≠ 2 := by
  have h := Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
  obtain ⟨s, hs, hc⟩ := h.exists_subset_card_eq k
  refine ⟨s, hc, ?_⟩
  intro p hp
  simpa using hs hp

theorem primeProduct_pos (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    0 < primeProduct s :=
  Finset.prod_pos (fun p hp => (hs p hp).pos)

theorem primeProduct_squarefree (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (primeProduct s) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq)
  · intro p hp
    exact (hs p hp).squarefree

theorem primeProduct_odd (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≠ 2) : Odd (primeProduct s) := by
  induction s using Finset.induction with
  | empty => simp [primeProduct]
  | @insert p s hp ih =>
    rw [primeProduct, Finset.prod_insert hp]
    exact ((hs p (by simp)).1.odd_of_ne_two (hs p (by simp)).2).mul
      (ih (fun q hq => hs q (by simp [hq])))

theorem primeProduct_subset (s t : Finset ℕ) (hst : t ⊆ s)
    (hs : ∀ p ∈ s, Nat.Prime p) : primeProduct t ≤ primeProduct s := by
  exact Finset.prod_le_prod_of_subset_of_one_le hst
    (fun _ _ => Nat.zero_le _) (fun p hp _ => (hs p hp).one_lt.le)

theorem primeProduct_nonempty_gt_one (s : Finset ℕ) (hne : s.Nonempty)
    (hs : ∀ p ∈ s, Nat.Prime p) : 1 < primeProduct s := by
  obtain ⟨p, hp⟩ := hne
  have hle : p ≤ primeProduct s := by
    simpa [primeProduct] using primeProduct_subset s {p} (by simpa) hs
  exact (hs p hp).one_lt.trans_le hle

theorem primeProduct_not_int_square (s : Finset ℕ) (hne : s.Nonempty)
    (hs : ∀ p ∈ s, Nat.Prime p) (a : ℤ) : a ^ 2 ≠ (primeProduct s : ℤ) := by
  intro heq
  have hsf : Squarefree (primeProduct s : ℤ) :=
    Int.squarefree_natCast.mpr (primeProduct_squarefree s hs)
  have hu : IsUnit a := hsf a (by rw [← pow_two, heq])
  have ha : a = 1 ∨ a = -1 := Int.isUnit_iff.mp hu
  have hgt : 1 < primeProduct s := primeProduct_nonempty_gt_one s hne hs
  have hgt' : (1 : ℤ) < primeProduct s := by exact_mod_cast hgt
  rcases ha with rfl | rfl
  · have heq' : (1 : ℤ) = primeProduct s := by simpa only [one_pow] using heq
    exact (ne_of_lt hgt') heq'
  · have heq' : (1 : ℤ) = primeProduct s := by simpa only [neg_one_sq] using heq
    exact (ne_of_lt hgt') heq'

theorem infinitely_many_large_primes (B : ℕ) :
    {q : ℕ | Nat.Prime q ∧ B < q}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  intro hb
  obtain ⟨b, hb⟩ := hb
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (max B b + 1)
  have hB : B < q := by omega
  have hbound := hb (show q ∈ {q : ℕ | Nat.Prime q ∧ B < q} from ⟨hp, hB⟩)
  omega

theorem quadratic_parameter_properties (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≠ 2)
    (q : ℕ) (hq : Nat.Prime q) (hlarge : 4 * primeProduct s < q) :
    0 < 2 * primeProduct s * q ∧
    Squarefree (2 * primeProduct s * q) ∧
    (2 * primeProduct s * q) % 4 = 2 ∧
    primeProduct s < 2 * primeProduct s * q := by
  have hP := primeProduct_pos s (fun p hp => (hs p hp).1)
  have hPsf := primeProduct_squarefree s (fun p hp => (hs p hp).1)
  have hPodd := primeProduct_odd s hs
  have hqne : q ≠ 2 := by omega
  have hqodd := hq.odd_of_ne_two hqne
  have htwoP : Nat.Coprime 2 (primeProduct s) := Nat.coprime_two_left.mpr hPodd
  have h2Psf : Squarefree (2 * primeProduct s) := squarefree_mul_iff.mpr
    ⟨Nat.coprime_iff_isRelPrime.mp htwoP, Nat.prime_two.squarefree, hPsf⟩
  have hqP : Nat.Coprime q (2 * primeProduct s) :=
    Nat.coprime_of_lt_prime (Nat.ne_of_gt (by omega)) (by omega) hq
  have hsf : Squarefree (2 * primeProduct s * q) := squarefree_mul_iff.mpr
    ⟨Nat.coprime_iff_isRelPrime.mp hqP.symm, h2Psf, hq.squarefree⟩
  refine ⟨Nat.mul_pos (Nat.mul_pos (by decide) hP) hq.pos, hsf, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hPodd
    obtain ⟨b, hb⟩ := hqodd
    rw [ha, hb]
    rw [show 2 * (2 * a + 1) * (2 * b + 1) = 4 * (2 * a * b + a + b) + 2 by ring]
    omega
  · nlinarith [hq.two_le]

/-- Infinitely many distinct positive squarefree parameters d ≡ 2 mod 4
carry the same selected prime factors. -/
theorem infinitely_many_parameters (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≠ 2) :
    {d : ℕ | ∃ q : ℕ, Nat.Prime q ∧ 4 * primeProduct s < q ∧
      d = 2 * primeProduct s * q}.Infinite := by
  have hP := primeProduct_pos s (fun p hp => (hs p hp).1)
  have hinj : Set.InjOn (fun q : ℕ => 2 * primeProduct s * q)
      {q : ℕ | Nat.Prime q ∧ 4 * primeProduct s < q} := by
    intro a _ b _ hab
    nlinarith
  have himg := (infinitely_many_large_primes (4 * primeProduct s)).image hinj
  apply himg.mono
  rintro d ⟨q, hq, rfl⟩
  exact ⟨q, hq.1, hq.2, rfl⟩

end NT0167PrimeFamily


noncomputable section

namespace NT0167TwoClassEmbedding

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [CommGroup G]

private theorem order_two_eval_add (c : G) (hc : c ^ 2 = 1) (a b : ZMod 2) :
    c ^ (a + b).val = c ^ a.val * c ^ b.val := by
  rw [ZMod.val_add]
  have ha : a.val < 2 := ZMod.val_lt a
  have hb : b.val < 2 := ZMod.val_lt b
  interval_cases hA : a.val <;> interval_cases hB : b.val <;>
    norm_num [hc, ← pow_two]

def classHom (c : ι → G) (hc : ∀ i, c i ^ 2 = 1) :
    (ι → Multiplicative (ZMod 2)) →* G where
  toFun a := ∏ i, c i ^ (Multiplicative.toAdd (a i)).val
  map_one' := by simp
  map_mul' a b := by
    simp only [Pi.mul_apply, toAdd_mul]
    simp_rw [order_two_eval_add _ (hc _)]
    exact Finset.prod_mul_distrib

private theorem classHom_eq_prod_support (c : ι → G) (hc : ∀ i, c i ^ 2 = 1)
    (a : ι → Multiplicative (ZMod 2)) :
    classHom c hc a = ∏ i ∈ Finset.univ.filter (fun i => a i ≠ 1), c i := by
  rw [← Finset.prod_ite_mem_eq]
  apply Finset.prod_congr rfl
  intro i hi
  change c i ^ (Multiplicative.toAdd (a i)).val =
    if i ∈ Finset.univ.filter (fun i => a i ≠ 1) then c i else 1
  have hcases : Multiplicative.toAdd (a i) = 0 ∨ Multiplicative.toAdd (a i) = 1 := by
    generalize Multiplicative.toAdd (a i) = z
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hcases with h | h
  · have ha : a i = 1 := Multiplicative.toAdd.injective h
    simp [ha]
  · have ha : a i ≠ 1 := by intro he; simpa [he] using h
    simp [ha, h, ZMod.val_one]

theorem classHom_injective (c : ι → G) (hc : ∀ i, c i ^ 2 = 1)
    (hind : ∀ s : Finset ι, s.Nonempty → ∏ i ∈ s, c i ≠ 1) :
    Function.Injective (classHom c hc) := by
  apply (classHom c hc).ker_eq_bot_iff.mp
  apply le_antisymm
  · intro a ha
    change a = 1
    have he : classHom c hc a = 1 := ha
    rw [classHom_eq_prod_support] at he
    have hempty : Finset.univ.filter (fun i => a i ≠ 1) = ∅ := by
      by_contra hne
      exact hind _ (Finset.nonempty_iff_ne_empty.mpr hne) he
    funext i
    change a i = 1
    by_contra hi
    have hmem : i ∈ Finset.univ.filter (fun i => a i ≠ 1) := by simp [hi]
    simpa [hempty] using hmem
  · exact bot_le

end NT0167TwoClassEmbedding


namespace NT0167SmallNormIdeal

open NumberField

/-- Small nonsquare positive norms obstruct principality in an imaginary
quadratic integer ring with its explicit integral norm formula. -/
theorem not_isPrincipal_of_small_norm
    {K : Type*} [Field K] [NumberField K] (d m : ℕ)
    (hd : 0 < d) (hmd : m < d)
    (hm : ∀ a : ℤ, a ^ 2 ≠ (m : ℤ))
    (hnorm : ∀ x : 𝓞 K, ∃ a b : ℤ, Algebra.norm ℤ x = a ^ 2 + (d : ℤ) * b ^ 2)
    (I : Ideal (𝓞 K)) (hI : Ideal.absNorm I = m) : ¬ I.IsPrincipal := by
  intro hprincipal
  obtain ⟨x, hx⟩ := (Submodule.isPrincipal_iff I).mp hprincipal
  have hnormabs : (Algebra.norm ℤ x).natAbs = m := by
    rw [hx] at hI
    change Ideal.absNorm (Ideal.span {x}) = m at hI
    rw [Ideal.absNorm_span_singleton] at hI
    exact hI
  obtain ⟨a, b, hn⟩ := hnorm x
  have hnn : 0 ≤ Algebra.norm ℤ x := by
    rw [hn]
    positivity
  have heq : Algebra.norm ℤ x = (m : ℤ) := by
    rw [← hnormabs, Int.natCast_natAbs, abs_of_nonneg hnn]
  have hb : b = 0 := by
    by_contra hb
    have hb' : b ≤ -1 ∨ 1 ≤ b := by omega
    have hb2 : 1 ≤ b ^ 2 := by rcases hb' with h | h <;> nlinarith
    have hd' : (0 : ℤ) < d := by exact_mod_cast hd
    have hmd' : (m : ℤ) < d := by exact_mod_cast hmd
    nlinarith [sq_nonneg a]
  exact hm a (by simpa [hb] using hn.symm.trans heq)

end NT0167SmallNormIdeal


noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace NT0167ClassFamily

open NumberField
open scoped nonZeroDivisors

/-- Independent small-norm ramified ideal classes produce the required
class-number divisor. All arithmetic hypotheses concern explicit ideals. -/
theorem class_number_divisible
    {K : Type*} [Field K] [NumberField K]
    (d : ℕ) (hd : 0 < d)
    (hnorm : ∀ x : 𝓞 K, ∃ a b : ℤ, Algebra.norm ℤ x = a ^ 2 + (d : ℤ) * b ^ 2)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (hsmall : NT0167PrimeFamily.primeProduct s < d)
    (I : s → (Ideal (𝓞 K))⁰)
    (hI : ∀ p : s, Ideal.absNorm (I p).1 = p.1)
    (hI2 : ∀ p : s, ((I p) ^ 2 : (Ideal (𝓞 K))⁰).1.IsPrincipal) :
    2 ^ s.card ∣ NumberField.classNumber K := by
  classical
  let c : s → ClassGroup (𝓞 K) := fun p => ClassGroup.mk0 (I p)
  have hc : ∀ p : s, c p ^ 2 = 1 := by
    intro p
    change ClassGroup.mk0 (I p) ^ 2 = 1
    rw [← map_pow (ClassGroup.mk0 : (Ideal (𝓞 K))⁰ →* ClassGroup (𝓞 K))]
    exact (ClassGroup.mk0_eq_one_iff ((I p ^ 2).2)).mpr (hI2 p)
  have hind : ∀ t : Finset s, t.Nonempty → ∏ p ∈ t, c p ≠ 1 := by
    intro t ht he
    let J : (Ideal (𝓞 K))⁰ := ∏ p ∈ t, I p
    have hprincipal : J.1.IsPrincipal := by
      have hclass : ClassGroup.mk0 J = 1 := by
        change ClassGroup.mk0 (∏ p ∈ t, I p) = 1
        rw [map_prod]
        exact he
      exact (ClassGroup.mk0_eq_one_iff J.2).mp hclass
    let u : Finset ℕ := t.image Subtype.val
    have hune : u.Nonempty := ht.image _
    have hus : u ⊆ s := by
      intro p hp
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
      exact q.2
    have hum : NT0167PrimeFamily.primeProduct u < d :=
      (NT0167PrimeFamily.primeProduct_subset s u hus hs).trans_lt hsmall
    have huprime : ∀ p ∈ u, Nat.Prime p := fun p hp => hs p (hus hp)
    have hJn : Ideal.absNorm J.1 = NT0167PrimeFamily.primeProduct u := by
      change Ideal.absNorm ((∏ p ∈ t, I p : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = _
      simp only [SubmonoidClass.coe_finset_prod, map_prod]
      simp_rw [hI]
      rw [NT0167PrimeFamily.primeProduct, Finset.prod_image]
      exact fun _ _ _ _ h => Subtype.val_injective h
    exact NT0167SmallNormIdeal.not_isPrincipal_of_small_norm d _ hd hum
      (NT0167PrimeFamily.primeProduct_not_int_square u hune huprime)
      hnorm J.1 hJn hprincipal
  let f := NT0167TwoClassEmbedding.classHom c hc
  have hf : Function.Injective f := NT0167TwoClassEmbedding.classHom_injective c hc hind
  have hcard : Nat.card (s → Multiplicative (ZMod 2)) = 2 ^ s.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun]
    simp
  rw [NumberField.classNumber, ← Nat.card_eq_fintype_card, ← hcard]
  have hrange : Nat.card (s → Multiplicative (ZMod 2)) = Nat.card f.range :=
    Nat.card_congr (MulEquiv.ofBijective f.rangeRestrict
      ⟨fun x y h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩).toEquiv
  rw [hrange]
  exact Subgroup.card_subgroup_dvd_card f.range

end NT0167ClassFamily


noncomputable section

namespace NT0167QuadraticRootEquiv

open Polynomial

/-- Every quadratic number field containing a root of a given irreducible
quadratic polynomial is canonically isomorphic to its AdjoinRoot model. -/
def rootEquiv (f : ℚ[X]) [Fact (Irreducible f)] (hf2 : f.natDegree = 2)
    (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (α : K) (hα : f.eval₂ (algebraMap ℚ K) α = 0) :
    AdjoinRoot f ≃ₐ[ℚ] K := by
  let φ : AdjoinRoot f →ₐ[ℚ] K :=
    AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ K) α hα
  have hfin : Module.finrank ℚ (AdjoinRoot f) = 2 := by
    simpa only [AdjoinRoot, hf2] using (finrank_quotient_span_eq_natDegree (f := f))
  haveI : FiniteDimensional ℚ (AdjoinRoot f) :=
    (AdjoinRoot.powerBasis (Fact.out : Irreducible f).ne_zero).finite
  have hs : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hfin.trans hK.symm) (f := φ.toLinearMap)).mp φ.injective
  exact AlgEquiv.ofBijective φ ⟨φ.injective, hs⟩

end NT0167QuadraticRootEquiv


noncomputable section

namespace NT0167ClassNumberTransport

open NumberField CommRing

/-- Ring isomorphisms transport Picard groups by extension of scalars. -/
def picCongr {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Pic R ≃* Pic S := by
  let f := Pic.mapRingHom e.toRingHom
  let g := Pic.mapRingHom e.symm.toRingHom
  apply MulEquiv.ofBijective f
  have hgf : g.comp f = MonoidHom.id _ := by
    dsimp [f, g]
    rw [Pic.mapRingHom_comp_mapRingHom]
    change Pic.mapRingHom (e.symm.toRingHom.comp e.toRingHom) = _
    rw [show e.symm.toRingHom.comp e.toRingHom = RingHom.id R by ext x; simp]
    exact Pic.mapRingHom_id
  have hfg : f.comp g = MonoidHom.id _ := by
    dsimp [f, g]
    rw [Pic.mapRingHom_comp_mapRingHom]
    change Pic.mapRingHom (e.toRingHom.comp e.symm.toRingHom) = _
    rw [show e.toRingHom.comp e.symm.toRingHom = RingHom.id S by ext x; simp]
    exact Pic.mapRingHom_id
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have h := congrArg g hxy
    simpa only [← MonoidHom.comp_apply, hgf, MonoidHom.id_apply] using h
  · intro y
    exact ⟨g y, by simpa only [← MonoidHom.comp_apply, hfg, MonoidHom.id_apply]⟩

def classGroupCongr {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] (e : R ≃+* S) : ClassGroup R ≃* ClassGroup S :=
  (ClassGroup.equivPic R).trans ((picCongr e).trans (ClassGroup.equivPic S).symm)

theorem classNumber_eq_of_ringEquiv
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (e : K ≃+* L) : NumberField.classNumber K = NumberField.classNumber L := by
  exact Fintype.card_congr (classGroupCongr (RingOfIntegers.mapRingEquiv e)).toEquiv

end NT0167ClassNumberTransport


/- Adapted from `NT9031IntegralBasis` in `solutions/AlgNTex_6_5_16.lean`.
   Original LeanANT authors and benchmark contributors retain attribution. -/

namespace Cox_Extra_Integral

open Polynomial Module NumberField

noncomputable abbrev f (d : ℕ) : ℚ[X] := X ^ 2 + C (d : ℚ)

lemma f_irreducible (d : ℕ) (hd : 0 < d) : Irreducible (f d) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have hdeg : (f d).natDegree = 2 := by
      rw [f, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by norm_num)]
      simp
    simp [hdeg]
  · intro x hx
    have hdq : (0 : ℚ) < d := by exact_mod_cast hd
    simp [f, Polynomial.IsRoot.def] at hx
    nlinarith [sq_nonneg x]

variable (d : ℕ) [Fact (0 < d)]

instance : Fact (Irreducible (f d)) := ⟨f_irreducible d Fact.out⟩

noncomputable abbrev K := AdjoinRoot (f d)
noncomputable abbrev θ : K d := AdjoinRoot.root (f d)

lemma f_monic : (f d).Monic := by unfold f; monicity <;> norm_num
lemma f_degree : (f d).natDegree = 2 := by unfold f; compute_degree <;> norm_num

lemma root_relation : (θ d) ^ 2 + (d : K d) = 0 := by
  simpa [f] using AdjoinRoot.eval₂_root (f d)

lemma theta_integral : IsIntegral ℤ (θ d) := by
  refine ⟨X ^ 2 + C (d : ℤ), ?_, ?_⟩
  · monicity <;> norm_num
  · simpa using root_relation d

noncomputable abbrev pb : PowerBasis ℚ (K d) where
  gen := θ d
  dim := 2
  basis := (AdjoinRoot.powerBasis (f_monic d).ne_zero).basis.reindex (finCongr (f_degree d))
  basis_eq_pow i := by
    rw [Basis.reindex_apply, (AdjoinRoot.powerBasis (f_monic d).ne_zero).basis_eq_pow]
    rfl

lemma pb_minpoly : (pb d).minpolyGen = f d := by
  rw [PowerBasis.minpolyGen_eq]
  exact AdjoinRoot.minpoly_powerBasis_gen_of_monic (f_monic d)

@[simp] lemma pb_basis_zero : (pb d).basis 0 = (1 : K d) := by
  simpa using (pb d).basis_eq_pow 0

@[simp] lemma pb_basis_one : (pb d).basis 1 = θ d := by
  simpa using (pb d).basis_eq_pow 1

lemma theta_matrix : Algebra.leftMulMatrix (pb d).basis (θ d) =
    !![0, -(d : ℚ); 1, 0] := by
  change Algebra.leftMulMatrix (pb d).basis (pb d).gen = _
  rw [PowerBasis.leftMulMatrix, pb_minpoly]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [f, pb, Polynomial.coeff_X]

lemma trace_theta_pow (n : ℕ) : Algebra.trace ℚ (K d) ((θ d) ^ n) =
    Matrix.trace ((!![0, -(d : ℚ); 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) ^ n) := by
  rw [Algebra.trace_eq_matrix_trace (pb d).basis, map_pow, theta_matrix]

lemma trace_values : Algebra.trace ℚ (K d) 1 = 2 ∧
    Algebra.trace ℚ (K d) (θ d) = 0 ∧
    Algebra.trace ℚ (K d) ((θ d) ^ 2) = -(2 * d : ℚ) := by
  have h0 := trace_theta_pow d 0
  have h1 := trace_theta_pow d 1
  have h2 := trace_theta_pow d 2
  norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_succ, pow_succ,
    Matrix.mul_apply, Matrix.one_apply] at h0 h1 h2
  refine ⟨h0, h1, ?_⟩
  calc
    Algebra.trace ℚ (K d) ((θ d) ^ 2) = -(d : ℚ) + -(d : ℚ) := by
      simpa [pow_two] using h2
    _ = -(2 * d : ℚ) := by ring

lemma representation (x : K d) : ∃ a b : ℚ,
    x = a • (1 : K d) + b • θ d := by
  refine ⟨(pb d).basis.repr x 0, (pb d).basis.repr x 1, ?_⟩
  have h := (pb d).basis.sum_repr x
  simpa only [Fin.sum_univ_two, pb_basis_zero (d := d), pb_basis_one (d := d)] using h.symm

lemma trace_form (a b : ℚ) :
    Algebra.trace ℚ (K d) (a • (1 : K d) + b • θ d) = 2 * a := by
  obtain ⟨h0, h1, _⟩ := trace_values d
  rw [map_add, map_smul, map_smul, h0, h1]
  simp; ring

lemma norm_form (a b : ℚ) :
    Algebra.norm ℚ (a • (1 : K d) + b • θ d) = a ^ 2 + d * b ^ 2 := by
  rw [Algebra.norm_eq_matrix_det (pb d).basis, map_add, map_smul, map_smul,
    map_one, theta_matrix]
  change Matrix.det (a • (1 : Matrix (Fin 2) (Fin 2) ℚ) +
    b • !![0, -(d : ℚ); 1, 0]) = _
  simp [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
  ring

lemma trace_mul_theta (a b : ℚ) :
    Algebra.trace ℚ (K d) ((a • (1 : K d) + b • θ d) * θ d) =
      -(2 * d : ℚ) * b := by
  obtain ⟨_, h1, h2⟩ := trace_values d
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, ← pow_two,
    map_add, map_smul, map_smul, h1, h2]
  simp; ring

lemma even_of_mod4_two (a c : ZMod 4) (h : a ^ 2 + 2 * c ^ 2 = 0) :
    ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) a = 0 ∧
    ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) c = 0 := by
  fin_cases a <;> fin_cases c <;>
    (first | decide | (exfalso; exact absurd h (by decide)))

lemma integral_coordinates (hsq : Squarefree d) (hd4 : d % 4 = 2)
    (x : K d) (hx : IsIntegral ℤ x) :
    ∃ a b : ℤ, x = (a : K d) + (b : K d) * θ d := by
  obtain ⟨a, b, rfl⟩ := representation d x
  obtain ⟨A, hA⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_trace (L := ℚ) hx)
  obtain ⟨B, hB⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_trace (L := ℚ) (hx.mul (theta_integral d)))
  obtain ⟨N, hN⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_norm ℚ hx)
  rw [trace_form] at hA
  rw [trace_mul_theta] at hB
  rw [norm_form] at hN
  change (A : ℚ) = 2 * a at hA
  change (B : ℚ) = -(2 * d : ℚ) * b at hB
  change (N : ℚ) = a ^ 2 + d * b ^ 2 at hN
  have heqRat : (4 * (d : ℚ)) * (N : ℚ) =
      (d : ℚ) * (A : ℚ) ^ 2 + (B : ℚ) ^ 2 := by
    calc
      (4 * (d : ℚ)) * (N : ℚ) = 4 * d * (a ^ 2 + d * b ^ 2) := by rw [hN]
      _ = (d : ℚ) * (2 * a) ^ 2 + (-(2 * d : ℚ) * b) ^ 2 := by ring
      _ = (d : ℚ) * (A : ℚ) ^ 2 + (B : ℚ) ^ 2 := by rw [hA, hB]
  have heq : (4 * (d : ℤ)) * N = (d : ℤ) * A ^ 2 + B ^ 2 := by
    exact_mod_cast heqRat
  have hdivsq : (d : ℤ) ∣ B ^ 2 := by
    refine ⟨4 * N - A ^ 2, ?_⟩
    nlinarith [heq]
  have hsqZ : Squarefree (d : ℤ) := Int.squarefree_natCast.mpr hsq
  have hdiv : (d : ℤ) ∣ B :=
    (hsqZ.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hdivsq
  obtain ⟨C, hBC⟩ := hdiv
  have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fact.out : 0 < d))
  have he4 : 4 * N = A ^ 2 + (d : ℤ) * C ^ 2 := by
    rw [hBC] at heq
    have hfactor : (d : ℤ) * (4 * N - A ^ 2 - d * C ^ 2) = 0 := by
      linear_combination heq
    have hz := (mul_eq_zero.mp hfactor).resolve_left hdZ
    nlinarith
  have hd4z : (d : ZMod 4) = 2 := by
    calc
      (d : ZMod 4) = ((d % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod d 4).symm
      _ = 2 := by rw [hd4]; rfl
  have hz : (4 : ZMod 4) * (N : ZMod 4) =
      (A : ZMod 4) ^ 2 + (d : ZMod 4) * (C : ZMod 4) ^ 2 := by
    simpa only [map_mul, map_add, map_pow, map_ofNat] using
      congrArg (Int.castRingHom (ZMod 4)) he4
  have hm : (A : ZMod 4) ^ 2 + 2 * (C : ZMod 4) ^ 2 = 0 := by
    simpa only [hd4z, show (4 : ZMod 4) = 0 from rfl, zero_mul] using hz.symm
  have hev := even_of_mod4_two (A : ZMod 4) (C : ZMod 4) hm
  have hAe : (2 : ℤ) ∣ A :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd A 2).mp (by simpa using hev.1)
  have hCe : (2 : ℤ) ∣ C :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd C 2).mp (by simpa using hev.2)
  obtain ⟨u, hu⟩ := hAe
  obtain ⟨v, hv⟩ := hCe
  refine ⟨u, -v, ?_⟩
  have ha : a = u := by
    rw [hu] at hA
    push_cast at hA
    linarith
  have hb : b = -v := by
    have hB' := hB
    rw [hBC, hv] at hB'
    push_cast at hB'
    have hzero : (d : ℚ) * (b + v) = 0 := by nlinarith [hB']
    rcases mul_eq_zero.mp hzero with h | h
    · have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hdZ
      exact False.elim (hdQ h)
    · linarith
  rw [ha, hb]
  simp [Algebra.smul_def]

noncomputable def intVectors : Fin 2 → 𝓞 (K d) :=
  ![1, ⟨θ d, theta_integral d⟩]

lemma intVectors_basis (hsq : Squarefree d) (hd4 : d % 4 = 2) :
    Function.Bijective (Finsupp.linearCombination ℤ (intVectors d)) := by
  constructor
  · change LinearIndependent ℤ (intVectors d)
    apply LinearIndependent.of_comp ((algebraMap (𝓞 (K d)) (K d)).toIntLinearMap)
    have hi := (pb d).basis.linearIndependent.restrict_scalars' ℤ
    convert hi using 1
    ext i
    fin_cases i
    · simpa only [intVectors, Matrix.cons_val_zero] using
        (pb_basis_zero (d := d)).symm
    · simpa only [intVectors, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
        (pb_basis_one (d := d)).symm
  · intro x
    obtain ⟨a, b, h⟩ := integral_coordinates d hsq hd4 (x : K d) x.property
    refine ⟨Finsupp.single 0 a + Finsupp.single 1 b, ?_⟩
    apply Subtype.ext
    change (((Finsupp.linearCombination ℤ (intVectors d))
      (Finsupp.single 0 a + Finsupp.single 1 b) : 𝓞 (K d)) : K d) = (x : K d)
    rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    change (algebraMap (𝓞 (K d)) (K d))
      (a • intVectors d 0 + b • intVectors d 1) = (x : K d)
    rw [map_add, map_zsmul, map_zsmul]
    simpa [intVectors, zsmul_eq_mul] using h.symm

noncomputable def intBasis (hsq : Squarefree d) (hd4 : d % 4 = 2) :
    Basis (Fin 2) ℤ (𝓞 (K d)) := by
  classical
  have hli : LinearIndependent ℤ (intVectors d) :=
    (intVectors_basis d hsq hd4).1
  have hs : Submodule.span ℤ (Set.range (intVectors d)) = ⊤ := by
    rw [← Finsupp.range_linearCombination, LinearMap.range_eq_top]
    exact (intVectors_basis d hsq hd4).2
  exact Basis.mk hli hs.ge

@[simp] lemma intBasis_apply (hsq : Squarefree d) (hd4 : d % 4 = 2)
    (i : Fin 2) : intBasis d hsq hd4 i = intVectors d i := by
  simp [intBasis, Basis.mk_apply]

noncomputable abbrev R := QuadraticAlgebra ℤ (-(d : ℤ)) 0
noncomputable def omegaO : 𝓞 (K d) := ⟨θ d, theta_integral d⟩

lemma omegaO_relation : omegaO d * omegaO d =
    (-(d : ℤ)) • (1 : 𝓞 (K d)) + (0 : ℤ) • omegaO d := by
  apply Subtype.ext
  change θ d * θ d = (-(d : ℤ)) • (1 : K d) + (0 : ℤ) • θ d
  calc
    θ d * θ d = -(d : K d) := by
      have hr := root_relation d
      calc
        θ d * θ d = (θ d) ^ 2 := by ring
        _ = -(d : K d) := eq_neg_of_add_eq_zero_left hr
    _ = (-(d : ℤ)) • (1 : K d) + (0 : ℤ) • θ d := by
      simp [zsmul_eq_mul]

noncomputable def toO : R d →+* 𝓞 (K d) :=
  (QuadraticAlgebra.lift ⟨omegaO d, omegaO_relation d⟩).toRingHom

lemma toO_apply (z : R d) :
    toO d z = z.re • (1 : 𝓞 (K d)) + z.im • omegaO d := rfl

lemma intBasis_repr_toO (hsq : Squarefree d) (hd4 : d % 4 = 2)
    (z : R d) :
    (intBasis d hsq hd4).repr (toO d z) = ![z.re, z.im] := by
  have h0 : (intBasis d hsq hd4).repr (1 : 𝓞 (K d)) = Finsupp.single 0 1 := by
    rw [← show intBasis d hsq hd4 0 = (1 : 𝓞 (K d)) by
      simp [intVectors]]
    exact (intBasis d hsq hd4).repr_self 0
  have h1 : (intBasis d hsq hd4).repr (omegaO d) = Finsupp.single 1 1 := by
    rw [← show intBasis d hsq hd4 1 = omegaO d by
      simp [intVectors, omegaO]]
    exact (intBasis d hsq hd4).repr_self 1
  rw [toO_apply, map_add, map_smul, map_smul]
  rw [h0, h1]
  ext i
  fin_cases i <;> simp

lemma toO_bijective (hsq : Squarefree d) (hd4 : d % 4 = 2) :
    Function.Bijective (toO d) := by
  constructor
  · intro x y h
    have hr := congrArg (intBasis d hsq hd4).repr h
    have hr' : ![x.re, x.im] = ![y.re, y.im] := by
      ext i
      have hi := congrArg (fun v : Fin 2 →₀ ℤ => v i) hr
      simpa [intBasis_repr_toO] using hi
    apply QuadraticAlgebra.ext
    · exact congrArg (fun v : Fin 2 → ℤ => v 0) hr'
    · exact congrArg (fun v : Fin 2 → ℤ => v 1) hr'
  · intro y
    let v := (intBasis d hsq hd4).repr y
    refine ⟨⟨v 0, v 1⟩, ?_⟩
    apply (intBasis d hsq hd4).repr.injective
    ext i
    have hi := congrArg (fun w : Fin 2 → ℤ => w i)
      (intBasis_repr_toO d hsq hd4 (⟨v 0, v 1⟩ : R d))
    fin_cases i <;> simpa [v] using hi

noncomputable def equivO (hsq : Squarefree d) (hd4 : d % 4 = 2) :
    R d ≃+* 𝓞 (K d) :=
  RingEquiv.ofBijective (toO d) (toO_bijective d hsq hd4)

lemma norm_integer_coordinates (hsq : Squarefree d) (hd4 : d % 4 = 2)
    (x : 𝓞 (K d)) :
    ∃ a b : ℤ, Algebra.norm ℤ x = a ^ 2 + (d : ℤ) * b ^ 2 := by
  obtain ⟨a, b, h⟩ := integral_coordinates d hsq hd4 (x : K d) x.property
  refine ⟨a, b, ?_⟩
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int, h]
  have hh := norm_form d (a : ℚ) (b : ℚ)
  simpa [Algebra.smul_def] using hh

end Cox_Extra_Integral


namespace Cox_Extra_Ideal

abbrev R (d : ℕ) := QuadraticAlgebra ℤ (-(d : ℤ)) 0

def ramifiedIdeal (d p : ℕ) : Ideal (R d) :=
  Ideal.span {((p : ℤ) : R d), (QuadraticAlgebra.omega : R d)}

lemma omega_sq (d : ℕ) :
    (QuadraticAlgebra.omega : R d) * QuadraticAlgebra.omega = -(d : R d) := by
  rw [QuadraticAlgebra.omega_mul_omega_eq_add]
  simp

lemma ramifiedIdeal_sq (d p : ℕ) (hsq : Squarefree d) (hpd : p ∣ d) :
    ramifiedIdeal d p ^ 2 = Ideal.span {((p : ℤ) : R d)} := by
  obtain ⟨t, ht⟩ := hpd
  have hsqprod : Squarefree (p * t) := by simpa [ht] using hsq
  have hcop : Nat.Coprime p t :=
    Nat.coprime_iff_isRelPrime.mpr (IsRelPrime.of_squarefree_mul hsqprod)
  let w : R d := ((p : ℤ) : R d)
  let z : R d := QuadraticAlgebra.omega
  let J : Ideal (R d) := Ideal.span {w, z}
  have hJ : ramifiedIdeal d p = J := rfl
  have hw : w ∈ J := Ideal.subset_span (by simp)
  have hz : z ∈ J := Ideal.subset_span (by simp)
  have hww : w * w ∈ J ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hw hw
  have hzz : z * z ∈ J ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hz hz
  have hzz' : -(d : R d) ∈ J ^ 2 := by
    simpa only [z, omega_sq] using hzz
  have hspan : J ^ 2 ≤ Ideal.span {w} := by
    change (Ideal.span {w, z}) ^ 2 ≤ Ideal.span {w}
    rw [pow_two, Ideal.span_pair_mul_span_pair]
    apply Ideal.span_le.mpr
    rintro x (rfl | rfl | rfl | rfl)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right w w)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right w z)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_left w z)
    · rw [show z * z = -(d : R d) by simpa [z] using omega_sq d]
      apply Ideal.mem_span_singleton.mpr
      refine ⟨-((t : ℤ) : R d), ?_⟩
      simp [w, ht, mul_comm, mul_left_comm, mul_assoc]
  have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p t + (t : ℤ) * Nat.gcdB p t := by
    simpa [hcop] using Nat.gcd_eq_gcd_ab p t
  have hpe : (p : ℤ) =
      (Nat.gcdA p t : ℤ) * (p : ℤ) ^ 2 + Nat.gcdB p t * (d : ℤ) := by
    calc
      (p : ℤ) = (p : ℤ) * 1 := by ring
      _ = (p : ℤ) * ((p : ℤ) * Nat.gcdA p t + (t : ℤ) * Nat.gcdB p t) := by
        rw [← hbez]
      _ = (Nat.gcdA p t : ℤ) * (p : ℤ) ^ 2 + Nat.gcdB p t * (d : ℤ) := by
        rw [ht]
        push_cast
        ring
  have hpeR : w = (Nat.gcdA p t : ℤ) • (w * w) +
      (-(Nat.gcdB p t : ℤ)) • (-(d : R d)) := by
    apply_fun (Int.castRingHom (R d)) at hpe
    simpa [w, zsmul_eq_mul, pow_two] using hpe
  have hwm : w ∈ J ^ 2 := by
    rw [hpeR]
    apply Ideal.add_mem
    · simpa only [zsmul_eq_mul] using
        (Submodule.smul_mem (J ^ 2) ((Nat.gcdA p t : ℤ) : R d) hww)
    · simpa only [zsmul_eq_mul] using
        (Submodule.smul_mem (J ^ 2) ((-(Nat.gcdB p t : ℤ)) : R d) hzz')
  apply le_antisymm
  · simpa [hJ, J, w] using hspan
  · rw [hJ]
    exact Ideal.span_le.mpr (by simpa using hwm)

noncomputable def evalMod (d p : ℕ) (hpd : p ∣ d) : R d →+* ZMod p := by
  have hz : (0 : ZMod p) * 0 = (-(d : ℤ)) • (1 : ZMod p) +
      (0 : ℤ) • (0 : ZMod p) := by
    have hd0 : (d : ZMod p) = 0 := by
      exact (ZMod.natCast_eq_zero_iff d p).mpr hpd
    simp [hd0, zsmul_eq_mul]
  exact (QuadraticAlgebra.lift ⟨0, hz⟩).toRingHom

lemma evalMod_apply (d p : ℕ) (hpd : p ∣ d) (z : R d) :
    evalMod d p hpd z = (z.re : ZMod p) := by
  simp [evalMod, QuadraticAlgebra.lift, zsmul_eq_mul]

lemma evalMod_surjective (d p : ℕ) (hpd : p ∣ d) :
    Function.Surjective (evalMod d p hpd) := by
  intro z
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
  refine ⟨((n : ℤ) : R d), ?_⟩
  simp [evalMod_apply]

lemma evalMod_ker (d p : ℕ) (hpd : p ∣ d) :
    RingHom.ker (evalMod d p hpd) = ramifiedIdeal d p := by
  ext z
  change evalMod d p hpd z = 0 ↔
    z ∈ Ideal.span {((p : ℤ) : R d), (QuadraticAlgebra.omega : R d)}
  rw [Ideal.mem_span_pair]
  constructor
  · intro hz
    have hpdz : (p : ℤ) ∣ z.re :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd z.re p).mp (by
        simpa [evalMod_apply] using hz)
    obtain ⟨a, ha⟩ := hpdz
    refine ⟨⟨a, 0⟩, ⟨z.im, 0⟩, ?_⟩
    apply QuadraticAlgebra.ext
    · simpa [ramifiedIdeal, QuadraticAlgebra.re_mul, ha] using (show a * p = z.re by
        simpa [mul_comm] using ha.symm)
    · simp [QuadraticAlgebra.im_mul]
  · rintro ⟨a, b, h⟩
    have hz := congrArg (evalMod d p hpd) h
    have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
    have hd0 : (d : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff d p).mpr hpd
    simpa [evalMod_apply, hp0, hd0] using hz.symm

lemma norm_ramifiedIdeal (d p : ℕ) (hprime : p.Prime) (hpd : p ∣ d) :
    Nat.card ((R d) ⧸ ramifiedIdeal d p) = p := by
  have he := RingHom.quotientKerEquivOfSurjective
    (evalMod_surjective d p hpd)
  rw [← evalMod_ker d p hpd]
  exact (Nat.card_congr he.toEquiv).trans (Nat.card_zmod p)

end Cox_Extra_Ideal


namespace Cox_Extra_Transport

open NumberField
open scoped nonZeroDivisors

variable (d : ℕ) [Fact (0 < d)]

noncomputable def e (hsq : Squarefree d) (hd4 : d % 4 = 2) :
    Cox_Extra_Ideal.R d ≃+* 𝓞 (Cox_Extra_Integral.K d) :=
  Cox_Extra_Integral.equivO d hsq hd4

noncomputable def ramifiedIdealO (hsq : Squarefree d) (hd4 : d % 4 = 2)
    (p : ℕ) : Ideal (𝓞 (Cox_Extra_Integral.K d)) :=
  (Cox_Extra_Ideal.ramifiedIdeal d p).map (e d hsq hd4)

theorem norm_ramifiedIdealO (hsq : Squarefree d) (hd4 : d % 4 = 2)
    (p : ℕ) (hp : p.Prime) (hpd : p ∣ d) :
    Ideal.absNorm (ramifiedIdealO d hsq hd4 p) = p := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  let eqv := Ideal.quotientEquiv (Cox_Extra_Ideal.ramifiedIdeal d p)
    (ramifiedIdealO d hsq hd4 p) (e d hsq hd4) rfl
  calc
    Nat.card (𝓞 (Cox_Extra_Integral.K d) ⧸ ramifiedIdealO d hsq hd4 p) =
        Nat.card (Cox_Extra_Ideal.R d ⧸ Cox_Extra_Ideal.ramifiedIdeal d p) :=
          (Nat.card_congr eqv.toEquiv).symm
    _ = p := Cox_Extra_Ideal.norm_ramifiedIdeal d p hp hpd

theorem ramifiedIdealO_sq_principal (hsq : Squarefree d) (hd4 : d % 4 = 2)
    (p : ℕ) (hpd : p ∣ d) :
    (ramifiedIdealO d hsq hd4 p ^ 2).IsPrincipal := by
  rw [ramifiedIdealO, ← Ideal.map_pow, Cox_Extra_Ideal.ramifiedIdeal_sq d p hsq hpd]
  rw [Ideal.map_span]
  simp only [Set.image_singleton]
  infer_instance

end Cox_Extra_Transport


noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace Cox_Extra

open NumberField
open scoped nonZeroDivisors

theorem model_class_number_divisible (d : ℕ) (hd : 0 < d)
    (hsq : Squarefree d) (hd4 : d % 4 = 2)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (hsmall : NT0167PrimeFamily.primeProduct s < d)
    (hpd : ∀ p ∈ s, p ∣ d) :
    letI : Fact (0 < d) := ⟨hd⟩
    2 ^ s.card ∣ NumberField.classNumber (Cox_Extra_Integral.K d) := by
  letI : Fact (0 < d) := ⟨hd⟩
  let I : s → (Ideal (𝓞 (Cox_Extra_Integral.K d)))⁰ := fun p =>
    ⟨Cox_Extra_Transport.ramifiedIdealO d hsq hd4 p.1,
      (mem_nonZeroDivisors_iff_ne_zero).mpr (by
        intro hz
        have hn := Cox_Extra_Transport.norm_ramifiedIdealO d hsq hd4 p.1
          (hs p.1 p.2) (hpd p.1 p.2)
        rw [hz, map_zero] at hn
        exact (hs p.1 p.2).ne_zero hn.symm)⟩
  apply NT0167ClassFamily.class_number_divisible d hd
    (Cox_Extra_Integral.norm_integer_coordinates d hsq hd4)
    s hs hsmall I
  · intro p
    exact Cox_Extra_Transport.norm_ramifiedIdealO d hsq hd4 p.1
      (hs p.1 p.2) (hpd p.1 p.2)
  · intro p
    change (Cox_Extra_Transport.ramifiedIdealO d hsq hd4 p.1 ^ 2).IsPrincipal
    exact Cox_Extra_Transport.ramifiedIdealO_sq_principal d hsq hd4 p.1
      (hpd p.1 p.2)


theorem universal_class_number_divisible (d : ℕ) (hd : 0 < d)
    (hsq : Squarefree d) (hd4 : d % 4 = 2)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (hsmall : NT0167PrimeFamily.primeProduct s < d)
    (hpd : ∀ p ∈ s, p ∣ d)
    (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2)
    (α : K) (hα : α ^ 2 = -(d : K)) :
    2 ^ s.card ∣ NumberField.classNumber K := by
  letI : Fact (0 < d) := ⟨hd⟩
  let eqv := NT0167QuadraticRootEquiv.rootEquiv (Cox_Extra_Integral.f d)
    (Cox_Extra_Integral.f_degree d) K hK α (by
      simp [Cox_Extra_Integral.f, Polynomial.eval₂_add,
        Polynomial.eval₂_pow, hα])
  have hmodel := model_class_number_divisible d hd hsq hd4 s hs hsmall hpd
  rw [NT0167ClassNumberTransport.classNumber_eq_of_ringEquiv eqv.toRingEquiv] at hmodel
  exact hmodel


theorem selected_parameter_property (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≠ 2)
    (d : ℕ) (hd : ∃ q : ℕ, Nat.Prime q ∧
      4 * NT0167PrimeFamily.primeProduct s < q ∧
      d = 2 * NT0167PrimeFamily.primeProduct s * q) :
    Squarefree d ∧ 0 < d ∧
      ∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K = 2 → (∃ α : K, α ^ 2 = -(d : K)) →
          2 ^ s.card ∣ NumberField.classNumber K := by
  obtain ⟨q, hq, hlarge, rfl⟩ := hd
  let d := 2 * NT0167PrimeFamily.primeProduct s * q
  obtain ⟨hdpos, hsq, hd4, hsmall⟩ :=
    NT0167PrimeFamily.quadratic_parameter_properties s hs q hq hlarge
  refine ⟨hsq, hdpos, ?_⟩
  intro K _ _ hK ⟨α, hα⟩
  have hpd : ∀ p ∈ s, p ∣ d := by
    intro p hp
    have hps : p ∣ NT0167PrimeFamily.primeProduct s :=
      Finset.dvd_prod_of_mem (fun x => x) hp
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hps 2) q
  exact universal_class_number_divisible d hdpos hsq hd4 s
    (fun p hp => (hs p hp).1) hsmall hpd K hK α hα


theorem statement (k : ℕ) (hk : 1 ≤ k) :
    {d : ℕ | Squarefree d ∧ 0 < d ∧
      ∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K = 2 → (∃ α : K, α ^ 2 = -(d : K)) →
          2 ^ k ∣ NumberField.classNumber K}.Infinite := by
  obtain ⟨s, hcard, hs⟩ := NT0167PrimeFamily.exists_odd_prime_set k
  have hinf := NT0167PrimeFamily.infinitely_many_parameters s hs
  apply hinf.mono
  intro d hd
  have h := selected_parameter_property s hs d hd
  simpa [hcard] using h

end Cox_Extra

#print axioms Cox_Extra.statement
