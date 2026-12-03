import Mathlib

namespace AlgNTex_8_1_1a
open NumberField Polynomial

variable (d : ℕ) [Fact (1 < d)] [Fact (Squarefree d)]

private lemma d_not_square : ¬ IsSquare d := by
  intro hd
  obtain ⟨n, hn⟩ := hd
  have hunit : IsUnit n := (Fact.out : Squarefree d) n (by
    rw [← hn])
  have hn1 : n = 1 := Nat.isUnit_iff.mp hunit
  have hd1 : d = 1 := by simpa [hn1] using hn
  have hdgt : 1 < d := Fact.out
  omega

instance : Fact (Irreducible (X ^ 2 - C (d : ℚ))) where
  out := by
    apply (X_pow_sub_C_irreducible_iff_of_prime Nat.prime_two).mpr
    intro b hb
    have hs : IsSquare (d : ℚ) := ⟨b, by nlinarith⟩
    exact d_not_square d (Rat.isSquare_natCast_iff.mp hs)

private lemma pell_infinite : Set.Infinite
    {(x, y) : ℤ × ℤ | x ^ 2 - (d : ℤ) * y ^ 2 = 1} := by
  have hdpos : (0 : ℤ) < d := by exact_mod_cast (show 0 < d by have := (Fact.out : 1 < d); omega)
  have hdns : ¬ IsSquare (d : ℤ) := by
    intro hs
    exact d_not_square d (Int.isSquare_natCast_iff.mp hs)
  obtain ⟨a, ha⟩ := Pell.IsFundamental.exists_of_not_isSquare hdpos hdns
  let f : ℤ → ℤ × ℤ := fun n => ((a ^ n).x, (a ^ n).y)
  have hf : Function.Injective f := by
    intro m n hmn
    have hy : (a ^ m).y = (a ^ n).y := congrArg Prod.snd hmn
    exact ha.y_strictMono.injective hy
  apply (Set.infinite_range_of_injective hf).mono
  rintro p ⟨n, rfl⟩
  exact (a ^ n).prop

private lemma pell_four_infinite : Set.Infinite
    {(x, y) : ℤ × ℤ | x ^ 2 - (d : ℤ) * y ^ 2 = 4} := by
  have hdpos : (0 : ℤ) < d := by exact_mod_cast (show 0 < d by have := (Fact.out : 1 < d); omega)
  have hdns : ¬ IsSquare (d : ℤ) := by
    intro hs
    exact d_not_square d (Int.isSquare_natCast_iff.mp hs)
  obtain ⟨a, ha⟩ := Pell.IsFundamental.exists_of_not_isSquare hdpos hdns
  let f : ℤ → ℤ × ℤ := fun n => (2 * (a ^ n).x, 2 * (a ^ n).y)
  have hf : Function.Injective f := by
    intro m n hmn
    have hy : 2 * (a ^ m).y = 2 * (a ^ n).y := congrArg Prod.snd hmn
    exact ha.y_strictMono.injective (by omega)
  apply (Set.infinite_range_of_injective hf).mono
  rintro p ⟨n, rfl⟩
  have hp := (a ^ n).prop
  dsimp [f]
  nlinarith

private abbrev K := AdjoinRoot (X ^ 2 - C (d : ℚ))

private noncomputable def realEmbedding : K d →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) (Real.sqrt d) (by
    simp [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Real.sq_sqrt]
    )

private noncomputable def complexEmbedding : K d →+* ℂ :=
  Complex.ofRealHom.comp (realEmbedding d)

private lemma complexEmbedding_isReal :
    NumberField.ComplexEmbedding.IsReal (complexEmbedding d) := by
  rw [NumberField.ComplexEmbedding.isReal_iff]
  apply RingHom.ext
  intro x
  change star (((realEmbedding d) x : ℂ)) = _
  simp [complexEmbedding]

private lemma finrank_two : Module.finrank ℚ (K d) = 2 := by
  have hf : (X ^ 2 - C (d : ℚ)) ≠ (0 : ℚ[X]) := by
    exact X_pow_sub_C_ne_zero (by norm_num) _
  simpa [K] using (AdjoinRoot.powerBasis hf).finrank.trans
    (natDegree_X_pow_sub_C : (X ^ 2 - C (d : ℚ)).natDegree = 2)

private lemma real_places_pos :
    0 < NumberField.InfinitePlace.nrRealPlaces (K d) := by
  classical
  let w : {w : NumberField.InfinitePlace (K d) // w.IsReal} :=
    ⟨NumberField.InfinitePlace.mk (complexEmbedding d),
      NumberField.InfinitePlace.isReal_mk_iff.mpr (complexEmbedding_isReal d)⟩
  exact Fintype.card_pos_iff.mpr ⟨w⟩

private lemma unit_rank_one : NumberField.Units.rank (K d) = 1 := by
  have hr := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K d)
  rw [finrank_two d] at hr
  have hp := real_places_pos d
  have hc : NumberField.InfinitePlace.nrComplexPlaces (K d) = 0 := by omega
  rw [NumberField.Units.rank,
    NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hc]
  omega

private lemma torsion_eq_one_or_neg_one
    (x : NumberField.Units.torsion (K d)) :
    (x : (𝓞 (K d))ˣ) = 1 ∨ (x : (𝓞 (K d))ˣ) = -1 := by
  by_cases! hc : 2 < orderOf (x : (𝓞 (K d))ˣ)
  · have hc' : 2 < orderOf (x.1 : K d) := by
      have he : orderOf (x.1 : K d) = orderOf ((x : (𝓞 (K d))ˣ).val) :=
        orderOf_injective (algebraMap (𝓞 (K d)) (K d)).toMonoidHom
          RingOfIntegers.coe_injective _
      rw [he, orderOf_units]
      exact hc
    linarith [NumberField.InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hc'
      (IsPrimitiveRoot.orderOf (x.1 : K d)), real_places_pos d]
  · interval_cases hi : orderOf (x : (𝓞 (K d))ˣ)
    · linarith [orderOf_pos_iff.2 ((CommGroup.mem_torsion _ x.1).1 x.2)]
    · exact Or.intro_left _ (orderOf_eq_one_iff.1 hi)
    · rw [← orderOf_units, CharP.orderOf_eq_two_iff 0 (by decide)] at hi
      simp [← Units.val_inj, ← Units.val_inj, Units.val_neg, Units.val_one, hi]

private lemma torsion_card_two :
    Nat.card (NumberField.Units.torsion (K d)) = 2 := by
  classical
  rw [Nat.card_eq_fintype_card]
  refine (Finset.card_eq_two.2 ⟨1, ⟨-1, neg_one_mem_torsion⟩,
    by simp [← Subtype.coe_ne_coe], Finset.ext fun x ↦ ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ _⟩⟩)
  rw [Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj, ← Subtype.val_inj]
  exact torsion_eq_one_or_neg_one d x

private noncomputable def torsionEquiv :
    Multiplicative (ZMod 2) ≃* NumberField.Units.torsion (K d) :=
  by
    let e := zmodCyclicMulEquiv (inferInstance : IsCyclic
      (NumberField.Units.torsion (K d)))
    rw [torsion_card_two d] at e
    exact e

private noncomputable def unitDecompHom :
    NumberField.Units.torsion (K d) ×
      Multiplicative (Fin (NumberField.Units.rank (K d)) → ℤ) →*
      (𝓞 (K d))ˣ where
  toFun p := p.1 * ∏ i, NumberField.Units.fundSystem (K d) i ^ (p.2.toAdd i)
  map_one' := by simp
  map_mul' a b := by
    change (a.1 * b.1) *
      ∏ i, NumberField.Units.fundSystem (K d) i ^ (a.2.toAdd i + b.2.toAdd i) =
        (a.1 * ∏ i, NumberField.Units.fundSystem (K d) i ^ (a.2.toAdd i)) *
        (b.1 * ∏ i, NumberField.Units.fundSystem (K d) i ^ (b.2.toAdd i))
    simp_rw [zpow_add]
    rw [Finset.prod_mul_distrib]
    ac_rfl

private noncomputable def unitDecomp :
    NumberField.Units.torsion (K d) ×
      Multiplicative (Fin (NumberField.Units.rank (K d)) → ℤ) ≃*
      (𝓞 (K d))ˣ := by
  apply MulEquiv.ofBijective (unitDecompHom d)
  constructor
  · intro a b hab
    obtain ⟨q, hq, hunique⟩ := NumberField.Units.exist_unique_eq_mul_prod (K d)
      (unitDecompHom d a)
    have ha : (unitDecompHom d a) =
        (a.1 : (𝓞 (K d))ˣ) *
          ∏ i, NumberField.Units.fundSystem (K d) i ^ (a.2.toAdd i) := rfl
    have hb : (unitDecompHom d a) =
        (b.1 : (𝓞 (K d))ˣ) *
          ∏ i, NumberField.Units.fundSystem (K d) i ^ (b.2.toAdd i) := by
      rw [hab]
      rfl
    have h := hunique (a.1, a.2.toAdd) ha
    have h' := hunique (b.1, b.2.toAdd) hb
    have hpair : (a.1, a.2.toAdd) = (b.1, b.2.toAdd) := h.trans h'.symm
    exact Prod.ext (congrArg Prod.fst hpair)
      (congrArg Multiplicative.ofAdd (congrArg Prod.snd hpair))
  · intro x
    obtain ⟨q, hq, _⟩ := NumberField.Units.exist_unique_eq_mul_prod (K d) x
    refine ⟨(q.1, Multiplicative.ofAdd q.2), ?_⟩
    exact hq.symm

private def rankIndex : Fin (NumberField.Units.rank (K d)) :=
  ⟨0, by rw [unit_rank_one d]; decide⟩

private lemma rankIndex_unique (i : Fin (NumberField.Units.rank (K d))) :
    i = rankIndex d := by
  apply Fin.ext
  have hi : i.val < 1 := by simpa [unit_rank_one d] using i.isLt
  change i.val = 0
  omega

private noncomputable def rankCoordEquiv :
    (Fin (NumberField.Units.rank (K d)) → ℤ) ≃+ ℤ where
  toFun f := f (rankIndex d)
  invFun n := fun _ => n
  left_inv f := by
    funext i
    rw [rankIndex_unique d i]
  right_inv n := rfl
  map_add' f g := rfl

private noncomputable def finalEquiv :
    (𝓞 (K d))ˣ ≃* Multiplicative (ZMod 2 × ℤ) :=
  ((MulEquiv.prodMultiplicative (ZMod 2) ℤ).trans
    ((torsionEquiv d).prodCongr (rankCoordEquiv d).symm.toMultiplicative)).trans
      (unitDecomp d) |>.symm

theorem algNTex_8_1_1a :
    (Nonempty <| (𝓞 <| AdjoinRoot <| X ^ 2 - C (d : ℚ))ˣ ≃*
      Multiplicative (ZMod 2 × ℤ)) ∧
    (d % 4 = 2 ∨ d % 4 = 3 → Set.Infinite {xy : ℤ × ℤ |
      xy.1 ^ 2 - (d : ℤ) * xy.2 ^ 2 = 1}) ∧
    (d % 4 = 1 → Set.Infinite {xy : ℤ × ℤ |
      xy.1 ^ 2 - (d : ℤ) * xy.2 ^ 2 = 4}) := by
  exact ⟨⟨finalEquiv d⟩, fun _ => pell_infinite d, fun _ => pell_four_infinite d⟩


end AlgNTex_8_1_1a
