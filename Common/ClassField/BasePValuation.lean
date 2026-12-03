import Common.ClassField.PValuation

/-! Construct the indexed valuations from the single base valuation in the source. -/
namespace LeanNTBench.ClassField
noncomputable section
variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- The single Henselian valuation specified in Neukirch IV.5 Exercise 2.
Relative valuations are derived below, not additional input. -/
structure BasePValuation (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P)) where
  valuation : Fixed (A := A) (⊤ : OpenSubgroup G) →* Multiplicative (ZP P)
  integers : ∀ m : ℤ, ∃ a : Fixed (A := A) (⊤ : OpenSubgroup G),
    valuation a = Multiplicative.ofAdd (m : ZP P)
  mod_integers : ∀ n : ℕ, 0 < n →
    (∀ q : ℕ, q.Prime → q ∣ n → ∃ p ∈ P, (p : Nat.Primes).1 = q) →
    (∀ a : Fixed (A := A) (⊤ : OpenSubgroup G), ∃ m : ℤ,
      ∃ b : Fixed (A := A) (⊤ : OpenSubgroup G),
        valuation a = Multiplicative.ofAdd (m : ZP P) * (valuation b) ^ n) ∧
    (∀ m : ℤ, (∃ b : Fixed (A := A) (⊤ : OpenSubgroup G),
      Multiplicative.ofAdd (m : ZP P) = (valuation b) ^ n) → (n : ℤ) ∣ m)
  norm_image : ∀ H : OpenSubgroup G,
    Set.range ((valuation).comp (openNorm H ⊤ le_top)) =
      Set.range (fun b : Fixed (A := A) (⊤ : OpenSubgroup G) =>
        (valuation b) ^ residueDegree d H)

variable {P : Set Nat.Primes} {d : G →* Multiplicative (ZP P)}

theorem residueDegree_ne_zero (hd : Function.Surjective d) (H : OpenSubgroup G) :
    residueDegree d H ≠ 0 := by
  exact ne_zero_of_dvd_ne_zero H.toSubgroup.index_ne_zero_of_finite
    (H.toSubgroup.index_map_dvd hd)

theorem zp_pow_injective {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (fun x : Multiplicative (ZP P) => x ^ n) := by
  exact pow_left_injective hn

@[simp] theorem openNorm_self (H : OpenSubgroup G) (a : Fixed (A := A) H) :
    openNorm H H le_rfl a = a := by
  have hs : H.toSubgroup.subgroupOf H.toSubgroup = ⊤ := by ext x; simp
  letI : Finite (H.toSubgroup ⧸ H.toSubgroup.subgroupOf H.toSubgroup) := by
    rw [hs]; infer_instance
  letI := Fintype.ofFinite (H.toSubgroup ⧸ H.toSubgroup.subgroupOf H.toSubgroup)
  apply Subtype.ext
  change normValue G A H.toSubgroup H.toSubgroup le_rfl a = a.val
  unfold normValue
  haveI : Subsingleton (H.toSubgroup ⧸ H.toSubgroup.subgroupOf H.toSubgroup) := by
    rw [hs]; exact QuotientGroup.subsingleton_quotient_top
  trans cosetAction G A H.toSubgroup H.toSubgroup le_rfl a (QuotientGroup.mk (1 : H))
  · exact Fintype.prod_subsingleton _ _
  · change (1 : G) • (a : A) = a
    exact one_smul G _

namespace BasePValuation
variable (v : BasePValuation (A := A) P d)

theorem exists_normalized (H : OpenSubgroup G) (a : Fixed (A := A) H) :
    ∃ x : Multiplicative (ZP P), x ^ residueDegree d H =
      v.valuation (openNorm H ⊤ le_top a) := by
  have h : v.valuation (openNorm H ⊤ le_top a) ∈
      Set.range ((v.valuation).comp (openNorm H ⊤ le_top)) := ⟨a, rfl⟩
  rw [v.norm_image] at h
  obtain ⟨b, hb⟩ := h
  exact ⟨v.valuation b, hb⟩

/-- Division of the base valuation of the norm by the actual residue degree. -/
def normalizedValue (H : OpenSubgroup G) (a : Fixed (A := A) H) :
    Multiplicative (ZP P) := (v.exists_normalized H a).choose

theorem normalizedValue_spec (H : OpenSubgroup G) (a : Fixed (A := A) H) :
    v.normalizedValue H a ^ residueDegree d H =
      v.valuation (openNorm H ⊤ le_top a) :=
  (v.exists_normalized H a).choose_spec

/-- The relative valuation is a homomorphism by uniqueness of division. -/
def normalizedHom (hd : Function.Surjective d) (H : OpenSubgroup G) :
    Fixed (A := A) H →* Multiplicative (ZP P) where
  toFun := v.normalizedValue H
  map_one' := by
    apply zp_pow_injective (residueDegree_ne_zero hd H)
    simp [v.normalizedValue_spec]
  map_mul' a b := by
    apply zp_pow_injective (residueDegree_ne_zero hd H)
    dsimp only
    rw [mul_pow, v.normalizedValue_spec, v.normalizedValue_spec,
      v.normalizedValue_spec, map_mul, map_mul]

@[simp] theorem normalizedHom_top (hd : Function.Surjective d)
    (a : Fixed (A := A) (⊤ : OpenSubgroup G)) :
    v.normalizedHom hd ⊤ a = v.valuation a := by
  have hf : residueDegree d (⊤ : OpenSubgroup G) = 1 := by
    unfold residueDegree
    have hmap : (⊤ : Subgroup G).map d = ⊤ := Subgroup.map_top_of_surjective d hd
    rw [show (⊤ : OpenSubgroup G).toSubgroup = ⊤ from rfl, hmap]
    exact Subgroup.index_top
  have h := v.normalizedValue_spec ⊤ a
  simpa [hf, normalizedHom] using h

/-- Construct every indexed valuation from the single valuation in the book. -/
def toPValuation (hd : Function.Surjective d) : PValuation (A := A) P d where
  valuation := v.normalizedHom hd
  integers := by simpa using v.integers
  mod_integers := by simpa using v.mod_integers
  norm_image H := by
    simpa only [MonoidHom.coe_comp, Function.comp_def, normalizedHom_top] using v.norm_image H
  normalized H a := by
    simpa only [normalizedHom_top] using v.normalizedValue_spec H a

end BasePValuation
end
end LeanNTBench.ClassField
