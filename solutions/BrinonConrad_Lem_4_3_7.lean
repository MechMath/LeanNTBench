import Mathlib
set_option linter.unusedVariables false
open Filter Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000


private lemma fraction_action_avoid {R FR G : Type*}
    [CommRing R] [IsDomain R] [Field FR] [Algebra R FR] [IsFractionRing R FR]
    [Group G] [TopologicalSpace G] [MulSemiringAction G R]
    [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [ContinuousSMul G R]
    (act : G → FR ≃+* FR)
    (hact : ∀ (g : G) (r : R), act g (algebraMap R FR r) = algebraMap R FR (g • r))
    (a b c d : R) (hb : b ∈ nonZeroDivisors R) (hd : d ∈ nonZeroDivisors R)
    (hne : algebraMap R FR a / algebraMap R FR b ≠
      algebraMap R FR c / algebraMap R FR d) :
    ∀ᶠ g in 𝓝 (1 : G),
      act g (algebraMap R FR a / algebraMap R FR b) ≠
        algebraMap R FR c / algebraMap R FR d := by
  have hb0 : algebraMap R FR b ≠ 0 := by
    simpa using (IsFractionRing.injective R FR).ne (by simpa using hb)
  have hd0 : algebraMap R FR d ≠ 0 := by
    simpa using (IsFractionRing.injective R FR).ne (by simpa using hd)
  have hcross : a * d - b * c ≠ 0 := by
    intro he
    have he' : algebraMap R FR a * algebraMap R FR d =
        algebraMap R FR b * algebraMap R FR c := by
      have := congrArg (algebraMap R FR) he
      simp only [map_sub, map_mul, map_zero] at this
      exact sub_eq_zero.mp this
    exact hne ((div_eq_div_iff hb0 hd0).mpr (by simpa [mul_comm] using he'))
  have hcont : Continuous (fun g : G ↦ (g • a) * d - (g • b) * c) := by
    have hca : Continuous (fun g : G ↦ g • a) :=
      continuous_smul.comp (continuous_id.prodMk continuous_const)
    have hcb : Continuous (fun g : G ↦ g • b) :=
      continuous_smul.comp (continuous_id.prodMk continuous_const)
    exact (hca.mul continuous_const).sub (hcb.mul continuous_const)
  have hev : ∀ᶠ g in 𝓝 (1 : G), (g • a) * d - (g • b) * c ≠ 0 := by
    apply (hcont.continuousAt.eventually_ne ?_)
    simpa using hcross
  filter_upwards [hev] with g hg heq
  have hb_g : algebraMap R FR (g • b) ≠ 0 := by
    rw [← hact]
    simpa using (act g).injective.ne hb0
  have hfr : algebraMap R FR (g • a) / algebraMap R FR (g • b) =
      algebraMap R FR c / algebraMap R FR d := by
    calc
      _ = (act g) (algebraMap R FR a / algebraMap R FR b) := by
        rw [map_div₀, hact, hact]
      _ = _ := heq
  have he' := (div_eq_div_iff hb_g hd0).mp hfr
  have heR : (g • a) * d = (g • b) * c :=
    (IsFractionRing.injective R FR) (by simpa [mul_comm] using he')
  exact hg (sub_eq_zero.mpr heR)

private lemma finite_galois_orbit {E L G : Type*}
    [Field E] [Field L] [Algebra E L] [Group G]
    (ρ : G →* (L ≃ₐ[E] L)) (x : L) (hx : IsIntegral E x) :
    (Set.range fun g : G ↦ ρ g x).Finite := by
  have hp0 : minpoly E x ≠ 0 := minpoly.ne_zero hx
  have hmap0 : (minpoly E x).map (algebraMap E L) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective E L)).mpr hp0
  have hroots := Polynomial.finite_setOf_isRoot (p :=
    (minpoly E x).map (algebraMap E L)) hmap0
  apply hroots.subset
  rintro y ⟨g, rfl⟩
  change Polynomial.eval (ρ g x) ((minpoly E x).map (algebraMap E L)) = 0
  simpa only [Polynomial.aeval_def, Polynomial.eval_map] using
    (minpoly.aeval_algHom E (ρ g).toAlgHom x)

private lemma eventually_fix_integral
    {R FR G : Type*} [CommRing R] [IsDomain R]
    [Field FR] [Algebra R FR] [IsFractionRing R FR]
    [Group G] [TopologicalSpace G] [MulSemiringAction G R]
    [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [ContinuousSMul G R]
    (E : Subfield FR) (Es : IntermediateField E FR)
    (act : G → FR ≃+* FR)
    (hact : ∀ (g : G) (r : R), act g (algebraMap R FR r) = algebraMap R FR (g • r))
    (ρ : G →* (Es ≃ₐ[E] Es))
    (hρ : ∀ (g : G) (x : Es), ((ρ g) x : FR) = act g (x : FR))
    (x : Es) (hx : IsIntegral E x) :
    ∀ᶠ g in 𝓝 (1 : G), ρ g x = x := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective R (x : FR)
  obtain ⟨s, hs⟩ := (finite_galois_orbit ρ x hx).exists_finset_coe
  have hsep (y : Es) (hy : y ≠ x) : ∀ᶠ g in 𝓝 (1 : G), ρ g x ≠ y := by
    obtain ⟨c, d, hd, hcd⟩ := IsFractionRing.div_surjective R (y : FR)
    have hxy : algebraMap R FR a / algebraMap R FR b ≠
        algebraMap R FR c / algebraMap R FR d := by
      rw [hab, hcd]
      exact Subtype.val_injective.ne (Ne.symm hy)
    have hav := fraction_action_avoid act hact a b c d hb hd hxy
    filter_upwards [hav] with g hg hgy
    apply hg
    calc
      act g (algebraMap R FR a / algebraMap R FR b) = act g (x : FR) := by rw [hab]
      _ = ((ρ g) x : FR) := (hρ g x).symm
      _ = (y : FR) := congrArg Subtype.val hgy
      _ = algebraMap R FR c / algebraMap R FR d := hcd.symm
  have hall : ∀ᶠ g in 𝓝 (1 : G), ∀ y ∈ s, y ≠ x → ρ g x ≠ y := by
    apply (Finset.eventually_all s).2
    intro y hy
    by_cases hxy : y = x
    · filter_upwards with g
      intro hneq
      exact False.elim (hneq hxy)
    · filter_upwards [hsep y hxy] with g hg
      intro _
      exact hg
  filter_upwards [hall] with g hg
  by_contra hne
  have hmem : ρ g x ∈ s := by
    change ρ g x ∈ (s : Set Es)
    rw [hs]
    exact ⟨g, rfl⟩
  exact hg (ρ g x) hmem hne rfl

private lemma eventually_fix_finite_intermediate
    {R FR G : Type*} [CommRing R] [IsDomain R]
    [Field FR] [Algebra R FR] [IsFractionRing R FR]
    [Group G] [TopologicalSpace G] [MulSemiringAction G R]
    [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [ContinuousSMul G R]
    (E : Subfield FR) (Es : IntermediateField E FR)
    (act : G → FR ≃+* FR)
    (hact : ∀ (g : G) (r : R), act g (algebraMap R FR r) = algebraMap R FR (g • r))
    (ρ : G →* (Es ≃ₐ[E] Es))
    (hρ : ∀ (g : G) (x : Es), ((ρ g) x : FR) = act g (x : FR))
    (F : IntermediateField E Es) [FiniteDimensional E F] :
    ∀ᶠ g in 𝓝 (1 : G), ρ g ∈ F.fixingSubgroup := by
  let b := Module.finBasis E F
  have hfix (i : Fin (Module.finrank E F)) :
      ∀ᶠ g in 𝓝 (1 : G), ρ g (b i : Es) = (b i : Es) := by
    have hi : IsIntegral E (b i : Es) :=
      (IsIntegral.of_finite E (b i)).map F.val
    exact eventually_fix_integral E Es act hact ρ hρ (b i : Es) hi
  have hall : ∀ᶠ g in 𝓝 (1 : G),
      ∀ i : Fin (Module.finrank E F), ρ g (b i : Es) = (b i : Es) := by
    simpa only [Finset.mem_univ, forall_const] using
      ((Finset.eventually_all Finset.univ).2 (fun i _ ↦ hfix i))
  filter_upwards [hall] with g hg
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  let zF : F := ⟨z, hz⟩
  change ρ g (zF : Es) = (zF : Es)
  have hfixall : ∀ w : F, w ∈ Submodule.span E (Set.range b) →
      ρ g (w : Es) = (w : Es) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      exact hg i
    | zero => simp
    | add x y hx hy ihx ihy => simpa using congrArg₂ (· + ·) ihx ihy
    | smul c x hx ih => simpa using congrArg (c • ·) ih
  apply hfixall zF
  rw [b.span_eq]
  trivial

private lemma continuous_galois_action
    {R FR G : Type*} [CommRing R] [IsDomain R]
    [Field FR] [Algebra R FR] [IsFractionRing R FR]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulSemiringAction G R]
    [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [ContinuousSMul G R]
    (E : Subfield FR) (Es : IntermediateField E FR)
    (act : G → FR ≃+* FR)
    (hact : ∀ (g : G) (r : R), act g (algebraMap R FR r) = algebraMap R FR (g • r))
    (ρ : G →* (Es ≃ₐ[E] Es))
    (hρ : ∀ (g : G) (x : Es), ((ρ g) x : FR) = act g (x : FR)) :
    Continuous ρ := by
  apply continuous_of_tendsto_nhds_one ρ
  apply Filter.tendsto_def.2
  intro s hs
  obtain ⟨F, hF, hsub⟩ := (krullTopology_mem_nhds_one_iff E Es s).mp hs
  letI : FiniteDimensional E F := hF
  exact (eventually_fix_finite_intermediate E Es act hact ρ hρ F).mono
    (fun g hg ↦ hsub hg)

namespace BrinonConrad_Lem_4_3_7.PAdicHodge.Section04

theorem lem_4_3_7
    (R : Type*) [CommRing R] [IsDomain R]
    (FR : Type*) [Field FR] [Algebra R FR] [IsFractionRing R FR]
    (GKinf : Type*) [Group GKinf] [TopologicalSpace GKinf] [IsTopologicalGroup GKinf]
    [MulSemiringAction GKinf R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    [ContinuousSMul GKinf R]
    (E : Subfield FR) (Es : IntermediateField E FR)
    (act : GKinf → FR ≃+* FR)
    (hact : ∀ (g : GKinf) (x : R), act g (algebraMap R FR x) = algebraMap R FR (g • x))
    (hfin : ∀ x : R, algebraMap R FR x ∈ Es → (Set.range fun g : GKinf => g • x).Finite)
    (ρ : GKinf →* (Es ≃ₐ[E] Es))
    (hρ : ∀ (g : GKinf) (x : Es), ((ρ g) x : FR) = act g (x : FR)) :
    Continuous ρ := by
  exact continuous_galois_action E Es act hact ρ hρ

end BrinonConrad_Lem_4_3_7.PAdicHodge.Section04
