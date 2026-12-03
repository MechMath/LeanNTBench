/- @problem
id:          NT-0080
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex12
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/AtiyahMacdonald_Ch5_Ex12.lean
status:      proved
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/89
upstream:
reviewed_by:
defects:
-/
import Mathlib



namespace AtiyahMacdonald_Ch5_Ex12.AM_5_ex12

noncomputable section

theorem statement_a (G A : Type*) [Group G] [Finite G] [CommRing A]
    [MulSemiringAction G A] :
    Algebra.IsIntegral (FixedPoints.subring A G) A := by
  letI : Algebra.IsInvariant (FixedPoints.subring A G) A G :=
    ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  exact Algebra.IsInvariant.isIntegral (FixedPoints.subring A G) A G

private theorem localization_stable (G A : Type*) [Group G] [CommRing A]
    [MulSemiringAction G A] (S : Submonoid A)
    (hS : ∀ σ : G, ∀ s ∈ S, σ • s ∈ S) (σ : G) :
    S.map (MulSemiringAction.toRingEquiv G A σ).toMonoidHom = S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hS σ y hy
  · intro hx
    refine ⟨σ⁻¹ • x, hS σ⁻¹ x hx, ?_⟩
    simp

private noncomputable def localizationAction (G A : Type*) [Group G] [CommRing A]
    [MulSemiringAction G A] (S : Submonoid A)
    (hS : ∀ σ : G, ∀ s ∈ S, σ • s ∈ S) :
    G →* RingAut (Localization S) where
  toFun σ := IsLocalization.ringEquivOfRingEquiv (Localization S) (Localization S)
    (MulSemiringAction.toRingEquiv G A σ) (localization_stable G A S hS σ)
  map_one' := by
    apply RingEquiv.ext
    intro x
    have h : (IsLocalization.ringEquivOfRingEquiv (Localization S) (Localization S)
        (MulSemiringAction.toRingEquiv G A 1) (localization_stable G A S hS 1)).toRingHom =
        RingHom.id (Localization S) := by
      apply IsLocalization.ringHom_ext S
      apply RingHom.ext
      intro a
      simp
    exact RingHom.congr_fun h x

  map_mul' σ τ := by
    apply RingEquiv.ext
    intro x
    have h : (IsLocalization.ringEquivOfRingEquiv (Localization S) (Localization S)
        (MulSemiringAction.toRingEquiv G A (σ * τ))
        (localization_stable G A S hS (σ * τ))).toRingHom =
      ((IsLocalization.ringEquivOfRingEquiv (Localization S) (Localization S)
          (MulSemiringAction.toRingEquiv G A σ)
          (localization_stable G A S hS σ)).toRingHom.comp
        (IsLocalization.ringEquivOfRingEquiv (Localization S) (Localization S)
          (MulSemiringAction.toRingEquiv G A τ)
          (localization_stable G A S hS τ)).toRingHom) := by
      apply IsLocalization.ringHom_ext S
      apply RingHom.ext
      intro a
      simp [mul_smul]
    exact RingHom.congr_fun h x

def SG (G A : Type*) [Group G] [CommRing A] [MulSemiringAction G A]
    (S : Submonoid A) : Submonoid (FixedPoints.subring A G) :=
  S.comap (FixedPoints.subring A G).subtype.toMonoidHom

def fixedLoc {G A : Type*} [Group G] [CommRing A] (S : Submonoid A)
    (act : G →* RingAut (Localization S)) : Subring (Localization S) :=
  ⨅ σ : G, RingHom.eqLocus (act σ : Localization S →+* Localization S)
    (RingHom.id (Localization S))

private theorem norm_mem (G A : Type*) [Group G] [Fintype G] [CommRing A]
    [MulSemiringAction G A] (S : Submonoid A)
    (hS : ∀ σ : G, ∀ s ∈ S, σ • s ∈ S) (s : S) :
    (∏ σ : G, σ • (s : A)) ∈ S := by
  apply Submonoid.prod_mem
  intro σ _
  exact hS σ s s.property

private def normS (G A : Type*) [Group G] [Fintype G] [CommRing A]
    [MulSemiringAction G A] (S : Submonoid A)
    (hS : ∀ σ : G, ∀ s ∈ S, σ • s ∈ S) (s : S) : SG G A S :=
  ⟨⟨∏ σ : G, σ • (s : A), fun σ => Finset.smul_prod_perm (s : A) σ⟩,
    norm_mem G A S hS s⟩

private theorem normS_dvd (G A : Type*) [Group G] [Fintype G] [CommRing A]
    [MulSemiringAction G A] (S : Submonoid A)
    (hS : ∀ σ : G, ∀ s ∈ S, σ • s ∈ S) (s : S) :
    ∃ t : S, ((normS G A S hS s : FixedPoints.subring A G) : A) = s * t := by
  classical
  let t : S := ⟨∏ σ ∈ (Finset.univ : Finset G).erase 1, σ • (s : A), by
    apply Submonoid.prod_mem
    intro σ _
    exact hS σ s s.property⟩
  refine ⟨t, ?_⟩
  exact (Finset.mul_prod_erase Finset.univ (fun σ : G => σ • (s : A))
    (Finset.mem_univ 1)).symm.trans (by simp [t])

private theorem localizationAction_algebraMap (G A : Type*) [Group G] [CommRing A]
    [MulSemiringAction G A] (S : Submonoid A)
    (hS : ∀ σ : G, ∀ s ∈ S, σ • s ∈ S) (σ : G) (a : A) :
    localizationAction G A S hS σ (algebraMap A (Localization S) a) =
      algebraMap A (Localization S) (σ • a) :=
  IsLocalization.ringEquivOfRingEquiv_eq (localization_stable G A S hS σ) a

private def fixedLocMap (G A : Type*) [Group G] [CommRing A]
    [MulSemiringAction G A] (S : Submonoid A)
    (hS : ∀ σ : G, ∀ s ∈ S, σ • s ∈ S) :
    FixedPoints.subring A G →+* fixedLoc S (localizationAction G A S hS) :=
  (algebraMap A (Localization S)).comp (FixedPoints.subring A G).subtype |>.codRestrict
    (fixedLoc S (localizationAction G A S hS)) (by
      intro a
      simp only [fixedLoc, Subring.mem_iInf, RingHom.mem_eqLocus]
      intro σ
      change localizationAction G A S hS σ
        (algebraMap A (Localization S) a.val) = algebraMap A (Localization S) a.val
      rw [localizationAction_algebraMap, a.property σ])

private noncomputable instance fixedLocAlgebra (G A : Type*) [Group G] [CommRing A]
    [MulSemiringAction G A] (S : Submonoid A)
    (hS : ∀ σ : G, ∀ s ∈ S, σ • s ∈ S) :
    Algebra (FixedPoints.subring A G) (fixedLoc S (localizationAction G A S hS)) :=
  (fixedLocMap G A S hS).toAlgebra

private theorem fixedLoc_isUnit_of_val {G A : Type*} [Group G] [CommRing A]
    (S : Submonoid A) (act : G →* RingAut (Localization S))
    (x : fixedLoc S act) (hx : IsUnit (x : Localization S)) : IsUnit x := by
  let u : Units (Localization S) := hx.unit
  let v : fixedLoc S act := ⟨(u⁻¹).val, by
    simp only [fixedLoc, Subring.mem_iInf, RingHom.mem_eqLocus]
    intro σ
    have hxfix : ∀ τ : G, act τ (x : Localization S) = x := by
      simpa only [fixedLoc, Subring.mem_iInf, RingHom.mem_eqLocus] using x.property
    have hfix : act σ (u : Localization S) = u := by
      simpa [u, hx.unit_spec] using hxfix σ
    have hunit : Units.map (act σ).toMonoidHom u = u := Units.ext hfix
    have h := congrArg (fun z : Units (Localization S) => ((z⁻¹ : Units (Localization S)) :
      Localization S)) hunit
    simpa using h⟩
  apply IsUnit.of_mul_eq_one v
  apply Subtype.ext
  change (u : Localization S) * (u⁻¹ : Units (Localization S)) = 1
  exact u.val_inv

private theorem fixedLocMap_cancel (G A : Type*) [Group G] [Fintype G]
    [CommRing A] [MulSemiringAction G A] (S : Submonoid A)
    (hS : ∀ σ : G, ∀ s ∈ S, σ • s ∈ S)
    {a b : FixedPoints.subring A G}
    (h : fixedLocMap G A S hS a = fixedLocMap G A S hS b) :
    ∃ c : SG G A S, (c : FixedPoints.subring A G) * a = c * b := by
  have h' : (algebraMap A (Localization S)) a.val =
      (algebraMap A (Localization S)) b.val := congrArg Subtype.val h
  obtain ⟨s, hs⟩ := (IsLocalization.eq_iff_exists S (Localization S)).mp h'
  obtain ⟨t, ht⟩ := normS_dvd G A S hS s
  refine ⟨normS G A S hS s, ?_⟩
  apply Subtype.ext
  change ((normS G A S hS s : FixedPoints.subring A G) : A) * a.val =
    ((normS G A S hS s : FixedPoints.subring A G) : A) * b.val
  rw [ht]
  calc
    (s : A) * (t : A) * a.val = (t : A) * ((s : A) * a.val) := by ring
    _ = (t : A) * ((s : A) * b.val) := by rw [hs]
    _ = (s : A) * (t : A) * b.val := by ring

private theorem fixedLocMap_units (G A : Type*) [Group G] [CommRing A]
    [MulSemiringAction G A] (S : Submonoid A)
    (hS : ∀ σ : G, ∀ s ∈ S, σ • s ∈ S)
    (s : SG G A S) :
    IsUnit (algebraMap (FixedPoints.subring A G)
      (fixedLoc S (localizationAction G A S hS)) s) := by
  apply fixedLoc_isUnit_of_val S (localizationAction G A S hS)
  change IsUnit ((algebraMap A (Localization S)) (s : A))
  exact IsLocalization.map_units (Localization S) ⟨(s : A), s.property⟩

private theorem invariant_clear (G A : Type*) [Group G] [Fintype G]
    [CommRing A] [MulSemiringAction G A] (S : Submonoid A)
    (hS : ∀ σ : G, ∀ s ∈ S, σ • s ∈ S)
    (b : A) (hb : ∀ σ : G,
      (algebraMap A (Localization S)) (σ • b) =
        (algebraMap A (Localization S)) b) :
    ∃ u : SG G A S, ∀ σ : G, σ • ((u : A) * b) = (u : A) * b := by
  classical
  have hσ (σ : G) : ∃ s : S, (s : A) * (σ • b) = (s : A) * b :=
    (IsLocalization.eq_iff_exists S (Localization S)).mp (hb σ)
  choose s hs using hσ
  let t : S := ∏ σ : G, s σ
  let u : SG G A S := normS G A S hS t
  refine ⟨u, ?_⟩
  intro σ
  have hdiv : (s σ : A) ∣ (u : A) := by
    obtain ⟨v, hv⟩ := normS_dvd G A S hS t
    have hst : (s σ : A) ∣ (t : A) := by
      simpa [t] using
        (Finset.dvd_prod_of_mem (fun τ : G => (s τ : A)) (Finset.mem_univ σ))
    rw [hv]
    exact dvd_mul_of_dvd_left hst _
  obtain ⟨v, hv⟩ := hdiv
  have hu : σ • (u : A) = (u : A) := u.val.property σ
  rw [smul_mul', hu, hv]
  calc
    (s σ : A) * v * (σ • b) = v * ((s σ : A) * (σ • b)) := by ring
    _ = v * ((s σ : A) * b) := by rw [hs σ]
    _ = (s σ : A) * v * b := by ring

private theorem fixedLocMap_surj (G A : Type*) [Group G] [Fintype G]
    [CommRing A] [MulSemiringAction G A] (S : Submonoid A)
    (hS : ∀ σ : G, ∀ s ∈ S, σ • s ∈ S)
    (z : fixedLoc S (localizationAction G A S hS)) :
    ∃ q : FixedPoints.subring A G × SG G A S,
      z * algebraMap (FixedPoints.subring A G)
          (fixedLoc S (localizationAction G A S hS)) q.2 =
        algebraMap (FixedPoints.subring A G)
          (fixedLoc S (localizationAction G A S hS)) q.1 := by
  classical
  obtain ⟨⟨a, s⟩, ha⟩ := IsLocalization.surj S (z : Localization S)
  obtain ⟨c, hc⟩ := normS_dvd G A S hS s
  let n : SG G A S := normS G A S hS s
  let b : A := a * (c : A)
  have hraw : (z : Localization S) * (algebraMap A (Localization S)) (n : A) =
      (algebraMap A (Localization S)) b := by
    change (z : Localization S) * (algebraMap A (Localization S)) (n : A) =
      (algebraMap A (Localization S)) (a * (c : A))
    rw [show (n : A) = (s : A) * (c : A) from hc, map_mul, ← mul_assoc, ha, map_mul]
  have hzfix : ∀ σ : G, localizationAction G A S hS σ (z : Localization S) = z := by
    simpa only [fixedLoc, Subring.mem_iInf, RingHom.mem_eqLocus] using z.property
  have hb (σ : G) : (algebraMap A (Localization S)) (σ • b) =
      (algebraMap A (Localization S)) b := by
    calc
      (algebraMap A (Localization S)) (σ • b) =
          localizationAction G A S hS σ ((algebraMap A (Localization S)) b) :=
        (localizationAction_algebraMap G A S hS σ b).symm
      _ = localizationAction G A S hS σ
          ((z : Localization S) * (algebraMap A (Localization S)) (n : A)) := by
        rw [hraw]
      _ = (z : Localization S) * (algebraMap A (Localization S)) (n : A) := by
        rw [map_mul, hzfix σ, localizationAction_algebraMap,
          show σ • (n : A) = (n : A) from n.val.property σ]
      _ = (algebraMap A (Localization S)) b := hraw
  obtain ⟨u, hu⟩ := invariant_clear G A S hS b hb
  let q : FixedPoints.subring A G := ⟨(u : A) * b, hu⟩
  refine ⟨⟨q, u * n⟩, ?_⟩
  apply Subtype.ext
  change (z : Localization S) * (algebraMap A (Localization S)) ((u : A) * (n : A)) =
    (algebraMap A (Localization S)) ((u : A) * b)
  rw [map_mul, map_mul]
  calc
    (z : Localization S) * ((algebraMap A (Localization S)) (u : A) *
        (algebraMap A (Localization S)) (n : A)) =
      (algebraMap A (Localization S)) (u : A) *
        ((z : Localization S) * (algebraMap A (Localization S)) (n : A)) := by ring
    _ = (algebraMap A (Localization S)) (u : A) *
        (algebraMap A (Localization S)) b := by rw [hraw]

private theorem fixedLoc_isLocalization (G A : Type*) [Group G] [Fintype G]
    [CommRing A] [MulSemiringAction G A] (S : Submonoid A)
    (hS : ∀ σ : G, ∀ s ∈ S, σ • s ∈ S) :
    IsLocalization (SG G A S) (fixedLoc S (localizationAction G A S hS)) := by
  rw [isLocalization_iff]
  refine ⟨fixedLocMap_units G A S hS, fixedLocMap_surj G A S hS, ?_⟩
  intro a b h
  exact fixedLocMap_cancel G A S hS h

theorem statement_b (G A : Type*) [Group G] [Finite G] [CommRing A]
    [MulSemiringAction G A] (S : Submonoid A)
    (hS : ∀ σ : G, ∀ s ∈ S, σ • s ∈ S) :
    ∃ act : G →* RingAut (Localization S),
      (∀ (σ : G) (a : A),
          act σ (algebraMap A (Localization S) a)
            = algebraMap A (Localization S) (σ • a)) ∧
      ∃ e : Localization (SG G A S) ≃+* fixedLoc S act,
        ∀ a : FixedPoints.subring A G,
          (fixedLoc S act).subtype
              (e (algebraMap (FixedPoints.subring A G)
                (Localization (SG G A S)) a))
            = algebraMap A (Localization S) (a : A) := by
  classical
  letI := Fintype.ofFinite G
  let act := localizationAction G A S hS
  refine ⟨act, localizationAction_algebraMap G A S hS, ?_⟩
  letI : IsLocalization (SG G A S) (fixedLoc S act) :=
    fixedLoc_isLocalization G A S hS
  let e := Localization.algEquiv (SG G A S) (fixedLoc S act)
  refine ⟨e.toRingEquiv, ?_⟩
  intro a
  change ((e (algebraMap (FixedPoints.subring A G)
    (Localization (SG G A S)) a) : fixedLoc S act) : Localization S) =
    algebraMap A (Localization S) (a : A)
  rw [e.commutes]
  rfl

end
end AtiyahMacdonald_Ch5_Ex12.AM_5_ex12
