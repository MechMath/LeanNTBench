/- @problem
id:          NT-0205
book:        Greenberg
source:      Greenberg, Iwasawa Theory for Elliptic Curves, Exercise 1.13
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Greenberg_Ex_1_13.lean
status:      in-review
targets:     ex_1_13
interface:   conditional
issue:       https://github.com/EonMath/LeanNTBench/issues/215
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Greenberg_Ex_1_13

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem finite_image_p_primary (p : ℕ) [Fact p.Prime]
    (H : Type) [AddCommGroup H] [Finite H] (f : ℤ_[p] →+ H) (z : ℤ_[p]) :
    ∃ k : ℕ, p ^ k • f z = 0 := by
  let N := Nat.card H
  have hN : N ≠ 0 := Nat.card_pos.ne'
  obtain ⟨k, m, hm, hNm⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hN p (Fact.out : p.Prime).ne_one
  have hunit : IsUnit (m : ℤ_[p]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm))
  obtain ⟨w, hw⟩ : ∃ w : ℤ_[p], m • w = z := by
    obtain ⟨u, hu⟩ := hunit
    refine ⟨(↑(u⁻¹) : ℤ_[p]) * z, ?_⟩
    rw [nsmul_eq_mul, ← hu, ← mul_assoc]
    simp
  refine ⟨k, ?_⟩
  have hzero : N • f w = 0 := card_nsmul_eq_zero'
  rw [hNm, mul_nsmul] at hzero
  have hwf : f z = m • f w := by rw [← hw, f.map_nsmul]
  rw [hwf]
  calc
    p ^ k • m • f w = m • p ^ k • f w := smul_comm (p ^ k) m (f w)
    _ = 0 := hzero

private theorem finite_image_p_group (p : ℕ) [Fact p.Prime]
    (H : Type) [Group H] [Finite H]
    (f : Multiplicative ℤ_[p] →* H) (z : Multiplicative ℤ_[p]) :
    ∃ k : ℕ, (f z) ^ (p ^ k) = 1 := by
  let N := Nat.card H
  have hN : N ≠ 0 := Nat.card_pos.ne'
  obtain ⟨k, m, hm, hNm⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hN p (Fact.out : p.Prime).ne_one
  have hunit : IsUnit (m : ℤ_[p]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm))
  obtain ⟨w, hw⟩ : ∃ w : ℤ_[p], m • w = Multiplicative.toAdd z := by
    obtain ⟨u, hu⟩ := hunit
    refine ⟨(↑(u⁻¹) : ℤ_[p]) * Multiplicative.toAdd z, ?_⟩
    rw [nsmul_eq_mul, ← hu, ← mul_assoc]
    simp
  have hz : z = (Multiplicative.ofAdd w) ^ m := by
    apply Multiplicative.toAdd.injective
    simpa only [toAdd_pow] using hw.symm
  refine ⟨k, ?_⟩
  rw [hz, map_pow, ← pow_mul, mul_comm]
  have hzero : (f (Multiplicative.ofAdd w)) ^ N = 1 := pow_card_eq_one'
  simpa only [hNm] using hzero

namespace Greenberg.IwasawaBenchmark

open scoped Classical TensorProduct WeierstrassCurve.Affine

private theorem fixed_point_descends
    (F K : Type) [Field F] [Field K] [Algebra F K] [IsGalois F K]
    (E : WeierstrassCurve F) [E.IsElliptic]
    (P : E⟮K⟯)
    (hP : ∀ σ : K ≃ₐ[F] K,
      WeierstrassCurve.Affine.Point.map σ.toAlgHom P = P) :
    ∃ Q : E⟮F⟯, WeierstrassCurve.Affine.Point.baseChange F K Q = P := by
  classical
  cases P with
  | zero =>
      exact ⟨0, rfl⟩
  | some x y hxy =>
      have hx : ∀ σ : K ≃ₐ[F] K, σ x = x := by
        intro σ
        have hh := hP σ
        exact (WeierstrassCurve.Affine.Point.some.inj hh).1
      have hy : ∀ σ : K ≃ₐ[F] K, σ y = y := by
        intro σ
        have hh := hP σ
        exact (WeierstrassCurve.Affine.Point.some.inj hh).2
      obtain ⟨x0, rfl⟩ :=
        (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hx
      obtain ⟨y0, rfl⟩ :=
        (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr hy
      have h0 : (E.baseChange F).toAffine.Nonsingular x0 y0 :=
        (WeierstrassCurve.Affine.baseChange_nonsingular
          (W := E.toAffine) (f := Algebra.ofId F K) x0 y0
          (Algebra.ofId F K).injective).mp hxy
      exact ⟨WeierstrassCurve.Affine.Point.some x0 y0 h0, rfl⟩

private theorem finite_galois_coordinate_orbit
    (F K : Type) [Field F] [Field K] [Algebra F K] [IsGalois F K]
    (x : K) :
    (Set.range fun σ : K ≃ₐ[F] K => σ x).Finite := by
  let q : Polynomial K := (minpoly F x).map (algebraMap F K)
  have hq : q ≠ 0 :=
    ((minpoly.monic ((Algebra.IsAlgebraic.isAlgebraic x).isIntegral)).map
      (algebraMap F K)).ne_zero
  apply (Polynomial.finite_setOf_isRoot hq).subset
  rintro y ⟨σ, rfl⟩
  change q.eval (σ x) = 0
  simpa only [q, Polynomial.eval_map, Polynomial.aeval_def] using
    minpoly.aeval_algHom F σ.toAlgHom x

private def pointCoords {F K : Type} [Field F] [Field K] [Algebra F K]
    (E : WeierstrassCurve F) : E⟮K⟯ → Option (K × K)
  | .zero => none
  | .some x y _ => some (x, y)

private theorem pointCoords_injective {F K : Type} [Field F] [Field K] [Algebra F K]
    (E : WeierstrassCurve F) :
    Function.Injective (pointCoords (K := K) E) := by
  intro P Q h
  cases P <;> cases Q
  · rfl
  · contradiction
  · contradiction
  · obtain ⟨hx, hy⟩ := Prod.mk.inj (Option.some.inj h)
    subst hx
    subst hy
    rfl

private theorem finite_galois_point_orbit
    (F K : Type) [Field F] [Field K] [Algebra F K] [IsGalois F K]
    (E : WeierstrassCurve F) [E.IsElliptic] (P : E⟮K⟯) :
    (Set.range fun σ : K ≃ₐ[F] K =>
      WeierstrassCurve.Affine.Point.map σ.toAlgHom P).Finite := by
  classical
  cases P with
  | zero =>
      apply (Set.finite_singleton (0 : E⟮K⟯)).subset
      rintro Q ⟨σ, rfl⟩
      exact WeierstrassCurve.Affine.Point.map_zero _
  | some x y hxy =>
      let X : Set K := Set.range fun σ : K ≃ₐ[F] K => σ x
      let Y : Set K := Set.range fun σ : K ≃ₐ[F] K => σ y
      have hX : X.Finite := finite_galois_coordinate_orbit F K x
      have hY : Y.Finite := finite_galois_coordinate_orbit F K y
      letI : Finite X := hX.to_subtype
      letI : Finite Y := hY.to_subtype
      let T : Set (Option (K × K)) :=
        Set.range (fun xy : X × Y => some (xy.1.1, xy.2.1))
      have hT : T.Finite := Set.finite_range _
      let O : Set (E⟮K⟯) := Set.range fun σ : K ≃ₐ[F] K =>
        WeierstrassCurve.Affine.Point.map σ.toAlgHom
          (WeierstrassCurve.Affine.Point.some x y hxy)
      have himage : ((pointCoords E) '' O).Finite := hT.subset (by
        rintro z ⟨Q, ⟨σ, rfl⟩, rfl⟩
        exact ⟨(⟨σ x, ⟨σ, rfl⟩⟩, ⟨σ y, ⟨σ, rfl⟩⟩), rfl⟩)
      apply Set.Finite.of_finite_fibers (pointCoords E) himage
      intro z hz
      obtain ⟨Q, hQ, hzQ⟩ := hz
      apply (Set.finite_singleton Q).subset
      rintro R ⟨hR, hZR⟩
      exact (pointCoords_injective (K := K) E (hZR.trans hzQ.symm)).symm ▸
        Set.mem_singleton Q

private noncomputable def orbitSubgroup
    (F K : Type) [Field F] [Field K] [Algebra F K]
    (E : WeierstrassCurve F) [E.IsElliptic] (P : E⟮K⟯) :
    AddSubgroup (E⟮K⟯) :=
  AddSubgroup.closure (Set.range fun σ : K ≃ₐ[F] K =>
    WeierstrassCurve.Affine.Point.map σ.toAlgHom P)

private theorem orbitSubgroup_mem
    (F K : Type) [Field F] [Field K] [Algebra F K]
    (E : WeierstrassCurve F) [E.IsElliptic] (P : E⟮K⟯) :
    P ∈ orbitSubgroup F K E P := by
  apply AddSubgroup.subset_closure
  exact ⟨1, WeierstrassCurve.Affine.Point.map_id P⟩

private theorem orbitSubgroup_torsion
    (p n : ℕ) (F K : Type) [Field F] [Field K] [Algebra F K]
    (E : WeierstrassCurve F) [E.IsElliptic]
    (P : E⟮K⟯) (hP : p ^ n • P = 0) :
    ∀ Q : orbitSubgroup F K E P, p ^ n • Q = 0 := by
  have hh : orbitSubgroup F K E P ≤ (nsmulAddMonoidHom (p ^ n)).ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro Q ⟨σ, rfl⟩
    change p ^ n • WeierstrassCurve.Affine.Point.map σ.toAlgHom P = 0
    rw [← map_nsmul, hP, map_zero]
  intro Q
  exact Subtype.ext (hh Q.property)

private theorem orbitSubgroup_finite
    (p n : ℕ) [Fact p.Prime] (F K : Type) [Field F] [Field K] [Algebra F K]
    [IsGalois F K] (E : WeierstrassCurve F) [E.IsElliptic]
    (P : E⟮K⟯) (hP : p ^ n • P = 0) :
    Finite (orbitSubgroup F K E P) := by
  have hFG : AddGroup.FG (orbitSubgroup F K E P) :=
    (AddGroup.fg_iff_addSubgroup_fg _).mpr
      ((AddSubgroup.fg_iff _).mpr
        ⟨Set.range fun σ : K ≃ₐ[F] K =>
          WeierstrassCurve.Affine.Point.map σ.toAlgHom P,
          rfl, finite_galois_point_orbit F K E P⟩)
  letI := hFG
  apply AddCommGroup.finite_of_fg_torsion
    (orbitSubgroup F K E P)
  intro Q
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  exact ⟨p ^ n, pow_pos (Fact.out : p.Prime).pos _,
    orbitSubgroup_torsion p n F K E P hP Q⟩

private theorem orbitSubgroup_stable
    (F K : Type) [Field F] [Field K] [Algebra F K]
    (E : WeierstrassCurve F) [E.IsElliptic]
    (P : E⟮K⟯) (σ : K ≃ₐ[F] K)
    (Q : orbitSubgroup F K E P) :
    WeierstrassCurve.Affine.Point.map σ.toAlgHom Q ∈ orbitSubgroup F K E P := by
  let φ := WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σ.toAlgHom
  have hle : orbitSubgroup F K E P ≤
      (orbitSubgroup F K E P).comap φ := by
    apply (AddSubgroup.closure_le _).mpr
    rintro R ⟨τ, rfl⟩
    change φ (WeierstrassCurve.Affine.Point.map τ.toAlgHom P) ∈
      orbitSubgroup F K E P
    rw [WeierstrassCurve.Affine.Point.map_map]
    exact AddSubgroup.subset_closure ⟨σ * τ, rfl⟩
  exact hle Q.property

private noncomputable def orbitAction
    (F K : Type) [Field F] [Field K] [Algebra F K]
    (E : WeierstrassCurve F) [E.IsElliptic] (P : E⟮K⟯) :
    (K ≃ₐ[F] K) →* AddAut (orbitSubgroup F K E P) where
  toFun σ :=
    { toFun Q := ⟨WeierstrassCurve.Affine.Point.map σ.toAlgHom Q,
        orbitSubgroup_stable F K E P σ Q⟩
      invFun Q := ⟨WeierstrassCurve.Affine.Point.map (σ⁻¹).toAlgHom Q,
        orbitSubgroup_stable F K E P σ⁻¹ Q⟩
      left_inv := by
        intro Q
        apply Subtype.ext
        change WeierstrassCurve.Affine.Point.map (σ⁻¹).toAlgHom
          (WeierstrassCurve.Affine.Point.map σ.toAlgHom (Q : E⟮K⟯)) = Q
        rw [WeierstrassCurve.Affine.Point.map_map]
        convert WeierstrassCurve.Affine.Point.map_id (Q : E⟮K⟯) using 1
        have hh : (σ⁻¹).toAlgHom.comp σ.toAlgHom = AlgHom.id F K := by
          apply AlgHom.ext
          intro x
          exact σ.symm_apply_apply x
        rw [hh]
        cases (Q : E⟮K⟯) <;> rfl
      right_inv := by
        intro Q
        apply Subtype.ext
        change WeierstrassCurve.Affine.Point.map σ.toAlgHom
          (WeierstrassCurve.Affine.Point.map (σ⁻¹).toAlgHom (Q : E⟮K⟯)) = Q
        rw [WeierstrassCurve.Affine.Point.map_map]
        convert WeierstrassCurve.Affine.Point.map_id (Q : E⟮K⟯) using 1
        have hh : σ.toAlgHom.comp (σ⁻¹).toAlgHom = AlgHom.id F K := by
          apply AlgHom.ext
          intro x
          exact σ.apply_symm_apply x
        rw [hh]
        cases (Q : E⟮K⟯) <;> rfl
      map_add' := by
        intro Q R
        apply Subtype.ext
        exact map_add _ _ _ }
  map_one' := by
    apply AddEquiv.ext
    intro Q
    apply Subtype.ext
    exact WeierstrassCurve.Affine.Point.map_id (Q : E⟮K⟯)
  map_mul' σ τ := by
    apply AddEquiv.ext
    intro Q
    apply Subtype.ext
    exact (WeierstrassCurve.Affine.Point.map_map τ.toAlgHom σ.toAlgHom
      (Q : E⟮K⟯)).symm

private theorem orbitAction_range_isPGroup
    (p n : ℕ) [Fact p.Prime]
    (F K : Type) [Field F] [Field K] [Algebra F K]
    [IsGalois F K] (E : WeierstrassCurve F) [E.IsElliptic]
    (P : E⟮K⟯) (hP : p ^ n • P = 0)
    (γ : (K ≃ₐ[F] K) ≃* Multiplicative ℤ_[p]) :
    IsPGroup p (orbitAction F K E P).range := by
  letI : Finite (orbitSubgroup F K E P) :=
    orbitSubgroup_finite p n F K E P hP
  letI : Finite (AddAut (orbitSubgroup F K E P)) := inferInstance
  intro g
  obtain ⟨σ, hσ⟩ := g.property
  let f : Multiplicative ℤ_[p] →* AddAut (orbitSubgroup F K E P) :=
    (orbitAction F K E P).comp γ.symm.toMonoidHom
  obtain ⟨k, hk⟩ := finite_image_p_group p _ f (γ σ)
  refine ⟨k, ?_⟩
  apply Subtype.ext
  change ((g : AddAut (orbitSubgroup F K E P)) ^ p ^ k) = 1
  rw [← hσ]
  convert hk using 1
  congr 1
  change (orbitAction F K E P) σ =
    (orbitAction F K E P) (γ.symm (γ σ))
  rw [γ.symm_apply_apply]

private theorem orbitSubgroup_isPGroup
    (p n : ℕ) [Fact p.Prime]
    (F K : Type) [Field F] [Field K] [Algebra F K]
    (E : WeierstrassCurve F) [E.IsElliptic]
    (P : E⟮K⟯) (hP : p ^ n • P = 0) :
    IsPGroup p (Multiplicative (orbitSubgroup F K E P)) := by
  intro Q
  refine ⟨n, ?_⟩
  apply Multiplicative.toAdd.injective
  simpa only [toAdd_pow] using
    orbitSubgroup_torsion p n F K E P hP (Multiplicative.toAdd Q)

private theorem nonzero_fixed_point
    (p n : ℕ) [Fact p.Prime]
    (F K : Type) [Field F] [Field K] [Algebra F K]
    [IsGalois F K] (E : WeierstrassCurve F) [E.IsElliptic]
    (P : E⟮K⟯) (hP : p ^ n • P = 0) (hne : P ≠ 0)
    (γ : (K ≃ₐ[F] K) ≃* Multiplicative ℤ_[p]) :
    ∃ Q : orbitSubgroup F K E P, Q ≠ 0 ∧
      ∀ σ : K ≃ₐ[F] K, (orbitAction F K E P σ) Q = Q := by
  classical
  let T := orbitSubgroup F K E P
  letI : Finite T := orbitSubgroup_finite p n F K E P hP
  have hmem := orbitSubgroup_mem F K E P
  haveI : Nontrivial T :=
    nontrivial_of_ne (⟨P, hmem⟩ : T) 0 (by
      intro h
      exact hne (congrArg Subtype.val h))
  have hcard : p ∣ Nat.card T := by
    obtain h | h :=
      (orbitSubgroup_isPGroup p n F K E P hP).card_eq_or_dvd
    · exact False.elim ((Nat.ne_of_gt (Finite.one_lt_card (α := T))) h)
    · exact h
  let G := (orbitAction F K E P).range
  letI : MulAction G T := MulAction.compHom T G.subtype
  have hzero : (0 : T) ∈ MulAction.fixedPoints G T := by
    apply MulAction.mem_fixedPoints.mpr
    intro g
    exact AddEquiv.map_zero g.1
  obtain ⟨Q, hQ, hneq⟩ :=
    (orbitAction_range_isPGroup p n F K E P hP γ)
      |>.exists_fixed_point_of_prime_dvd_card_of_fixed_point T hcard hzero
  refine ⟨Q, Ne.symm hneq, ?_⟩
  intro σ
  have hσ : (orbitAction F K E P σ : AddAut T) ∈ G :=
    ⟨σ, rfl⟩
  exact (MulAction.mem_fixedPoints.mp hQ ⟨_, hσ⟩)

structure IsZpExtension (p : ℕ) [Fact p.Prime] (F K : Type*) [Field F] [Field K]
    [Algebra F K] : Prop where
  galois : IsGalois F K
  galZp : Nonempty ((K ≃ₐ[F] K) ≃* Multiplicative ℤ_[p])

section Greenberg_1_13

/-- **Exercise 1.13.** Let `F_∞/F` be a `ℤ_p`-extension and `E` an elliptic curve
over `F`.  Prove that if `E(F)_{p-prim} = 0` then `E(F_∞)_{p-prim} = 0`.

The `p`-primary subgroup is `AddCommGroup.primaryComponent (E⟮·⟯) p` (the
subgroup of points of `p`-power additive order), so "`E(·)_{p-prim} = 0`" is
`AddCommGroup.primaryComponent (E⟮·⟯) p = ⊥`.  This is faithful to the
quantifier form `∀ P, (∃ n, p^n • P = 0) → P = 0`: membership in
`primaryComponent` is `∃ n, addOrderOf P = p^n`, which by
`exists_addOrderOf_eq_prime_pow_iff` is exactly `∃ n, p^n • P = 0`, and `= ⊥`
forces every such `P` to be `0` (`addOrderOf 0 = 1 = p^0`).  Following the source
("`E` is an elliptic curve defined over `F`"), `E` is taken over `F` directly. -/
theorem ex_1_13 (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Algebra ℚ F] [NumberField F]
    (E : WeierstrassCurve F) [E.IsElliptic]
    (Finf : Type) [Field Finf] [Algebra F Finf]
    (hZp : IsZpExtension p F Finf)
    (hF : AddCommGroup.primaryComponent (E⟮F⟯) p = ⊥) :
    AddCommGroup.primaryComponent (E⟮Finf⟯) p = ⊥ := by
  classical
  letI : IsGalois F Finf := hZp.galois
  apply le_antisymm _ bot_le
  intro P hP
  rw [AddSubgroup.mem_bot]
  obtain ⟨n, hn⟩ := exists_addOrderOf_eq_prime_pow_iff.mp hP
  by_contra hne
  obtain ⟨Q, hQne, hQfixed⟩ :=
    nonzero_fixed_point p n F Finf E P hn hne hZp.galZp.some
  have hfixed (σ : Finf ≃ₐ[F] Finf) :
      WeierstrassCurve.Affine.Point.map σ.toAlgHom (Q : E⟮Finf⟯) = Q :=
    congrArg Subtype.val (hQfixed σ)
  obtain ⟨R, hR⟩ := fixed_point_descends F Finf E Q hfixed
  have hQtor : p ^ n • (Q : E⟮Finf⟯) = 0 := by
    exact congrArg Subtype.val
      (orbitSubgroup_torsion p n F Finf E P hn Q)
  have hRtor : p ^ n • R = 0 := by
    apply WeierstrassCurve.Affine.Point.map_injective
      (f := Algebra.ofId F Finf)
    rw [map_nsmul, map_zero, hR, hQtor]
  have hRmem : R ∈ AddCommGroup.primaryComponent (E⟮F⟯) p :=
    exists_addOrderOf_eq_prime_pow_iff.mpr ⟨n, hRtor⟩
  rw [hF, AddSubgroup.mem_bot] at hRmem
  apply hQne
  apply Subtype.ext
  rw [← hR, hRmem, map_zero]
  rfl

end Greenberg_1_13

end Greenberg.IwasawaBenchmark

end Greenberg_Ex_1_13
