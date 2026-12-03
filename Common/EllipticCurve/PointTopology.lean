import Common.EllipticCurve.PointReduction

/-! The projective topology and the canonical Weierstrass embedding. -/

namespace LeanNTBench.EllipticCurve

open ValuativeRel
open WeierstrassCurve
open WeierstrassCurve.Affine

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]

/-- The quotient topology on projective `N`-space induced by the valued
topology on nonzero homogeneous coordinate vectors. -/
@[reducible] noncomputable def projectiveTopology (N : ℕ) :
    TopologicalSpace (Projectivization K (Fin (N + 1) → K)) :=
  TopologicalSpace.coinduced
    (fun f : {f : Fin (N + 1) → K // f ≠ 0} => Projectivization.mk K f.1 f.2)
    instTopologicalSpaceSubtype

/-- The actual projective embedding of a Weierstrass curve: the point at
infinity is `[0:1:0]`, and an affine point is `[x:y:1]`. -/
noncomputable def weierstrassEmbedding (W : WeierstrassCurve K) :
    W.toAffine.Point → Projectivization K (Fin 3 → K)
  | .zero => Projectivization.mk K ![0, 1, 0] (by
      intro h
      have := congrArg (fun v : Fin 3 → K => v 1) h
      simp at this)
  | .some x y _ => Projectivization.mk K ![x, y, 1] (by
      intro h
      have := congrArg (fun v : Fin 3 → K => v 2) h
      simp at this)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Homogeneous Weierstrass coordinates identify each curve point uniquely. -/
theorem weierstrassEmbedding_injective (W : WeierstrassCurve K) :
    Function.Injective (weierstrassEmbedding K W) := by
  intro P Q h
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y hp =>
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp h
      have hz := congrArg (fun v : Fin 3 → K => v 2) ha
      have hy := congrArg (fun v : Fin 3 → K => v 1) ha
      simp [Pi.smul_apply] at hz hy
      simp [hz] at hy
  | some x y hp =>
    cases Q with
    | zero =>
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp h
      have hz := congrArg (fun v : Fin 3 → K => v 2) ha
      simp [Pi.smul_apply] at hz
    | some x' y' hq =>
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp h
      have hz := congrArg (fun v : Fin 3 → K => v 2) ha
      have hx := congrArg (fun v : Fin 3 → K => v 0) ha
      have hy := congrArg (fun v : Fin 3 → K => v 1) ha
      simp [Pi.smul_apply] at hz hx hy
      subst a
      simp at hx hy
      subst x'
      subst y'
      rfl

/-- The topology on rational curve points induced by their canonical
Weierstrass embedding in the projective plane. -/
@[reducible] noncomputable def pointTopology (W : WeierstrassCurve K) :
    TopologicalSpace W.toAffine.Point :=
  TopologicalSpace.induced (weierstrassEmbedding K W) (projectiveTopology K 2)

end LeanNTBench.EllipticCurve
