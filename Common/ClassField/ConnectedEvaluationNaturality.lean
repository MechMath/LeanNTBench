import Common.ClassField.OrbitPushComposition

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open IV_6_common LeanNTBench.LocalField CategoryTheory
open scoped BigOperators

universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Moving the point of a connected object is the canonical conjugation
map on its stabilizer abelianization. -/
theorem connectedPointEvaluation_conj (X : BSet G) (hX : IsConn G X)
    (x : X.carrier) (σ : G) (a : orbitAbelianization G X) :
    connectedPointEvaluation G X hX (σ • x) a =
      (orbitTopAbelianizationConj G x σ).toAdditive
        (connectedPointEvaluation G X hX x a) := by
  classical
  let y : X.carrier := σ • x
  let o : orbitIndex G X := Quotient.mk _ x
  let r := orbitRepresentative G X o
  have hxy : MulAction.orbitRel G X.carrier x y :=
    ⟨σ⁻¹, by simp [y]⟩
  have hoy : (Quotient.mk _ y : orbitIndex G X) = o :=
    Quotient.sound ⟨σ, rfl⟩
  have hrx : MulAction.orbitRel G X.carrier r x := by
    apply Quotient.exact
    exact Quotient.out_eq o
  have hry : MulAction.orbitRel G X.carrier r y := by
    obtain ⟨τ, hτ⟩ := hrx
    exact ⟨τ * σ⁻¹, by simp [mul_smul, y, hτ]⟩
  have hcomp := DFunLike.congr_fun (pointConjEquiv_trans G r x y hrx hxy hry) (a o)
  have hmap (b : Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x))) :
      pointConjEquiv G x y hxy b =
        (orbitTopAbelianizationConj G x σ).toAdditive b := by
    induction b using Quotient.inductionOn with | h b =>
      rw [pointConjEquiv_apply_mk]
      let τ := Classical.choose hxy
      have hτ : τ • y = x := Classical.choose_spec hxy
      have hk : σ * τ ∈ MulAction.stabilizer G y := by
        change (σ * τ) • y = y
        rw [mul_smul, hτ]
      let k : ↥(MulAction.stabilizer G y) := ⟨σ * τ, hk⟩
      let c : ↥(MulAction.stabilizer G y) := stabilizerConj G x σ b
      have he : (MulAction.stabilizerEquivStabilizer hτ.symm).symm b = k⁻¹ * c * k := by
        apply Subtype.ext
        simp only [MulAction.stabilizerEquivStabilizer_symm_apply]
        dsimp [k, c, stabilizerConj, MulAut.conj]
        group
      rw [he]
      change (QuotientGroup.mk (k⁻¹ * c * k) :
        TopologicalAbelianization ↥(MulAction.stabilizer G y)) = QuotientGroup.mk c
      simpa only [inv_inv] using topAbelianization_mk_conj k⁻¹ c
  let hp (q : orbitIndex G X) :
      MulAction.orbitRel G X.carrier (orbitRepresentative G X q) y := by
    obtain ⟨τ, hτ⟩ := hX.2 y (orbitRepresentative G X q)
    exact ⟨τ, hτ⟩
  let F (q : orbitIndex G X) :
      Additive (TopologicalAbelianization ↥(MulAction.stabilizer G y)) :=
    pointConjEquiv G (orbitRepresentative G X q) y (hp q) (a q)
  have hy : connectedPointEvaluation G X hX y a = F (Quotient.mk _ y) := by
    change pointConjEquiv G (orbitRepresentative G X (Quotient.mk _ y)) y _
      (a (Quotient.mk _ y)) = _
    exact congrArg (fun e => e (a (Quotient.mk _ y)))
      (pointConjEquiv_choice G _ y _ (hp (Quotient.mk _ y)))
  have ho : F o = pointConjEquiv G r y hry (a o) := by
    exact congrArg (fun e => e (a o)) (pointConjEquiv_choice G r y (hp o) hry)
  calc
    connectedPointEvaluation G X hX y a = F (Quotient.mk _ y) := hy
    _ = F o := congrArg F hoy
    _ = pointConjEquiv G r y hry (a o) := ho
    _ = (orbitTopAbelianizationConj G x σ).toAdditive
        (connectedPointEvaluation G X hX x a) := by
      change _ = (orbitTopAbelianizationConj G x σ).toAdditive
        (pointConjEquiv G r x hrx (a o))
      rw [← hmap]
      exact hcomp.symm

/-- On connected finite `G`-sets, the orbitwise push agrees with inclusion
of point stabilizers under the canonical evaluation at a point. -/
theorem connectedPointEvaluation_push {X Y : BSet G}
    (hX : IsConn G X) (hY : IsConn G Y) (f : X ⟶ Y)
    (x : X.carrier) (a : orbitAbelianization G X) :
    connectedPointEvaluation G Y hY (f.1 x) (orbitAbelianizationPush G f a) =
      pointAbelianizationPush G f x (connectedPointEvaluation G X hX x a) := by
  classical
  let o : orbitIndex G X := Quotient.mk _ x
  let p : orbitIndex G Y := Quotient.mk _ (f.1 x)
  let r := orbitRepresentative G X o
  let s := orbitRepresentative G Y p
  have hro : MulAction.orbitRel G X.carrier r x := by
    apply Quotient.exact
    exact Quotient.out_eq o
  have hsp : MulAction.orbitRel G Y.carrier s (f.1 x) := by
    apply Quotient.exact
    exact Quotient.out_eq p
  have hfrs : MulAction.orbitRel G Y.carrier (f.1 r) s :=
    orbitRepresentative_map_related G f o
  have hp : orbitIndexMap G f o = p := rfl
  have hsum : (orbitAbelianizationPush G f a) (orbitIndexMap G f o) =
      orbitComponentPush G f o (a o) := by
    letI := orbitIndex_subsingleton G X hX
    letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
    unfold orbitAbelianizationPush finiteDependentPush
    dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single o]
    · simp
    · intro q _ hq
      have hqo : q = o := Subsingleton.elim q o
      exact (hq hqo).elim
    · simp
  change pointConjEquiv G s (f.1 x) hsp ((orbitAbelianizationPush G f a) p) =
    pointAbelianizationPush G f x (pointConjEquiv G r x hro (a o))
  change pointConjEquiv G s (f.1 x) hsp
    ((orbitAbelianizationPush G f a) (orbitIndexMap G f o)) = _
  rw [hsum]
  change pointConjEquiv G s (f.1 x) hsp
      (pointConjEquiv G (f.1 r) s hfrs (pointAbelianizationPush G f r (a o))) = _
  have hfrx : MulAction.orbitRel G Y.carrier (f.1 r) (f.1 x) := by
    obtain ⟨σ, hσ⟩ := hro
    exact ⟨σ, (f.2 σ x).symm.trans (congrArg f.1 hσ)⟩
  have htrans := DFunLike.congr_fun
    (pointConjEquiv_trans G (f.1 r) s (f.1 x) hfrs hsp hfrx)
    (pointAbelianizationPush G f r (a o))
  rw [show pointConjEquiv G s (f.1 x) hsp
      (pointConjEquiv G (f.1 r) s hfrs (pointAbelianizationPush G f r (a o))) =
      pointConjEquiv G (f.1 r) (f.1 x) hfrx
        (pointAbelianizationPush G f r (a o)) from htrans]
  exact (DFunLike.congr_fun (pointAbelianizationPush_conj G f r x hro hfrx) (a o)).symm

end LeanNTBench.ClassField.Sec6B.IV_6_ex20
