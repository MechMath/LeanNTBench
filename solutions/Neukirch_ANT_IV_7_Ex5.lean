/- @problem
id:          NT-0293
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 7.Ex5
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_7_Ex5.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/303
upstream:
reviewed_by:
defects:
-/
import Mathlib



namespace Sec7

namespace IV_7_ex5

section Cohomology

variable (Γ : Type*) [Group Γ] (M : Type*) [AddCommGroup M] (α : Γ →* AddAut M)

/-- The group `Z¹(Γ, M)` of 1-cocycles (crossed homomorphisms)
`u : Γ → M`, `u(st) = u(s) + s·u(t)`, for the action `α`. -/
def Z1 : AddSubgroup (Γ → M) where
  carrier := {u | ∀ s t : Γ, u (s * t) = u s + α s (u t)}
  zero_mem' := by intro s t; simp
  add_mem' := by
    intro u v hu hv s t
    simp only [Pi.add_apply, hu s t, hv s t, map_add]
    abel
  neg_mem' := by
    intro u hu s t
    simp only [Pi.neg_apply, hu s t, map_neg]
    abel

/-- The group `B¹(Γ, M)` of 1-coboundaries `u(s) = s·m − m`. -/
def B1 : AddSubgroup (Γ → M) where
  carrier := {u | ∃ m : M, ∀ s : Γ, u s = α s m - m}
  zero_mem' := ⟨0, by intro s; simp⟩
  add_mem' := by
    rintro u v ⟨m, hm⟩ ⟨m', hm'⟩
    exact ⟨m + m', by intro s; simp only [Pi.add_apply, hm s, hm' s, map_add]; abel⟩
  neg_mem' := by
    rintro u ⟨m, hm⟩
    exact ⟨-m, by intro s; simp only [Pi.neg_apply, hm s, map_neg]; abel⟩

/-- `H¹(Γ, M) = Z¹(Γ, M) / B¹(Γ, M)`, as a genuine quotient group. -/
abbrev H1 : Type _ := ↥(Z1 Γ M α) ⧸ ((B1 Γ M α).addSubgroupOf (Z1 Γ M α))

end Cohomology

section Induced

variable (G : Type*) [Group G] (g : Subgroup G)
  (A : Type*) [AddCommGroup A] (ρ : ↥g →* AddAut A)

/-- The underlying additive group of the induced `G`-module `Ind_G^g(A)`
(book p. 313): all functions `f : G → A` with `f(xτ) = f(x)^τ` for `τ ∈ g` —
in left-action translation, `f(x·τ) = τ⁻¹ • f(x)`. -/
def IndSub : AddSubgroup (G → A) where
  carrier := {f | ∀ (x : G) (τ : ↥g), f (x * τ) = ρ τ⁻¹ (f x)}
  zero_mem' := by intro x τ; simp
  add_mem' := by
    intro u v hu hv x τ
    simp only [Pi.add_apply, hu x τ, hv x τ, map_add]
  neg_mem' := by
    intro u hu x τ
    simp only [Pi.neg_apply, hu x τ, map_neg]

/-- The action of `σ ∈ G` on `Ind_G^g(A)`: the book's `f^σ(x) = f(σx)`, in
left-action translation `(σ • f)(x) = f(σ⁻¹x)`. -/
noncomputable def indAut (σ : G) : AddAut ↥(IndSub G g A ρ) where
  toFun f := ⟨fun x => f.1 (σ⁻¹ * x), by
    intro x τ
    have h := f.2 (σ⁻¹ * x) τ
    simpa [mul_assoc] using h⟩
  invFun f := ⟨fun x => f.1 (σ * x), by
    intro x τ
    have h := f.2 (σ * x) τ
    simpa [mul_assoc] using h⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    simp
  right_inv f := by
    apply Subtype.ext
    funext x
    simp
  map_add' f h := rfl

/-- The induced `G`-module structure on `Ind_G^g(A)`, as a homomorphism
`G →* AddAut (Ind_G^g(A))`. -/
noncomputable def indAction : G →* AddAut ↥(IndSub G g A ρ) where
  toFun := indAut G g A ρ
  map_one' := by
    apply AddEquiv.ext
    intro f
    apply Subtype.ext
    funext x
    simp [indAut]
  map_mul' σ τ := by
    apply AddEquiv.ext
    intro f
    apply Subtype.ext
    funext x
    simp [indAut, mul_assoc]

end Induced

section ShapiroMaps

variable (G : Type*) [Group G] (g : Subgroup G) [g.Normal]
  (A : Type*) [AddCommGroup A] (ρ : ↥g →* AddAut A)

private def evalOne (u : ↥(Z1 G ↥(IndSub G g A ρ) (indAction G g A ρ))) :
    ↥(Z1 ↥g A ρ) where
  val := fun τ => (u.1 τ.1).1 1
  property := by
    intro s t
    have hu := u.2 s.1 t.1
    have hu1 := congrArg (fun f : ↥(IndSub G g A ρ) => f.1 1) hu
    have hsub := (u.1 t.1).2 1 (s⁻¹)
    have hsub' : (u.1 t.1).1 (s.1⁻¹) = ρ s ((u.1 t.1).1 1) := by
      simpa using hsub
    change (u.1 (s.1 * t.1)).1 1 =
      (u.1 s.1).1 1 + (indAction G g A ρ s.1 (u.1 t.1)).1 1 at hu1
    simpa [indAction, indAut, hsub'] using hu1

noncomputable def qrep (q : G ⧸ g) : G := by
  classical
  exact if q = 1 then 1 else Classical.choose (QuotientGroup.mk'_surjective g q)

lemma qrep_spec (q : G ⧸ g) : QuotientGroup.mk' g (qrep G g q) = q := by
  classical
  by_cases hq : q = 1
  · simp [qrep, hq]
  · rw [qrep, if_neg hq]
    exact Classical.choose_spec (QuotientGroup.mk'_surjective g q)

lemma qrep_one : qrep G g (1 : G ⧸ g) = 1 := by simp [qrep]

noncomputable def sectionFactor (s : G) (q : G ⧸ g) : ↥g := by
  let q' := QuotientGroup.mk' g s⁻¹ * q
  refine ⟨(qrep G g q)⁻¹ * s * qrep G g q', ?_⟩
  apply (QuotientGroup.eq_one_iff _).mp
  have hr := qrep_spec G g q
  have hr' := qrep_spec G g q'
  calc
    QuotientGroup.mk' g ((qrep G g q)⁻¹ * s * qrep G g q') =
        (QuotientGroup.mk' g (qrep G g q))⁻¹ * QuotientGroup.mk' g s *
          QuotientGroup.mk' g (qrep G g q') := by simp [mul_assoc]
    _ = q⁻¹ * (QuotientGroup.mk' g s) * (QuotientGroup.mk' g s⁻¹ * q) := by
      rw [hr, hr']
    _ = 1 := by
      have hinv : QuotientGroup.mk' g s⁻¹ = (QuotientGroup.mk' g s)⁻¹ := by simp
      rw [hinv]
      group

noncomputable def pointFactor (x : G) : ↥g := by
  let q := QuotientGroup.mk' g x
  refine ⟨(qrep G g q)⁻¹ * x, ?_⟩
  apply (QuotientGroup.eq_one_iff _).mp
  change QuotientGroup.mk' g ((qrep G g q)⁻¹ * x) = 1
  rw [map_mul, map_inv, qrep_spec]
  simp [q]

lemma sectionFactor_mul (s t : G) (q : G ⧸ g) :
    sectionFactor G g (s * t) q =
      sectionFactor G g s q * sectionFactor G g t (QuotientGroup.mk' g s⁻¹ * q) := by
  apply Subtype.ext
  change (qrep G g q)⁻¹ * (s * t) *
      qrep G g (QuotientGroup.mk' g (s * t)⁻¹ * q) =
    ((qrep G g q)⁻¹ * s * qrep G g (QuotientGroup.mk' g s⁻¹ * q)) *
      ((qrep G g (QuotientGroup.mk' g s⁻¹ * q))⁻¹ * t *
        qrep G g (QuotientGroup.mk' g t⁻¹ * (QuotientGroup.mk' g s⁻¹ * q)) )
  have hq : QuotientGroup.mk' g (s * t)⁻¹ * q =
      QuotientGroup.mk' g t⁻¹ * (QuotientGroup.mk' g s⁻¹ * q) := by
    simp [map_mul, mul_assoc]
  rw [hq]
  group

lemma sectionFactor_pointFactor (s x : G) :
    sectionFactor G g s (QuotientGroup.mk' g x) * pointFactor G g (s⁻¹ * x) =
      pointFactor G g x := by
  apply Subtype.ext
  have hq : QuotientGroup.mk' g s⁻¹ * QuotientGroup.mk' g x =
      QuotientGroup.mk' g (s⁻¹ * x) := by simp
  change (qrep G g (QuotientGroup.mk' g x))⁻¹ * s *
      qrep G g (QuotientGroup.mk' g s⁻¹ * QuotientGroup.mk' g x) *
        ((qrep G g (QuotientGroup.mk' g s⁻¹ * QuotientGroup.mk' g x))⁻¹ * (s⁻¹ * x)) =
      (qrep G g (QuotientGroup.mk' g x))⁻¹ * x
  rw [hq]
  group

lemma pointFactor_mul (x : G) (τ : ↥g) :
    pointFactor G g (x * τ.1) = pointFactor G g x * τ := by
  apply Subtype.ext
  have hq : QuotientGroup.mk' g (x * τ.1) = QuotientGroup.mk' g x := by
    simp [map_mul, τ.2]
  change (qrep G g (QuotientGroup.mk' g (x * τ.1)))⁻¹ * (x * τ.1) =
      ((qrep G g (QuotientGroup.mk' g x))⁻¹ * x) * τ.1
  rw [hq]
  group

lemma sectionFactor_subgroup (τ : ↥g) :
    sectionFactor G g τ.1 (1 : G ⧸ g) = τ := by
  apply Subtype.ext
  change (qrep G g (1 : G ⧸ g))⁻¹ * τ.1 *
      qrep G g (QuotientGroup.mk' g τ.1⁻¹ * 1) = τ.1
  have hq : QuotientGroup.mk' g τ.1⁻¹ = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    exact g.inv_mem τ.2
  rw [qrep_one, hq]
  simp [qrep_one]

lemma pointFactor_one : pointFactor G g (1 : G) = 1 := by
  apply Subtype.ext
  simp [pointFactor, qrep_one]

lemma pointFactor_spec (x : G) : qrep G g (QuotientGroup.mk' g x) *
    (pointFactor G g x : G) = x := by
  simp [pointFactor]

private lemma cocycle_eval
    (u : ↥(Z1 G ↥(IndSub G g A ρ) (indAction G g A ρ)))
    (a b x : G) :
    (u.1 (a * b)).1 x = (u.1 a).1 x + (u.1 b).1 (a⁻¹ * x) := by
  have h := congrArg (fun f : ↥(IndSub G g A ρ) => f.1 x) (u.2 a b)
  change (u.1 (a * b)).1 x = (u.1 a).1 x +
    ((indAction G g A ρ a) (u.1 b)).1 x at h
  simpa [indAction, indAut] using h

private noncomputable def correctionValue
    (u : ↥(Z1 G ↥(IndSub G g A ρ) (indAction G g A ρ))) :
    ↥(IndSub G g A ρ) := by
  refine ⟨fun x => (Inv.inv (ρ (pointFactor G g x)) : AddAut A)
    ((u.1 (qrep G g (QuotientGroup.mk' g x))).1
      (qrep G g (QuotientGroup.mk' g x))), ?_⟩
  intro x τ
  have hq : QuotientGroup.mk' g (x * τ.1) = QuotientGroup.mk' g x := by
    simp [map_mul, τ.2]
  change (Inv.inv (ρ (pointFactor G g (x * τ.1))) : AddAut A)
      ((u.1 (qrep G g (QuotientGroup.mk' g (x * τ.1)))).1
        (qrep G g (QuotientGroup.mk' g (x * τ.1)))) =
    ρ τ⁻¹ ((Inv.inv (ρ (pointFactor G g x)) : AddAut A)
      ((u.1 (qrep G g (QuotientGroup.mk' g x))).1
        (qrep G g (QuotientGroup.mk' g x))))
  rw [hq, pointFactor_mul G g x τ]
  have hauto : (Inv.inv (ρ (pointFactor G g x * τ)) : AddAut A) =
      ρ τ⁻¹ * (Inv.inv (ρ (pointFactor G g x)) : AddAut A) := by
    calc
      _ = Inv.inv (ρ (pointFactor G g x) * ρ τ) := by rw [map_mul]
      _ = Inv.inv (ρ τ) * Inv.inv (ρ (pointFactor G g x)) := by group
      _ = _ := by rw [map_inv]
  rw [hauto]
  simp [AddAut.mul_apply]


noncomputable def liftOne
    (v : ↥(Z1 ↥g A ρ)) : ↥(Z1 G ↥(IndSub G g A ρ) (indAction G g A ρ)) where
  val := fun s => ⟨fun x => (Inv.inv (ρ (pointFactor G g x)) : AddAut A)
    (v.1 (sectionFactor G g s
    (QuotientGroup.mk' g x))), by
      intro x τ
      have hq : QuotientGroup.mk' g (x * τ.1) = QuotientGroup.mk' g x := by
        simp [map_mul, τ.2]
      change (Inv.inv (ρ (pointFactor G g (x * τ.1))) : AddAut A)
          (v.1 (sectionFactor G g s (QuotientGroup.mk' g (x * τ.1)))) =
        ρ τ⁻¹ ((Inv.inv (ρ (pointFactor G g x)) : AddAut A)
          (v.1 (sectionFactor G g s (QuotientGroup.mk' g x))))
      have hauto : (Inv.inv (ρ (pointFactor G g x * τ)) : AddAut A) =
          ρ τ⁻¹ * (Inv.inv (ρ (pointFactor G g x)) : AddAut A) := by
        calc
          _ = Inv.inv (ρ (pointFactor G g x) * ρ τ) := by rw [map_mul]
          _ = Inv.inv (ρ τ) * Inv.inv (ρ (pointFactor G g x)) := by group
          _ = _ := by rw [map_inv]
      rw [pointFactor_mul G g x τ, hq]
      rw [hauto]
      simp [AddAut.mul_apply]⟩
  property := by
    intro s t
    apply Subtype.ext
    funext x
    let q := QuotientGroup.mk' g x
    let q' := QuotientGroup.mk' g s⁻¹ * q
    let fs := sectionFactor G g s q
    let ft := sectionFactor G g t q'
    let hx := pointFactor G g x
    let hy := pointFactor G g (s⁻¹ * x)
    have hfac := sectionFactor_mul G g s t q
    have hpt := sectionFactor_pointFactor G g s x
    have hpt' : fs * hy = hx := by simpa [fs, hy, hx, q] using hpt
    have hgroup : hx⁻¹ * fs = hy⁻¹ := by
      calc
        hx⁻¹ * fs = (fs * hy)⁻¹ * fs := by rw [hpt']
        _ = hy⁻¹ := by group
    have hauto : (Inv.inv (ρ hx) : AddAut A) * ρ fs =
        (Inv.inv (ρ hy) : AddAut A) := by
      have h := congrArg ρ hgroup
      simp only [map_mul, map_inv] at h
      exact h
    have hv := v.2 fs ft
    have hv' := congrArg (Inv.inv (ρ hx) : AddAut A) hv
    rw [map_add, ← AddAut.mul_apply, hauto] at hv'
    change (Inv.inv (ρ hx) : AddAut A) (v.1 (sectionFactor G g (s * t) q)) =
      (Inv.inv (ρ hx) : AddAut A) (v.1 fs) +
        (Inv.inv (ρ hy) : AddAut A) (v.1 ft)
    rw [hfac]
    simpa [fs, ft, hx, hy, q, q'] using hv'

private def evalOneHom :
    ↥(Z1 G ↥(IndSub G g A ρ) (indAction G g A ρ)) →+ ↥(Z1 ↥g A ρ) where
  toFun := evalOne G g A ρ
  map_zero' := by
    ext τ
    rfl
  map_add' u v := by
    ext τ
    rfl

private noncomputable def liftOneHom :
    ↥(Z1 ↥g A ρ) →+ ↥(Z1 G ↥(IndSub G g A ρ) (indAction G g A ρ)) where
  toFun := liftOne G g A ρ
  map_zero' := by
    apply Subtype.ext
    funext s
    apply Subtype.ext
    funext x
    simp [liftOne]
  map_add' u v := by
    apply Subtype.ext
    funext s
    apply Subtype.ext
    funext x
    simp [liftOne, map_add]

private noncomputable def sectionValue (m : A) : ↥(IndSub G g A ρ) := by
  refine ⟨fun x => (Inv.inv (ρ (pointFactor G g x)) : AddAut A) m, ?_⟩
  intro x τ
  have hq : QuotientGroup.mk' g (x * τ.1) = QuotientGroup.mk' g x := by
    simp [map_mul, τ.2]
  change (Inv.inv (ρ (pointFactor G g (x * τ.1))) : AddAut A) m =
    ρ τ⁻¹ ((Inv.inv (ρ (pointFactor G g x)) : AddAut A) m)
  have hauto : (Inv.inv (ρ (pointFactor G g x * τ)) : AddAut A) =
      ρ τ⁻¹ * (Inv.inv (ρ (pointFactor G g x)) : AddAut A) := by
    calc
      _ = Inv.inv (ρ (pointFactor G g x) * ρ τ) := by rw [map_mul]
      _ = Inv.inv (ρ τ) * Inv.inv (ρ (pointFactor G g x)) := by group
      _ = _ := by rw [map_inv]
  rw [pointFactor_mul G g x τ, hauto]
  simp [AddAut.mul_apply]

private lemma evalOne_preservesB1 (u : ↥(Z1 G ↥(IndSub G g A ρ) (indAction G g A ρ)))
    (hu : u ∈ (B1 G ↥(IndSub G g A ρ) (indAction G g A ρ)).addSubgroupOf
      (Z1 G ↥(IndSub G g A ρ) (indAction G g A ρ))) :
    evalOneHom G g A ρ u ∈ (B1 ↥g A ρ).addSubgroupOf (Z1 ↥g A ρ) := by
  change u.1 ∈ B1 G ↥(IndSub G g A ρ) (indAction G g A ρ) at hu
  rcases hu with ⟨F, hF⟩
  change (evalOne G g A ρ u).1 ∈ B1 ↥g A ρ
  refine ⟨F.1 1, ?_⟩
  intro τ
  have hboundary := hF τ.1
  have hval := congrArg (fun f : ↥(IndSub G g A ρ) => f.1 1) hboundary
  have hind := F.2 1 τ⁻¹
  have hind' : F.1 (τ.1⁻¹) = ρ τ (F.1 1) := by simpa using hind
  change (u.1 τ.1).1 1 = ρ τ (F.1 1) - F.1 1
  rw [show (u.1 τ).1 1 = ((indAction G g A ρ) τ.1 F).1 1 - F.1 1 from
    congrArg (fun f : ↥(IndSub G g A ρ) => f.1 1) hboundary]
  simp [indAction, indAut, hind']

private lemma liftOne_preservesB1 (v : ↥(Z1 ↥g A ρ))
    (hv : v ∈ (B1 ↥g A ρ).addSubgroupOf (Z1 ↥g A ρ)) :
    liftOneHom G g A ρ v ∈
      (B1 G ↥(IndSub G g A ρ) (indAction G g A ρ)).addSubgroupOf
        (Z1 G ↥(IndSub G g A ρ) (indAction G g A ρ)) := by
  change v.1 ∈ B1 ↥g A ρ at hv
  rcases hv with ⟨m, hm⟩
  change (liftOne G g A ρ v).1 ∈ B1 G ↥(IndSub G g A ρ) (indAction G g A ρ)
  refine ⟨sectionValue G g A ρ m, ?_⟩
  intro s
  apply Subtype.ext
  funext x
  let q := QuotientGroup.mk' g x
  let fs := sectionFactor G g s q
  let hx := pointFactor G g x
  let hy := pointFactor G g (s⁻¹ * x)
  have hpt := sectionFactor_pointFactor G g s x
  have hgroup : hx⁻¹ * fs = hy⁻¹ := by
    have hpt' : fs * hy = hx := by simpa [fs, hy, hx, q] using hpt
    calc
      hx⁻¹ * fs = (fs * hy)⁻¹ * fs := by rw [hpt']
      _ = hy⁻¹ := by group
  have hauto : (Inv.inv (ρ hx) : AddAut A) * ρ fs =
      (Inv.inv (ρ hy) : AddAut A) := by
    have h := congrArg ρ hgroup
    simp only [map_mul, map_inv] at h
    exact h
  have hval := hm fs
  change (Inv.inv (ρ hx) : AddAut A) (v.1 fs) =
      (indAction G g A ρ s (sectionValue G g A ρ m)).1 x -
        (sectionValue G g A ρ m).1 x
  rw [hval]
  rw [map_sub]
  change ((Inv.inv (ρ hx) : AddAut A) * ρ fs) m -
      (Inv.inv (ρ hx) : AddAut A) m = _
  rw [hauto]
  simp [indAction, indAut, sectionValue, fs, hx, hy, q, AddAut.mul_apply]

private lemma eval_liftOne (v : ↥(Z1 ↥g A ρ)) :
    evalOne G g A ρ (liftOne G g A ρ v) = v := by
  apply Subtype.ext
  funext τ
  simp only [evalOne, liftOne, pointFactor_one, sectionFactor_subgroup, map_one,
    inv_one, AddAut.one_apply]

private lemma lift_eval_diff_boundary
    (u : ↥(Z1 G ↥(IndSub G g A ρ) (indAction G g A ρ))) :
    ∃ F : ↥(IndSub G g A ρ), ∀ s : G,
      (liftOne G g A ρ (evalOne G g A ρ u)).1 s =
        u.1 s + ((indAction G g A ρ s) F - F) := by
  refine ⟨correctionValue G g A ρ u, ?_⟩
  intro s
  apply Subtype.ext
  funext x
  let q := QuotientGroup.mk' g x
  let r := qrep G g q
  let q' := QuotientGroup.mk' g (s⁻¹ * x)
  let r' := qrep G g q'
  let hx := pointFactor G g x
  let hy := pointFactor G g (s⁻¹ * x)
  let fs := sectionFactor G g s q
  have hfac : (fs : G) = r⁻¹ * (s * r') := by
    simp [fs, sectionFactor, q, r, q', r', map_mul, mul_assoc]
  have hrx : r * hx = x := by simpa [r, hx, q] using pointFactor_spec G g x
  have hry : r' * hy = s⁻¹ * x := by
    simpa [r', hy, q'] using pointFactor_spec G g (s⁻¹ * x)
  have hratio : r' * (hy * hx⁻¹) = s⁻¹ * r := by
    calc
      r' * (hy * hx⁻¹) = (r' * hy) * hx⁻¹ := by group
      _ = (s⁻¹ * x) * hx⁻¹ := by rw [hry]
      _ = s⁻¹ * r := by rw [← hrx]; simp [mul_assoc]
  have hunit (y : G) : (u.1 1).1 y = 0 := by
    have h := cocycle_eval G g A ρ u 1 1 y
    have hc : (u.1 1).1 y + 0 = (u.1 1).1 y + (u.1 1).1 y := by
      simpa using h
    have hz := add_left_cancel hc
    simpa using hz.symm
  have hsum : (u.1 (r⁻¹)).1 1 + (u.1 r).1 r = 0 := by
    have h := cocycle_eval G g A ρ u r⁻¹ r 1
    have hh : r⁻¹ * r = (1 : G) := inv_mul_cancel r
    simp only [hh, inv_inv] at h
    rw [hunit 1] at h
    simpa using h.symm
  have hinv : (u.1 (r⁻¹)).1 1 = -((u.1 r).1 r) :=
    eq_neg_of_add_eq_zero_left hsum
  have hfirst : (u.1 (r⁻¹ * (s * r'))).1 1 =
      (u.1 (r⁻¹)).1 1 + (u.1 (s * r')).1 r := by
    simpa using cocycle_eval G g A ρ u r⁻¹ (s * r') 1
  have hexpand : (u.1 fs).1 1 =
      -((u.1 r).1 r) + (u.1 s).1 r + (u.1 r').1 (s⁻¹ * r) := by
    calc
      (u.1 fs).1 1 = (u.1 (r⁻¹ * (s * r'))).1 1 := by rw [hfac]
      _ = (u.1 (r⁻¹)).1 1 + (u.1 (s * r')).1 r := hfirst
      _ = -((u.1 r).1 r) + (u.1 s).1 r + (u.1 r').1 (s⁻¹ * r) := by
        rw [hinv, cocycle_eval G g A ρ u s r' r]
        abel
  have hux := (u.1 s).2 r hx
  change (u.1 s).1 (r * hx) = ρ hx⁻¹ ((u.1 s).1 r) at hux
  rw [hrx] at hux
  have hux' : (Inv.inv (ρ hx) : AddAut A) ((u.1 s).1 r) = (u.1 s).1 x := by
    simpa [map_inv] using hux.symm
  have hthird : (Inv.inv (ρ hx) : AddAut A) ((u.1 r').1 (s⁻¹ * r)) =
      (Inv.inv (ρ hy) : AddAut A) ((u.1 r').1 r') := by
    have hr := (u.1 r').2 r' (hy * hx⁻¹)
    change (u.1 r').1 (r' * (hy * hx⁻¹)) =
      ρ (hy * hx⁻¹)⁻¹ ((u.1 r').1 r') at hr
    rw [hratio] at hr
    have hauto : (Inv.inv (ρ hx) : AddAut A) * ρ (hy * hx⁻¹)⁻¹ =
        (Inv.inv (ρ hy) : AddAut A) := by
      calc
        _ = ρ (hx⁻¹) * ρ ((hy * hx⁻¹)⁻¹) := by rw [← map_inv]
        _ = ρ (hx⁻¹ * (hy * hx⁻¹)⁻¹) := by rw [← map_mul]
        _ = ρ (hy⁻¹) := by congr 1 <;> group
        _ = _ := by rw [map_inv]
    have hc := congrArg (Inv.inv (ρ hx) : AddAut A) hr
    rw [← AddAut.mul_apply, hauto] at hc
    exact hc
  change (Inv.inv (ρ hx) : AddAut A) ((u.1 fs).1 1) =
      (u.1 s).1 x +
        ((indAction G g A ρ s (correctionValue G g A ρ u)).1 x -
          (correctionValue G g A ρ u).1 x)
  rw [hexpand, map_add, map_add, map_neg, hux', hthird]
  simp [indAction, indAut, correctionValue, r, r', q, q', hx, hy,
    AddAut.mul_apply]
  abel


private noncomputable def shapiroForward :
    H1 G ↥(IndSub G g A ρ) (indAction G g A ρ) →+ H1 ↥g A ρ :=
  QuotientAddGroup.map
    ((B1 G ↥(IndSub G g A ρ) (indAction G g A ρ)).addSubgroupOf
      (Z1 G ↥(IndSub G g A ρ) (indAction G g A ρ)))
    ((B1 ↥g A ρ).addSubgroupOf (Z1 ↥g A ρ))
    (evalOneHom G g A ρ)
    (by
      intro u hu
      exact evalOne_preservesB1 G g A ρ u hu)

private noncomputable def shapiroBackward :
    H1 ↥g A ρ →+ H1 G ↥(IndSub G g A ρ) (indAction G g A ρ) :=
  QuotientAddGroup.map
    ((B1 ↥g A ρ).addSubgroupOf (Z1 ↥g A ρ))
    ((B1 G ↥(IndSub G g A ρ) (indAction G g A ρ)).addSubgroupOf
      (Z1 G ↥(IndSub G g A ρ) (indAction G g A ρ)))
    (liftOneHom G g A ρ)
    (by
      intro v hv
      exact liftOne_preservesB1 G g A ρ v hv)

private lemma lift_eval_memB1
    (u : ↥(Z1 G ↥(IndSub G g A ρ) (indAction G g A ρ))) :
    ((liftOneHom G g A ρ (evalOneHom G g A ρ u) - u).1) ∈
      B1 G ↥(IndSub G g A ρ) (indAction G g A ρ) := by
  obtain ⟨F, hF⟩ := lift_eval_diff_boundary G g A ρ u
  change ((liftOneHom G g A ρ (evalOneHom G g A ρ u) - u).1) ∈
    B1 G ↥(IndSub G g A ρ) (indAction G g A ρ)
  refine ⟨F, ?_⟩
  intro s
  have hs := hF s
  change (liftOne G g A ρ (evalOne G g A ρ u)).1 s - u.1 s =
      (indAction G g A ρ s F - F) 
  rw [hs]
  abel

private lemma eval_liftOneHom (v : ↥(Z1 ↥g A ρ)) :
    evalOneHom G g A ρ (liftOneHom G g A ρ v) = v := by
  exact eval_liftOne G g A ρ v

private lemma shapiroForwardBackward (v : H1 ↥g A ρ) :
    shapiroForward G g A ρ (shapiroBackward G g A ρ v) = v := by
  refine QuotientAddGroup.induction_on v ?_
  intro z
  change QuotientAddGroup.mk
    (evalOneHom G g A ρ (liftOneHom G g A ρ z)) = QuotientAddGroup.mk z
  rw [eval_liftOneHom G g A ρ z]

private lemma shapiroBackwardForward (u :
    H1 G ↥(IndSub G g A ρ) (indAction G g A ρ)) :
    shapiroBackward G g A ρ (shapiroForward G g A ρ u) = u := by
  refine QuotientAddGroup.induction_on u ?_
  intro z
  change QuotientAddGroup.mk
    (liftOneHom G g A ρ (evalOneHom G g A ρ z)) = QuotientAddGroup.mk z
  rw [QuotientAddGroup.eq]
  have hz := lift_eval_memB1 G g A ρ z
  have hmem : -(liftOneHom G g A ρ (evalOneHom G g A ρ z) - z) ∈
      (B1 G ↥(IndSub G g A ρ) (indAction G g A ρ)).addSubgroupOf
        (Z1 G ↥(IndSub G g A ρ) (indAction G g A ρ)) := by
    change ((liftOneHom G g A ρ (evalOneHom G g A ρ z) - z).1) ∈
      B1 G ↥(IndSub G g A ρ) (indAction G g A ρ) at hz
    have hz' : (liftOneHom G g A ρ (evalOneHom G g A ρ z) - z) ∈
        (B1 G ↥(IndSub G g A ρ) (indAction G g A ρ)).addSubgroupOf
          (Z1 G ↥(IndSub G g A ρ) (indAction G g A ρ)) := hz
    have hneg := ((B1 G ↥(IndSub G g A ρ) (indAction G g A ρ)).addSubgroupOf
      (Z1 G ↥(IndSub G g A ρ) (indAction G g A ρ))).neg_mem hz'
    exact hneg
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hmem

end ShapiroMaps

/-- **IV.§7, Exercise 5** (p. 315). "If `G` is a group, `g` a normal subgroup
and `A` a `g`-module, then `H¹(G, Ind_G^g(A)) ≅ H¹(g, A)`."

The `g`-module structure on `A` is the homomorphism `ρ : g →* AddAut A`;
`Ind_G^g(A)` carries the `G`-action `indAction` defined above (the book's
`f^σ(x) = f(σx)`, translated to left actions). The asserted isomorphism is
induced by restriction to `g` followed by evaluation at `1 ∈ G`
(Shapiro's lemma in degree 1). -/
theorem statement (G : Type*) [Group G] (g : Subgroup G) [g.Normal]
    (A : Type*) [AddCommGroup A] (ρ : ↥g →* AddAut A) :
    Nonempty (H1 G ↥(IndSub G g A ρ) (indAction G g A ρ) ≃+ H1 ↥g A ρ) := by
  let f := shapiroForward G g A ρ
  let h := shapiroBackward G g A ρ
  have hleft : ∀ x, h (f x) = x := by
    intro x
    exact shapiroBackwardForward G g A ρ x
  have hright : ∀ y, f (h y) = y := by
    intro y
    exact shapiroForwardBackward G g A ρ y
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      calc
        x = h (f x) := (hleft x).symm
        _ = h (f y) := congrArg h hxy
        _ = y := hleft y
    · intro y
      exact ⟨h y, hright y⟩
  exact ⟨AddEquiv.ofBijective f hbij⟩

end IV_7_ex5

end Sec7
