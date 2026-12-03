/- @problem
id:          NT-0284
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 3.Ex4
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_3_Ex4.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/294
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_3_Ex4




namespace Sec3

namespace IV_3_ex4

variable (G : Type*) [Group G] [TopologicalSpace G]
variable (A : Type*) [CommGroup A] [MulDistribMulAction G A]

/-- `Z¹(G,A)`: the group of *continuous* 1-cocycles — all maps `f : G → A` that are
continuous with respect to the discrete topology on `A` (i.e. locally constant) and
satisfy the cocycle condition, in left notation `f(στ) = f(σ) · σ(f(τ))` (the book's
`f(στ) = f(σ)^τ f(τ)` for right modules, p. 284). -/
def Z1 : Subgroup (G → A) where
  carrier := {f | IsLocallyConstant f ∧ ∀ σ τ : G, f (σ * τ) = f σ * σ • f τ}
  one_mem' := ⟨IsLocallyConstant.const 1, fun σ τ => by simp⟩
  mul_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨hf.mul hg, fun σ τ => ?_⟩
    rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, hf' σ τ, hg' σ τ, smul_mul']
    exact mul_mul_mul_comm _ _ _ _
  inv_mem' := by
    rintro f ⟨hf, hf'⟩
    refine ⟨hf.inv, fun σ τ => ?_⟩
    rw [Pi.inv_apply, Pi.inv_apply, Pi.inv_apply, hf' σ τ, mul_inv, smul_inv']

/-- `B¹(G,A)`: the group of 1-coboundaries `f_a(σ) = σ(a)/a` (the book's
`f_a(σ) = a^{σ-1}`, p. 284), `a ∈ A`. -/
def B1 : Subgroup (G → A) where
  carrier := {f | ∃ a : A, ∀ σ : G, f σ = σ • a / a}
  one_mem' := ⟨1, fun σ => by simp⟩
  mul_mem' := by
    rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a * b, fun σ => by
      rw [Pi.mul_apply, ha σ, hb σ, div_mul_div_comm, smul_mul']⟩
  inv_mem' := by
    rintro f ⟨a, ha⟩
    refine ⟨a⁻¹, fun σ => ?_⟩
    simp only [Pi.inv_apply, ha σ, smul_inv', div_eq_mul_inv, mul_inv, inv_inv,
      mul_comm]

/-- `H¹(G,A) = Z¹(G,A)/B¹(G,A)` (for a continuous module, `B¹ ⊆ Z¹`; we quotient by
`B¹ ∩ Z¹ = B1.subgroupOf Z1`, which is the same subgroup under the continuity
hypothesis on the module). -/
abbrev H1 : Type _ := Z1 G A ⧸ (B1 G A).subgroupOf (Z1 G A)

variable (N : Subgroup G)

/-- `Z¹(G/g, A^g)` for `g = N`, encoded on representatives: the group of maps
`f : G/N → A` that are continuous (locally constant for the quotient topology),
take values in the fixed module `A^N`, and satisfy the cocycle identity
`f(σ̄τ̄) = f(σ̄) · σ(f(τ̄))` on representatives.  Since the induced `G/N`-action on
`A^N` is `σ̄ • a = σ • a`, this subgroup is canonically `Z¹(G/N, A^N)`; this
encoding avoids transporting the module structure to `G/N` (no choice is involved:
membership pins the honest data). -/
def Z1bar : Subgroup (G ⧸ N → A) where
  carrier := {f | IsLocallyConstant f ∧
    (∀ (q : G ⧸ N) (x : G), x ∈ N → x • f q = f q) ∧
    ∀ σ τ : G, f (QuotientGroup.mk (σ * τ)) =
      f (QuotientGroup.mk σ) * σ • f (QuotientGroup.mk τ)}
  one_mem' := ⟨IsLocallyConstant.const 1, fun q x _ => by simp, fun σ τ => by simp⟩
  mul_mem' := by
    rintro f g ⟨hf, hffix, hf'⟩ ⟨hg, hgfix, hg'⟩
    refine ⟨hf.mul hg, fun q x hx => ?_, fun σ τ => ?_⟩
    · rw [Pi.mul_apply, smul_mul', hffix q x hx, hgfix q x hx]
    · rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, hf' σ τ, hg' σ τ, smul_mul']
      exact mul_mul_mul_comm _ _ _ _
  inv_mem' := by
    rintro f ⟨hf, hffix, hf'⟩
    refine ⟨hf.inv, fun q x hx => ?_, fun σ τ => ?_⟩
    · rw [Pi.inv_apply, smul_inv', hffix q x hx]
    · rw [Pi.inv_apply, Pi.inv_apply, Pi.inv_apply, hf' σ τ, mul_inv, smul_inv']

/-- `B¹(G/g, A^g)` for `g = N`, on representatives: coboundaries `σ̄ ↦ σ(a)/a` of
elements `a ∈ A^N`. -/
def B1bar : Subgroup (G ⧸ N → A) where
  carrier := {f | ∃ a : A, (∀ x : G, x ∈ N → x • a = a) ∧
    ∀ σ : G, f (QuotientGroup.mk σ) = σ • a / a}
  one_mem' := ⟨1, fun x _ => by simp, fun σ => by simp⟩
  mul_mem' := by
    rintro f g ⟨a, hafix, ha⟩ ⟨b, hbfix, hb⟩
    refine ⟨a * b, fun x hx => ?_, fun σ => ?_⟩
    · rw [smul_mul', hafix x hx, hbfix x hx]
    · rw [Pi.mul_apply, ha σ, hb σ, div_mul_div_comm, smul_mul']
  inv_mem' := by
    rintro f ⟨a, hafix, ha⟩
    refine ⟨a⁻¹, fun x hx => ?_, fun σ => ?_⟩
    · rw [smul_inv', hafix x hx]
    · simp only [Pi.inv_apply, ha σ, smul_inv', div_eq_mul_inv, mul_inv, inv_inv,
        mul_comm]

/-- `H¹(G/g, A^g)` for `g = N`, in the representative encoding. -/
abbrev H1bar : Type _ := Z1bar G A N ⧸ (B1bar G A N).subgroupOf (Z1bar G A N)

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G]

private lemma coboundary_local (hA : ∀ a : A, IsOpen {σ : G | σ • a = a})
    (a : A) : IsLocallyConstant (fun σ : G => σ • a / a) := by
  letI : TopologicalSpace A := ⊥
  haveI : DiscreteTopology A := ⟨rfl⟩
  haveI : ContinuousSMul G A := continuousSMul_iff_stabilizer_isOpen.mpr hA
  apply (IsLocallyConstant.iff_continuous _).mpr
  fun_prop

private def coboundaryZ1 (hA : ∀ a : A, IsOpen {σ : G | σ • a = a})
    (a : A) : Z1 G A := ⟨fun σ => σ • a / a, by
  refine ⟨coboundary_local G A hA a, fun σ τ => ?_⟩
  change (σ * τ) • a / a = (σ • a / a) * σ • (τ • a / a)
  rw [mul_smul]
  simp only [smul_mul', smul_inv', div_eq_mul_inv]
  simp [mul_left_comm, mul_assoc]
⟩

def inflateZ1 : Z1bar G A N →* Z1 G A where
  toFun f := ⟨(f : G ⧸ N → A) ∘ QuotientGroup.mk, by
    rcases f.2 with ⟨hf, hfix, hcoc⟩
    refine ⟨hf.comp_continuous ?_, fun σ τ => ?_⟩
    · exact QuotientGroup.continuous_mk
    · exact hcoc σ τ⟩
  map_one' := by ext σ; rfl
  map_mul' f g := by ext σ; rfl

def restrictZ1 : Z1 G A →* Z1 ↥N A where
  toFun f := ⟨fun x => (f : G → A) x, by
    rcases f.2 with ⟨hf, hcoc⟩
    refine ⟨hf.comp_continuous continuous_subtype_val, fun σ τ => ?_⟩
    exact hcoc σ τ⟩
  map_one' := by ext σ; rfl
  map_mul' f g := by ext σ; rfl

private lemma inflate_coboundary (f : Z1bar G A N)
    (hf : f ∈ (B1bar G A N).subgroupOf (Z1bar G A N)) :
    inflateZ1 G A N f ∈ (B1 G A).subgroupOf (Z1 G A) := by
  rcases hf with ⟨a, _, ha⟩
  exact ⟨a, fun σ => ha σ⟩

private lemma restrict_coboundary (f : Z1 G A)
    (hf : f ∈ (B1 G A).subgroupOf (Z1 G A)) :
    restrictZ1 G A N f ∈ (B1 ↥N A).subgroupOf (Z1 ↥N A) := by
  rcases hf with ⟨a, ha⟩
  exact ⟨a, fun σ => ha σ⟩

def inflateH1 : H1bar G A N →* H1 G A :=
  QuotientGroup.lift ((B1bar G A N).subgroupOf (Z1bar G A N))
    ((QuotientGroup.mk' ((B1 G A).subgroupOf (Z1 G A))).comp
      (inflateZ1 G A N))
    (by intro f hf; exact (QuotientGroup.eq_one_iff _).mpr (inflate_coboundary G A N f hf))

def restrictH1 : H1 G A →* H1 ↥N A :=
  QuotientGroup.lift ((B1 G A).subgroupOf (Z1 G A))
    ((QuotientGroup.mk' ((B1 ↥N A).subgroupOf (Z1 ↥N A))).comp
      (restrictZ1 G A N))
    (by intro f hf; exact (QuotientGroup.eq_one_iff _).mpr (restrict_coboundary G A N f hf))


private def descendFun (f : Z1 G A) (hf : ∀ x : ↥N, (f : G → A) x = 1) :
    G ⧸ N → A :=
  fun q => Quotient.liftOn q (f : G → A) (by
    intro a b hab
    have hN : a⁻¹ * b ∈ N := by simpa only [QuotientGroup.leftRel_apply] using hab
    have hb : b = a * (a⁻¹ * b) := by group
    rw [hb, f.2.2, hf ⟨a⁻¹ * b, hN⟩]
    simp)

private def descendZ1 [N.Normal] (f : Z1 G A) (hf : ∀ x : ↥N, (f : G → A) x = 1) :
    Z1bar G A N := ⟨descendFun G A N f hf, by
  have heval (σ : G) : descendFun G A N f hf (QuotientGroup.mk σ) = (f : G → A) σ := rfl
  refine ⟨?_, ?_, ?_⟩
  · letI : TopologicalSpace A := ⊥
    haveI : DiscreteTopology A := ⟨rfl⟩
    apply (IsLocallyConstant.iff_continuous _).mpr
    apply QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp
    exact (IsLocallyConstant.iff_continuous _).mp f.2.1
  · intro q x hx
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
    have h := f.2.2 x σ
    rw [hf ⟨x,hx⟩, one_mul] at h
    have hq : (QuotientGroup.mk (x * σ) : G ⧸ N) = QuotientGroup.mk σ := by
      calc
        (QuotientGroup.mk (x * σ) : G ⧸ N) = QuotientGroup.mk x * QuotientGroup.mk σ := rfl
        _ = 1 * QuotientGroup.mk σ := by rw [(QuotientGroup.eq_one_iff x).mpr hx]
        _ = QuotientGroup.mk σ := one_mul _
    have hh := congrArg (descendFun G A N f hf) hq
    rw [heval, heval] at hh
    rw [heval]
    exact h.symm.trans hh
  · intro σ τ
    exact f.2.2 σ τ
⟩

private lemma bar_one [N.Normal] (f : Z1bar G A N) :
    (f : G ⧸ N → A) (QuotientGroup.mk (1 : G)) = 1 := by
  have h := f.2.2.2 1 1
  simp only [one_mul, one_smul] at h
  exact (mul_right_cancel ((one_mul _).trans h)).symm

private lemma bar_on_N [N.Normal] (f : Z1bar G A N) (x : ↥N) :
    (f : G ⧸ N → A) (QuotientGroup.mk (x : G)) = 1 := by
  rw [(QuotientGroup.eq_one_iff (x : G)).mpr x.2]
  exact bar_one G A N f

private lemma inflateH1_ker [N.Normal] (f : Z1bar G A N)
    (hf : inflateH1 G A N (QuotientGroup.mk f) = 1) :
    (QuotientGroup.mk f : H1bar G A N) = 1 := by
  have hb : inflateZ1 G A N f ∈ (B1 G A).subgroupOf (Z1 G A) := by
    apply (QuotientGroup.eq_one_iff _).mp
    exact hf
  rcases hb with ⟨a, ha⟩
  apply (QuotientGroup.eq_one_iff _).mpr
  change f ∈ (B1bar G A N).subgroupOf (Z1bar G A N)
  refine ⟨a, ?_, ?_⟩
  · intro x hx
    have h := ha x
    have h1 := bar_on_N G A N f ⟨x, hx⟩
    -- `x • a / a = 1` forces `x • a = a`.
    exact eq_of_div_eq_one (h.symm.trans h1)
  · intro σ
    exact ha σ

private lemma inflateH1_injective [N.Normal] :
    Function.Injective (inflateH1 G A N) := by
  apply (MonoidHom.ker_eq_bot_iff (inflateH1 G A N)).mp
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro y hy
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective y
  exact inflateH1_ker G A N f hy

private lemma restrict_inflate_one [N.Normal] (f : Z1bar G A N) :
    restrictH1 G A N (inflateH1 G A N (QuotientGroup.mk f)) = 1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  change restrictZ1 G A N (inflateZ1 G A N f) ∈
    (B1 ↥N A).subgroupOf (Z1 ↥N A)
  refine ⟨1, fun x => ?_⟩
  simpa using bar_on_N G A N f x

private lemma kernel_in_inflation [N.Normal]
    (hA : ∀ a : A, IsOpen {σ : G | σ • a = a})
    (f : Z1 G A)
    (hf : restrictH1 G A N (QuotientGroup.mk f) = 1) :
    ∃ y : H1bar G A N, inflateH1 G A N y = QuotientGroup.mk f := by
  have hb : restrictZ1 G A N f ∈ (B1 ↥N A).subgroupOf (Z1 ↥N A) := by
    apply (QuotientGroup.eq_one_iff _).mp
    exact hf
  rcases hb with ⟨a, ha⟩
  let b : Z1 G A := coboundaryZ1 G A hA a
  let c : Z1 G A := f * b⁻¹
  have hc : ∀ x : ↥N, (c : G → A) x = 1 := by
    intro x
    change (f : G → A) x * ((b : G → A) x)⁻¹ = 1
    have hx : (f : G → A) x = (x : G) • a / a := ha x
    rw [hx]
    simp [b, coboundaryZ1]
  refine ⟨QuotientGroup.mk (descendZ1 G A N c hc), ?_⟩
  have hbc : (QuotientGroup.mk b : H1 G A) = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨a, fun σ => rfl⟩
  have hcf : (QuotientGroup.mk c : H1 G A) = QuotientGroup.mk f := by
    change (QuotientGroup.mk (f * b⁻¹) : H1 G A) = QuotientGroup.mk f
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hbc]
    simp
  change (QuotientGroup.mk (inflateZ1 G A N (descendZ1 G A N c hc)) : H1 G A) = _
  have hci : inflateZ1 G A N (descendZ1 G A N c hc) = c := by
    ext σ
    rfl
  rw [hci]
  exact hcf

/-- **Neukirch IV.§3, Exercise 4** (p. 284).
"Let `G` be a profinite group and `A` a continuous `G`-module.  Put
`H¹(G,A) = Z¹(G,A)/B¹(G,A)`, where `Z¹(G,A)` consists of all continuous maps
`f : G → A` (with respect to the discrete topology on `A`) such that
`f(στ) = f(σ)^τ f(τ)`, and `B¹(G,A)` consists of all functions of the form
`f_a(σ) = a^{σ-1}`, `a ∈ A`.  Show that if `g` is a closed normal subgroup of `G`,
then one has an exact sequence
`1 → H¹(G/g, A^g) → H¹(G,A) → H¹(g,A)`."

Encoding: the two arrows are the *inflation* (composition with `G → G/g`) and the
*restriction* (restriction of cocycles to `g`); they are quantified existentially
and pinned by their values on representatives (first two clauses), and exactness of
`1 → · → · → ·` is the injectivity of the inflation together with
`ker(res) = im(inf)` (last two clauses).  The closed subgroup `g = N` carries the
subspace topology, and `G/N` the quotient topology.  Continuity of the module is
the open-stabilizer hypothesis `hA` (condition (iv), p. 276). -/
theorem statement [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (hA : ∀ a : A, IsOpen {σ : G | σ • a = a})
    (hN_normal : N.Normal) (hN_closed : IsClosed (N : Set G)) :
    ∃ (inf : H1bar G A N →* H1 G A) (res : H1 G A →* H1 ↥N A),
      -- `inf` is inflation: on representatives it is composition with `G → G/N`
      (∀ (fb : Z1bar G A N) (F : Z1 G A),
        (∀ σ : G, (F : G → A) σ = (fb : G ⧸ N → A) (QuotientGroup.mk σ)) →
        inf (QuotientGroup.mk fb) = QuotientGroup.mk F) ∧
      -- `res` is restriction: on representatives it is restriction to `N`
      (∀ (F : Z1 G A) (r : Z1 ↥N A),
        (∀ x : ↥N, (r : ↥N → A) x = (F : G → A) ↑x) →
        res (QuotientGroup.mk F) = QuotientGroup.mk r) ∧
      -- exactness at `H¹(G/N, A^N)`:
      Function.Injective inf ∧
      -- exactness at `H¹(G, A)`:
      (∀ x : H1 G A, res x = 1 ↔ ∃ y, inf y = x) := by
  letI : N.Normal := hN_normal
  refine ⟨inflateH1 G A N, restrictH1 G A N, ?_, ?_,
    inflateH1_injective G A N, ?_⟩
  · intro fb F hF
    change (QuotientGroup.mk (inflateZ1 G A N fb) : H1 G A) = QuotientGroup.mk F
    congr 1
    ext σ
    exact (hF σ).symm
  · intro F r hr
    change (QuotientGroup.mk (restrictZ1 G A N F) : H1 ↥N A) = QuotientGroup.mk r
    congr 1
    ext x
    exact (hr x).symm
  · intro x
    constructor
    · obtain ⟨F, rfl⟩ := QuotientGroup.mk_surjective x
      exact kernel_in_inflation G A N hA F
    · rintro ⟨y, rfl⟩
      obtain ⟨fb, rfl⟩ := QuotientGroup.mk_surjective y
      exact restrict_inflate_one G A N fb


end IV_3_ex4

end Sec3

end Neukirch_ANT_IV_3_Ex4
