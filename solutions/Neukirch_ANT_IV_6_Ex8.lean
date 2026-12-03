/- @problem
id:          NT-0321
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex8
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_IV_6_Ex8.lean
status:      staging
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/331
upstream:
reviewed_by:
defects:
-/
import Mathlib


namespace Sec6A

open scoped BigOperators

universe u v

/- ═══════════════ IV.6 Exercise 8 — f Galois ⟺ π₁(X,x) ⊴ π₁(Y,y); G(X|Y) ≅ π₁(Y,y)/π₁(X,x) ═══════════════ -/

namespace IV_6_ex8

variable (G : Type u) [Group G] (X Y : Type v) [MulAction G X] [MulAction G Y]

/-- `G(X|Y) = Aut_Y(X)`: the group of `G`-equivariant automorphisms of `X`
over `Y` (bijections `e : X ≃ X` commuting with the `G`-action and satisfying
`f ∘ e = f`), as a subgroup of `Equiv.Perm X`.  This is the bracketed
definition folded into the exercise. -/
def deck (f : X → Y) : Subgroup (Equiv.Perm X) where
  carrier := {e : Equiv.Perm X |
    (∀ (σ : G) (a : X), e (σ • a) = σ • e a) ∧ ∀ a : X, f (e a) = f a}
  one_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  mul_mem' := fun {e₁ e₂} h₁ h₂ => ⟨fun σ a => by
      simp only [Equiv.Perm.mul_apply, h₂.1, h₁.1], fun a => by
      simp only [Equiv.Perm.mul_apply, h₂.2, h₁.2]⟩
  inv_mem' := fun {e} h => by
    refine ⟨fun σ a => e.injective ?_, fun a => ?_⟩
    · rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, h.1, Equiv.apply_symm_apply]
    · have hthis := h.2 (e⁻¹ a)
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hthis
      rw [Equiv.Perm.inv_def]
      exact hthis.symm

/-- `f` is **Galois** (bracketed definition folded into the exercise): the
group `G(X|Y) = Aut_Y(X)` operates transitively on the fibres `f⁻¹(y)`.
(The bracketed definition also requires `X`, `Y` connected; connectivity is
carried as an explicit hypothesis of `statement_a`/`statement_b` below.) -/
def IsGaloisMap (f : X → Y) : Prop :=
  ∀ a b : X, f a = f b → ∃ e ∈ deck G X Y f, e a = b

private noncomputable def cosetRight (H K : Subgroup G) (hHK : H ≤ K)
    [hN : (H.subgroupOf K).Normal] (t : G) (ht : t ∈ K) : G ⧸ H → G ⧸ H :=
  fun q => Quotient.liftOn' q (fun g : G => (QuotientGroup.mk (g * t⁻¹) : G ⧸ H))
    (by
    intro a b hab
    have habH : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
    have habK : a⁻¹ * b ∈ K := hHK habH
    have hq : (⟨a⁻¹ * b, habK⟩ : K) ∈ H.subgroupOf K := habH
    have hc := hN.conj_mem (⟨a⁻¹ * b, habK⟩ : K) hq (⟨t, ht⟩ : K)
    have hcH : t * (a⁻¹ * b) * t⁻¹ ∈ H := by
      simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv,
        inv_inv] using hc
    have heq : (a * t⁻¹)⁻¹ * (b * t⁻¹) = t * (a⁻¹ * b) * t⁻¹ := by group
    apply QuotientGroup.eq.mpr
    rw [heq]
    exact hcH)

private theorem cosetRight_mk (H K : Subgroup G) (hHK : H ≤ K)
    [hN : (H.subgroupOf K).Normal] (t : G) (ht : t ∈ K) (g : G) :
    cosetRight G H K hHK t ht (QuotientGroup.mk g) = QuotientGroup.mk (g * t⁻¹) := by
  rfl

private theorem cosetRight_smul (H K : Subgroup G) (hHK : H ≤ K)
    [hN : (H.subgroupOf K).Normal] (t : G) (ht : t ∈ K) (g : G) (q : G ⧸ H) :
    cosetRight G H K hHK t ht (g • q) = g • cosetRight G H K hHK t ht q := by
  refine Quotient.inductionOn' q ?_
  intro a
  change QuotientGroup.mk (g * a * t⁻¹) = QuotientGroup.mk (g * (a * t⁻¹))
  congr 1
  group

private theorem cosetRight_comp_inv (H K : Subgroup G) (hHK : H ≤ K)
    [hN : (H.subgroupOf K).Normal] (t : G) (ht : t ∈ K) :
    Function.Bijective (cosetRight G H K hHK t ht) := by
  constructor
  · intro q q' h
    revert h
    refine Quotient.inductionOn₂' q q' ?_
    intro a b hab
    have h' : (QuotientGroup.mk (a * t⁻¹) : G ⧸ H) = QuotientGroup.mk (b * t⁻¹) := by
      simpa only [cosetRight_mk] using hab
    have habH : (a * t⁻¹)⁻¹ * (b * t⁻¹) ∈ H := QuotientGroup.eq.mp h'
    have habK : (a * t⁻¹)⁻¹ * (b * t⁻¹) ∈ K := hHK habH
    have hq : (⟨(a * t⁻¹)⁻¹ * (b * t⁻¹), habK⟩ : K) ∈ H.subgroupOf K := habH
    have hc := hN.conj_mem
      (⟨(a * t⁻¹)⁻¹ * (b * t⁻¹), habK⟩ : K) hq (⟨t⁻¹, K.inv_mem ht⟩ : K)
    apply QuotientGroup.eq.mpr
    have heq : t⁻¹ * ((a * t⁻¹)⁻¹ * (b * t⁻¹)) * t = a⁻¹ * b := by group
    rw [← heq]
    have hcH : t⁻¹ * ((a * t⁻¹)⁻¹ * (b * t⁻¹)) * t ∈ H :=
      by simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv,
        inv_inv] using hc
    exact hcH
  · intro q
    refine Quotient.inductionOn' q ?_
    intro a
    refine ⟨QuotientGroup.mk (a * t), ?_⟩
    change QuotientGroup.mk ((a * t) * t⁻¹) = QuotientGroup.mk a
    congr 1
    group

private noncomputable def quotientOrbitEquiv (α : Type v) [MulAction G α]
    (x : α) (htrans : ∀ a b : α, ∃ g : G, g • a = b) : G ⧸ MulAction.stabilizer G x ≃ α :=
  Equiv.ofBijective (MulAction.ofQuotientStabilizer G x) ⟨
    MulAction.injective_ofQuotientStabilizer G x,
    fun y => let ⟨g, hg⟩ := htrans x y; ⟨QuotientGroup.mk g, by simpa using hg⟩⟩

private theorem quotientOrbitEquiv_smul (α : Type v) [MulAction G α]
    (x : α) (htrans : ∀ a b : α, ∃ g : G, g • a = b) (g : G) (q : G ⧸ MulAction.stabilizer G x) :
    quotientOrbitEquiv G α x htrans (g • q) = g • quotientOrbitEquiv G α x htrans q :=
  MulAction.ofQuotientStabilizer_smul G x g q

private noncomputable def deckOfStabilizer (X Y : Type v) [MulAction G X] [MulAction G Y]
    (htransX : ∀ a b : X, ∃ g : G, g • a = b)
    (f : X → Y) (hf : ∀ (g : G) (a : X), f (g • a) = g • f a)
    (x : X) (hHK : MulAction.stabilizer G x ≤ MulAction.stabilizer G (f x))
    [hnormal : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f x))).Normal]
    (t : G) (ht : t ∈ MulAction.stabilizer G (f x)) : ↥(deck G X Y f) := by
  classical
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f x)
  let E := quotientOrbitEquiv G X x htransX
  let R : (G ⧸ H) ≃ (G ⧸ H) := Equiv.ofBijective
    (cosetRight G H K hHK t ht) (cosetRight_comp_inv G H K hHK t ht)
  let e : Equiv.Perm X := E.symm.trans (R.trans E)
  refine ⟨e, ?_⟩
  constructor
  · intro g a
    change E (R (E.symm (g • a))) = g • E (R (E.symm a))
    have hE (q : G ⧸ H) : E (g • q) = g • E q := by
      simpa [E] using quotientOrbitEquiv_smul G X x htransX g q
    rw [← hE]
    apply congrArg E
    have hsymm : E.symm (g • a) = g • E.symm a := by
      apply E.injective
      calc
        E (E.symm (g • a)) = g • a := E.apply_symm_apply _
        _ = g • E (E.symm a) := by rw [E.apply_symm_apply]
        _ = E (g • E.symm a) := (hE (E.symm a)).symm
    rw [hsymm]
    exact cosetRight_smul G H K hHK t ht g (E.symm a)
  · intro a
    obtain ⟨g, rfl⟩ := htransX x a
    change f (E (R (E.symm (g • x)))) = f (g • x)
    have hs : E.symm (g • x) = QuotientGroup.mk g := by
      apply E.injective
      simp [E, quotientOrbitEquiv]
    rw [hs]
    change f (E (R (QuotientGroup.mk g))) = f (g • x)
    rw [show R (QuotientGroup.mk g) = QuotientGroup.mk (g * t⁻¹) by
      simp [R, cosetRight_mk]]
    change f (MulAction.ofQuotientStabilizer G x
      (QuotientGroup.mk (g * t⁻¹) : G ⧸ MulAction.stabilizer G x)) = f (g • x)
    rw [MulAction.ofQuotientStabilizer_mk, hf, hf, mul_smul]
    have htfix : t • f x = f x := MulAction.mem_stabilizer_iff.mp ht
    have htinverse : t⁻¹ • f x = f x := by
      calc
        t⁻¹ • f x = t⁻¹ • (t • f x) := by rw [htfix]
        _ = f x := by simp
    rw [htinverse]

private theorem deckOfStabilizer_apply_smul (X Y : Type v) [MulAction G X] [MulAction G Y]
    (htransX : ∀ a b : X, ∃ g : G, g • a = b)
    (f : X → Y) (hf : ∀ (g : G) (a : X), f (g • a) = g • f a)
    (x : X) (hHK : MulAction.stabilizer G x ≤ MulAction.stabilizer G (f x))
    [hnormal : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f x))).Normal]
    (t : G) (ht : t ∈ MulAction.stabilizer G (f x)) (g : G) :
    (deckOfStabilizer G X Y htransX f hf x hHK t ht).1 (g • x) = (g * t⁻¹) • x := by
  classical
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f x)
  let E := quotientOrbitEquiv G X x htransX
  let R : (G ⧸ H) ≃ (G ⧸ H) := Equiv.ofBijective
    (cosetRight G H K hHK t ht) (cosetRight_comp_inv G H K hHK t ht)
  have hs : E.symm (g • x) = QuotientGroup.mk g := by
    apply E.injective
    simp [E, quotientOrbitEquiv]
  change E (R (E.symm (g • x))) = (g * t⁻¹) • x
  rw [hs, show R (QuotientGroup.mk g) = QuotientGroup.mk (g * t⁻¹) by
    simp [R, cosetRight_mk]]
  exact MulAction.ofQuotientStabilizer_mk G x (g * t⁻¹)

@[simp] private theorem deckOfStabilizer_apply_base (X Y : Type v) [MulAction G X] [MulAction G Y]
    (htransX : ∀ a b : X, ∃ g : G, g • a = b)
    (f : X → Y) (hf : ∀ (g : G) (a : X), f (g • a) = g • f a)
    (x : X) (hHK : MulAction.stabilizer G x ≤ MulAction.stabilizer G (f x))
    [hnormal : ((MulAction.stabilizer G x).subgroupOf
      (MulAction.stabilizer G (f x))).Normal]
    (t : G) (ht : t ∈ MulAction.stabilizer G (f x)) :
    (deckOfStabilizer G X Y htransX f hf x hHK t ht).1 x = t⁻¹ • x := by
  simpa using deckOfStabilizer_apply_smul G X Y htransX f hf x hHK t ht 1

/-- **Neukirch IV.§6, Exercise 8, first claim** (book p. 307).

"[If `X` is a finite `G`-set and `x ∈ X`, then
`π₁(X, x) = G_x = {σ ∈ G | σx = x}` is called the *fundamental group* of `X`
with base point `x`.  For a map `f : X → Y` in `B(G)`, one puts
`G(X|Y) = Aut_Y(X)`; `f` is called *Galois* if `X` and `Y` are connected and
`G(X|Y)` operates transitively on the fibres `f⁻¹(y)`.]
Let `f : X → Y` be a map of connected finite `G`-sets, and let `x ∈ X`,
`y = f(x) ∈ Y`.  Show that `f` is Galois if and only if `π₁(X, x)` is a
normal subgroup of `π₁(Y, y)`."

Here `π₁(X,x) = MulAction.stabilizer G x`, viewed inside
`π₁(Y,y) = MulAction.stabilizer G (f x)` via `subgroupOf` (note
`G_x ≤ G_{f x}` automatically, by equivariance of `f`). -/
theorem statement_a
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (X Y : Type v) [Finite X] [Finite Y] [MulAction G X] [MulAction G Y]
    (hcontX : ∀ x : X, IsOpen {σ : G | σ • x = x})
    (hcontY : ∀ y : Y, IsOpen {σ : G | σ • y = y})
    (htransX : ∀ a b : X, ∃ σ : G, σ • a = b)
    (htransY : ∀ a b : Y, ∃ σ : G, σ • a = b)
    (f : X → Y) (hf : ∀ (σ : G) (a : X), f (σ • a) = σ • f a)
    (x : X) :
    IsGaloisMap G X Y f ↔
      ((MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f x))).Normal := by
  classical
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f x)
  have hHK : H ≤ K := by
    intro g hg
    change g • x = x at hg
    change g • f x = f x
    rw [← hf, hg]
  constructor
  · intro hGal
    constructor
    intro n hn k
    change k * n * k⁻¹ ∈ H.subgroupOf K
    have hnG : (n : G) ∈ H := hn
    have hkG : (k : G) ∈ K := k.2
    have hkfix : (k : G) • f x = f x := MulAction.mem_stabilizer_iff.mp hkG
    have hfiber : f x = f ((k : G)⁻¹ • x) := by
      rw [hf, (inv_smul_eq_iff).2 hkfix.symm]
    obtain ⟨e, he, hex⟩ := hGal x ((k : G)⁻¹ • x) hfiber
    have hnfix : (n : G) • x = x := MulAction.mem_stabilizer_iff.mp hnG
    have hcomm := he.1 (n : G) x
    rw [hnfix, hex] at hcomm
    have hconj : ((k : G) * (n : G) * (k : G)⁻¹) • x = x := by
      have hh := congrArg (fun z => (k : G) • z) hcomm
      simpa [smul_smul, mul_assoc] using hh.symm
    exact MulAction.mem_stabilizer_iff.mpr hconj
  · intro hnormal
    letI : (H.subgroupOf K).Normal := hnormal
    intro a b hab
    obtain ⟨g, hg⟩ := htransX x a
    obtain ⟨h, hh⟩ := htransX x b
    have hga : f (g • x) = g • f x := hf g x
    have hha : f (h • x) = h • f x := hf h x
    have hpoints : g • f x = h • f x := by
      calc
        g • f x = f (g • x) := hga.symm
        _ = f a := by rw [hg]
        _ = f b := hab
        _ = f (h • x) := by rw [hh]
        _ = h • f x := hha
    let t := h⁻¹ * g
    have htfix : t • f x = f x := by
      dsimp [t]
      rw [mul_smul]
      calc
        h⁻¹ • (g • f x) = h⁻¹ • (h • f x) := congrArg (fun z => h⁻¹ • z) hpoints
        _ = f x := by simp
    have ht : t ∈ K := MulAction.mem_stabilizer_iff.mpr htfix
    have he : (deckOfStabilizer G X Y htransX f hf x hHK t ht).1 a = b := by
      rw [← hg, ← hh, deckOfStabilizer_apply_smul G X Y htransX f hf x hHK t ht g]
      change (g * t⁻¹) • x = h • x
      simp [t, mul_assoc]
    exact ⟨deckOfStabilizer G X Y htransX f hf x hHK t ht,
      (deckOfStabilizer G X Y htransX f hf x hHK t ht).2, he⟩

/-- **Neukirch IV.§6, Exercise 8, second claim** (book p. 307).

"In this case, one has a canonical isomorphism
`G(X|Y) ≅ π₁(Y, y)/π₁(X, x)`."

The normality (equivalent to Galois by `statement_a`) is carried as an
instance so that the quotient group exists.  The isomorphism is pinned to be
the canonical one: the class of `σ ∈ π₁(Y,y)` maps to the unique deck
transformation sending the base point `x` to `σ⁻¹ • x` (the inverse makes
`σ ↦ e_σ` a homomorphism). -/
theorem statement_b
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (X Y : Type v) [Finite X] [Finite Y] [MulAction G X] [MulAction G Y]
    (hcontX : ∀ x : X, IsOpen {σ : G | σ • x = x})
    (hcontY : ∀ y : Y, IsOpen {σ : G | σ • y = y})
    (htransX : ∀ a b : X, ∃ σ : G, σ • a = b)
    (htransY : ∀ a b : Y, ∃ σ : G, σ • a = b)
    (f : X → Y) (hf : ∀ (σ : G) (a : X), f (σ • a) = σ • f a)
    (x : X) (hGal : IsGaloisMap G X Y f)
    [((MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f x))).Normal] :
    ∃ φ : (↥(MulAction.stabilizer G (f x)) ⧸
        (MulAction.stabilizer G x).subgroupOf (MulAction.stabilizer G (f x))) ≃*
        ↥(deck G X Y f),
      ∀ σ : ↥(MulAction.stabilizer G (f x)),
        ((φ (QuotientGroup.mk σ) : ↥(deck G X Y f)) : Equiv.Perm X) x = (σ : G)⁻¹ • x := by
  classical
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f x)
  have hHK : H ≤ K := by
    intro g hg
    change g • x = x at hg
    change g • f x = f x
    rw [← hf, hg]
  let N := H.subgroupOf K
  letI : N.Normal := inferInstance
  have dext (d₁ d₂ : ↥(deck G X Y f))
      (hx : (d₁ : Equiv.Perm X) x = (d₂ : Equiv.Perm X) x) : d₁ = d₂ := by
    apply Subtype.ext
    apply Equiv.ext
    intro a
    obtain ⟨g, rfl⟩ := htransX x a
    calc
      (d₁ : Equiv.Perm X) (g • x) = g • (d₁ : Equiv.Perm X) x := d₁.2.1 g x
      _ = g • (d₂ : Equiv.Perm X) x := by rw [hx]
      _ = (d₂ : Equiv.Perm X) (g • x) := (d₂.2.1 g x).symm
  let ψ : K →* ↥(deck G X Y f) := {
    toFun := fun t => deckOfStabilizer G X Y htransX f hf x hHK t.1 t.2
    map_one' := by
      apply dext (deckOfStabilizer G X Y htransX f hf x hHK 1 (show (1 : G) ∈ K by simp)) 1
      simpa using deckOfStabilizer_apply_base G X Y htransX f hf x hHK 1
        (show (1 : G) ∈ K by simp)
    map_mul' := by
      intro a b
      apply dext
        (deckOfStabilizer G X Y htransX f hf x hHK (a * b).1 (mul_mem a.2 b.2))
        (deckOfStabilizer G X Y htransX f hf x hHK a.1 a.2 *
          deckOfStabilizer G X Y htransX f hf x hHK b.1 b.2)
      have hl := deckOfStabilizer_apply_base G X Y htransX f hf x hHK (a * b).1 (mul_mem a.2 b.2)
      change ((deckOfStabilizer G X Y htransX f hf x hHK (a * b).1 (mul_mem a.2 b.2) : Equiv.Perm X) x) = _
      rw [hl]
      change (a.1 * b.1)⁻¹ • x =
        (deckOfStabilizer G X Y htransX f hf x hHK a.1 a.2 : Equiv.Perm X)
          ((deckOfStabilizer G X Y htransX f hf x hHK b.1 b.2 : Equiv.Perm X) x)
      rw [deckOfStabilizer_apply_base G X Y htransX f hf x hHK b.1 b.2]
      rw [(deckOfStabilizer G X Y htransX f hf x hHK a.1 a.2).2.1 b.1⁻¹ x]
      rw [deckOfStabilizer_apply_base G X Y htransX f hf x hHK a.1 a.2]
      simp [mul_smul]
  }
  have hNker : N ≤ ψ.ker := by
    intro n hn
    apply MonoidHom.mem_ker.mpr
    apply dext (ψ n) 1
    have hnfix : (n : G) • x = x := MulAction.mem_stabilizer_iff.mp hn
    change (deckOfStabilizer G X Y htransX f hf x hHK n.1 n.2 : Equiv.Perm X) x = x
    rw [deckOfStabilizer_apply_base]
    calc
      (n : G)⁻¹ • x = (n : G)⁻¹ • ((n : G) • x) := by rw [hnfix]
      _ = x := by simp
  let φ0 : (K ⧸ N) →* ↥(deck G X Y f) := QuotientGroup.lift N ψ hNker
  have hsurj : Function.Surjective φ0 := by
    intro d
    obtain ⟨g, hg⟩ := htransX x ((d : Equiv.Perm X) x)
    have hgK : g ∈ K := by
      apply MulAction.mem_stabilizer_iff.mpr
      calc
        g • f x = f (g • x) := (hf g x).symm
        _ = f ((d : Equiv.Perm X) x) := by rw [hg]
        _ = f x := d.2.2 x
    refine ⟨QuotientGroup.mk ⟨g⁻¹, K.inv_mem hgK⟩, ?_⟩
    apply dext (φ0 (QuotientGroup.mk ⟨g⁻¹, K.inv_mem hgK⟩)) d
    change (deckOfStabilizer G X Y htransX f hf x hHK g⁻¹ (K.inv_mem hgK) : Equiv.Perm X) x =
      (d : Equiv.Perm X) x
    rw [deckOfStabilizer_apply_base]
    simpa [inv_inv] using hg
  have hinj : Function.Injective φ0 := by
    intro q₁ q₂ hq
    revert hq
    refine Quotient.inductionOn₂' q₁ q₂ ?_
    intro a b hab
    apply QuotientGroup.eq.mpr
    have hbase := congrArg (fun d : ↥(deck G X Y f) => (d : Equiv.Perm X) x) hab
    have hbase' : (ψ a : ↥(deck G X Y f)).1 x = (ψ b : ↥(deck G X Y f)).1 x := by
      simpa [φ0, QuotientGroup.lift_mk] using hbase
    have ha : ((ψ a : ↥(deck G X Y f)) : Equiv.Perm X) x = (a : G)⁻¹ • x := by
      exact deckOfStabilizer_apply_base G X Y htransX f hf x hHK a.1 a.2
    have hb : ((ψ b : ↥(deck G X Y f)) : Equiv.Perm X) x = (b : G)⁻¹ • x := by
      exact deckOfStabilizer_apply_base G X Y htransX f hf x hHK b.1 b.2
    rw [ha, hb] at hbase'
    have hba : (b : G) * (a : G)⁻¹ ∈ H := by
      apply MulAction.mem_stabilizer_iff.mp
      calc
        ((b : G) * (a : G)⁻¹) • x = (b : G) • ((a : G)⁻¹ • x) := by rw [mul_smul]
        _ = (b : G) • ((b : G)⁻¹ • x) := by rw [hbase']
        _ = x := by simp
    have hq : (⟨(b : G) * (a : G)⁻¹, hHK hba⟩ : K) ∈ N := hba
    have hconj := (show N.Normal from inferInstance).conj_mem
      (⟨(b : G) * (a : G)⁻¹, hHK hba⟩ : K) hq
      (⟨(a : G)⁻¹, K.inv_mem a.2⟩ : K)
    have hmemH : (a : G)⁻¹ * (b : G) ∈ H := by
      have hc := Subgroup.mem_subgroupOf.mp hconj
      change (a : G)⁻¹ * ((b : G) * (a : G)⁻¹) * ((a : G)⁻¹)⁻¹ ∈ H at hc
      simpa [inv_inv, mul_assoc] using hc
    change ((a : K)⁻¹ * b) ∈ H.subgroupOf K
    exact hmemH
  let φ : (K ⧸ N) ≃* ↥(deck G X Y f) := MulEquiv.ofBijective φ0 ⟨hinj, hsurj⟩
  refine ⟨φ, ?_⟩
  intro σ
  simpa [φ, φ0, QuotientGroup.lift_mk, ψ] using
    deckOfStabilizer_apply_base G X Y htransX f hf x hHK σ.1 σ.2

end IV_6_ex8

end Sec6A
