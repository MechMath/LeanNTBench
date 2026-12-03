/- @problem
id:          NT-0286
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 3.Ex6
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_3_Ex6.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/296
upstream:
reviewed_by:
defects:
-/
import Mathlib

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace Neukirch_ANT_IV_3_Ex6




namespace Sec3

namespace IV_3_ex6

variable (G : Type*) [Group G] [TopologicalSpace G]

section Machinery

variable (M : Type*) [CommGroup M] [MulDistribMulAction G M]

/-- `Z¹(G,M)`: continuous (locally constant) 1-cocycles, left convention
`f(στ) = f(σ) · σ(f(τ))`.  (Duplicate of `IV_3_ex4.Z1`.) -/
def Z1 : Subgroup (G → M) where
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

/-- `B¹(G,M)`: 1-coboundaries `f_a(σ) = σ(a)/a`, `a ∈ M`. -/
def B1 : Subgroup (G → M) where
  carrier := {f | ∃ a : M, ∀ σ : G, f σ = σ • a / a}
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

/-- `H¹(G,M) = Z¹(G,M)/B¹(G,M)`. -/
abbrev H1 : Type _ := Z1 G M ⧸ (B1 G M).subgroupOf (Z1 G M)

/-- The fixed module `M^G = {a ∈ M | σa = a for all σ ∈ G}`, as a subgroup of `M`. -/
def fixedSubgroup : Subgroup M where
  carrier := {a | ∀ σ : G, σ • a = a}
  one_mem' := fun σ => smul_one σ
  mul_mem' := by
    intro a b ha hb σ
    rw [smul_mul', ha σ, hb σ]
  inv_mem' := by
    intro a ha σ
    rw [smul_inv', ha σ]

end Machinery

section Proof

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {A B : Type*} [CommGroup A] [CommGroup B]
  [MulDistribMulAction G A] [MulDistribMulAction G B]

open scoped Pointwise

private lemma orbit_lc (hA : ∀ a : A, IsOpen {σ : G | σ • a = a}) (a : A) :
    IsLocallyConstant (fun σ : G => σ • a) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro σ
  refine ⟨σ • {τ : G | τ • a = a}, (hA a).leftCoset σ,
    ⟨1, one_smul G a, mul_one σ⟩, ?_⟩
  rintro τ ⟨g, hg, rfl⟩
  change (σ * g) • a = σ • a
  rw [mul_smul, hg]

private def mapZ (i : A →* B) (hi : ∀ (σ : G) (a : A), i (σ • a) = σ • i a) :
    Z1 G A →* Z1 G B where
  toFun f := ⟨i ∘ f.1, f.2.1.comp i, by
    intro σ τ
    change i (f.1 (σ * τ)) = i (f.1 σ) * σ • i (f.1 τ)
    rw [f.2.2, map_mul, hi]⟩
  map_one' := by ext σ; exact map_one i
  map_mul' f g := by ext σ; exact map_mul i _ _

private def mapH (i : A →* B) (hi : ∀ (σ : G) (a : A), i (σ • a) = σ • i a) :
    H1 G A →* H1 G B :=
  QuotientGroup.map _ _ (mapZ i hi) (by
    intro f hf
    obtain ⟨a, ha⟩ := hf
    change ∀ σ, f.1 σ = σ • a / a at ha
    exact ⟨i a, fun σ => by change i (f.1 σ) = _; rw [ha σ, map_div, hi]⟩)

omit [IsTopologicalGroup G] in
private lemma class_eq (f g : Z1 G A) :
    (QuotientGroup.mk f : H1 G A) = QuotientGroup.mk g ↔
      ∃ a : A, ∀ σ : G, f.1 σ / g.1 σ = σ • a / a := by
  rw [QuotientGroup.eq_iff_div_mem]
  rfl

omit [IsTopologicalGroup G] in
private lemma class_one (f : Z1 G A) :
    (QuotientGroup.mk f : H1 G A) = 1 ↔
      ∃ a : A, ∀ σ : G, f.1 σ = σ • a / a := by
  rw [QuotientGroup.eq_one_iff]
  rfl

private def boundary (hA : ∀ a : A, IsOpen {σ : G | σ • a = a}) (a : A) : Z1 G A :=
  ⟨fun σ => σ • a / a, (orbit_lc hA a).div (IsLocallyConstant.const a), by
    intro σ τ
    change (σ * τ) • a / a = (σ • a / a) * σ • (τ • a / a)
    rw [mul_smul, smul_div']
    simp [div_eq_mul_inv, mul_left_comm, mul_assoc]⟩

private noncomputable def liftZ (i : A →* B) (hinj : Function.Injective i)
    (hi : ∀ (σ : G) (a : A), i (σ • a) = σ • i a)
    (f : Z1 G B) (hf : ∀ σ, ∃ a, i a = f.1 σ) : Z1 G A := by
  classical
  let t : G → A := fun σ => (hf σ).choose
  have ht (σ) : i (t σ) = f.1 σ := (hf σ).choose_spec
  refine ⟨t, ?_, ?_⟩
  · apply (IsLocallyConstant.iff_exists_open _).mpr
    intro σ
    obtain ⟨U, hU, hσ, htau⟩ := (IsLocallyConstant.iff_exists_open _).mp f.2.1 σ
    exact ⟨U, hU, hσ, fun τ hτ => hinj (by rw [ht, ht, htau τ hτ])⟩
  · intro σ τ
    apply hinj
    rw [map_mul, hi, ht, ht, ht, f.2.2]

omit [IsTopologicalGroup G] in
private lemma liftZ_spec (i : A →* B) (hinj : Function.Injective i)
    (hi : ∀ (σ : G) (a : A), i (σ • a) = σ • i a)
    (f : Z1 G B) (hf : ∀ σ, ∃ a, i a = f.1 σ) (σ : G) :
    i ((liftZ i hinj hi f hf).1 σ) = f.1 σ := (hf σ).choose_spec

end Proof


/-- **Neukirch IV.§3, Exercise 6** (p. 284).
"If `1 → A → B → C → 1` is an exact sequence of continuous `G`-modules, then one has
an exact sequence
`1 → A^G → B^G → C^G → H¹(G,A) → H¹(G,B) → H¹(G,C)`."

Encoding: `ι : A →* B` and `π : B →* C` are `G`-equivariant homomorphisms forming a
short exact sequence (`hι_inj`, `hπ_surj`, `hexact`); the three modules are
continuous (`hA`, `hB`, `hC`, the open-stabilizer condition).  The six-term sequence
is produced existentially: `u₁, u₂` on fixed modules and `v₁, v₂` on `H¹` are pinned
to be the maps functorially induced by `ι` and `π` (on representatives, for the
`H¹`'s), and `δ` is pinned to be the connecting homomorphism
`c ↦ [σ ↦ σ(b)/b]` for any preimage `b` of `c` under `π` (the cocycle with values in
`A` obtained via the injection `ι`).  Exactness is: injectivity at `A^G` and
`ker = im` at the four interior nodes. -/
theorem statement [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (A B C : Type*) [CommGroup A] [CommGroup B] [CommGroup C]
    [MulDistribMulAction G A] [MulDistribMulAction G B] [MulDistribMulAction G C]
    (hA : ∀ a : A, IsOpen {σ : G | σ • a = a})
    (hB : ∀ b : B, IsOpen {σ : G | σ • b = b})
    (hC : ∀ c : C, IsOpen {σ : G | σ • c = c})
    (ι : A →* B) (π : B →* C)
    (hι_equiv : ∀ (σ : G) (a : A), ι (σ • a) = σ • ι a)
    (hπ_equiv : ∀ (σ : G) (b : B), π (σ • b) = σ • π b)
    (hι_inj : Function.Injective ι) (hπ_surj : Function.Surjective π)
    (hexact : ∀ b : B, π b = 1 ↔ ∃ a : A, ι a = b) :
    ∃ (u₁ : fixedSubgroup G A →* fixedSubgroup G B)
      (u₂ : fixedSubgroup G B →* fixedSubgroup G C)
      (δ : fixedSubgroup G C →* H1 G A)
      (v₁ : H1 G A →* H1 G B) (v₂ : H1 G B →* H1 G C),
      -- the five maps are the canonical ones:
      (∀ a : fixedSubgroup G A, (u₁ a : B) = ι a) ∧
      (∀ b : fixedSubgroup G B, (u₂ b : C) = π b) ∧
      (∀ (c : fixedSubgroup G C) (b : B), π b = (c : C) →
        ∀ f : Z1 G A, (∀ σ : G, ι ((f : G → A) σ) = σ • b / b) →
        δ c = QuotientGroup.mk f) ∧
      (∀ (f : Z1 G A) (g : Z1 G B),
        (∀ σ : G, (g : G → B) σ = ι ((f : G → A) σ)) →
        v₁ (QuotientGroup.mk f) = QuotientGroup.mk g) ∧
      (∀ (g : Z1 G B) (h : Z1 G C),
        (∀ σ : G, (h : G → C) σ = π ((g : G → B) σ)) →
        v₂ (QuotientGroup.mk g) = QuotientGroup.mk h) ∧
      -- exactness (`1 → A^G → B^G → C^G → H¹(G,A) → H¹(G,B) → H¹(G,C)`):
      Function.Injective u₁ ∧
      (∀ x, u₂ x = 1 ↔ ∃ y, u₁ y = x) ∧
      (∀ x, δ x = 1 ↔ ∃ y, u₂ y = x) ∧
      (∀ x, v₁ x = 1 ↔ ∃ y, δ y = x) ∧
      (∀ x, v₂ x = 1 ↔ ∃ y, v₁ y = x) := by
  classical
  let u₁ : fixedSubgroup G A →* fixedSubgroup G B := {
    toFun a := ⟨ι a, fun σ => by rw [← hι_equiv, a.2 σ]⟩
    map_one' := Subtype.ext (map_one ι)
    map_mul' a b := Subtype.ext (map_mul ι a.1 b.1) }
  let u₂ : fixedSubgroup G B →* fixedSubgroup G C := {
    toFun b := ⟨π b, fun σ => by rw [← hπ_equiv, b.2 σ]⟩
    map_one' := Subtype.ext (map_one π)
    map_mul' a b := Subtype.ext (map_mul π a.1 b.1) }
  have hπι (a : A) : π (ι a) = 1 := (hexact _).mpr ⟨a, rfl⟩
  let liftB (c : fixedSubgroup G C) : B := (hπ_surj c.1).choose
  have hliftB (c : fixedSubgroup G C) : π (liftB c) = c.1 := (hπ_surj c.1).choose_spec
  have hd (c : fixedSubgroup G C) (σ : G) :
      ∃ a : A, ι a = (boundary hB (liftB c)).1 σ := by
    apply (hexact _).mp
    change π (σ • liftB c / liftB c) = 1
    rw [map_div, hπ_equiv, hliftB, c.2 σ, div_self']
  let dz (c : fixedSubgroup G C) : Z1 G A :=
    liftZ ι hι_inj hι_equiv (boundary hB (liftB c)) (hd c)
  have hdz (c : fixedSubgroup G C) (σ : G) :
      ι ((dz c).1 σ) = σ • liftB c / liftB c :=
    liftZ_spec ι hι_inj hι_equiv _ (hd c) σ
  have compare (f g : Z1 G A) (b b' : B)
      (hf : ∀ σ, ι (f.1 σ) = σ • b / b)
      (hg : ∀ σ, ι (g.1 σ) = σ • b' / b') (hbb : π b = π b') :
      (QuotientGroup.mk f : H1 G A) = QuotientGroup.mk g := by
    have hker : π (b / b') = 1 := by rw [map_div, hbb, div_self']
    obtain ⟨a, ha⟩ := (hexact _).mp hker
    apply (class_eq f g).mpr
    refine ⟨a, fun σ => hι_inj ?_⟩
    rw [map_div, map_div, hf, hg, hι_equiv, ha, smul_div']
    simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  let δ : fixedSubgroup G C →* H1 G A := {
    toFun c := QuotientGroup.mk (dz c)
    map_one' := by
      change (QuotientGroup.mk (dz 1) : H1 G A) = QuotientGroup.mk 1
      apply compare (dz 1) 1 (liftB 1) 1 (hdz 1)
      · intro σ; simp
      · rw [hliftB]; simp
    map_mul' c c' := by
      change (QuotientGroup.mk (dz (c * c')) : H1 G A) =
        QuotientGroup.mk (dz c) * QuotientGroup.mk (dz c')
      rw [← QuotientGroup.mk_mul]
      apply compare (dz (c * c')) (dz c * dz c') (liftB (c * c'))
        (liftB c * liftB c') (hdz (c * c'))
      · intro σ
        change ι ((dz c).1 σ * (dz c').1 σ) = _
        rw [map_mul, hdz, hdz, smul_mul']
        simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      · rw [hliftB, map_mul, hliftB, hliftB]; rfl }
  have δspec (c : fixedSubgroup G C) (b : B) (hb : π b = c.1)
      (f : Z1 G A) (hf : ∀ σ, ι (f.1 σ) = σ • b / b) :
      δ c = QuotientGroup.mk f := by
    exact compare (dz c) f (liftB c) b (hdz c) hf ((hliftB c).trans hb.symm)
  let v₁ := mapH ι hι_equiv
  let v₂ := mapH π hπ_equiv
  have hv₁ (f : Z1 G A) : v₁ (QuotientGroup.mk f) = QuotientGroup.mk (mapZ ι hι_equiv f) := rfl
  have hv₂ (f : Z1 G B) : v₂ (QuotientGroup.mk f) = QuotientGroup.mk (mapZ π hπ_equiv f) := rfl
  refine ⟨u₁, u₂, δ, v₁, v₂, (fun _ => rfl), (fun _ => rfl), δspec, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g hg
    rw [hv₁]
    congr 1
    apply Subtype.ext
    funext σ
    exact (hg σ).symm
  · intro f g hg
    rw [hv₂]
    congr 1
    apply Subtype.ext
    funext σ
    exact (hg σ).symm
  · intro a a' h
    apply Subtype.ext
    apply hι_inj
    exact congrArg Subtype.val h
  · intro b
    constructor
    · intro hb
      have hpb : π b.1 = 1 := congrArg Subtype.val hb
      obtain ⟨a, ha⟩ := (hexact b.1).mp hpb
      refine ⟨⟨a, fun σ => hι_inj ?_⟩, Subtype.ext ha⟩
      rw [hι_equiv, ha, b.2 σ]
    · rintro ⟨a, rfl⟩
      apply Subtype.ext
      exact hπι a
  · intro c
    constructor
    · intro hc
      obtain ⟨a, ha⟩ := (class_one (dz c)).mp hc
      let b := liftB c / ι a
      have hb (σ : G) : σ • b = b := by
        have h := hdz c σ
        rw [ha σ, map_div, hι_equiv] at h
        dsimp [b]
        rw [smul_div']
        exact (div_eq_div_iff_mul_eq_mul).mpr (by
          have hh := (div_eq_div_iff_mul_eq_mul).mp h
          calc
            (σ • liftB c) * ι a = (σ • ι a) * liftB c := hh.symm
            _ = liftB c * (σ • ι a) := mul_comm _ _)
      refine ⟨⟨b, hb⟩, Subtype.ext ?_⟩
      change π (liftB c / ι a) = c.1
      rw [map_div, hliftB, hπι, div_one]
    · rintro ⟨b, rfl⟩
      have h := δspec (u₂ b) b.1 rfl 1 (fun σ => by
        change ι 1 = σ • b.1 / b.1
        rw [map_one, b.2 σ, div_self'])
      exact h.trans (map_one (QuotientGroup.mk' _))
  · intro x
    induction x using Quotient.inductionOn with | h f =>
      rw [hv₁, class_one]
      constructor
      · rintro ⟨b, hb⟩
        have hfixed (σ : G) : σ • π b = π b := by
          have h := congrArg π (hb σ)
          change π (ι (f.1 σ)) = π (σ • b / b) at h
          rw [hπι, map_div, hπ_equiv] at h
          exact div_eq_one.mp h.symm
        refine ⟨⟨π b, hfixed⟩, δspec _ b rfl f hb⟩
      · rintro ⟨c, hc⟩
        have hclass : (QuotientGroup.mk (dz c) : H1 G A) = QuotientGroup.mk f := hc
        obtain ⟨a, ha⟩ := (class_eq (dz c) f).mp hclass
        refine ⟨liftB c / ι a, fun σ => ?_⟩
        have h := congrArg ι (ha σ)
        rw [map_div, map_div, hdz, hι_equiv] at h
        change ι (f.1 σ) = _
        rw [smul_div']
        have hh := (div_eq_div_iff_mul_eq_mul).mp h
        apply (eq_div_iff_mul_eq').mpr
        apply (mul_right_cancel_iff (a := σ • ι a)).mp
        calc
          ι (f.1 σ) * (liftB c / ι a) * (σ • ι a) =
            ((σ • liftB c / liftB c) * ι a) * (liftB c / ι a) := by rw [hh]; ac_rfl
          _ = σ • liftB c := by simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
          _ = (σ • liftB c / (σ • ι a)) * (σ • ι a) := by simp [div_eq_mul_inv, mul_comm]
  · intro x
    induction x using Quotient.inductionOn with | h g =>
      rw [hv₂, class_one]
      constructor
      · rintro ⟨c, hc⟩
        obtain ⟨b, hb⟩ := hπ_surj c
        let t : Z1 G B := g / boundary hB b
        have ht (σ) : ∃ a, ι a = t.1 σ := by
          apply (hexact _).mp
          change π (g.1 σ / (σ • b / b)) = 1
          rw [map_div, map_div, hπ_equiv, hb]
          change (mapZ π hπ_equiv g).1 σ / (σ • c / c) = 1
          rw [hc σ, div_self']
        let f := liftZ ι hι_inj hι_equiv t ht
        refine ⟨QuotientGroup.mk f, ?_⟩
        rw [hv₁]
        apply (class_eq _ _).mpr
        refine ⟨b⁻¹, fun σ => ?_⟩
        change ι (f.1 σ) / g.1 σ = _
        rw [show ι (f.1 σ) = t.1 σ from liftZ_spec ι hι_inj hι_equiv t ht σ]
        change (g.1 σ / (σ • b / b)) / g.1 σ = _
        rw [smul_inv']
        simp [div_eq_mul_inv, mul_comm, mul_assoc]
      · rintro ⟨y, hy⟩
        induction y using Quotient.inductionOn with | h f =>
          have heq : (QuotientGroup.mk (mapZ ι hι_equiv f) : H1 G B) =
              QuotientGroup.mk g := hy
          obtain ⟨b, hb⟩ := (class_eq _ _).mp heq
          refine ⟨(π b)⁻¹, fun σ => ?_⟩
          have h := congrArg π (hb σ)
          change π (ι (f.1 σ) / g.1 σ) = π (σ • b / b) at h
          rw [map_div, hπι, map_div, hπ_equiv, one_div] at h
          change π (g.1 σ) = _
          rw [smul_inv']
          have hh := congrArg Inv.inv h
          simpa [div_eq_mul_inv, mul_comm] using hh

end IV_3_ex6

end Sec3

end Neukirch_ANT_IV_3_Ex6
