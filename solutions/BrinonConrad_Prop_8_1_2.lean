/- @problem
id:          NT-0135
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Prop.8.1.2
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Prop_8_1_2.lean
status:      staging
targets:     prop_8_1_2
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/145
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace PAdicHodge.Section08

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

universe u v

open scoped TensorProduct

/-! ## §8.1 Newton and Hodge polygons -/

/-! ### Filtered vector spaces `Fil_F` and the Hodge number -/

/-- A `Fil_F`-object: a finite-dimensional `F`-vector space `D` with a decreasing,
exhaustive, separated `ℤ`-indexed filtration by `F`-subspaces. (`Fil^i ⊇ Fil^{i+1}`;
`Fil^i = ⊤` for `i ≪ 0`; `Fil^i = ⊥` for `i ≫ 0`.) -/
structure FilVS (F : Type*) [Field F] where
  /-- underlying vector space -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module F carrier]
  [finite : Module.Finite F carrier]
  /-- the filtration `Fil^i` -/
  Fil : ℤ → Submodule F carrier
  /-- decreasing -/
  antitone : Antitone Fil
  /-- exhaustive: `Fil^i = ⊤` for small `i` -/
  exhaustive : ∃ a : ℤ, Fil a = ⊤
  /-- separated: `Fil^i = ⊥` for large `i` -/
  separated : ∃ b : ℤ, Fil b = ⊥

attribute [instance] FilVS.addCommGroup FilVS.module FilVS.finite

/-- The `i`-th graded piece `gr^i(D) = Fil^i(D) / Fil^{i+1}(D)`. -/
abbrev FilVS.gr {F : Type*} [Field F] (D : FilVS F) (i : ℤ) : Type _ :=
  (D.Fil i) ⧸ (Submodule.comap (D.Fil i).subtype (D.Fil (i + 1)))

/-- [def:8.1.1] The **Hodge number** of a `Fil_F`-object `D`:
`t_H(D) = Σ_{i ∈ ℤ} i · dim_F gr^i(D)`. (The Hodge polygon `P_H(D)` has leftmost
endpoint `(0,0)`, `dim gr^i` segments of slope `i`; its right endpoint is
`(dim D, t_H(D))`. `t_H` is exactly the `y`-coordinate of that right endpoint.) The sum
is finite since only finitely many `gr^i` are nonzero. -/
noncomputable def t_H {F : Type*} [Field F] (D : FilVS F) : ℤ :=
  ∑ᶠ i : ℤ, i * (Module.finrank F (D.gr i) : ℤ)

private theorem filVS_gr_finrank_add {F : Type*} [Field F] (E : FilVS.{v} F) (n : ℤ) :
    Module.finrank F (E.gr n) + Module.finrank F (E.Fil (n + 1)) =
      Module.finrank F (E.Fil n) := by
  let N := Submodule.comap (E.Fil n).subtype (E.Fil (n + 1))
  have hle : E.Fil (n + 1) ≤ E.Fil n := by
    apply E.antitone
    omega
  have he : N ≃ₗ[F] E.Fil (n + 1) := Submodule.comapSubtypeEquivOfLe hle
  have hq := Submodule.finrank_quotient_add_finrank (R := F) (M := E.Fil n) N
  change Module.finrank F (E.gr n) + Module.finrank F N = _ at hq
  rw [LinearEquiv.finrank_eq he] at hq
  simpa [N] using hq

private theorem filVS_gr_finrank_sub {F : Type*} [Field F] (E : FilVS.{v} F) (n : ℤ) :
    Module.finrank F (E.gr n) =
      Module.finrank F (E.Fil n) - Module.finrank F (E.Fil (n + 1)) := by
  have h := filVS_gr_finrank_add E n
  omega

private theorem filVS_gr_support_finite {F : Type*} [Field F] (E : FilVS.{v} F) :
    (Function.support (fun n : ℤ => Module.finrank F (E.gr n))).Finite := by
  obtain ⟨a, ha⟩ := E.exhaustive
  obtain ⟨b, hb⟩ := E.separated
  apply Set.Finite.subset (Set.finite_Icc a b)
  intro n hn
  change Module.finrank F (E.gr n) ≠ 0 at hn
  simp only [Set.mem_Icc]
  constructor
  · by_contra h
    have hna : n < a := lt_of_not_ge h
    have hn1 : n + 1 ≤ a := by omega
    have h0 := filVS_gr_finrank_sub E n
    have han : E.Fil n = ⊤ := by
      apply le_antisymm le_top
      rw [← ha]
      exact E.antitone (le_of_lt hna)
    have han1 : E.Fil (n + 1) = ⊤ := by
      apply le_antisymm le_top
      rw [← ha]
      exact E.antitone hn1
    have hfn : Module.finrank F (E.Fil n) = Module.finrank F E.carrier := by
      rw [han]
      exact finrank_top F E.carrier
    have hfn1 : Module.finrank F (E.Fil (n + 1)) = Module.finrank F E.carrier := by
      rw [han1]
      exact finrank_top F E.carrier
    rw [hfn, hfn1] at h0
    simp at h0
    exact hn h0
  · by_contra h
    have hnb : b ≤ n := le_of_lt (lt_of_not_ge h)
    have h0 := filVS_gr_finrank_sub E n
    have hbn : E.Fil n = ⊥ := by
      apply le_antisymm
      · rw [← hb]
        exact E.antitone hnb
      · exact bot_le
    have hbn1 : E.Fil (n + 1) = ⊥ := by
      apply le_antisymm
      · rw [← hb]
        exact E.antitone (by omega)
      · exact bot_le
    have hfn : Module.finrank F (E.Fil n) = 0 := by rw [hbn]; exact finrank_bot F E.carrier
    have hfn1 : Module.finrank F (E.Fil (n + 1)) = 0 := by rw [hbn1]; exact finrank_bot F E.carrier
    rw [hfn, hfn1] at h0
    simp at h0
    exact hn h0

private theorem filVS_hodge_term_support_finite {F : Type*} [Field F]
    (E : FilVS.{v} F) :
    Function.HasFiniteSupport
      (fun n : ℤ => n * (Module.finrank F (E.gr n) : ℤ)) := by
  apply Set.Finite.subset (filVS_gr_support_finite E)
  intro n hn
  change n * (Module.finrank F (E.gr n) : ℤ) ≠ 0 at hn
  change Module.finrank F (E.gr n) ≠ 0
  by_contra hz
  apply hn
  simp [hz]

private theorem filVS_gr_rank_sum {F : Type*} [Field F] (E : FilVS.{v} F) :
    (Module.finrank F E.carrier : ℤ) =
      ∑ᶠ n : ℤ, (Module.finrank F (E.gr n) : ℤ) := by
obtain ⟨a, ha⟩ := E.exhaustive
obtain ⟨b, hb⟩ := E.separated
let f : ℤ → ℤ := fun n => (Module.finrank F (E.gr n) : ℤ)
have hzero_left : ∀ n, n < a → f n = 0 := by
  intro n hn
  have hfil : E.Fil n = ⊤ := by
    apply le_antisymm le_top
    rw [← ha]
    exact E.antitone (le_of_lt hn)
  have hfil1 : E.Fil (n + 1) = ⊤ := by
    apply le_antisymm le_top
    rw [← ha]
    exact E.antitone (by omega)
  have hdim : Module.finrank F (E.gr n) = 0 := by
    rw [filVS_gr_finrank_sub E n, show Module.finrank F (E.Fil n) = Module.finrank F E.carrier by
      rw [hfil]; exact finrank_top F E.carrier,
      show Module.finrank F (E.Fil (n + 1)) = Module.finrank F E.carrier by
      rw [hfil1]; exact finrank_top F E.carrier]
    simp
  simp [f, hdim]
have hzero_right : ∀ n, b ≤ n → f n = 0 := by
  intro n hn
  have hfil : E.Fil n = ⊥ := by
    apply le_antisymm
    · rw [← hb]
      exact E.antitone hn
    · exact bot_le
  have hfil1 : E.Fil (n + 1) = ⊥ := by
    apply le_antisymm
    · rw [← hb]
      exact E.antitone (by omega)
    · exact bot_le
  have hdim : Module.finrank F (E.gr n) = 0 := by
    rw [filVS_gr_finrank_sub E n,
      show Module.finrank F (E.Fil n) = 0 by rw [hfil]; exact finrank_bot F E.carrier,
      show Module.finrank F (E.Fil (n + 1)) = 0 by rw [hfil1]; exact finrank_bot F E.carrier]
  simp [f, hdim]
have hsum : (∑ᶠ n : ℤ, f n) = ∑ n ∈ Finset.Icc a b, f n := by
  apply finsum_eq_sum_of_support_subset
  intro n hn
  change f n ≠ 0 at hn
  simp only [Finset.mem_coe, Finset.mem_Icc]
  constructor
  · by_contra h
    exact hn (hzero_left n (lt_of_not_ge h))
  · by_contra h
    exact hn (hzero_right n (le_of_not_ge h))
by_cases hab : a ≤ b
· let N : ℕ := (b - a).toNat
  have hN : (N : ℤ) = b - a := by
    dsimp [N]
    exact Int.toNat_of_nonneg (by omega)
  have hsum_range : (∑ n ∈ Finset.Icc a b, f n) =
      ∑ k ∈ Finset.range (N + 1), f (a + (k : ℤ)) := by
    apply Finset.sum_bij (fun n _ => (n - a).toNat)
    · intro n hn
      simp only [Finset.mem_range]
      rcases Finset.mem_Icc.mp hn with ⟨hna, hnb⟩
      have hcast : ((n - a).toNat : ℤ) = n - a := Int.toNat_of_nonneg (by omega)
      have hbound : ((n - a).toNat : ℤ) ≤ (N : ℤ) := by rw [hcast, hN]; omega
      have hbound' : (n - a).toNat ≤ N := by exact_mod_cast hbound
      omega
    · intro n hn m hm hnm
      rcases Finset.mem_Icc.mp hn with ⟨hna, hnb⟩
      rcases Finset.mem_Icc.mp hm with ⟨hma, hmb⟩
      have hncast : ((n - a).toNat : ℤ) = n - a := Int.toNat_of_nonneg (by omega)
      have hmcast : ((m - a).toNat : ℤ) = m - a := Int.toNat_of_nonneg (by omega)
      have hcast : ((n - a).toNat : ℤ) = ((m - a).toNat : ℤ) := by exact_mod_cast hnm
      rw [hncast, hmcast] at hcast
      omega
    · intro k hk
      have hk' : k ≤ N := by
        have : k < N + 1 := Finset.mem_range.mp hk
        omega
      refine ⟨a + (k : ℤ), ?_, ?_⟩
      · simp only [Finset.mem_Icc]
        have hkz : (k : ℤ) ≤ N := by exact_mod_cast hk'
        have hbEq : b = a + (N : ℤ) := by omega
        rw [hbEq]
        omega
      · simp [add_sub_cancel_left]
    · intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨hna, hnb⟩
      have hncast : ((n - a).toNat : ℤ) = n - a := Int.toNat_of_nonneg (by omega)
      have heq : a + ((n - a).toNat : ℤ) = n := by rw [hncast]; omega
      exact congrArg f heq.symm
  let rankAt : ℤ → ℕ := fun j => Module.finrank F (E.Fil j)
  let r : ℕ → ℤ := fun k => (rankAt (a + (k : ℤ)) : ℤ)
  have hdiff : ∀ k : ℕ, f (a + (k : ℤ)) = r k - r (k + 1) := by
    intro k
    have h := filVS_gr_finrank_add E (a + (k : ℤ))
    have hc : (Module.finrank F (E.gr (a + (k : ℤ))) : ℤ) +
        (rankAt (a + (k : ℤ) + 1) : ℤ) = (rankAt (a + (k : ℤ)) : ℤ) := by
      exact_mod_cast h
    have hi : a + (k : ℤ) + 1 = a + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    have hri : rankAt (a + (k : ℤ) + 1) = rankAt (a + ((k + 1 : ℕ) : ℤ)) := congrArg rankAt hi
    dsimp [f, r]
    rw [hri] at hc
    have hgoal := hc
    change (Module.finrank F (E.gr (a + (k : ℤ))) : ℤ) =
      (rankAt (a + (k : ℤ)) : ℤ) - (rankAt (a + ((k + 1 : ℕ) : ℤ)) : ℤ)
    omega
  have hend : a + ((N + 1 : ℕ) : ℤ) = b + 1 := by
    rw [Int.natCast_add, Int.natCast_one, hN]
    omega
  have hEnd : r (N + 1) = 0 := by
    have hfil : E.Fil (a + ((N + 1 : ℕ) : ℤ)) = ⊥ := by
      rw [hend]
      apply le_antisymm
      · rw [← hb]
        exact E.antitone (by omega)
      · exact bot_le
    have hRank : rankAt (a + ((N + 1 : ℕ) : ℤ)) = 0 := by
      dsimp [rankAt]
      calc
        Module.finrank F (E.Fil (a + ((N + 1 : ℕ) : ℤ))) =
            Module.finrank F (⊥ : Submodule F E.carrier) := congrArg
              (fun S : Submodule F E.carrier => Module.finrank F S) hfil
        _ = 0 := finrank_bot F E.carrier
    simpa [r, Nat.cast_add] using congrArg (fun m : ℕ => (m : ℤ)) hRank
  have hStart : r 0 = Module.finrank F E.carrier := by
    have hRank : rankAt a = Module.finrank F E.carrier := by
      dsimp [rankAt]
      calc
        Module.finrank F (E.Fil a) = Module.finrank F (⊤ : Submodule F E.carrier) := congrArg
          (fun S : Submodule F E.carrier => Module.finrank F S) ha
        _ = Module.finrank F E.carrier := finrank_top F E.carrier
    dsimp [r]
    change (rankAt (a + (0 : ℤ)) : ℤ) = _
    rw [add_zero]
    exact congrArg (fun m : ℕ => (m : ℤ)) hRank
  rw [hsum, hsum_range]
  symm
  calc
    (∑ k ∈ Finset.range (N + 1), f (a + (k : ℤ))) =
        ∑ k ∈ Finset.range (N + 1), (r k - r (k + 1)) := by simp_rw [hdiff]
    _ = r 0 - r (N + 1) := Finset.sum_range_sub' r (N + 1)
    _ = Module.finrank F E.carrier := by rw [hStart, hEnd]; simp
· have htopbot : (⊤ : Submodule F E.carrier) = ⊥ := by
    have hfil : E.Fil a = ⊥ := by
      apply le_antisymm
      · calc
          E.Fil a ≤ E.Fil b := E.antitone (le_of_not_ge hab)
          _ = ⊥ := hb
      · exact bot_le
    simpa [ha] using hfil
  have hdim : Module.finrank F E.carrier = 0 := by
    rw [← finrank_top F E.carrier, htopbot, finrank_bot]
  have hzero : ∀ n, Module.finrank F (E.gr n) = 0 := by
    intro n
    have hfil : E.Fil n = ⊥ := by
      apply le_antisymm
      · calc
          E.Fil n ≤ ⊤ := le_top
          _ = ⊥ := htopbot
      · exact bot_le
    have hnext : E.Fil (n + 1) = ⊥ := by
      apply le_antisymm
      · calc
          E.Fil (n + 1) ≤ ⊤ := le_top
          _ = ⊥ := htopbot
      · exact bot_le
    rw [filVS_gr_finrank_sub E n,
      show Module.finrank F (E.Fil n) = 0 by rw [hfil]; exact finrank_bot F E.carrier,
      show Module.finrank F (E.Fil (n + 1)) = 0 by rw [hnext]; exact finrank_bot F E.carrier]
  simp [hzero, hdim]

section BrinonConrad_8_1_2

/-- [prop:8.1.2] Behaviour of the Hodge number under duality, tensor, and short exact
sequences. We carry the dual `Dv`, tensor `Dtp`, and the three terms `D', D''` of a short
exact sequence as `Fil_F`-objects that are *pinned* to the correct constructions by their
defining numerical data: the dual has reversed filtration jumps, the tensor product has the
convolved filtration, and the SES has additive dimensions. The conclusions are the three
`t_H` identities. -/
theorem prop_8_1_2 {F : Type*} [Field F] (D D' : FilVS F)
    -- `Dv = D^∨`: pinned by the negated graded dimensions (t_H-free), NOT by `t_H` itself:
    (Dv : FilVS F)
    -- `Dtp = D ⊗ D'`: pinned by the convolved graded dimensions (t_H-free), NOT by `t_H`:
    (Dtp : FilVS F)
    -- a short exact sequence `0 → Dse' → Dse → Dse'' → 0` in `Fil_F`:
    (Dse Dse' Dse'' : FilVS F)
    (i : Dse'.carrier →ₗ[F] Dse.carrier) (q : Dse.carrier →ₗ[F] Dse''.carrier)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (hexact : LinearMap.range i = LinearMap.ker q)
    -- strictness: `i, q` are filtered maps inducing subspace/quotient filtrations:
    (histrict : ∀ n : ℤ, Submodule.map i (Dse'.Fil n) = Dse.Fil n ⊓ LinearMap.range i)
    (hqstrict : ∀ n : ℤ, Submodule.map q (Dse.Fil n) = Dse''.Fil n)
    -- `Dv = D^∨`: filtration jumps negated, pinned at the graded-dimension level
    -- (`dim gr^i(D^∨) = dim gr^{-i}(D)`); t_H-free, so `t_H Dv = -t_H D` is DERIVED below:
    (hdualgr : ∀ i : ℤ,
      Module.finrank F (Dv.gr i) = Module.finrank F (D.gr (-i)))
    -- `Dtp = D ⊗ D'`: convolved filtration, pinned at the graded-dimension level
    -- (`dim gr^k(D⊗D') = Σ_{i+j=k} dim gr^i(D)·dim gr^j(D')`); t_H-free, the tensor `t_H`
    -- identity is DERIVED below:
    (htensgr : ∀ k : ℤ,
      (Module.finrank F (Dtp.gr k) : ℤ)
        = ∑ᶠ ij : ℤ × ℤ, if ij.1 + ij.2 = k
            then (Module.finrank F (D.gr ij.1) : ℤ) * (Module.finrank F (D'.gr ij.2) : ℤ)
            else 0) :
    t_H Dv = - t_H D ∧
    t_H Dtp = (Module.finrank F D.carrier : ℤ) * t_H D'
                + (Module.finrank F D'.carrier : ℤ) * t_H D ∧
    t_H Dse = t_H Dse' + t_H Dse'' := by
  have hfilrank_add (n : ℤ) :
      Module.finrank F (Dse.Fil n) =
        Module.finrank F (Dse'.Fil n) + Module.finrank F (Dse''.Fil n) := by
    let A := Dse.Fil n
    let B := Dse'.Fil n
    let C := Dse''.Fil n
    let qn : A →ₗ[F] Dse''.carrier := q.comp A.subtype
    let fn : B →ₗ[F] A := LinearMap.codRestrict A (i.comp B.subtype) (fun x => by
      have hm : i x.1 ∈ Submodule.map i B := Submodule.mem_map_of_mem (f := i) x.2
      rw [histrict n] at hm
      exact hm.1)
    have hfninj : Function.Injective fn := by
      intro x y hxy
      apply Subtype.ext
      apply hi
      exact congrArg Subtype.val hxy
    have hrange : fn.range = qn.ker := by
      apply le_antisymm
      · intro x hx
        obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hx
        apply LinearMap.mem_ker.mpr
        change q x.1 = 0
        rw [← hy]
        change q (i y.1) = 0
        apply LinearMap.mem_ker.mp
        rw [← hexact]
        exact LinearMap.mem_range_self i y.1
      · intro x hx
        have hxker : q x.1 = 0 := LinearMap.mem_ker.mp hx
        have hxrange : x.1 ∈ LinearMap.range i := by
          rw [hexact]
          exact LinearMap.mem_ker.mpr hxker
        have hxmap : x.1 ∈ Submodule.map i B := by
          rw [histrict n]
          exact ⟨x.2, hxrange⟩
        obtain ⟨y, hyB, hiy⟩ := Submodule.mem_map.mp hxmap
        apply LinearMap.mem_range.mpr
        refine ⟨⟨y, hyB⟩, ?_⟩
        apply Subtype.ext
        change i y = x.1
        exact hiy
    have hfrank : Module.finrank F fn.range = Module.finrank F B := by
      rw [LinearMap.range_eq_map]
      calc
        Module.finrank F (Submodule.map fn ⊤) = Module.finrank F (⊤ : Submodule F B) :=
          (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective fn hfninj ⊤)).symm
        _ = Module.finrank F B := finrank_top F B
    have hqrange : qn.range = C := by
      dsimp [qn, A, C]
      rw [LinearMap.range_comp]
      simpa using hqstrict n
    have hqrank := LinearMap.finrank_range_add_finrank_ker qn
    rw [← hrange, hfrank, hqrange] at hqrank
    simpa [Nat.add_comm] using hqrank.symm
  have hgrrank_add (n : ℤ) :
      Module.finrank F (Dse.gr n) =
        Module.finrank F (Dse'.gr n) + Module.finrank F (Dse''.gr n) := by
    have h0 := hfilrank_add n
    have h1 := hfilrank_add (n + 1)
    have hg0 := filVS_gr_finrank_add Dse n
    have hg1 := filVS_gr_finrank_add Dse' n
    have hg2 := filVS_gr_finrank_add Dse'' n
    omega
  have htensor : t_H Dtp =
      (Module.finrank F D.carrier : ℤ) * t_H D' +
        (Module.finrank F D'.carrier : ℤ) * t_H D := by
    classical
    let S := (filVS_gr_support_finite D).toFinset
    let T := (filVS_gr_support_finite D').toFinset
    let P := S ×ˢ T
    let addSlope : ℤ × ℤ → ℤ := fun p => p.1 + p.2
    let H := P.image addSlope
    have hconv (k : ℤ) : (Module.finrank F (Dtp.gr k) : ℤ) =
        ∑ p ∈ P with addSlope p = k,
          (Module.finrank F (D.gr p.1) : ℤ) * (Module.finrank F (D'.gr p.2) : ℤ) := by
      rw [htensgr]
      have hsupp : Function.support (fun p : ℤ × ℤ =>
          if p.1 + p.2 = k then
            (Module.finrank F (D.gr p.1) : ℤ) * (Module.finrank F (D'.gr p.2) : ℤ)
          else 0) ⊆ P := by
        intro p hp
        simp only [Function.mem_support, ne_eq] at hp
        change p ∈ P
        simp only [P, Finset.mem_product]
        constructor
        · apply (filVS_gr_support_finite D).mem_toFinset.mpr
          simp only [Function.mem_support]
          by_contra hz
          simp [hz] at hp
        · apply (filVS_gr_support_finite D').mem_toFinset.mpr
          simp only [Function.mem_support]
          by_contra hz
          simp [hz] at hp
      rw [finsum_eq_sum_of_support_subset _ hsupp]
      rw [← Finset.sum_filter]
    have filVS_gr_support_finiteTensor :
        Function.support (fun k : ℤ => (Module.finrank F (Dtp.gr k) : ℤ)) ⊆ H := by
      intro k hk
      have hsumne : (∑ p ∈ P with addSlope p = k,
          (Module.finrank F (D.gr p.1) : ℤ) * (Module.finrank F (D'.gr p.2) : ℤ)) ≠ 0 := by
        rw [← hconv k]
        exact_mod_cast (show Module.finrank F (Dtp.gr k) ≠ 0 from by
          simpa [Function.mem_support] using hk)
      obtain ⟨p, hp, hval⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsumne
      rcases Finset.mem_filter.mp hp with ⟨hpP, heq⟩
      exact Finset.mem_image.mpr ⟨p, hpP, by simpa [addSlope] using heq⟩
    have htnstp : t_H Dtp = ∑ k ∈ H,
        k * (Module.finrank F (Dtp.gr k) : ℤ) := by
      unfold t_H
      apply finsum_eq_sum_of_support_subset
      intro k hk
      have hwt : k * (Module.finrank F (Dtp.gr k) : ℤ) ≠ 0 := by
        simpa [Function.mem_support] using hk
      have hm : (Module.finrank F (Dtp.gr k) : ℤ) ≠ 0 := by
        intro hz
        simp [hz] at hwt
      exact filVS_gr_support_finiteTensor (by simpa [Function.mem_support] using hm)
    have hfiber (k : ℤ) : k * (Module.finrank F (Dtp.gr k) : ℤ) =
        ∑ p ∈ P with addSlope p = k,
          addSlope p * ((Module.finrank F (D.gr p.1) : ℤ) *
            (Module.finrank F (D'.gr p.2) : ℤ)) := by
      rw [hconv, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro p hp
      simp only [Finset.mem_filter] at hp
      rw [hp.2]
    rw [htnstp]
    calc
      (∑ k ∈ H, k * (Module.finrank F (Dtp.gr k) : ℤ)) =
          ∑ k ∈ H, ∑ p ∈ P with addSlope p = k,
            addSlope p * ((Module.finrank F (D.gr p.1) : ℤ) *
              (Module.finrank F (D'.gr p.2) : ℤ)) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [hfiber]
      _ = ∑ p ∈ P, addSlope p * ((Module.finrank F (D.gr p.1) : ℤ) *
              (Module.finrank F (D'.gr p.2) : ℤ)) := by
        exact Finset.sum_fiberwise_of_maps_to (s := P) (t := H) (g := addSlope)
          (by intro p hp; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩)
          (fun p => addSlope p * ((Module.finrank F (D.gr p.1) : ℤ) *
            (Module.finrank F (D'.gr p.2) : ℤ)))
      _ = (Module.finrank F D.carrier : ℤ) * t_H D' +
          (Module.finrank F D'.carrier : ℤ) * t_H D := by
        have hSdim : (∑ a ∈ S, (Module.finrank F (D.gr a) : ℤ)) =
            (Module.finrank F D.carrier : ℤ) := by
          have hs := finsum_eq_sum_of_support_subset
            (fun a : ℤ => (Module.finrank F (D.gr a) : ℤ)) (by
              intro a ha
              have ha' : (Module.finrank F (D.gr a) : ℤ) ≠ 0 := by
                simpa [Function.mem_support] using ha
              have hn : Module.finrank F (D.gr a) ≠ 0 := by exact_mod_cast ha'
              exact (filVS_gr_support_finite D).mem_toFinset.mpr hn)
          rw [← hs, filVS_gr_rank_sum D]
        have hTdim : (∑ b ∈ T, (Module.finrank F (D'.gr b) : ℤ)) =
            (Module.finrank F D'.carrier : ℤ) := by
          have hs := finsum_eq_sum_of_support_subset
            (fun b : ℤ => (Module.finrank F (D'.gr b) : ℤ)) (by
              intro b hb
              have hb' : (Module.finrank F (D'.gr b) : ℤ) ≠ 0 := by
                simpa [Function.mem_support] using hb
              have hn : Module.finrank F (D'.gr b) ≠ 0 := by exact_mod_cast hb'
              exact (filVS_gr_support_finite D').mem_toFinset.mpr hn)
          rw [← hs, filVS_gr_rank_sum D']
        have hSslope : (∑ a ∈ S, a * (Module.finrank F (D.gr a) : ℤ)) = t_H D := by
          unfold t_H
          symm
          exact finsum_eq_sum_of_support_subset _ (by
            intro a ha
            apply (filVS_gr_support_finite D).mem_toFinset.mpr
            simp only [Function.mem_support]
            by_contra hz
            simp [hz] at ha)
        have hTslope : (∑ b ∈ T, b * (Module.finrank F (D'.gr b) : ℤ)) = t_H D' := by
          unfold t_H
          symm
          exact finsum_eq_sum_of_support_subset _ (by
            intro b hb
            apply (filVS_gr_support_finite D').mem_toFinset.mpr
            simp only [Function.mem_support]
            by_contra hz
            simp [hz] at hb)
        have hfactor :
            (∑ a ∈ S, ∑ b ∈ T,
                (a + b) * ((Module.finrank F (D.gr a) : ℤ) *
                  (Module.finrank F (D'.gr b) : ℤ))) =
              (∑ a ∈ S, a * (Module.finrank F (D.gr a) : ℤ)) *
                  (∑ b ∈ T, (Module.finrank F (D'.gr b) : ℤ)) +
              (∑ a ∈ S, (Module.finrank F (D.gr a) : ℤ)) *
                  (∑ b ∈ T, b * (Module.finrank F (D'.gr b) : ℤ)) := by
          simp_rw [add_mul, Finset.sum_add_distrib]
          have h1 : (∑ a ∈ S, ∑ b ∈ T,
              a * ((Module.finrank F (D.gr a) : ℤ) *
                (Module.finrank F (D'.gr b) : ℤ))) =
              (∑ a ∈ S, a * (Module.finrank F (D.gr a) : ℤ)) *
                (∑ b ∈ T, (Module.finrank F (D'.gr b) : ℤ)) := by
            rw [Finset.sum_mul_sum]
            apply Finset.sum_congr rfl
            intro a ha
            apply Finset.sum_congr rfl
            intro b hb
            ring
          have h2 : (∑ a ∈ S, ∑ b ∈ T,
              b * ((Module.finrank F (D.gr a) : ℤ) *
                (Module.finrank F (D'.gr b) : ℤ))) =
              (∑ a ∈ S, (Module.finrank F (D.gr a) : ℤ)) *
                (∑ b ∈ T, b * (Module.finrank F (D'.gr b) : ℤ)) := by
            rw [Finset.sum_mul_sum]
            apply Finset.sum_congr rfl
            intro a ha
            apply Finset.sum_congr rfl
            intro b hb
            ring
          rw [h1, h2]
        rw [show P = S ×ˢ T by rfl, Finset.sum_product]
        simp only [addSlope]
        rw [hfactor, hSslope, hTdim, hSdim, hTslope]
        ring
  have hses : t_H Dse = t_H Dse' + t_H Dse'' := by
    unfold t_H
    calc
      (∑ᶠ n : ℤ, n * (Module.finrank F (Dse.gr n) : ℤ)) =
          ∑ᶠ n : ℤ,
            (n * (Module.finrank F (Dse'.gr n) : ℤ) +
              n * (Module.finrank F (Dse''.gr n) : ℤ)) := by
        apply finsum_congr
        intro n
        rw [hgrrank_add n]
        push_cast
        ring
      _ = (∑ᶠ n : ℤ, n * (Module.finrank F (Dse'.gr n) : ℤ)) +
          (∑ᶠ n : ℤ, n * (Module.finrank F (Dse''.gr n) : ℤ)) :=
        finsum_add_distrib (filVS_hodge_term_support_finite Dse') (filVS_hodge_term_support_finite Dse'')
  have hdual : t_H Dv = -t_H D := by
    unfold t_H
    calc
      (∑ᶠ n : ℤ, n * (Module.finrank F (Dv.gr n) : ℤ)) =
          ∑ᶠ n : ℤ, n * (Module.finrank F (D.gr (-n)) : ℤ) := by
            congr 1
            funext n
            rw [hdualgr n]
      _ = - (∑ᶠ n : ℤ, n * (Module.finrank F (D.gr n) : ℤ)) := by
        calc
          _ = ∑ᶠ n : ℤ, - ((-n) * (Module.finrank F (D.gr (-n)) : ℤ)) := by
            apply finsum_congr
            intro n
            ring
          _ = - (∑ᶠ n : ℤ, ((-n) * (Module.finrank F (D.gr (-n)) : ℤ))) :=
            finsum_neg_distrib _
          _ = - (∑ᶠ n : ℤ, n * (Module.finrank F (D.gr n) : ℤ)) := by
            congr 1
            exact finsum_comp_equiv (Equiv.neg ℤ)
              (f := fun n : ℤ => n * (Module.finrank F (D.gr n) : ℤ))
  exact ⟨hdual, htensor, hses⟩

end BrinonConrad_8_1_2

end PAdicHodge.Section08
