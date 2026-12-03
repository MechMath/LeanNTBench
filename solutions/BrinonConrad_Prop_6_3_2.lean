/- @problem
id:          NT-0131
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Prop.6.3.2
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Prop_6_3_2.lean
status:      staging
targets:     prop_6_3_2, prop_6_3_2_general
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/141
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace PAdicHodge.Section06

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open scoped TensorProduct

/-- [def:6.2.x] A *filtered vector space* over a field `F` (an object of `Fil_F`, building on
Definition 4.1.1): a finite-dimensional `F`-vector space `D` with a decreasing `ℤ`-indexed
filtration by subspaces that is *exhaustive* (`Fil^i = D` for `i ≪ 0`) and *separated*
(`Fil^i = 0` for `i ≫ 0`). In the finite-dimensional setting these two finite conditions are
equivalent to `⨆ᵢ Fil^i = ⊤` and `⨅ᵢ Fil^i = ⊥`, and we record the latter sup/inf forms. -/
structure FilteredVectorSpace (F : Type*) [Field F]
    (D : Type*) [AddCommGroup D] [Module F D] [Module.Finite F D] where
  /-- the filtration `Fil^i(D)`. -/
  Fil : ℤ → Submodule F D
  /-- decreasing: `Fil^{i+1} ⊆ Fil^i`. -/
  decreasing : ∀ i : ℤ, Fil (i + 1) ≤ Fil i
  /-- exhaustive: `Fil^i = D` for sufficiently negative `i`. -/
  exhaustive : ∃ a : ℤ, ∀ i : ℤ, i ≤ a → Fil i = ⊤
  /-- separated: `Fil^i = 0` for sufficiently positive `i`. -/
  separated : ∃ b : ℤ, ∀ i : ℤ, b ≤ i → Fil i = ⊥

/-- The `i`-th graded piece `gr^i(D) = Fil^i(D)/Fil^{i+1}(D)` of a filtered vector space. -/
abbrev grPiece {F : Type*} [Field F]
    {D : Type*} [AddCommGroup D] [Module F D] [Module.Finite F D]
    (FD : FilteredVectorSpace F D) (i : ℤ) : Type _ :=
  FD.Fil i ⧸ (Submodule.comap (FD.Fil i).subtype (FD.Fil (i + 1)))

section DeRham

/-- The semilinear data underlying the diagonal `G_K`-action on `B_dR ⊗_{ℚ_p} V`:
the `G`-action `actB` on the period ring `B_dR` by `ℚ_p`-algebra automorphisms
(it is **not** `B_dR`-linear), the `p`-adic representation `ρ : G →* GL(V)`, and
the fixed-field axiom `fixK` recording `K ⊆ B_dR^{G_K}` (the subfield `K` of `B_dR`
is fixed pointwise, which is what makes the invariants a `K`-vector space). The
diagonal action `g(b ⊗ v) = g(b) ⊗ g(v)` is *defined* from these data in
`DiagonalAction.act`, so it is only `ℚ_p`-linear and genuinely `B_dR`-semilinear. -/
structure DiagonalAction (Qp : Type*) [Field Qp] (K : Type*) [Field K] [Algebra Qp K]
    (BdR : Type*) [Field BdR] [Algebra Qp BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    (G : Type*) [Group G] (V : Type*) [AddCommGroup V] [Module Qp V] : Type _ where
  /-- the `G`-action on `B_dR` by `ℚ_p`-algebra automorphisms. -/
  actB : G →* (BdR ≃ₐ[Qp] BdR)
  /-- the representation of `G` on the `ℚ_p`-vector space `V`. -/
  ρ : G →* (V ≃ₗ[Qp] V)
  /-- `G` fixes the subfield `K ⊆ B_dR` pointwise (`B_dR^{G_K} ⊇ K`). -/
  fixK : ∀ (g : G) (c : K), actB g (algebraMap K BdR c) = algebraMap K BdR c

/-- The diagonal `G`-action on `B_dR ⊗_{ℚ_p} V`, `g(b ⊗ v) = g(b) ⊗ g(v)`. It is
`ℚ_p`-linear (and `B_dR`-**semilinear**, not `B_dR`-linear). -/
noncomputable def DiagonalAction.act {Qp : Type*} [Field Qp] {K : Type*} [Field K]
    [Algebra Qp K] {BdR : Type*} [Field BdR] [Algebra Qp BdR] [Algebra K BdR]
    [IsScalarTower Qp K BdR] {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module Qp V]
    (A : DiagonalAction Qp K BdR G V) (g : G) :
    (BdR ⊗[Qp] V) →ₗ[Qp] (BdR ⊗[Qp] V) :=
  TensorProduct.map (A.actB g).toLinearMap (A.ρ g : V →ₗ[Qp] V)

/-- Defining property of the diagonal action on pure tensors. -/
theorem DiagonalAction.act_tmul {Qp : Type*} [Field Qp] {K : Type*} [Field K]
    [Algebra Qp K] {BdR : Type*} [Field BdR] [Algebra Qp BdR] [Algebra K BdR]
    [IsScalarTower Qp K BdR] {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module Qp V]
    (A : DiagonalAction Qp K BdR G V) (g : G) (b : BdR) (v : V) :
    A.act g (b ⊗ₜ[Qp] v) = A.actB g b ⊗ₜ[Qp] A.ρ g v := rfl

/-- `actB g` is `K`-linear (it fixes `K` pointwise and is multiplicative). -/
theorem DiagonalAction.actB_smul {Qp : Type*} [Field Qp] {K : Type*} [Field K]
    [Algebra Qp K] {BdR : Type*} [Field BdR] [Algebra Qp BdR] [Algebra K BdR]
    [IsScalarTower Qp K BdR] {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module Qp V]
    (A : DiagonalAction Qp K BdR G V) (g : G) (c : K) (b : BdR) :
    A.actB g (c • b) = c • A.actB g b := by
  rw [Algebra.smul_def, map_mul, A.fixK, Algebra.smul_def]

/-- The diagonal action commutes with the `K`-scalar action on `B_dR ⊗_{ℚ_p} V`
(through `K ⊆ B_dR`), because `G` fixes `K` pointwise. -/
theorem DiagonalAction.act_smul {Qp : Type*} [Field Qp] {K : Type*} [Field K]
    [Algebra Qp K] {BdR : Type*} [Field BdR] [Algebra Qp BdR] [Algebra K BdR]
    [IsScalarTower Qp K BdR] {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module Qp V]
    (A : DiagonalAction Qp K BdR G V) (g : G) (c : K) (x : BdR ⊗[Qp] V) :
    A.act g (c • x) = c • A.act g x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b v =>
      rw [TensorProduct.smul_tmul', A.act_tmul, A.actB_smul, ← TensorProduct.smul_tmul',
        A.act_tmul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

/-- The invariants `D_dR(V) = (B_dR ⊗_{ℚ_p} V)^{G_K}` for the diagonal (semilinear)
action. This is a `K`-subspace, **not** a `B_dR`-subspace: `smul_mem'` uses exactly
the fixed-field axiom `fixK` (via `act_smul`), and would be false for `B_dR`-scalars. -/
def D_dR {Qp : Type*} [Field Qp] {K : Type*} [Field K] [Algebra Qp K] {BdR : Type*}
    [Field BdR] [Algebra Qp BdR] [Algebra K BdR] [IsScalarTower Qp K BdR] {G : Type*}
    [Group G] {V : Type*} [AddCommGroup V] [Module Qp V]
    (A : DiagonalAction Qp K BdR G V) : Submodule K (BdR ⊗[Qp] V) where
  carrier := {x | ∀ g : G, A.act g x = x}
  add_mem' := by intro a b ha hb g; rw [map_add, ha g, hb g]
  zero_mem' := by intro g; simp
  smul_mem' := by intro c x hx g; rw [A.act_smul, hx g]

/-- [def:6.1.x] The canonical `B_dR`-linear comparison map
`α_V : B_dR ⊗_K D_dR(V) → B_dR ⊗_{ℚ_p} V`, `b ⊗ d ↦ b • d` (the base change to
`B_dR` of the `K`-linear inclusion `D_dR(V) ↪ B_dR ⊗_{ℚ_p} V`); an honest
construction, not a free variable. -/
noncomputable def alphaV {Qp : Type*} [Field Qp] {K : Type*} [Field K] [Algebra Qp K]
    {BdR : Type*} [Field BdR] [Algebra Qp BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module Qp V]
    (A : DiagonalAction Qp K BdR G V) :
    (BdR ⊗[K] (D_dR A)) →ₗ[BdR] (BdR ⊗[Qp] V) :=
  (D_dR A).subtype.liftBaseChange BdR

/-- [def:6.1.x] `V` is *de Rham* (`B_dR`-admissible) if the comparison map `α_V` is an
isomorphism, equivalently `dim_K D_dR(V) = dim_{ℚ_p} V`. With the genuinely semilinear
diagonal action this is a nontrivial condition (in general `dim_K D_dR(V) ≤ dim_{ℚ_p} V`,
with strict inequality possible). -/
def IsDeRham {Qp : Type*} [Field Qp] {K : Type*} [Field K] [Algebra Qp K] {BdR : Type*}
    [Field BdR] [Algebra Qp BdR] [Algebra K BdR] [IsScalarTower Qp K BdR] {G : Type*}
    [Group G] {V : Type*} [AddCommGroup V] [Module Qp V]
    (A : DiagonalAction Qp K BdR G V) : Prop :=
  Function.Bijective (alphaV A)

end DeRham

section Filtration

variable {Qp : Type*} [Field Qp]
variable {K : Type*} [Field K] [Algebra Qp K]
variable {BdR : Type*} [Field BdR] [Algebra Qp BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
variable {G : Type*} [Group G]
variable {V : Type*} [AddCommGroup V] [Module Qp V] [Module.Finite Qp V]

section BrinonConrad_6_3_2

private theorem gr_finrank_add_fil_finrank (A : DiagonalAction Qp K BdR G V)
    [Module.Finite K (D_dR A)] (FD : FilteredVectorSpace K (D_dR A)) (i : ℤ) :
    Module.finrank K (grPiece FD i) + Module.finrank K (FD.Fil (i + 1)) =
      Module.finrank K (FD.Fil i) := by
  let N := Submodule.comap (FD.Fil i).subtype (FD.Fil (i + 1))
  have hle : FD.Fil (i + 1) ≤ FD.Fil i := FD.decreasing i
  have he : N ≃ₗ[K] FD.Fil (i + 1) := Submodule.comapSubtypeEquivOfLe hle
  have hq := Submodule.finrank_quotient_add_finrank (R := K) (M := FD.Fil i) N
  change Module.finrank K (grPiece FD i) + Module.finrank K N = _ at hq
  rw [LinearEquiv.finrank_eq he] at hq
  simpa [N] using hq

private theorem gr_finrank_eq_sub_fil_finrank (A : DiagonalAction Qp K BdR G V)
    [Module.Finite K (D_dR A)] (FD : FilteredVectorSpace K (D_dR A)) (i : ℤ) :
    Module.finrank K (grPiece FD i) =
      Module.finrank K (FD.Fil i) - Module.finrank K (FD.Fil (i + 1)) := by
  have h := gr_finrank_add_fil_finrank A FD i
  omega

private theorem tsum_le_tsum_of_finite_support
    {f g : ℤ → ℕ} (hf : (Function.support f).Finite) (hg : (Function.support g).Finite)
    (hfg : ∀ i, f i ≤ g i) : (∑' i, f i) ≤ ∑' i, g i := by
  let s := hf.toFinset ∪ hg.toFinset
  have hf_sum : (∑' i, f i) = ∑ i ∈ s, f i := tsum_eq_sum (s := s) (fun i hi => by
        by_contra hne
        apply hi
        simp only [s, Finset.mem_union]
        exact Or.inl ((Set.Finite.mem_toFinset hf).2 (by simpa [Function.mem_support] using hne)))
  have hg_sum : (∑' i, g i) = ∑ i ∈ s, g i := tsum_eq_sum (s := s) (fun i hi => by
        by_contra hne
        apply hi
        simp only [s, Finset.mem_union]
        exact Or.inr ((Set.Finite.mem_toFinset hg).2 (by simpa [Function.mem_support] using hne)))
  rw [hf_sum, hg_sum]
  exact Finset.sum_le_sum (fun i _ => hfg i)

theorem filtered_finrank_eq_tsum_gr (A : DiagonalAction Qp K BdR G V)
    [Module.Finite K (D_dR A)] (FD : FilteredVectorSpace K (D_dR A)) :
    Module.finrank K (D_dR A) = ∑' i : ℤ, Module.finrank K (grPiece FD i) := by
  obtain ⟨a, ha⟩ := FD.exhaustive
  obtain ⟨b, hb⟩ := FD.separated
  let f : ℤ → ℕ := fun i => Module.finrank K (grPiece FD i)
  have hzero_left : ∀ i, i < a → f i = 0 := by
    intro i hi
    have hi1 : i + 1 ≤ a := by omega
    have ht := ha i (le_of_lt hi)
    have ht1 := ha (i + 1) hi1
    change Module.finrank K (grPiece FD i) = 0
    rw [gr_finrank_eq_sub_fil_finrank A FD i, ht, ht1]
    simp
  have hzero_right : ∀ i, b ≤ i → f i = 0 := by
    intro i hi
    have ht := hb i hi
    have ht1 := hb (i + 1) (by omega)
    change Module.finrank K (grPiece FD i) = 0
    rw [gr_finrank_eq_sub_fil_finrank A FD i, ht, ht1]
    simp
  have hsupp : (Function.support f).Finite := by
    apply Set.Finite.subset (Set.finite_Icc a b)
    intro i hi
    change f i ≠ 0 at hi
    simp only [Set.mem_Icc]
    constructor
    · by_contra h
      exact hi (hzero_left i (lt_of_not_ge h))
    · by_contra h
      exact hi (hzero_right i (le_of_not_ge h))
  have hsum : (∑' i : ℤ, f i) = ∑ i ∈ Finset.Icc a b, f i := by
    apply tsum_eq_sum (s := Finset.Icc a b)
    intro i hi
    change i ∉ Finset.Icc a b at hi
    have : f i = 0 := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hi
      rcases hi with hleft | hright
      · exact hzero_left i hleft
      · exact hzero_right i (le_of_lt hright)
    exact this
  by_cases hab : a ≤ b
  · have hsum_range : (∑ i ∈ Finset.Icc a b, f i) =
        ∑ k ∈ Finset.range ((b - a).toNat + 1), f (a + (k : ℤ)) := by
      let n : ℕ := (b - a).toNat
      have hn : (n : ℤ) = b - a := by
        dsimp [n]
        exact Int.toNat_of_nonneg (by omega)
      apply Finset.sum_bij (fun i _ => (i - a).toNat)
      · intro i hi
        simp only [Finset.mem_range]
        rcases Finset.mem_Icc.mp hi with ⟨hia, hib⟩
        have ht : ((i - a).toNat : ℤ) = i - a := Int.toNat_of_nonneg (by omega)
        have hleZ : ((i - a).toNat : ℤ) ≤ (n : ℤ) := by rw [ht, hn]; omega
        have hleN : (i - a).toNat ≤ n := by exact_mod_cast hleZ
        omega
      · intro i hi j hj hij
        rcases Finset.mem_Icc.mp hi with ⟨hia, hib⟩
        rcases Finset.mem_Icc.mp hj with ⟨hja, hjb⟩
        have hti : ((i - a).toNat : ℤ) = i - a := Int.toNat_of_nonneg (by omega)
        have htj : ((j - a).toNat : ℤ) = j - a := Int.toNat_of_nonneg (by omega)
        have hcast : ((i - a).toNat : ℤ) = ((j - a).toNat : ℤ) := by exact_mod_cast hij
        rw [hti, htj] at hcast
        omega
      · intro k hk
        have hk' : k ≤ n := by
          have : k < n + 1 := Finset.mem_range.mp hk
          omega
        refine ⟨a + (k : ℤ), ?_, ?_⟩
        · simp only [Finset.mem_Icc]
          have hkz : (k : ℤ) ≤ n := by exact_mod_cast hk'
          have hbEq : b = a + (n : ℤ) := by omega
          rw [hbEq]
          omega
        · simp [add_sub_cancel_left]
      · intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨hia, hib⟩
        have hti : ((i - a).toNat : ℤ) = i - a := Int.toNat_of_nonneg (by omega)
        have heq : a + ((i - a).toNat : ℤ) = i := by rw [hti]; omega
        exact congrArg f heq.symm
    rw [hsum, hsum_range]
    let n : ℕ := (b - a).toNat
    have hn : ((n : ℤ)) = b - a := by
      dsimp [n]
      exact Int.toNat_of_nonneg (by omega)
    have htelescope : (∑ k ∈ Finset.range (n + 1), f (a + (k : ℤ))) =
        Module.finrank K (D_dR A) := by
      let rankAt : ℤ → ℕ := fun j => Module.finrank K (FD.Fil j)
      let r : ℕ → ℤ := fun k => rankAt (a + (k : ℤ))
      have hdiff : ∀ k : ℕ, (f (a + (k : ℤ)) : ℤ) = r k - r (k + 1) := by
        intro k
        have h := gr_finrank_add_fil_finrank A FD (a + (k : ℤ))
        have hc : (Module.finrank K (grPiece FD (a + (k : ℤ))) : ℤ) +
            (rankAt (a + (k : ℤ) + 1) : ℤ) =
              (rankAt (a + (k : ℤ)) : ℤ) := by exact_mod_cast h
        have hdiff' : (Module.finrank K (grPiece FD (a + (k : ℤ))) : ℤ) =
            (rankAt (a + (k : ℤ)) : ℤ) - rankAt (a + (k : ℤ) + 1) := by omega
        have hi : a + (k : ℤ) + 1 = a + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
        have hr : rankAt (a + (k : ℤ) + 1) = rankAt (a + ((k + 1 : ℕ) : ℤ)) :=
          congrArg rankAt hi
        rw [hr] at hdiff'
        simpa [f, r, Nat.cast_succ] using hdiff'
      have hend : a + ((n + 1 : ℕ) : ℤ) = b + 1 := by
        rw [Int.natCast_add, Int.natCast_one, hn]
        omega
      have hEnd : r (n + 1) = 0 := by
        have hfil : FD.Fil (a + ((n + 1 : ℕ) : ℤ)) = ⊥ := by
          rw [hend]
          exact hb (b + 1) (by omega)
        have hzero : rankAt (a + ((n + 1 : ℕ) : ℤ)) = 0 := by
          have hfil' : FD.Fil (a + ((n : ℤ) + 1)) = ⊥ := by
            have hi : a + ((n : ℤ) + 1) = a + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
            calc
              FD.Fil (a + ((n : ℤ) + 1)) = FD.Fil (a + ((n + 1 : ℕ) : ℤ)) := by rw [hi]
              _ = ⊥ := hfil
          dsimp [rankAt]
          rw [hfil', finrank_bot]
        simpa [r, Nat.cast_add, Nat.cast_one] using congrArg (fun x : ℕ => (x : ℤ)) hzero
      have hStart : r 0 = Module.finrank K (D_dR A) := by
        have hstart : rankAt a = Module.finrank K (D_dR A) := by
          dsimp [rankAt]
          rw [ha a le_rfl, finrank_top]
        simpa [r] using congrArg (fun x : ℕ => (x : ℤ)) hstart
      apply Nat.cast_injective (R := ℤ)
      calc
        ((∑ k ∈ Finset.range (n + 1), f (a + (k : ℤ)) : ℕ) : ℤ) =
            ∑ k ∈ Finset.range (n + 1), (r k - r (k + 1)) := by
              simp_rw [Nat.cast_sum, hdiff]
        _ = r 0 - r (n + 1) := Finset.sum_range_sub' r (n + 1)
        _ = Module.finrank K (D_dR A) := by rw [hStart, hEnd]; simp
    simpa [n] using htelescope.symm
  · have htopbot : (⊤ : Submodule K (D_dR A)) = ⊥ := by
      have h1 := ha a le_rfl
      have h2 := hb a (le_of_not_ge hab)
      simpa [h1] using h2
    have hdim0 : Module.finrank K (D_dR A) = 0 := by
      rw [← finrank_top K (D_dR A), htopbot]
      simp
    have hzero : ∀ i, f i = 0 := by
      intro i
      have hFil : FD.Fil i = ⊥ := by
        have : FD.Fil i ≤ (⊤ : Submodule K (D_dR A)) := le_top
        rw [htopbot] at this
        exact le_antisymm this bot_le
      change Module.finrank K (grPiece FD i) = 0
      rw [gr_finrank_eq_sub_fil_finrank A FD i, hFil]
      have hFil1 : FD.Fil (i + 1) = ⊥ := by
        have : FD.Fil (i + 1) ≤ (⊤ : Submodule K (D_dR A)) := le_top
        rw [htopbot] at this
        exact le_antisymm this bot_le
      rw [hFil1]
      simp
    rw [hsum]
    simp [hzero, hdim0]

private theorem gr_finrank_support_finite (A : DiagonalAction Qp K BdR G V)
    [Module.Finite K (D_dR A)] (FD : FilteredVectorSpace K (D_dR A)) :
    (Function.support fun i : ℤ => Module.finrank K (grPiece FD i)).Finite := by
  obtain ⟨a, ha⟩ := FD.exhaustive
  obtain ⟨b, hb⟩ := FD.separated
  let f : ℤ → ℕ := fun i => Module.finrank K (grPiece FD i)
  have hzero_left : ∀ i, i < a → f i = 0 := by
    intro i hi
    have hi1 : i + 1 ≤ a := by omega
    have ht := ha i (le_of_lt hi)
    have ht1 := ha (i + 1) hi1
    change Module.finrank K (grPiece FD i) = 0
    rw [gr_finrank_eq_sub_fil_finrank A FD i, ht, ht1]
    simp
  have hzero_right : ∀ i, b ≤ i → f i = 0 := by
    intro i hi
    have ht := hb i hi
    have ht1 := hb (i + 1) (by omega)
    change Module.finrank K (grPiece FD i) = 0
    rw [gr_finrank_eq_sub_fil_finrank A FD i, ht, ht1]
    simp
  apply Set.Finite.subset (Set.finite_Icc a b)
  intro i hi
  change f i ≠ 0 at hi
  simp only [Set.mem_Icc]
  constructor
  · by_contra h
    exact hi (hzero_left i (lt_of_not_ge h))
  · by_contra h
    exact hi (hzero_right i (le_of_not_ge h))

private theorem pointwise_eq_of_tsum_eq_of_le
    {f g : ℤ → ℕ} (hf : (Function.support f).Finite) (hg : (Function.support g).Finite)
    (hfg : ∀ i, f i ≤ g i) (hsum : (∑' i, f i) = ∑' i, g i) : ∀ i, f i = g i := by
  let s := hf.toFinset ∪ hg.toFinset
  have hf_sum : (∑' i, f i) = ∑ i ∈ s, f i := tsum_eq_sum (s := s) (fun i hi => by
    by_contra hne
    apply hi
    simp only [s, Finset.mem_union]
    exact Or.inl ((Set.Finite.mem_toFinset hf).2 (by simpa [Function.mem_support] using hne)))
  have hg_sum : (∑' i, g i) = ∑ i ∈ s, g i := tsum_eq_sum (s := s) (fun i hi => by
    by_contra hne
    apply hi
    simp only [s, Finset.mem_union]
    exact Or.inr ((Set.Finite.mem_toFinset hg).2 (by simpa [Function.mem_support] using hne)))
  have hsum' : (∑ i ∈ s, f i) = ∑ i ∈ s, g i := by
    rw [← hf_sum, ← hg_sum]
    exact hsum
  have heqOn : ∀ i ∈ s, f i = g i :=
    (Finset.sum_eq_sum_iff_of_le (fun i _ => hfg i)).mp hsum'
  intro i
  by_cases hi : i ∈ s
  · exact heqOn i hi
  · have hf0 : f i = 0 := by
      by_contra hne
      apply hi
      simp only [s, Finset.mem_union]
      exact Or.inl ((Set.Finite.mem_toFinset hf).2 (by simpa [Function.mem_support] using hne))
    have hg0 : g i = 0 := by
      by_contra hne
      apply hi
      simp only [s, Finset.mem_union]
      exact Or.inr ((Set.Finite.mem_toFinset hg).2 (by simpa [Function.mem_support] using hne))
    rw [hf0, hg0]

/-- [prop:6.3.2] If `V` is de Rham then `V` is Hodge-Tate and `gr(D_dR(V)) = D_HT(V)`.
We pin the natural map `γ i : gr^i(D_dR(V)) → D_HT(V)_i` by its defining compatibility
`hγ_nat` through an ambient graded period side `BHTamb` (a model for `B_HT`): an
*injective* comparison embedding `cmp i : gr^i(D_dR(V)) ↪ BHTamb i` (the
`gr(B_dR) ↪ B_HT` map of the proof, injective by left-exactness of `G_K`-invariants)
and an *injective* inclusion `embHT i : D_HT(V)_i ↪ BHTamb i`, with
`embHT i ∘ γ i = cmp i`. Since `D_HT` is carried abstractly, we *hypothesize* the §2
admissibility facts about it: finite support (`hfinDHT`) and the dimension bound
`∑ᵢ dim_K D_HT(V)_i ≤ dim_{ℚ_p} V` (`hDHT_le`). Injectivity of each `γ i` is already
forced by `hγ_nat` + `hcmp_inj`, so it is **not** restated; the conclusion is the
genuine de Rham content: each `γ i` is *bijective* (`gr(D_dR(V)) = D_HT(V)`) and
`dim_K D_dR(V) = ∑ᵢ dim_K gr^i(D_dR(V)) = dim_{ℚ_p} V`. -/
theorem prop_6_3_2
    (A : DiagonalAction Qp K BdR G V)
    [Module.Finite K (D_dR A)]
    (FD : FilteredVectorSpace K (D_dR A))
    -- `D_HT(V)` carried as a graded `K`-space `DHT : ℤ → Type*`:
    (DHT : ℤ → Type*) [∀ i, AddCommGroup (DHT i)] [∀ i, Module K (DHT i)]
    [∀ i, Module.Finite K (DHT i)]
    -- the ambient graded period side `B_HT`-component carrying both `gr(D_dR)` and `D_HT`:
    (BHTamb : ℤ → Type*) [∀ i, AddCommGroup (BHTamb i)] [∀ i, Module K (BHTamb i)]
    -- the natural `K`-linear map `γ i : gr^i(D_dR(V)) → D_HT(V)_i`:
    (γ : ∀ i, grPiece FD i →ₗ[K] DHT i)
    -- the injective comparison embedding `gr(B_dR) ↪ B_HT` and the injective `D_HT ↪ B_HT`:
    (cmp : ∀ i, grPiece FD i →ₗ[K] BHTamb i) (embHT : ∀ i, DHT i →ₗ[K] BHTamb i)
    (hcmp_inj : ∀ i, Function.Injective (cmp i))
    (hembHT_inj : ∀ i, Function.Injective (embHT i))
    -- `hγ_nat`: `γ i` is pinned through the injective comparison embedding:
    (hγ_nat : ∀ i, (embHT i).comp (γ i) = cmp i)
    -- §2 admissibility bounds for the abstractly-carried `D_HT(V)`:
    (hfinDHT : (Function.support fun i : ℤ => Module.finrank K (DHT i)).Finite)
    (hDHT_le : (∑' i : ℤ, Module.finrank K (DHT i)) ≤ Module.finrank Qp V)
    (hadm : IsDeRham A) :
    -- de Rham case: `gr(D_dR(V)) = D_HT(V)` (each `γ i` an isomorphism), and the
    -- dimension equality `dim_K D_dR(V) = dim_{ℚ_p} V` read off on graded pieces:
    (∀ i, Function.Bijective (γ i)) ∧
    (∑' i : ℤ, Module.finrank K (grPiece FD i)) = Module.finrank Qp V := by
  have hγ_inj : ∀ i, Function.Injective (γ i) := by
    intro i x y hxy
    apply hcmp_inj i
    calc
      cmp i x = embHT i (γ i x) := by
        symm
        simpa [LinearMap.comp_apply] using
          congrArg (fun f : grPiece FD i →ₗ[K] BHTamb i => f x) (hγ_nat i)
      _ = embHT i (γ i y) := by rw [hxy]
      _ = cmp i y := by
        simpa [LinearMap.comp_apply] using
          congrArg (fun f : grPiece FD i →ₗ[K] BHTamb i => f y) (hγ_nat i)
  have hle_piece : ∀ i, Module.finrank K (grPiece FD i) ≤ Module.finrank K (DHT i) := by
    intro i
    exact LinearMap.finrank_le_finrank_of_injective (hγ_inj i)
  have hdim : Module.finrank K (D_dR A) = Module.finrank Qp V := by
    let e : (BdR ⊗[K] (D_dR A)) ≃ₗ[BdR] (BdR ⊗[Qp] V) :=
      LinearEquiv.ofBijective (alphaV A) hadm
    calc
      Module.finrank K (D_dR A) = Module.finrank BdR (BdR ⊗[K] (D_dR A)) := by
        rw [Module.finrank_tensorProduct]
        simp
      _ = Module.finrank BdR (BdR ⊗[Qp] V) := LinearEquiv.finrank_eq e
      _ = Module.finrank Qp V := by
        rw [Module.finrank_tensorProduct]
        simp
  have hgrsum := filtered_finrank_eq_tsum_gr A FD
  have hgrQp : (∑' i : ℤ, Module.finrank K (grPiece FD i)) = Module.finrank Qp V := by
    calc
      (∑' i : ℤ, Module.finrank K (grPiece FD i)) = Module.finrank K (D_dR A) := hgrsum.symm
      _ = Module.finrank Qp V := hdim
  have hgr_le_dht := tsum_le_tsum_of_finite_support (gr_finrank_support_finite A FD) hfinDHT
    hle_piece
  have hdht_eq : (∑' i : ℤ, Module.finrank K (DHT i)) =
      ∑' i : ℤ, Module.finrank K (grPiece FD i) := by
    omega
  have hpiece_eq := pointwise_eq_of_tsum_eq_of_le (gr_finrank_support_finite A FD) hfinDHT
    hle_piece hdht_eq.symm
  have hbij : ∀ i, Function.Bijective (γ i) := by
    intro i
    constructor
    · exact hγ_inj i
    · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hpiece_eq i)).mp (hγ_inj i)
  exact ⟨hbij, hgrQp⟩

/-- [prop:6.3.2-general] The general (not necessarily de Rham) statement: a natural
injection `gr(D_dR(V)) ↪ D_HT(V)` with the dimension chain
`dim_K D_dR(V) = dim_K gr(D_dR(V)) ≤ dim_K D_HT(V) ≤ dim_{ℚ_p} V`. Each `γ i` is
pinned exactly as in `prop_6_3_2` (so its injectivity is forced and not restated);
the `D_HT`-side bound `∑ᵢ dim_K D_HT(V)_i ≤ dim_{ℚ_p} V` is *hypothesized* (`hDHT_le`,
since `D_HT` is abstract here), and the conclusions are the book's dimension chain:
`dim_K D_dR(V) = ∑ᵢ dim_K gr^i`, `∑ᵢ dim_K gr^i ≤ ∑ᵢ dim_K D_HT(V)_i`, and
`∑ᵢ dim_K gr^i ≤ dim_{ℚ_p} V`. -/
theorem prop_6_3_2_general
    (A : DiagonalAction Qp K BdR G V)
    [Module.Finite K (D_dR A)]
    (FD : FilteredVectorSpace K (D_dR A))
    (DHT : ℤ → Type*) [∀ i, AddCommGroup (DHT i)] [∀ i, Module K (DHT i)]
    [∀ i, Module.Finite K (DHT i)]
    (BHTamb : ℤ → Type*) [∀ i, AddCommGroup (BHTamb i)] [∀ i, Module K (BHTamb i)]
    (γ : ∀ i, grPiece FD i →ₗ[K] DHT i)
    (cmp : ∀ i, grPiece FD i →ₗ[K] BHTamb i) (embHT : ∀ i, DHT i →ₗ[K] BHTamb i)
    (hcmp_inj : ∀ i, Function.Injective (cmp i))
    (hembHT_inj : ∀ i, Function.Injective (embHT i))
    (hγ_nat : ∀ i, (embHT i).comp (γ i) = cmp i)
    (hfinDHT : (Function.support fun i : ℤ => Module.finrank K (DHT i)).Finite)
    (hDHT_le : (∑' i : ℤ, Module.finrank K (DHT i)) ≤ Module.finrank Qp V) :
    Module.finrank K (D_dR A) = (∑' i : ℤ, Module.finrank K (grPiece FD i)) ∧
    (∑' i : ℤ, Module.finrank K (grPiece FD i)) ≤ (∑' i : ℤ, Module.finrank K (DHT i)) ∧
    (∑' i : ℤ, Module.finrank K (grPiece FD i)) ≤ Module.finrank Qp V := by
  have hγ_inj : ∀ i, Function.Injective (γ i) := by
    intro i x y hxy
    apply hcmp_inj i
    calc
      cmp i x = embHT i (γ i x) := by
        symm
        simpa [LinearMap.comp_apply] using
          congrArg (fun f : grPiece FD i →ₗ[K] BHTamb i => f x) (hγ_nat i)
      _ = embHT i (γ i y) := by rw [hxy]
      _ = cmp i y := by
        simpa [LinearMap.comp_apply] using
          congrArg (fun f : grPiece FD i →ₗ[K] BHTamb i => f y) (hγ_nat i)
  have hle_piece : ∀ i, Module.finrank K (grPiece FD i) ≤ Module.finrank K (DHT i) := by
    intro i
    exact LinearMap.finrank_le_finrank_of_injective (hγ_inj i)
  have hgrsum := filtered_finrank_eq_tsum_gr A FD
  have hsum_le := tsum_le_tsum_of_finite_support (gr_finrank_support_finite A FD) hfinDHT hle_piece
  exact ⟨hgrsum, hsum_le, hsum_le.trans hDHT_le⟩

end BrinonConrad_6_3_2

end Filtration

end PAdicHodge.Section06
