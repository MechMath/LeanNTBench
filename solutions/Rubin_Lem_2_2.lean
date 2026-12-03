/- @problem
id:          NT-0380
book:        Rubin
source:      Rubin, Euler Systems, Ch. I-II, Lem.2.2
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Rubin_Lem_2_2.lean
status:      staging
targets:     lem_2_2
interface:   conditional
issue:       https://github.com/EonMath/LeanNTBench/issues/1
reviewed_by:
defects:
-/
import Mathlib

set_option autoImplicit false

namespace Rubin.EulerSystemsBenchmark

open scoped Classical

section Rubin_2_2

/-- Interface of standard Galois-cohomology inputs for Rubin, *Euler Systems*, Lemma 2.2.

Intended reading of the abstract carriers (for a field `K`, `O` the ring of integers of a
finite extension `Φ` of `ℚ_p`, `T` a free finitely generated `O`-module with continuous
`G_K`-action, `V = T ⊗_O Φ`, `W = V/T`, and `W_M` the `M`-torsion of `W`, `W_M ≅ T/MT`):
`VGK = V^{G_K}`, `WGK = W^{G_K}`, `WGKmodM = W^{G_K}/M·W^{G_K}`, `H1WM = H^1(K,W_M)`,
`H1W = H^1(K,W)`, `H1WmodM = H^1(K,W)_M` (the `M`-torsion of `H^1(K,W)`), `H1T = H^1(K,T)`,
`H1Ttors = H^1(K,T)_tors` (the `O`-torsion of `H^1(K,T)`), and the field `H1V = H^1(K,V)`.
Continuous Galois cohomology and its connecting maps are absent from Mathlib, so the
standard inputs to the lemma are axiomatized as fields; every field is a true statement
about the intended objects.

Field groups:

1. LES of `(1) : 0 → W_M → W →^{·M} W → 0` (the exactness of `(1)` itself uses the
   divisibility of `W`, which is thereby absorbed into this group): the segment
   `W^{G_K} →^{·M} W^{G_K} →^{d1} H^1(K,W_M) →^{iota} H^1(K,W) →^{MH} H^1(K,W)`, exact at
   each interior node (`exact_smulM_d1`, `exact_d1_iota`, `exact_iota_MH`), where
   `smulWGK` is the `O`-action on `W^{G_K}`, `d1` the connecting map, `iota` the map
   induced by `W_M ↪ W`, and `MH` multiplication by `M` on `H^1(K,W)`.

2. Pinning of `α` and `β` as the induced maps: `proj` is the surjective quotient map
   `W^{G_K} → W^{G_K}/M·W^{G_K}` with kernel `M·W^{G_K}` (`proj_surjective`,
   `exact_smulM_proj`) and `α ∘ proj = d1` (`alpha_proj`); `epsW` is the inclusion
   `H^1(K,W)_M ↪ H^1(K,W)` whose image is exactly the `M`-torsion `ker MH`
   (`epsW_injective`, `exact_epsW_MH`), and `β` is `iota` corestricted along it
   (`beta_epsW`).

3. LES of the bottom row of `(2)`, `0 → T → V → W → 0`: the segment
   `V^{G_K} →^{γ} W^{G_K} →^{d2} H^1(K,T) →^{jmap} H^1(K,V)`, exact at each interior node
   (`exact_gamma_d2`, `exact_d2_jmap`), with `d2` the connecting map and `jmap` the map
   induced by `T ↪ V`.

4. Structural facts (from which `im d2 = H^1(K,T)_tors` is derived, not granted):
   `H^1(K,V)` is a `Φ`-vector space, hence nonzero elements of `O` act injectively on it
   (`smulV`, `smulV_torsionfree`); `jmap` and `d2` are `O`-linear (`jmap_smul`,
   `d2_smul`); and `W^{G_K}` is an `O`-torsion module, since `W = V/T` is
   (`WGK_torsion`).

5. Pinning of `tors` and `δ`: `tors` is the `O`-torsion subgroup of `H^1(K,T)` by its
   defining property (`torsSpec`); `eT` identifies the abstract carrier `H1Ttors` with
   `tors` (`eT_injective`, `eT_range`); and `δ` is the connecting map `d2` corestricted
   to the torsion subgroup (`delta_eT`).

6. Top row of `(2)`, `0 → T →^{·M} T → T/MT ≅ W_M → 0`, and pinning of `mulM` and `f`:
   `mulM` is multiplication by `M` on `H^1(K,T)` (`mulM_spec`); `fMmap` is the map
   induced by `T ↠ T/MT ≅ W_M`, and the LES of the top row gives
   `ker fMmap = M·H^1(K,T)` (`exact_mulM_fMmap`); the two connecting maps are compatible,
   `fMmap ∘ d2 = d1` (`fMmap_d2` — naturality of the connecting map for the morphism of
   coefficient sequences from the bottom row of `(2)` to `(1)` given by
   `t ↦ M⁻¹t mod T`); and `f` is the composite `H^1(K,T) → H^1(K,W_M) → H^1(K,W)`
   induced by `T ↠ T/MT ≅ W_M ↪ W` (`f_spec`).

No field states any conjunct of the conclusion of `lem_2_2`; each of (i), (ii), (iii)
follows from these fields by a diagram chase spanning several fields. -/
structure Lem22Interface
    {O : Type*} [CommRing O] (M : O)
    {WGKmodM H1WM H1WmodM : Type*}
    [AddCommGroup WGKmodM] [AddCommGroup H1WM] [AddCommGroup H1WmodM]
    (α : WGKmodM →+ H1WM) (β : H1WM →+ H1WmodM)
    {VGK WGK H1Ttors : Type*}
    [AddCommGroup VGK] [AddCommGroup WGK] [AddCommGroup H1Ttors]
    (γ : VGK →+ WGK) (δ : WGK →+ H1Ttors)
    {H1T H1W : Type*} [AddCommGroup H1T] [Module O H1T] [AddCommGroup H1W]
    (f : H1T →+ H1W) (mulM : H1T →+ H1T) (tors : AddSubgroup H1T) where
  /-- The `O`-action on `W^{G_K}` (each scalar acting as an additive endomorphism). -/
  smulWGK : O → WGK →+ WGK
  /-- Connecting map `W^{G_K} = H^0(K,W) → H^1(K,W_M)` of the sequence `(1)`. -/
  d1 : WGK →+ H1WM
  /-- LES of `(1)` at the node `H^0(K,W)`: `ker d1 = M·W^{G_K}`. -/
  exact_smulM_d1 : Function.Exact (smulWGK M) d1
  /-- The map `H^1(K,W_M) → H^1(K,W)` induced by the inclusion `W_M ↪ W`. -/
  iota : H1WM →+ H1W
  /-- LES of `(1)` at the node `H^1(K,W_M)`: `ker iota = im d1`. -/
  exact_d1_iota : Function.Exact d1 iota
  /-- Multiplication by `M` on `H^1(K,W)` (the map induced by `W →^{·M} W`). -/
  MH : H1W →+ H1W
  /-- LES of `(1)` at the node `H^1(K,W)`: `ker MH = im iota`. -/
  exact_iota_MH : Function.Exact iota MH
  /-- The quotient map `W^{G_K} → W^{G_K}/M·W^{G_K}`. -/
  proj : WGK →+ WGKmodM
  proj_surjective : Function.Surjective proj
  /-- `WGKmodM` is the quotient by `M·W^{G_K}`: `ker proj = im (smulWGK M)`. -/
  exact_smulM_proj : Function.Exact (smulWGK M) proj
  /-- `α` is the map induced by the connecting map `d1` on the quotient. -/
  alpha_proj : ∀ w : WGK, α (proj w) = d1 w
  /-- The inclusion `H^1(K,W)_M ↪ H^1(K,W)` of the `M`-torsion subgroup. -/
  epsW : H1WmodM →+ H1W
  epsW_injective : Function.Injective epsW
  /-- `H1WmodM` is exactly the `M`-torsion of `H^1(K,W)`: `im epsW = ker MH`. -/
  exact_epsW_MH : Function.Exact epsW MH
  /-- `β` is `iota` corestricted to the `M`-torsion subgroup `H^1(K,W)_M`. -/
  beta_epsW : ∀ x : H1WM, epsW (β x) = iota x
  /-- Connecting map `W^{G_K} = H^0(K,W) → H^1(K,T)` of the bottom row of `(2)`. -/
  d2 : WGK →+ H1T
  /-- LES of the bottom row of `(2)` at `H^0(K,W)`: `ker d2 = im γ`. -/
  exact_gamma_d2 : Function.Exact γ d2
  /-- Carrier for `H^1(K,V)`. -/
  H1V : Type*
  /-- The zero element of `H^1(K,V)`. -/
  zeroV : H1V
  /-- The map `H^1(K,T) → H^1(K,V)` induced by `T ↪ V`. -/
  jmap : H1T → H1V
  /-- LES of the bottom row of `(2)` at `H^1(K,T)`: `ker jmap = im d2`. -/
  exact_d2_jmap : ∀ x : H1T, jmap x = zeroV ↔ x ∈ Set.range d2
  /-- The `O`-action on `H^1(K,V)`. -/
  smulV : O → H1V → H1V
  /-- `jmap` is `O`-linear. -/
  jmap_smul : ∀ (r : O) (x : H1T), jmap (r • x) = smulV r (jmap x)
  /-- `H^1(K,V)` is a vector space over `Φ = Frac O`, hence `O`-torsion-free: every
  nonzero `r : O` acts injectively into `zeroV`. -/
  smulV_torsionfree : ∀ r : O, r ≠ 0 → ∀ v : H1V, smulV r v = zeroV → v = zeroV
  /-- The connecting map `d2` is `O`-linear. -/
  d2_smul : ∀ (r : O) (w : WGK), d2 (smulWGK r w) = r • d2 w
  /-- `W^{G_K}` is an `O`-torsion module (`W = V/T` is a torsion module). -/
  WGK_torsion : ∀ w : WGK, ∃ r : O, r ≠ 0 ∧ smulWGK r w = 0
  /-- `tors` is the `O`-torsion subgroup of `H^1(K,T)`, by its defining property. -/
  torsSpec : ∀ x : H1T, x ∈ tors ↔ ∃ r : O, r ≠ 0 ∧ r • x = 0
  /-- Identification of the abstract carrier `H1Ttors` with the subgroup `tors`. -/
  eT : H1Ttors →+ H1T
  eT_injective : Function.Injective eT
  eT_range : eT.range = tors
  /-- `δ` is the connecting map `d2` corestricted to the torsion subgroup. -/
  delta_eT : ∀ w : WGK, eT (δ w) = d2 w
  /-- `mulM` is multiplication by `M` on `H^1(K,T)`. -/
  mulM_spec : ∀ x : H1T, mulM x = M • x
  /-- The map `H^1(K,T) → H^1(K,W_M)` induced by `T ↠ T/MT ≅ W_M`. -/
  fMmap : H1T →+ H1WM
  /-- LES of the top row of `(2)` (`0 → T →^{·M} T → W_M → 0`) at `H^1(K,T)`:
  `ker fMmap = M·H^1(K,T)`. -/
  exact_mulM_fMmap : Function.Exact mulM fMmap
  /-- Naturality of the connecting maps: `fMmap ∘ d2 = d1`. -/
  fMmap_d2 : ∀ w : WGK, fMmap (d2 w) = d1 w
  /-- `f` is the composite `H^1(K,T) → H^1(K,W_M) → H^1(K,W)` induced by
  `T ↠ T/MT ≅ W_M ↪ W`. -/
  f_spec : ∀ x : H1T, f x = iota (fMmap x)

/-- Rubin, *Euler Systems* (Princeton, 2000), Lemma 2.2 — conditional formalization.
The hypothesis `h : Lem22Interface …` supplies the standard long-exact-sequence segments
of the coefficient sequences `(1)` and `(2)`, the pinnings of `α β γ δ f mulM tors` as the
induced/connecting maps, and the structural facts (`H^1(K,V)` torsion-free, `W^{G_K}`
torsion, `H^1(K,W)_M` = `M`-torsion kernel); see `Lem22Interface` for the field groups.
Each of the three parts of the conclusion then follows by a diagram chase spanning several
interface fields and is not granted by any single field.

[lem:2.2] *Suppose `M ∈ O` is nonzero.*
(i) *The sequence (1) induces an exact sequence*
`0 → W^{G_K}/M·W^{G_K} → H^1(K,W_M) → H^1(K,W)_M → 0`.
(ii) *The bottom row of (2) induces an exact sequence*
`V^{G_K} → W^{G_K} → H^1(K,T)_tors → 0`.
(iii) *The kernel of the map `H^1(K,T) → H^1(K,W)` induced by `T ↠ T/MT ≅ W_M ↪ W` is*
`M·H^1(K,T) + H^1(K,T)_tors`. -/
theorem lem_2_2
    {O : Type*} [CommRing O] {M : O} (hM : M ≠ 0)
    {WGKmodM H1WM H1WmodM : Type*}
    [AddCommGroup WGKmodM] [AddCommGroup H1WM] [AddCommGroup H1WmodM]
    (α : WGKmodM →+ H1WM) (β : H1WM →+ H1WmodM)
    {VGK WGK H1Ttors : Type*}
    [AddCommGroup VGK] [AddCommGroup WGK] [AddCommGroup H1Ttors]
    (γ : VGK →+ WGK) (δ : WGK →+ H1Ttors)
    {H1T H1W : Type*} [AddCommGroup H1T] [Module O H1T] [AddCommGroup H1W]
    (f : H1T →+ H1W) (mulM : H1T →+ H1T) (tors : AddSubgroup H1T)
    (h : Lem22Interface M α β γ δ f mulM tors) :
    (Function.Injective α ∧ Function.Exact α β ∧ Function.Surjective β) ∧
    (Function.Exact γ δ ∧ Function.Surjective δ) ∧
    (f.ker = mulM.range ⊔ tors) := by
  have hαinj : Function.Injective α := by
    intro x y hxy
    apply sub_eq_zero.mp
    have hx0 : α (x - y) = 0 := by simp [map_sub, hxy]
    obtain ⟨w, hw⟩ := h.proj_surjective (x - y)
    have hd : h.d1 w = 0 := by
      calc
        h.d1 w = α (h.proj w) := (h.alpha_proj w).symm
        _ = 0 := by rw [hw]; exact hx0
    obtain ⟨z, hz⟩ := Set.mem_range.mp ((h.exact_smulM_d1 w).mp hd)
    have hp : h.proj w = 0 := (h.exact_smulM_proj w).mpr ⟨z, hz⟩
    simpa [hw] using hp
  have hexαβ : Function.Exact α β := by
    intro y
    constructor
    · intro hy
      have hi : h.iota y = 0 := by
        rw [← h.beta_epsW]
        simp [hy]
      obtain ⟨w, hw⟩ := (h.exact_d1_iota y).mp hi
      refine ⟨h.proj w, ?_⟩
      rw [h.alpha_proj]
      exact hw
    · rintro ⟨q, rfl⟩
      obtain ⟨w, hw⟩ := h.proj_surjective q
      apply h.epsW_injective
      rw [h.beta_epsW, map_zero]
      calc
        h.iota (α q) = h.iota (h.d1 w) := by rw [← hw, h.alpha_proj]
        _ = 0 := (h.exact_d1_iota (h.d1 w)).mpr ⟨w, rfl⟩
  have hβsurj : Function.Surjective β := by
    intro z
    have hMz : h.MH (h.epsW z) = 0 :=
      (h.exact_epsW_MH (h.epsW z)).mpr ⟨z, rfl⟩
    obtain ⟨y, hy⟩ := (h.exact_iota_MH (h.epsW z)).mp hMz
    refine ⟨y, ?_⟩
    apply h.epsW_injective
    rw [h.beta_epsW]
    exact hy
  have hrange_d2_tors : ∀ w : WGK, h.d2 w ∈ tors := by
    intro w
    obtain ⟨r, hr, hrw⟩ := h.WGK_torsion w
    apply (h.torsSpec _).2
    refine ⟨r, hr, ?_⟩
    rw [← h.d2_smul]
    simpa [hrw] using (map_zero h.d2)
  have hδexact : Function.Exact γ δ := by
    intro w
    constructor
    · intro hw
      have hd : h.d2 w = 0 := by
        rw [← h.delta_eT]
        simp [hw]
      exact (h.exact_gamma_d2 w).mp hd
    · intro hw
      have hd : h.d2 w = 0 := (h.exact_gamma_d2 w).mpr hw
      apply h.eT_injective
      simpa [h.delta_eT] using hd
  have hδsurj : Function.Surjective δ := by
    intro z
    have hzt : (h.eT z) ∈ tors := by
      exact (congrArg (fun S : AddSubgroup H1T => h.eT z ∈ S) h.eT_range).mp ⟨z, rfl⟩
    obtain ⟨r, hr, hrz⟩ := (h.torsSpec _).mp hzt
    have hj0 : h.jmap 0 = h.zeroV :=
      (h.exact_d2_jmap 0).mpr ⟨0, map_zero h.d2⟩
    have hj : h.jmap (h.eT z) = h.zeroV := by
      apply h.smulV_torsionfree r hr
      calc
        h.smulV r (h.jmap (h.eT z)) = h.jmap (r • h.eT z) :=
          (h.jmap_smul r (h.eT z)).symm
        _ = h.jmap 0 := by rw [hrz]
        _ = h.zeroV := hj0
    obtain ⟨w, hw⟩ := Set.mem_range.mp ((h.exact_d2_jmap (h.eT z)).mp hj)
    refine ⟨w, ?_⟩
    apply h.eT_injective
    calc
      h.eT (δ w) = h.d2 w := h.delta_eT w
      _ = h.eT z := hw
  have hker : f.ker = mulM.range ⊔ tors := by
    ext x
    change f x = 0 ↔ x ∈ mulM.range ⊔ tors
    constructor
    · intro hx
      have hix : h.iota (h.fMmap x) = 0 := by rw [← h.f_spec]; exact hx
      obtain ⟨z, hz⟩ := Set.mem_range.mp ((h.exact_d1_iota (h.fMmap x)).mp hix)
      have hzero : h.fMmap (x - h.d2 z) = 0 := by
        rw [map_sub, h.fMmap_d2, hz]
        simp
      obtain ⟨y, hy⟩ := Set.mem_range.mp ((h.exact_mulM_fMmap (x - h.d2 z)).mp hzero)
      rw [AddSubgroup.mem_sup]
      refine ⟨mulM y, ⟨y, rfl⟩, h.d2 z, hrange_d2_tors z, ?_⟩
      have hx' : mulM y = x - h.d2 z := hy
      calc
        mulM y + h.d2 z = (x - h.d2 z) + h.d2 z := by rw [hx']
        _ = x := by abel
    · intro hx
      rw [AddSubgroup.mem_sup] at hx
      obtain ⟨a, ha, t, ht, hxt⟩ := hx
      have hfa : f a = 0 := by
        obtain ⟨y, hy⟩ := Set.mem_range.mp ha
        have hzero : h.fMmap (mulM y) = 0 := by
          apply (h.exact_mulM_fMmap (mulM y)).mpr
          exact ⟨y, rfl⟩
        rw [h.f_spec, ← hy, hzero, map_zero]
      have hft : f t = 0 := by
        obtain ⟨r, hr, hrt⟩ := (h.torsSpec _).mp ht
        have hj0 : h.jmap 0 = h.zeroV :=
          (h.exact_d2_jmap 0).mpr ⟨0, map_zero h.d2⟩
        have hjt : h.jmap t = h.zeroV := by
          apply h.smulV_torsionfree r hr
          calc
            h.smulV r (h.jmap t) = h.jmap (r • t) := (h.jmap_smul r t).symm
            _ = h.jmap 0 := by rw [hrt]
            _ = h.zeroV := hj0
        obtain ⟨w, hw⟩ := Set.mem_range.mp ((h.exact_d2_jmap t).mp hjt)
        have hfdt : f (h.d2 w) = 0 := by
          rw [h.f_spec, h.fMmap_d2]
          exact (h.exact_d1_iota (h.d1 w)).mpr ⟨w, rfl⟩
        have : h.d2 w = t := hw
        simpa [this] using hfdt
      rw [← hxt, map_add, hfa, hft, add_zero]
  exact ⟨⟨hαinj, hexαβ, hβsurj⟩, ⟨hδexact, hδsurj⟩, hker⟩

end Rubin_2_2

end Rubin.EulerSystemsBenchmark
