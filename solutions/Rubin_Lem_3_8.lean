/- @problem
id:          NT-0382
book:        Rubin
source:      Rubin, Euler Systems, Ch. I-II, Lem.3.8
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Rubin_Lem_3_8.lean
status:      staging
targets:     lem_3_8
interface:   conditional
issue:       https://github.com/EonMath/LeanNTBench/issues/3
reviewed_by:
defects:
-/
import Mathlib

set_option autoImplicit false

namespace Rubin.EulerSystemsBenchmark

open scoped Classical

section Rubin_3_8

/-- Interface axiomatizing the standard Galois-cohomology facts used by Rubin,
*Euler Systems*, Ch. I, Lemma 3.8.

Intended model: `K` is a local field, `O` the ring of integers of a finite extension `Φ`
of `ℚ_p`, `T` a `p`-adic representation of `G_K` over `O`, `V = T ⊗ Φ`, `W = V/T`, and,
for nonzero `M ∈ O`, `W_M = M⁻¹T/T ≅ T/MT` (the `M`-torsion of `W`).  The theorem binds
abstract carriers `H1T = H¹(K,T)`, `H1WM = H¹(K,W_M)`, the map `g : H1T →+ H1WM` induced
by `T ↠ M⁻¹T/T = W_M` (that is, `t ↦ M⁻¹t mod T`), and the Bloch–Kato "finite" subgroups
`HfT = H¹_f(K,T)`, `HfWM = H¹_f(K,W_M)`.  These objects are absent from Mathlib, so this
structure binds the remaining objects of Rubin's proof and records the standard facts
relating them.

Fields:
* carriers `H1V = H¹(K,V)`, `H1W = H¹(K,W)`, `H2T = H²(K,T)`, and inertia cohomology
  `H1IT = H¹(I,T)`, `H1IWM = H¹(I,W_M)` (`I ⊆ G_K` the inertia subgroup);
* the functorial maps `a` (from `T ↪ V`), `b` (from `V ↠ W`), `iota` (from `W_M ⊆ W`),
  the automorphism `nu` of `H¹(K,V)` induced by multiplication by `M` on `V`, the
  endomorphism `mT` of `H¹(K,T)` induced by multiplication by `M` on `T`, the connecting
  maps `delta1`, `delta2` into `H²(K,T)`, and the inertia restrictions `resT`, `resWM`
  with the inertia-level map `gI`;
* the subgroups `HfV = H¹_f(K,V)` (Bloch–Kato) and `HurT = H¹_ur(K,T)`;
* the standard facts: commutativity of the evident squares, `Φ`-stability of `H¹_f(K,V)`,
  exactness of the relevant long exact sequences, and Rubin's defining descriptions of
  `H¹_f(K,T)` (inverse image of `H¹_f(K,V)`) and of `H¹_f(K,W_M)` (inverse image under
  `iota` of `H¹_f(K,W) = b(H¹_f(K,V))`).

No field restates a conjunct of Lemma 3.8: the fields are definitions and exactness or
functoriality inputs, and the conclusion follows from them only by Rubin's diagram chase,
so the conclusion is derivable in every model of this interface, while the intended
Galois-cohomology model satisfies every field. -/
structure Lem38Setup {O : Type*} [CommRing O] (M : O)
    {H1T H1WM : Type*} [AddCommGroup H1T] [AddCommGroup H1WM]
    (g : H1T →+ H1WM) (HfT : AddSubgroup H1T) (HfWM : AddSubgroup H1WM) where
  /-- Carrier for `H¹(K,V)`. -/
  H1V : Type*
  /-- Carrier for `H¹(K,W)`. -/
  H1W : Type*
  /-- Carrier for `H²(K,T)`. -/
  H2T : Type*
  /-- Carrier for the inertia cohomology `H¹(I,T)`. -/
  H1IT : Type*
  /-- Carrier for the inertia cohomology `H¹(I,W_M)`. -/
  H1IWM : Type*
  [addCommGroupH1V : AddCommGroup H1V]
  [addCommGroupH1W : AddCommGroup H1W]
  [addCommGroupH2T : AddCommGroup H2T]
  [addCommGroupH1IT : AddCommGroup H1IT]
  [addCommGroupH1IWM : AddCommGroup H1IWM]
  /-- The map `H¹(K,T) → H¹(K,V)` induced by the inclusion `T ↪ V`. -/
  a : H1T →+ H1V
  /-- The map `H¹(K,V) → H¹(K,W)` induced by the projection `V ↠ W = V/T`. -/
  b : H1V →+ H1W
  /-- The map `H¹(K,W_M) → H¹(K,W)` induced by the inclusion `W_M ⊆ W`. -/
  iota : H1WM →+ H1W
  /-- The automorphism of `H¹(K,V)` induced by multiplication by `M` on `V` (an
  isomorphism because the nonzero `M ∈ O` is invertible in the field `Φ`). -/
  nu : H1V ≃+ H1V
  /-- The endomorphism of `H¹(K,T)` induced by multiplication by `M` on `T`. -/
  mT : H1T →+ H1T
  /-- The connecting map `H¹(K,W_M) → H²(K,T)` of `0 → T → M⁻¹T → W_M → 0`, with
  `H¹(K,M⁻¹T)` identified with `H¹(K,T)` via multiplication by `M`. -/
  delta1 : H1WM →+ H2T
  /-- The connecting map `H¹(K,W) → H²(K,T)` of `0 → T → V → W → 0`. -/
  delta2 : H1W →+ H2T
  /-- Restriction to inertia `H¹(K,T) → H¹(I,T)`. -/
  resT : H1T →+ H1IT
  /-- Restriction to inertia `H¹(K,W_M) → H¹(I,W_M)`. -/
  resWM : H1WM →+ H1IWM
  /-- The map `H¹(I,T) → H¹(I,W_M)` induced by `T ↠ W_M`. -/
  gI : H1IT →+ H1IWM
  /-- The Bloch–Kato subgroup `H¹_f(K,V) ⊆ H¹(K,V)`. -/
  HfV : AddSubgroup H1V
  /-- The subgroup `H¹_ur(K,T) ⊆ H¹(K,T)` of unramified classes. -/
  HurT : AddSubgroup H1T
  /-- The square `T ↠ W_M ⊆ W` versus `T ↪ V —(M⁻¹)→ V ↠ W` commutes: both composites
  are induced by the same map `t ↦ M⁻¹t mod T` on coefficients. -/
  square : ∀ t : H1T, iota (g t) = b (nu.symm (a t))
  /-- `a` intertwines multiplication by `M` on `H¹(K,T)` and on `H¹(K,V)`. -/
  a_mT : ∀ t : H1T, a (mT t) = nu (a t)
  /-- `H¹_f(K,V)` is a `Φ`-subspace of `H¹(K,V)`, hence stable under the invertible
  scalar `M` and its inverse. -/
  nu_mem_HfV : ∀ v : H1V, nu v ∈ HfV ↔ v ∈ HfV
  /-- Exactness of `H¹(K,T) —a→ H¹(K,V) —b→ H¹(K,W)` (long exact sequence of
  `0 → T → V → W → 0`). -/
  exact_at_H1V : ∀ v : H1V, b v = 0 ↔ ∃ t : H1T, a t = v
  /-- Exactness of `H¹(K,T) —M→ H¹(K,T) —g→ H¹(K,W_M)` (long exact sequence of
  `0 → T —M→ T → W_M → 0`). -/
  exact_at_H1T : ∀ t : H1T, g t = 0 ↔ ∃ s : H1T, mT s = t
  /-- Exactness of `H¹(K,T) —g→ H¹(K,W_M) —δ₁→ H²(K,T)` (same long exact sequence,
  under the identification `H¹(K,M⁻¹T) ≅ H¹(K,T)`). -/
  exact_at_H1WM : ∀ c : H1WM, delta1 c = 0 ↔ ∃ t : H1T, g t = c
  /-- Functoriality of the connecting maps for the morphism of short exact sequences
  `(0 → T → M⁻¹T → W_M → 0) → (0 → T → V → W → 0)` which is the identity on `T`. -/
  delta_compat : ∀ c : H1WM, delta2 (iota c) = delta1 c
  /-- `δ₂ ∘ b = 0` (long exact sequence of `0 → T → V → W → 0`). -/
  delta2_b : ∀ v : H1V, delta2 (b v) = 0
  /-- Functoriality of restriction to inertia with respect to `T ↠ W_M`. -/
  res_compat : ∀ t : H1T, resWM (g t) = gI (resT t)
  /-- `H¹_ur(K,T)` consists of the classes killed by restriction to inertia. -/
  mem_HurT : ∀ t : H1T, t ∈ HurT ↔ resT t = 0
  /-- Rubin's definition of `H¹_f(K,T)`: the inverse image of `H¹_f(K,V)` under `a`. -/
  mem_HfT : ∀ t : H1T, t ∈ HfT ↔ a t ∈ HfV
  /-- Rubin's definition of `H¹_f(K,W_M)`: the inverse image under `iota` of
  `H¹_f(K,W) = b(H¹_f(K,V))`. -/
  mem_HfWM : ∀ c : H1WM, c ∈ HfWM ↔ ∃ v ∈ HfV, b v = iota c

attribute [instance] Lem38Setup.addCommGroupH1V Lem38Setup.addCommGroupH1W
  Lem38Setup.addCommGroupH2T Lem38Setup.addCommGroupH1IT Lem38Setup.addCommGroupH1IWM

/-- The hypothesis of Rubin, *Euler Systems*, Ch. I, Lemma 3.8(ii), made contentful
through the interface `S`: the residue characteristic `ℓ` of `K` is a (finite) rational
prime different from `p` — the book's condition "`ℓ ≠ p, ∞`" — and `T` is unramified.
Unramifiedness is expressed through the inertia/Frobenius data of `S`:

* `finite_eq_unram`: `H¹_f(K,T) = H¹_ur(K,T)`; in the intended model this holds because
  for `ℓ ≠ p` the Bloch–Kato condition on `V` is the unramified one, and for unramified
  `T` the map `H¹(I,T) = Hom(I,T) → Hom(I,V) = H¹(I,V)` is injective;
* `mem_HurWM`: the subgroup `HurWM` bound by the theorem really is
  `H¹_ur(K,W_M) = ker(H¹(K,W_M) → H¹(I,W_M))`;
* `unram_lift`: every unramified class in `H¹(K,W_M)` lifts to an unramified class in
  `H¹(K,T)`; in the intended model this is the surjectivity of
  `T/(Fr−1)T = H¹(Kᵘʳ/K,T) → H¹(Kᵘʳ/K,W_M) = W_M/(Fr−1)W_M`, i.e. right-exactness of
  Frobenius coinvariants applied to `T ↠ W_M` (valid since `T`, hence `W_M`, is
  unramified). -/
structure Lem38UnramHyp {O : Type*} [CommRing O] {M : O} (p ℓ : ℕ)
    {H1T H1WM : Type*} [AddCommGroup H1T] [AddCommGroup H1WM]
    {g : H1T →+ H1WM} {HfT : AddSubgroup H1T} {HfWM : AddSubgroup H1WM}
    (S : Lem38Setup M g HfT HfWM) (HurWM : AddSubgroup H1WM) : Prop where
  /-- `ℓ` is a finite rational prime (the book's "`ℓ ≠ ∞`"). -/
  ell_prime : ℓ.Prime
  /-- `ℓ ≠ p`. -/
  ell_ne_p : ℓ ≠ p
  /-- For `ℓ ≠ p` and `T` unramified, `H¹_f(K,T) = H¹_ur(K,T)`. -/
  finite_eq_unram : HfT = S.HurT
  /-- `HurWM` is the unramified subgroup `H¹_ur(K,W_M)`, described as the kernel of
  restriction to inertia. -/
  mem_HurWM : ∀ c : H1WM, c ∈ HurWM ↔ S.resWM c = 0
  /-- Every unramified class in `H¹(K,W_M)` is the image of an unramified class in
  `H¹(K,T)` (surjectivity of Frobenius coinvariants for unramified `T ↠ W_M`). -/
  unram_lift : ∀ c : H1WM, S.resWM c = 0 → ∃ t : H1T, S.resT t = 0 ∧ g t = c

/-- Conditional formalization of Rubin, *Euler Systems*, Ch. I, Lemma 3.8, stated
relative to the explicit interface `Lem38Setup`, which axiomatizes the Galois-cohomology
groups, functorial maps, long exact sequences, Bloch–Kato subgroups and inertia data
absent from Mathlib; the unramified hypothesis of part (ii) is the contentful predicate
`Lem38UnramHyp`, expressed through the interface's inertia/Frobenius data.  The intended
Galois-cohomology model satisfies every interface field, and the conclusion below is
derivable from the interface fields alone in every model.

[lem:3.8] *Suppose `M ∈ O` is nonzero.*
(i) `H^1_f(K,W_M)` *is the image of `H^1_f(K,T)` under the map `H^1(K,T) → H^1(K,W_M)` induced
by `T ↠ M^{-1}T/T = W_M`.*
(ii) *If `ℓ ≠ p,∞` and `T` is unramified then* `H^1_f(K,W_M) = H^1_ur(K,W_M)`. -/
theorem lem_3_8
    {O : Type*} [CommRing O] {M : O} (hM : M ≠ 0)
    (p ℓ : ℕ) [Fact p.Prime]
    {H1T H1WM : Type*} [AddCommGroup H1T] [AddCommGroup H1WM]
    (g : H1T →+ H1WM) (HfT : AddSubgroup H1T) (HfWM HurWM : AddSubgroup H1WM)
    (hS : Lem38Setup M g HfT HfWM) :
    (HfWM = HfT.map g) ∧ (Lem38UnramHyp p ℓ hS HurWM → HfWM = HurWM) := by
  have hLift : ∀ c : H1WM, c ∈ HfWM → ∃ t : H1T, t ∈ HfT ∧ g t = c := by
    intro c hc
    rcases (hS.mem_HfWM c).mp hc with ⟨v, hv, hbv⟩
    have hd : hS.delta1 c = 0 := by
      calc
        hS.delta1 c = hS.delta2 (hS.iota c) := (hS.delta_compat c).symm
        _ = hS.delta2 (hS.b v) := by rw [hbv.symm]
        _ = 0 := hS.delta2_b v
    rcases (hS.exact_at_H1WM c).mp hd with ⟨t, hgt⟩
    have hbieq : hS.b (hS.nu.symm (hS.a t)) = hS.b v := by
      calc
        hS.b (hS.nu.symm (hS.a t)) = hS.iota (g t) := (hS.square t).symm
        _ = hS.iota c := by rw [hgt]
        _ = hS.b v := hbv.symm
    have hzero : hS.b (hS.nu.symm (hS.a t) - v) = 0 := by
      rw [map_sub, hbieq, sub_self]
    rcases (hS.exact_at_H1V (hS.nu.symm (hS.a t) - v)).mp hzero with ⟨s, has⟩
    have hrel : hS.nu (hS.a s) = hS.a t - hS.nu v := by
      rw [has]
      simp
    have hmt : hS.a (hS.mT s) = hS.a t - hS.nu v := by
      rw [hS.a_mT]
      exact hrel
    have hfinite : hS.a (t - hS.mT s) ∈ hS.HfV := by
      have hdiff : hS.a (t - hS.mT s) = hS.nu v := by
        rw [map_sub, hmt]
        abel
      rw [hdiff]
      exact (hS.nu_mem_HfV v).2 hv
    have htfinite : t - hS.mT s ∈ HfT := (hS.mem_HfT _).2 hfinite
    have hgm : g (hS.mT s) = 0 :=
      (hS.exact_at_H1T (hS.mT s)).2 ⟨s, rfl⟩
    refine ⟨t - hS.mT s, htfinite, ?_⟩
    rw [map_sub, hgm, sub_zero]
    exact hgt
  constructor
  · apply le_antisymm
    · intro c hc
      rcases hLift c hc with ⟨t, ht, htc⟩
      change c ∈ HfT.map g
      exact (AddSubgroup.mem_map).2 ⟨t, ht, htc⟩
    · intro c hc
      change c ∈ HfT.map g at hc
      rcases (AddSubgroup.mem_map).1 hc with ⟨t, ht, htc⟩
      apply (hS.mem_HfWM c).2
      refine ⟨hS.nu.symm (hS.a t), ?_, ?_⟩
      · have hnu : hS.nu (hS.nu.symm (hS.a t)) ∈ hS.HfV := by
          rw [hS.nu.apply_symm_apply]
          exact (hS.mem_HfT t).mp ht
        exact (hS.nu_mem_HfV _).mp hnu
      · calc
          hS.b (hS.nu.symm (hS.a t)) = hS.iota (g t) := (hS.square t).symm
          _ = hS.iota c := by rw [htc]
  · intro hU
    apply le_antisymm
    · intro c hc
      rcases hLift c hc with ⟨t, ht, htc⟩
      have htU : t ∈ hS.HurT := by
        rw [← hU.finite_eq_unram]
        exact ht
      have hresT : hS.resT t = 0 := (hS.mem_HurT t).mp htU
      rw [hU.mem_HurWM c]
      calc
        hS.resWM c = hS.resWM (g t) := by rw [htc]
        _ = hS.gI (hS.resT t) := hS.res_compat t
        _ = 0 := by rw [hresT, map_zero]
    · intro c hc
      have hres : hS.resWM c = 0 := (hU.mem_HurWM c).mp hc
      rcases hU.unram_lift c hres with ⟨t, hresT, htc⟩
      have htU : t ∈ hS.HurT := (hS.mem_HurT t).2 hresT
      have ht : t ∈ HfT := by rw [hU.finite_eq_unram]; exact htU
      change c ∈ HfWM
      apply (hS.mem_HfWM c).2
      refine ⟨hS.nu.symm (hS.a t), ?_, ?_⟩
      · have hnu : hS.nu (hS.nu.symm (hS.a t)) ∈ hS.HfV := by
          rw [hS.nu.apply_symm_apply]
          exact (hS.mem_HfT t).mp ht
        exact (hS.nu_mem_HfV _).mp hnu
      · calc
          hS.b (hS.nu.symm (hS.a t)) = hS.iota (g t) := (hS.square t).symm
          _ = hS.iota c := by rw [htc]

end Rubin_3_8

end Rubin.EulerSystemsBenchmark
