/- @problem
id:          NT-0124
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Lem.3.2.8
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Lem_3_2_8.lean
status:      staging
targets:     lem_3_2_8
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/133
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace PAdicHodge.Section03

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped TensorProduct

/-! ## §3.0 Semilinear algebra preliminaries. -/

/-- A `φ`-semilinear endomorphism of an `R`-module `M`, where `φ : R → R` is a ring
endomorphism: an additive map `T : M → M` with `T (c • m) = φ c • T m`. This is the
basic notion used throughout §3 (Definition 3.1.1 and the Cohen-ring analogues). -/
structure SemilinearEnd (R : Type*) [CommRing R] (φ : R →+* R)
    (M : Type*) [AddCommGroup M] [Module R M] where
  toFun : M → M
  map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul' : ∀ (c : R) (m : M), toFun (c • m) = φ c • toFun m

/-- [def:etale] Étaleness of a `φ`-semilinear endomorphism `T : M → M`
(Definitions 3.1.1, 3.2.2, 3.3.2): the image `T(M)` spans `M` over `R`. For the
book's objects this is equivalent to the book's primary formulation "the
linearization `φ*(M) = R ⊗_{φ,R} M → M`, `c ⊗ m ↦ c • T m`, is an isomorphism":
over a field for finite-dimensional `M` by Definition 3.1.1 ("Equivalently,
`φ_{M₀}(M₀)` spans `M₀` over `E`", scalar extension along a field map preserving
dimension), and over the Cohen ring `𝒪_ℰ` for finitely generated `M` by the remark
after Definition 3.2.2 (the linearization is a map between modules with the same
rank and invariant factors, hence isomorphism ⟺ surjective; surjectivity = the
image of `T` spans). DEVIATION: the span form is used as the definition; all uses
in this file are finitely generated over a field or over the Cohen ring, where the
two forms agree. -/
structure IsEtaleSemilinear (R : Type*) [CommRing R] (φ : R →+* R)
    (M : Type*) [AddCommGroup M] [Module R M]
    (T : SemilinearEnd R φ M) : Prop where
  span_range : Submodule.span R (Set.range T.toFun) = ⊤

/-! ## §3.1 p-torsion representations

Throughout: `E` a field of characteristic `p > 0` with separable closure `E_s`,
`G_E = Gal(E_s/E)`, Frobenius `φ_E : x ↦ x^p`. -/

section pTorsion

variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]

variable (Es : Type*) [Field Es] [Algebra E Es] [CharP Es p] [Algebra (ZMod p) Es]
variable (G : Type*) [Group G] [MulSemiringAction G Es] [SMulCommClass G E Es]
/-- The `p`-power Frobenius `φ_{E_s} : E_s → E_s`. -/
noncomputable def frobEs : Es →+* Es := frobenius Es p

end pTorsion

/-! ## §3.2 Torsion and lattice representations

We now lift coefficients from `F_p` to `Z_p`. We fix a Cohen ring `𝒪` (= `𝒪_ℰ`): a
complete DVR of characteristic `0` with uniformizer `p` and residue field `E`, with a
Frobenius lift `φ : 𝒪 → 𝒪` of `φ_E`. We carry `𝒪` as a `variable` with its instances,
and the extra structural data (`φ`, residue iso, uniformizer) as hypotheses. -/

section Cohen

variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]
variable (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [CharZero 𝒪]
-- the Frobenius lift `φ : 𝒪_ℰ → 𝒪_ℰ`
variable (φ : 𝒪 →+* 𝒪)

/-! ### The maximal unramified extension `𝒪_ℰ^un` and its completion `Ô = 𝒪_ℰ^un^`
as period rings: carried abstractly as `𝒪_ℰ`-algebras with `G_E`-action and pinned
Frobenius lifts. -/

variable (G : Type*) [Group G]

section BrinonConrad_3_2_8

/-- [lem:3.2.8] The natural Frobenius-compatible map
`ℰ/𝒪_ℰ → (ℰ^un/𝒪_ℰ^un)^{G_E}` is an isomorphism; equivalently (the book's reduction
in the proof, via the `p^n`-torsion levels of `ℰ^un/𝒪_ℰ^un`), for every `n ≥ 1` the
natural map `𝒪_ℰ/(p^n) → (𝒪_ℰ^un/(p^n))^{G_E}` is bijective. We carry `𝒪_ℰ^un` as
an `𝒪`-algebra `Oun` with `G`-action and pinned Frobenius lift `φun`, residue maps
`π𝒪 : 𝒪 → E` and `π : Oun → E_s` with kernel `(p)` compatible with all structure
(the Lemma-3.2.4-type input `E_s^{G_E} = E` is `hEsfix`), and `p`-torsion-freeness
of `Oun`. The conclusion is stated at each torsion level `n ≥ 1` with the induced
map unfolded on residue classes: injectivity, and surjectivity onto the classes
fixed by `G` modulo `p^n`. -/
theorem lem_3_2_8
    (Es : Type*) [Field Es] [CharP Es p] [Algebra E Es] [MulSemiringAction G Es]
    (hEsfix : ∀ x : Es, (∀ g : G, g • x = x) → ∃ e : E, algebraMap E Es e = x)
    (Oun : Type*) [CommRing Oun] [Algebra 𝒪 Oun] [MulSemiringAction G Oun]
    [SMulCommClass G 𝒪 Oun]
    (φun : Oun →+* Oun)
    (hφun_lift : ∀ x : 𝒪, φun (algebraMap 𝒪 Oun x) = algebraMap 𝒪 Oun (φ x))
    (hφun_comm : ∀ (g : G) (x : Oun), g • φun x = φun (g • x))
    (π𝒪 : 𝒪 →+* E) (hπ𝒪_surj : Function.Surjective π𝒪)
    (hπ𝒪_ker : RingHom.ker π𝒪 = Ideal.span {(p : 𝒪)})
    (π : Oun →+* Es) (hπ_surj : Function.Surjective π)
    (hπ_ker : RingHom.ker π = Ideal.span {(p : Oun)})
    (hπ_alg : ∀ x : 𝒪, π (algebraMap 𝒪 Oun x) = algebraMap E Es (π𝒪 x))
    (hπ_equiv : ∀ (g : G) (x : Oun), π (g • x) = g • π x)
    (hπ_frob : ∀ x : Oun, π (φun x) = frobEs p Es (π x))
    (hpreg : ∀ x : Oun, (p : Oun) * x = 0 → x = 0) :
    ∀ n : ℕ, 1 ≤ n →
      (∀ x : 𝒪, algebraMap 𝒪 Oun x ∈ Ideal.span {(p : Oun) ^ n} →
        x ∈ Ideal.span {(p : 𝒪) ^ n}) ∧
      (∀ y : Oun, (∀ g : G, g • y - y ∈ Ideal.span {(p : Oun) ^ n}) →
        ∃ x : 𝒪, algebraMap 𝒪 Oun x - y ∈ Ideal.span {(p : Oun) ^ n}) := by
  intro n hn
  let P : ℕ → Prop := fun k =>
    (∀ x : 𝒪, algebraMap 𝒪 Oun x ∈ Ideal.span {(p : Oun) ^ k} →
      x ∈ Ideal.span {(p : 𝒪) ^ k}) ∧
    (∀ y : Oun, (∀ g : G, g • y - y ∈ Ideal.span {(p : Oun) ^ k}) →
      ∃ x : 𝒪, algebraMap 𝒪 Oun x - y ∈ Ideal.span {(p : Oun) ^ k})
  have hEmbedFixed (g : G) (x : 𝒪) :
      g • algebraMap 𝒪 Oun x = algebraMap 𝒪 Oun x := by
    rw [Algebra.algebraMap_eq_smul_one]
    rw [smul_comm]
    simp
  have hp : ∀ k, P k := by
    intro k
    induction k with
    | zero =>
        constructor
        · intro x hx
          exact Ideal.mem_span_singleton'.mpr ⟨x, by simp⟩
        · intro y hy
          refine ⟨0, ?_⟩
          exact Ideal.mem_span_singleton'.mpr ⟨-y, by simp⟩
    | succ k ih =>
        constructor
        · intro x hx
          have hpowP : algebraMap 𝒪 Oun x ∈ Ideal.span {(p : Oun)} := by
            obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hx
            apply Ideal.mem_span_singleton'.mpr
            refine ⟨a * (p : Oun) ^ k, ?_⟩
            calc
              (a * (p : Oun) ^ k) * (p : Oun) = a * (p : Oun) ^ (k + 1) := by
                rw [pow_succ]
                ring
              _ = algebraMap 𝒪 Oun x := ha
          have hπzero : π (algebraMap 𝒪 Oun x) = 0 := by
            have hker : algebraMap 𝒪 Oun x ∈ RingHom.ker π := by
              rw [hπ_ker]
              exact hpowP
            exact (RingHom.mem_ker.mp hker)
          have hres : algebraMap E Es (π𝒪 x) = 0 := by
            simpa [hπ_alg] using hπzero
          have hxres : π𝒪 x = 0 := (RingHom.injective (algebraMap E Es)) (by simpa using hres)
          have hxker : x ∈ RingHom.ker π𝒪 := RingHom.mem_ker.mpr hxres
          rw [hπ𝒪_ker] at hxker
          obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hxker
          have hmapx : algebraMap 𝒪 Oun x = algebraMap 𝒪 Oun b * (p : Oun) := by
            calc
              algebraMap 𝒪 Oun x = algebraMap 𝒪 Oun (b * (p : 𝒪)) := by rw [hb]
              _ = algebraMap 𝒪 Oun b * algebraMap 𝒪 Oun (p : 𝒪) := map_mul _ _ _
              _ = algebraMap 𝒪 Oun b * (p : Oun) := by simp
          obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hx
          have hcancel : (p : Oun) * algebraMap 𝒪 Oun b =
              (p : Oun) * (a * (p : Oun) ^ k) := by
            calc
              (p : Oun) * algebraMap 𝒪 Oun b = algebraMap 𝒪 Oun b * (p : Oun) := by ring
              _ = algebraMap 𝒪 Oun x := hmapx.symm
              _ = a * (p : Oun) ^ (k + 1) := ha.symm
              _ = (p : Oun) * (a * (p : Oun) ^ k) := by rw [pow_succ]; ring
          have hzero : (p : Oun) * (algebraMap 𝒪 Oun b - a * (p : Oun) ^ k) = 0 := by
            rw [mul_sub, hcancel]
            ring
          have hfac : algebraMap 𝒪 Oun b = a * (p : Oun) ^ k := by
            have hz := hpreg _ hzero
            exact sub_eq_zero.mp hz
          have hbpow : algebraMap 𝒪 Oun b ∈ Ideal.span {(p : Oun) ^ k} := by
            apply Ideal.mem_span_singleton'.mpr
            refine ⟨a, ?_⟩
            exact hfac.symm
          have hB : b ∈ Ideal.span {(p : 𝒪) ^ k} := by
            exact ih.1 b hbpow
          have hBfac : ∃ c : 𝒪, c * (p : 𝒪) ^ k = b := by
            exact Ideal.mem_span_singleton'.mp hB
          obtain ⟨c, hc⟩ := hBfac
          have hc' : c * (p : 𝒪) ^ (k + 1) = x := by
            calc
              c * (p : 𝒪) ^ (k + 1) = (c * (p : 𝒪) ^ k) * (p : 𝒪) := by rw [pow_succ]; ring
              _ = b * (p : 𝒪) := by rw [hc]
              _ = x := hb
          exact Ideal.mem_span_singleton'.mpr ⟨c, hc'⟩
        · intro y hy
          have hresfix : ∀ g : G, g • π y = π y := by
            intro g
            have hpow := hy g
            have hpowP : g • y - y ∈ Ideal.span {(p : Oun)} := by
              obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hpow
              apply Ideal.mem_span_singleton'.mpr
              refine ⟨a * (p : Oun) ^ k, ?_⟩
              calc
                (a * (p : Oun) ^ k) * (p : Oun) = a * (p : Oun) ^ (k + 1) := by rw [pow_succ]; ring
                _ = g • y - y := ha
            have hker : π (g • y - y) = 0 := by
              have hk : g • y - y ∈ RingHom.ker π := by
                rw [hπ_ker]
                exact hpowP
              exact (RingHom.mem_ker.mp hk)
            have heq : g • π y - π y = 0 := by
              simpa [map_sub, hπ_equiv] using hker
            exact sub_eq_zero.mp heq
          obtain ⟨e, he⟩ := hEsfix (π y) hresfix
          obtain ⟨x₀, hx₀⟩ := hπ𝒪_surj e
          have hresx₀ : π (algebraMap 𝒪 Oun x₀) = π y := by
            rw [hπ_alg, hx₀, he]
          have hdker : y - algebraMap 𝒪 Oun x₀ ∈ RingHom.ker π := by
            apply RingHom.mem_ker.mpr
            simp [map_sub, hresx₀]
          rw [hπ_ker] at hdker
          obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hdker
          have hfactor : y - algebraMap 𝒪 Oun x₀ = (p : Oun) * z := by
            calc
              y - algebraMap 𝒪 Oun x₀ = z * (p : Oun) := hz.symm
              _ = (p : Oun) * z := by ring
          have hzinv : ∀ g : G, g • z - z ∈ Ideal.span {(p : Oun) ^ k} := by
            intro g
            have hstep : (p : Oun) * (g • z - z) = g • y - y := by
              calc
                (p : Oun) * (g • z - z) = (p : Oun) * (g • z) - (p : Oun) * z := by ring
                _ = (p : 𝒪) • (g • z) - (p : 𝒪) • z := by simp [Algebra.smul_def]
                _ = g • ((p : 𝒪) • z) - (p : 𝒪) • z := by rw [smul_comm g (p : 𝒪) z]
                _ = g • ((p : Oun) * z) - (p : Oun) * z := by simp [Algebra.smul_def]
                _ = g • (y - algebraMap 𝒪 Oun x₀) - (y - algebraMap 𝒪 Oun x₀) := by rw [← hfactor]
                _ = g • y - y := by
                  rw [smul_sub, hEmbedFixed g x₀]
                  ring
            have hpow' : g • y - y ∈ Ideal.span {(p : Oun) ^ (k + 1)} := hy g
            obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hpow'
            have hcancel : (p : Oun) * (g • z - z) =
                (p : Oun) * (a * (p : Oun) ^ k) := by
              calc
                (p : Oun) * (g • z - z) = g • y - y := hstep
                _ = a * (p : Oun) ^ (k + 1) := ha.symm
                _ = (p : Oun) * (a * (p : Oun) ^ k) := by rw [pow_succ]; ring
            have hzero : (p : Oun) * ((g • z - z) - a * (p : Oun) ^ k) = 0 := by
              rw [mul_sub, hcancel]
              ring
            have hfac : g • z - z = a * (p : Oun) ^ k := by
              have hz' := hpreg _ hzero
              exact sub_eq_zero.mp hz'
            apply Ideal.mem_span_singleton'.mpr
            refine ⟨a, ?_⟩
            exact hfac.symm
          obtain ⟨x₁, hx₁⟩ := ih.2 z hzinv
          refine ⟨x₀ + (p : 𝒪) * x₁, ?_⟩
          have hyEq : y = algebraMap 𝒪 Oun x₀ + (p : Oun) * z := by
            have := hfactor
            linear_combination this
          have hresult : algebraMap 𝒪 Oun (x₀ + (p : 𝒪) * x₁) - y =
              (p : Oun) * (algebraMap 𝒪 Oun x₁ - z) := by
            rw [map_add, map_mul]
            simp only [map_natCast]
            rw [hyEq]
            ring
          rw [hresult]
          obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hx₁
          apply Ideal.mem_span_singleton'.mpr
          refine ⟨c, ?_⟩
          calc
            c * (p : Oun) ^ (k + 1) = (p : Oun) * (c * (p : Oun) ^ k) := by rw [pow_succ]; ring
            _ = (p : Oun) * (algebraMap 𝒪 Oun x₁ - z) := by rw [hc]
            _ = _ := by ring
  exact hp n

end BrinonConrad_3_2_8

end Cohen

end PAdicHodge.Section03
