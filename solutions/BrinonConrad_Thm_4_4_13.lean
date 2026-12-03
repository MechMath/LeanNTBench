import Mathlib

namespace PAdicHodge.Section04

set_option autoImplicit false
set_option linter.unusedVariables false
open scoped BigOperators Pointwise

variable (p : ℕ) [Fact p.Prime]

section BrinonConrad_4_4_13

theorem thm_4_4_13
    (G : Type*) [Group G]
    (K : Type*) [Field K]
    (BdRplus : Type*) [CommRing BdRplus] [IsDomain BdRplus] [IsLocalRing BdRplus]
    [IsDiscreteValuationRing BdRplus]
    [IsAdicComplete (IsLocalRing.maximalIdeal BdRplus) BdRplus]
    [Algebra K BdRplus] [MulSemiringAction G BdRplus]
    (hKfix : ∀ (g : G) (x : K), g • algebraMap K BdRplus x = algebraMap K BdRplus x)
    (CK : Type*) [Field CK] [MulSemiringAction G CK]
    (θ : BdRplus →+* CK) (hθsurj : Function.Surjective θ)
    (hθequiv : ∀ (g : G) (x : BdRplus), θ (g • x) = g • θ x)
    (hθker : RingHom.ker θ = IsLocalRing.maximalIdeal BdRplus)
    (t : BdRplus) (htm : Ideal.span {t} = IsLocalRing.maximalIdeal BdRplus)
    (χ : G →* Kˣ)
    (htAct : ∀ g : G, g • t = algebraMap K BdRplus (χ g : K) * t)
    (hCK0 : ∀ c : CK, (∀ g : G, g • c = c) → ∃ x : K, θ (algebraMap K BdRplus x) = c)
    (hCKq : ∀ q : ℤ, q ≠ 0 → ∀ c : CK,
      (∀ g : G, g • c = θ (algebraMap K BdRplus ((χ g ^ q : Kˣ) : K)) * c) → c = 0)
    (BdR : Type*) [Field BdR] [Algebra BdRplus BdR] [IsFractionRing BdRplus BdR]
    [Algebra K BdR] [IsScalarTower K BdRplus BdR] [MulSemiringAction G BdR]
    (hBdRact : ∀ (g : G) (x : BdRplus),
      g • algebraMap BdRplus BdR x = algebraMap BdRplus BdR (g • x)) :
    ∀ b : BdR, (∀ g : G, g • b = b) → ∃ x : K, algebraMap K BdR x = b := by
  let Eig (q : ℤ) (x : BdRplus) : Prop :=
    ∀ g : G, g • x = algebraMap K BdRplus ((χ g ^ q : Kˣ) : K) * x
  have htne : t ≠ 0 := by
    intro ht0
    have hmaxne : IsLocalRing.maximalIdeal BdRplus ≠ (⊥ : Ideal BdRplus) :=
      IsDiscreteValuationRing.not_a_field BdRplus
    apply hmaxne
    rw [← htm, ht0]
    simp
  have htirr : Irreducible t :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer t).2 htm.symm
  have hreszero : ∀ q : ℤ, q ≠ 0 → ∀ x : BdRplus, Eig q x → θ x = 0 := by
    intro q hq x hx
    apply hCKq q hq (θ x)
    intro g
    rw [← hθequiv, hx g, map_mul]
  have hcoeff (g : G) (q : ℤ) :
      algebraMap K BdRplus ((χ g ^ q : Kˣ) : K) =
        algebraMap K BdRplus (χ g : K) *
          algebraMap K BdRplus ((χ g ^ (q - 1) : Kˣ) : K) := by
    rw [← map_mul]
    apply congrArg (algebraMap K BdRplus)
    have hpow : χ g ^ q = χ g * χ g ^ (q - 1) := by
      calc
        χ g ^ q = χ g ^ (1 + (q - 1)) := by congr 1; omega
        _ = χ g ^ (1 : ℤ) * χ g ^ (q - 1) := zpow_add _ _ _
        _ = χ g * χ g ^ (q - 1) := by simp
    simpa using congrArg (fun u : Kˣ => (u : K)) hpow
  have hdivide : ∀ q : ℤ, ∀ x : BdRplus, Eig q x → θ x = 0 →
      ∃ y : BdRplus, x = t * y ∧ Eig (q - 1) y := by
    intro q x hx hθx
    have hxker : x ∈ RingHom.ker θ := by
      change θ x = 0
      exact hθx
    have hxmax : x ∈ IsLocalRing.maximalIdeal BdRplus := by
      rw [← hθker]
      exact hxker
    rw [← htm] at hxmax
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hxmax
    refine ⟨y, hy, ?_⟩
    intro g
    have hmain :
        (algebraMap K BdRplus (χ g : K) * t) * (g • y) =
          algebraMap K BdRplus ((χ g ^ q : Kˣ) : K) * (t * y) := by
      calc
        _ = (g • t) * (g • y) := by rw [htAct]
        _ = g • (t * y) := by rw [smul_mul']
        _ = algebraMap K BdRplus ((χ g ^ q : Kˣ) : K) * (t * y) := by
          rw [← hy, hx g]
    have hmain' :
        (algebraMap K BdRplus (χ g : K) * t) * (g • y) =
          (algebraMap K BdRplus (χ g : K) * t) *
            (algebraMap K BdRplus ((χ g ^ (q - 1) : Kˣ) : K) * y) := by
      rw [hmain, hcoeff]
      ring
    have hχ : algebraMap K BdRplus (χ g : K) ≠ 0 := by
      exact (map_ne_zero (algebraMap K BdRplus)).2 (Units.ne_zero (χ g))
    exact mul_left_cancel₀ (mul_ne_zero hχ htne) hmain'
  have hnegative : ∀ q : ℤ, q < 0 → ∀ x : BdRplus, Eig q x → x = 0 := by
    intro q hq x hx
    have hiter : ∀ n : ℕ, ∃ y : BdRplus,
        x = t ^ n * y ∧ Eig (q - n) y := by
      intro n
      induction n with
      | zero => exact ⟨x, by simp, by simpa using hx⟩
      | succ n ih =>
          obtain ⟨y, hxy, hy⟩ := ih
          have hqn : q - (n : ℤ) ≠ 0 := by omega
          obtain ⟨z, hyz, hz⟩ := hdivide (q - n) y hy
            (hreszero (q - n) hqn y hy)
          refine ⟨z, ?_, ?_⟩
          · rw [hxy, hyz]
            calc
              t ^ n * (t * z) = (t ^ n * t) * z := by ring
              _ = t ^ (n + 1) * z := by rw [pow_succ]
          · have heq : q - (n : ℤ) - 1 = q - ((n + 1 : ℕ) : ℤ) := by omega
            simpa [heq] using hz
    have hhaus : IsHausdorff (IsLocalRing.maximalIdeal BdRplus) BdRplus :=
      IsAdicComplete.toIsHausdorff
    apply hhaus.haus x
    intro n
    obtain ⟨y, hxy, hy⟩ := hiter n
    apply SModEq.zero.mpr
    rw [hxy]
    have hpow : t ^ n ∈ (IsLocalRing.maximalIdeal BdRplus) ^ n := by
      rw [← htm, Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton_self _
    simpa only [smul_eq_mul] using
      (Submodule.smul_mem_smul hpow (by simp : y ∈ (⊤ : Submodule BdRplus BdRplus)))
  have hweightZero : ∀ x : BdRplus, Eig 0 x →
      ∃ k : K, x = algebraMap K BdRplus k := by
    intro x hx
    have hinv : ∀ g : G, g • x = x := by
      intro g
      simpa [Eig] using hx g
    obtain ⟨k, hk⟩ := hCK0 (θ x) (fun g => by rw [← hθequiv, hinv])
    have heigDiff : Eig 0 (x - algebraMap K BdRplus k) := by
      intro g
      rw [smul_sub, hinv g, hKfix g k]
      simp
    have hθdiff : θ (x - algebraMap K BdRplus k) = 0 := by
      rw [map_sub, hk, sub_self]
    obtain ⟨y, hy, hyEig⟩ := hdivide 0 (x - algebraMap K BdRplus k) heigDiff hθdiff
    have hyzero : y = 0 := hnegative (-1) (by norm_num) y (by simpa using hyEig)
    refine ⟨k, ?_⟩
    have := hy
    rw [hyzero, mul_zero] at this
    exact sub_eq_zero.mp this
  have hweightNat : ∀ n : ℕ, ∀ x : BdRplus, Eig (n : ℤ) x →
      ∃ k : K, x = algebraMap K BdRplus k * t ^ n := by
    intro n
    induction n with
    | zero =>
        intro x hx
        obtain ⟨k, hk⟩ := hweightZero x (by simpa using hx)
        exact ⟨k, by simpa using hk⟩
    | succ n ih =>
        intro x hx
        have hn : (n : ℤ) + 1 ≠ 0 := by omega
        have hzero := hreszero ((n : ℤ) + 1) hn x (by simpa using hx)
        obtain ⟨y, hy, hyEig⟩ := hdivide (n + 1) x (by simpa using hx) hzero
        obtain ⟨k, hk⟩ := ih y (by simpa using hyEig)
        refine ⟨k, ?_⟩
        rw [hy, hk]
        simp [pow_succ, mul_assoc, mul_comm]
  intro b hb
  obtain ⟨a, s, hs, hfrac⟩ := IsFractionRing.div_surjective BdRplus b
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs0 htirr
  let x : BdRplus := a * (↑u⁻¹ : BdRplus)
  have hden : algebraMap BdRplus BdR s =
      algebraMap BdRplus BdR (↑u : BdRplus) *
        (algebraMap BdRplus BdR t) ^ n := by
    rw [hu, map_mul, map_pow]
  have hrel : algebraMap BdRplus BdR x =
      algebraMap BdRplus BdR (t ^ n) * b := by
    dsimp [x]
    have hmapt : algebraMap BdRplus BdR t ≠ 0 :=
      by simpa using (IsFractionRing.injective BdRplus BdR).ne htne
    calc
      _ = algebraMap BdRplus BdR a * (algebraMap BdRplus BdR (↑u : BdRplus))⁻¹ := by
        simp [map_mul]
      _ = (algebraMap BdRplus BdR t) ^ n *
          (algebraMap BdRplus BdR a / algebraMap BdRplus BdR s) := by
        rw [hden]
        field_simp [hmapt]
      _ = algebraMap BdRplus BdR (t ^ n) * b := by
        rw [hfrac, ← map_pow]
  have hmap (c : K) :
      algebraMap BdRplus BdR (algebraMap K BdRplus c) = algebraMap K BdR c :=
    (IsScalarTower.algebraMap_apply K BdRplus BdR c).symm
  have hmul (c : K) (y : BdRplus) :
      algebraMap K BdR c * algebraMap BdRplus BdR y =
        algebraMap BdRplus BdR (algebraMap K BdRplus c * y) := by
    rw [← hmap c, map_mul]
  have hxEig : Eig (n : ℤ) x := by
    intro g
    have htpow : g • t ^ n =
        algebraMap K BdRplus ((χ g ^ (n : ℤ) : Kˣ) : K) * t ^ n := by
      have hpowAction : ∀ m : ℕ, g • t ^ m = (g • t) ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            calc
              g • t ^ (m + 1) = g • (t ^ m * t) := by rw [pow_succ]
              _ = (g • t ^ m) * (g • t) := by rw [smul_mul']
              _ = (g • t) ^ m * (g • t) := by rw [ih]
              _ = (g • t) ^ (m + 1) := by rw [pow_succ]
      calc
        g • t ^ n = (g • t) ^ n := hpowAction n
        _ = (algebraMap K BdRplus (χ g : K) * t) ^ n := by rw [htAct]
        _ = algebraMap K BdRplus ((χ g ^ (n : ℤ) : Kˣ) : K) * t ^ n := by
          rw [mul_pow, ← map_pow]
          simp [zpow_natCast]
    apply IsFractionRing.injective BdRplus BdR
    calc
      algebraMap BdRplus BdR (g • x) = g • algebraMap BdRplus BdR x :=
        (hBdRact g x).symm
      _ = g • (algebraMap BdRplus BdR (t ^ n) * b) := by rw [hrel]
      _ = algebraMap BdRplus BdR (g • t ^ n) * b := by
        rw [smul_mul', hBdRact g (t ^ n), hb g]
      _ = algebraMap BdRplus BdR
          (algebraMap K BdRplus ((χ g ^ (n : ℤ) : Kˣ) : K) * x) := by
        calc
          algebraMap BdRplus BdR (g • t ^ n) * b =
              algebraMap BdRplus BdR
                (algebraMap K BdRplus ((χ g ^ (n : ℤ) : Kˣ) : K) * t ^ n) * b := by
            rw [htpow]
          _ = algebraMap BdRplus BdR
                (algebraMap K BdRplus ((χ g ^ (n : ℤ) : Kˣ) : K)) *
                algebraMap BdRplus BdR (t ^ n) * b := by rw [map_mul]
          _ = algebraMap K BdR ((χ g ^ (n : ℤ) : Kˣ) : K) *
                (algebraMap BdRplus BdR (t ^ n) * b) := by rw [hmap, mul_assoc]
          _ = algebraMap K BdR ((χ g ^ (n : ℤ) : Kˣ) : K) *
                algebraMap BdRplus BdR x := by rw [← hrel]
          _ = algebraMap BdRplus BdR
                (algebraMap K BdRplus ((χ g ^ (n : ℤ) : Kˣ) : K) * x) := by
            exact hmul _ _
  obtain ⟨k, hx⟩ := hweightNat n x hxEig
  have hfinal : algebraMap BdRplus BdR x =
      algebraMap K BdR k * (algebraMap BdRplus BdR t) ^ n := by
    rw [hx, map_mul, map_pow]
    rw [hmap]
  rw [hrel] at hfinal
  rw [map_pow] at hfinal
  have htPowNe : (algebraMap BdRplus BdR t) ^ n ≠ 0 :=
    pow_ne_zero n (by simpa using (IsFractionRing.injective BdRplus BdR).ne htne)
  have hbval : b = algebraMap K BdR k := by
    apply mul_left_cancel₀ htPowNe
    calc
      (algebraMap BdRplus BdR t) ^ n * b =
          algebraMap K BdR k * (algebraMap BdRplus BdR t) ^ n := hfinal
      _ = (algebraMap BdRplus BdR t) ^ n * algebraMap K BdR k := by
        rw [mul_comm]
  exact ⟨k, hbval.symm⟩

end BrinonConrad_4_4_13
end PAdicHodge.Section04
