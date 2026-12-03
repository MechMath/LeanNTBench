/- @problem
id:          NT-0075
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex23
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/AtiyahMacdonald_Ch3_Ex23.lean
status:      staging
targets:     statement_a, statement_b, statement_c, statement_d, statement_e
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/84
upstream:
reviewed_by:
defects:
-/
import Mathlib



/- ═══════════════ [AM 3.23] the presheaf A(U) = A_f on basic open sets ═══════════════ -/

namespace AM_3_ex23


open PrimeSpectrum

variable {A : Type*} [CommRing A]

private theorem exists_pos_pow_eq_mul (f g : A)
    (h : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f) :
    ∃ (n : ℕ) (u : A), 0 < n ∧ g ^ n = u * f := by
  obtain ⟨n, hn⟩ := (PrimeSpectrum.basicOpen_le_basicOpen_iff g f).mp h
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hn
  cases n with
  | zero =>
      have hu1 : 1 ∈ Ideal.span ({f} : Set A) := by simpa using hn
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hu1
      have hv' : v * f = 1 := by simpa using hv
      refine ⟨1, g * v, by norm_num, ?_⟩
      rw [pow_one]
      calc
        g = g * 1 := by ring
        _ = g * (v * f) := by rw [hv']
        _ = (g * v) * f := by ring
  | succ n =>
      refine ⟨n + 1, u, Nat.zero_lt_succ _, ?_⟩
      simpa using hu.symm



/-- **A&M Ch 3, Ex 23(a).** "If `U = X_f`, show that the ring `A(U) = A_f` depends only
on `U` and not on `f`": if `X_f = X_g` then `A_f` and `A_g` are canonically isomorphic
`A`-algebras. -/
theorem statement_a (f g : A)
    (h : PrimeSpectrum.basicOpen f = PrimeSpectrum.basicOpen g) :
    Nonempty (Localization.Away f ≃ₐ[A] Localization.Away g) := by
  let φ : Localization.Away f →+* Localization.Away g :=
    Localization.awayLift (algebraMap A (Localization.Away g)) f
      ((PrimeSpectrum.basicOpen_le_basicOpen_iff_algebraMap_isUnit (f := g) (g := f)).mp h.ge)
  let ψ : Localization.Away g →+* Localization.Away f :=
    Localization.awayLift (algebraMap A (Localization.Away f)) g
      ((PrimeSpectrum.basicOpen_le_basicOpen_iff_algebraMap_isUnit (f := f) (g := g)).mp h.le)
  have hφ : φ.comp (algebraMap A (Localization.Away f)) = algebraMap A (Localization.Away g) := by
    simp [φ, Localization.awayLift]
  have hψ : ψ.comp (algebraMap A (Localization.Away g)) = algebraMap A (Localization.Away f) := by
    simp [ψ, Localization.awayLift]
  have h₁ : ψ.comp φ = RingHom.id (Localization.Away f) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    simp [RingHom.comp_assoc, hφ, hψ]
  have h₂ : φ.comp ψ = RingHom.id (Localization.Away g) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers g)
    simp [RingHom.comp_assoc, hφ, hψ]
  let φₐ : Localization.Away f →ₐ[A] Localization.Away g :=
    { toRingHom := φ
      commutes' := fun a => by
        have := congrArg (fun k : A →+* Localization.Away g => k a) hφ
        simpa [RingHom.comp_apply] using this }
  refine ⟨AlgEquiv.ofBijective φₐ ?_⟩
  constructor
  · intro x y hxy
    change φ x = φ y at hxy
    have hx : ψ (φ x) = x := by
      have hx := congrArg (fun k : Localization.Away f →+* Localization.Away f => k x) h₁
      simpa [RingHom.comp_apply] using hx
    have hy : ψ (φ y) = y := by
      have hy := congrArg (fun k : Localization.Away f →+* Localization.Away f => k y) h₁
      simpa [RingHom.comp_apply] using hy
    calc
      x = ψ (φ x) := hx.symm
      _ = ψ (φ y) := congrArg ψ hxy
      _ = y := hy
  · intro y
    refine ⟨ψ y, ?_⟩
    have hy := congrArg (fun k : Localization.Away g →+* Localization.Away g => k y) h₂
    simpa [RingHom.comp_apply] using hy

/-- **A&M Ch 3, Ex 23(b).** "Let `U' = X_g` be another basic open set such that
`U' ⊆ U`.  Show that there is an equation of the form `gⁿ = uf` for some integer `n > 0`
and some `u ∈ A`, and use this to define a homomorphism `ρ : A(U) → A(U')` (i.e.
`A_f → A_g`) by mapping `a/fᵐ` to `auᵐ/gᵐⁿ`.  Show that `ρ` depends only on `U` and
`U'`."

Formalized as: (i) the equation `gⁿ = uf` exists; (ii) there is a (restriction)
homomorphism `ρ : A_f → A_g` compatible with the canonical maps from `A`, it is the
unique such homomorphism ("depends only on `U` and `U'`"), and it satisfies the book's
formula `ρ(a/fᵐ) = auᵐ/gᵐⁿ` for every equation `gⁿ = uf`. -/
theorem statement_b (f g : A)
    (h : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f) :
    (∃ (n : ℕ) (u : A), 0 < n ∧ g ^ n = u * f) ∧
    ∃ ρ : Localization.Away f →+* Localization.Away g,
      ρ.comp (algebraMap A (Localization.Away f)) = algebraMap A (Localization.Away g) ∧
      (∀ ρ' : Localization.Away f →+* Localization.Away g,
        ρ'.comp (algebraMap A (Localization.Away f)) =
          algebraMap A (Localization.Away g) → ρ' = ρ) ∧
      ∀ (n : ℕ) (u : A), g ^ n = u * f →
        ∀ (a : A) (m : ℕ),
          ρ (Localization.mk a ⟨f ^ m, pow_mem (Submonoid.mem_powers f) m⟩) =
            Localization.mk (a * u ^ m)
              ⟨g ^ (m * n), pow_mem (Submonoid.mem_powers g) (m * n)⟩ := by
  obtain ⟨n, u, hnpos, heq⟩ := exists_pos_pow_eq_mul f g h
  refine ⟨⟨n, u, hnpos, heq⟩, ?_⟩
  let hu : IsUnit (algebraMap A (Localization.Away g) f) :=
    (PrimeSpectrum.basicOpen_le_basicOpen_iff_algebraMap_isUnit (f := g) (g := f)).mp h
  let ρ : Localization.Away f →+* Localization.Away g :=
    Localization.awayLift (algebraMap A (Localization.Away g)) f hu
  have hρ : ρ.comp (algebraMap A (Localization.Away f)) = algebraMap A (Localization.Away g) := by
    simp [ρ, Localization.awayLift]
  refine ⟨ρ, hρ, ?_, ?_⟩
  · intro ρ' hρ'
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    calc
      ρ'.comp (algebraMap A (Localization.Away f)) = algebraMap A (Localization.Away g) := hρ'
      _ = ρ.comp (algebraMap A (Localization.Away f)) := hρ.symm
  · intro n' u' heq' a m
    let v : Localization.Away g := Localization.mk u' ⟨g ^ n', pow_mem (Submonoid.mem_powers g) n'⟩
    have hden : IsUnit (algebraMap A (Localization.Away g) (g ^ n')) :=
      IsLocalization.map_units (Localization.Away g) ⟨g ^ n', pow_mem (Submonoid.mem_powers g) n'⟩
    have hvden : v * algebraMap A (Localization.Away g) (g ^ n') = algebraMap A (Localization.Away g) u' := by
      dsimp [v]
      rw [Localization.mk_eq_mk']
      exact IsLocalization.mk'_spec _ _ _
    have hv : algebraMap A (Localization.Away g) f * v = 1 := by
      apply (IsUnit.mul_right_inj hden).1
      calc
        algebraMap A (Localization.Away g) (g ^ n') *
            (algebraMap A (Localization.Away g) f * v) =
              algebraMap A (Localization.Away g) f *
                (v * algebraMap A (Localization.Away g) (g ^ n')) := by ac_rfl
        _ = algebraMap A (Localization.Away g) f * algebraMap A (Localization.Away g) u' := by rw [hvden]
        _ = algebraMap A (Localization.Away g) (f * u') := by rw [← map_mul]
        _ = algebraMap A (Localization.Away g) (u' * f) := by rw [mul_comm]
        _ = algebraMap A (Localization.Away g) (g ^ n') := by rw [← heq']
        _ = algebraMap A (Localization.Away g) (g ^ n') * 1 := by simp
    let ρ' : Localization.Away f →+* Localization.Away g :=
      Localization.awayLift (algebraMap A (Localization.Away g)) f
        (isUnit_iff_exists_inv.mpr ⟨v, hv⟩)
    have hρ' : ρ'.comp (algebraMap A (Localization.Away f)) = algebraMap A (Localization.Away g) := by
      simp [ρ', Localization.awayLift]
    have hEq : ρ = ρ' := by
      apply IsLocalization.ringHom_ext (Submonoid.powers f)
      simp [hρ, hρ']
    rw [hEq]
    rw [Localization.awayLift_mk (algebraMap A (Localization.Away g)) f a v hv m]
    dsimp [v]
    rw [Localization.mk_eq_mk']
    calc
      algebraMap A (Localization.Away g) a *
          IsLocalization.mk' (Localization.Away g) u'
            ⟨g ^ n', pow_mem (Submonoid.mem_powers g) n'⟩ ^ m =
          IsLocalization.mk' (Localization.Away g) a (1 : Submonoid.powers g) *
            IsLocalization.mk' (Localization.Away g) (u' ^ m)
              (⟨g ^ n', pow_mem (Submonoid.mem_powers g) n'⟩ ^ m) := by
            rw [IsLocalization.mk'_one, ← IsLocalization.mk'_pow]
      _ = IsLocalization.mk' (Localization.Away g) (a * u' ^ m)
            ((1 : Submonoid.powers g) * ⟨g ^ n', pow_mem (Submonoid.mem_powers g) n'⟩ ^ m) := by
            rw [← IsLocalization.mk'_mul]
      _ = IsLocalization.mk' (Localization.Away g) (a * u' ^ m)
            ⟨g ^ (m * n'), pow_mem (Submonoid.mem_powers g) (m * n')⟩ := by
            congr 2
            apply Subtype.ext
            simp [pow_mul, Nat.mul_comm]

/-- **A&M Ch 3, Ex 23(c).** "If `U = U'`, then `ρ` is the identity map."  With
`U = U' = X_f` (same presentation), any restriction homomorphism — i.e. any ring
homomorphism `A_f → A_f` compatible with the canonical maps from `A` — is the
identity. -/
theorem statement_c (f : A) (ρ : Localization.Away f →+* Localization.Away f)
    (hρ : ρ.comp (algebraMap A (Localization.Away f)) =
      algebraMap A (Localization.Away f)) :
    ρ = RingHom.id (Localization.Away f) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers f)
  calc
    ρ.comp (algebraMap A (Localization.Away f)) = algebraMap A (Localization.Away f) := hρ
    _ = (RingHom.id (Localization.Away f)).comp (algebraMap A (Localization.Away f)) := by simp

/-- **A&M Ch 3, Ex 23(d).** "If `U ⊇ U' ⊇ U''` are basic open sets in `X`, show that
the diagram `A(U) → A(U'')`, factoring through `A(U')` (in which the arrows are
restriction homomorphisms), is commutative": with `U = X_f ⊇ U' = X_g ⊇ U'' = X_k`,
the composite of the restriction homomorphisms `A_f → A_g → A_k` equals the restriction
homomorphism `A_f → A_k`. -/
theorem statement_d (f g k : A)
    (hgf : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f)
    (hkg : PrimeSpectrum.basicOpen k ≤ PrimeSpectrum.basicOpen g)
    (ρ₁ : Localization.Away f →+* Localization.Away g)
    (ρ₂ : Localization.Away g →+* Localization.Away k)
    (ρ₃ : Localization.Away f →+* Localization.Away k)
    (h₁ : ρ₁.comp (algebraMap A (Localization.Away f)) =
      algebraMap A (Localization.Away g))
    (h₂ : ρ₂.comp (algebraMap A (Localization.Away g)) =
      algebraMap A (Localization.Away k))
    (h₃ : ρ₃.comp (algebraMap A (Localization.Away f)) =
      algebraMap A (Localization.Away k)) :
    ρ₂.comp ρ₁ = ρ₃ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers f)
  calc
    (ρ₂.comp ρ₁).comp (algebraMap A (Localization.Away f)) =
        algebraMap A (Localization.Away k) := by
      rw [RingHom.comp_assoc, h₁, h₂]
    _ = ρ₃.comp (algebraMap A (Localization.Away f)) := h₃.symm

/-- The canonical map `A(U) = A_f → A_𝔭` for a point `x = 𝔭 ∈ U = X_f` (i.e. `f ∉ 𝔭`);
this is the cocone map to the stalk in Ex 23(e). -/
noncomputable def toStalk (𝔭 : Ideal A) [𝔭.IsPrime] (f : A) (hf : f ∉ 𝔭) :
    Localization.Away f →+* Localization.AtPrime 𝔭 :=
  Localization.awayLift (algebraMap A (Localization.AtPrime 𝔭)) f
    (IsLocalization.map_units (M := 𝔭.primeCompl) (Localization.AtPrime 𝔭) ⟨f, hf⟩)

private theorem toStalk_eq_map (𝔭 : Ideal A) [𝔭.IsPrime] (f : A) (hf : f ∉ 𝔭) :
    toStalk 𝔭 f hf = IsLocalization.map (Localization.AtPrime 𝔭) (RingHom.id A)
      (show Submonoid.powers f ≤ 𝔭.primeCompl.comap (RingHom.id A) from by
        rintro x ⟨n, rfl⟩
        exact 𝔭.primeCompl.pow_mem hf n) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers f)
  simp [toStalk, Localization.awayLift, IsLocalization.map_comp]

/-- **A&M Ch 3, Ex 23(e).** "Let `x (= 𝔭)` be a point of `X`.  Show that
`lim_{U ∋ x} A(U) ≅ A_𝔭`."

Formalized by the concrete universal property of the direct limit of the rings
`A(U) = A_f` over the basic open sets `U = X_f ∋ x` (i.e. `f ∉ 𝔭`), with cocone maps
`toStalk 𝔭 f hf : A_f → A_𝔭`:
1. (cocone compatibility) the maps `toStalk` commute with all restriction
   homomorphisms `A_f → A_g`;
2. (joint surjectivity) every element of `A_𝔭` comes from some `A_f` with `f ∉ 𝔭`;
3. (eventual equality) two elements of `A_f` with the same image in `A_𝔭` are
   identified by some restriction homomorphism `A_f → A_g` with `𝔭 ∈ X_g ⊆ X_f`.
Together these say precisely that `A_𝔭` is the direct limit `lim_{U ∋ x} A(U)`. -/
theorem statement_e (𝔭 : Ideal A) [𝔭.IsPrime] :
    (∀ (f g : A) (hf : f ∉ 𝔭) (hg : g ∉ 𝔭)
        (ρ : Localization.Away f →+* Localization.Away g),
        ρ.comp (algebraMap A (Localization.Away f)) =
          algebraMap A (Localization.Away g) →
        (toStalk 𝔭 g hg).comp ρ = toStalk 𝔭 f hf) ∧
    (∀ y : Localization.AtPrime 𝔭,
        ∃ (f : A) (hf : f ∉ 𝔭) (z : Localization.Away f), toStalk 𝔭 f hf z = y) ∧
    ∀ (f : A) (hf : f ∉ 𝔭) (z w : Localization.Away f),
      toStalk 𝔭 f hf z = toStalk 𝔭 f hf w →
      ∃ (g : A) (hg : g ∉ 𝔭) (ρ : Localization.Away f →+* Localization.Away g),
        PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f ∧
        ρ.comp (algebraMap A (Localization.Away f)) =
          algebraMap A (Localization.Away g) ∧
        ρ z = ρ w := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g hf hg ρ hρ
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    calc
      ((toStalk 𝔭 g hg).comp ρ).comp (algebraMap A (Localization.Away f)) =
          algebraMap A (Localization.AtPrime 𝔭) := by
        rw [RingHom.comp_assoc, hρ]
        simp [toStalk, Localization.awayLift]
      _ = (toStalk 𝔭 f hf).comp (algebraMap A (Localization.Away f)) := by
        simp [toStalk, Localization.awayLift]
  · intro y
    obtain ⟨⟨a, s⟩, hy⟩ := IsLocalization.surj (𝔭.primeCompl) y
    let f : A := s
    have hf : f ∉ 𝔭 := s.2
    let hle : Submonoid.powers f ≤ 𝔭.primeCompl.comap (RingHom.id A) := by
      rintro x ⟨n, rfl⟩
      exact 𝔭.primeCompl.pow_mem hf n
    let d : Submonoid.powers f := ⟨f, ⟨1, by simp⟩⟩
    let z : Localization.Away f := IsLocalization.mk' (Localization.Away f) a d
    refine ⟨f, hf, z, ?_⟩
    rw [toStalk_eq_map]
    change IsLocalization.map (Localization.AtPrime 𝔭) (RingHom.id A) hle
      (IsLocalization.mk' (Localization.Away f) a d) = y
    rw [IsLocalization.map_mk' (T := 𝔭.primeCompl) (Q := Localization.AtPrime 𝔭) hle a d]
    apply (IsUnit.mul_left_inj (IsLocalization.map_units (Localization.AtPrime 𝔭) s)).1
    calc
      IsLocalization.mk' (Localization.AtPrime 𝔭) a ⟨f, hf⟩ *
          algebraMap A (Localization.AtPrime 𝔭) f = algebraMap A (Localization.AtPrime 𝔭) a :=
        IsLocalization.mk'_spec _ _ _
      _ = y * algebraMap A (Localization.AtPrime 𝔭) f := hy.symm
  · intro f hf z w hzw
    obtain ⟨a, d, hz⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers f) z
    obtain ⟨m, hm⟩ := d.2
    let dm : Submonoid.powers f := ⟨f ^ m, pow_mem (Submonoid.mem_powers f) m⟩
    have hdm : d = dm := by
      apply Subtype.ext
      exact hm.symm
    rw [hdm] at hz
    obtain ⟨b, e, hw⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers f) w
    obtain ⟨n, hn⟩ := e.2
    let en : Submonoid.powers f := ⟨f ^ n, pow_mem (Submonoid.mem_powers f) n⟩
    have hen : e = en := by
      apply Subtype.ext
      exact hn.symm
    rw [hen] at hw
    have hle : Submonoid.powers f ≤ 𝔭.primeCompl.comap (RingHom.id A) := by
      rintro x ⟨j, rfl⟩
      exact 𝔭.primeCompl.pow_mem hf j
    have hzto : toStalk 𝔭 f hf z = IsLocalization.mk' (Localization.AtPrime 𝔭) a ⟨f ^ m, 𝔭.primeCompl.pow_mem hf m⟩ := by
      rw [← hz, toStalk_eq_map]
      exact IsLocalization.map_mk' hle a dm
    have hwto : toStalk 𝔭 f hf w = IsLocalization.mk' (Localization.AtPrime 𝔭) b ⟨f ^ n, 𝔭.primeCompl.pow_mem hf n⟩ := by
      rw [← hw, toStalk_eq_map]
      exact IsLocalization.map_mk' hle b en
    have hfrac : IsLocalization.mk' (Localization.AtPrime 𝔭) a ⟨f ^ m, 𝔭.primeCompl.pow_mem hf m⟩ =
        IsLocalization.mk' (Localization.AtPrime 𝔭) b ⟨f ^ n, 𝔭.primeCompl.pow_mem hf n⟩ :=
      hzto.symm.trans (hzw.trans hwto)
    have hcross : algebraMap A (Localization.AtPrime 𝔭) (a * f ^ n) =
        algebraMap A (Localization.AtPrime 𝔭) (b * f ^ m) := by
      have haux := (IsLocalization.mk'_eq_iff_eq_mul).mp hfrac
      calc
        algebraMap A (Localization.AtPrime 𝔭) (a * f ^ n) =
            algebraMap A (Localization.AtPrime 𝔭) a * algebraMap A (Localization.AtPrime 𝔭) (f ^ n) := by rw [map_mul]
        _ = (IsLocalization.mk' (Localization.AtPrime 𝔭) b ⟨f ^ n, 𝔭.primeCompl.pow_mem hf n⟩ *
              algebraMap A (Localization.AtPrime 𝔭) (f ^ m)) * algebraMap A (Localization.AtPrime 𝔭) (f ^ n) := by rw [haux]
        _ = algebraMap A (Localization.AtPrime 𝔭) b * algebraMap A (Localization.AtPrime 𝔭) (f ^ m) := by
              calc
                (IsLocalization.mk' (Localization.AtPrime 𝔭) b ⟨f ^ n, 𝔭.primeCompl.pow_mem hf n⟩ *
                    algebraMap A (Localization.AtPrime 𝔭) (f ^ m)) *
                    algebraMap A (Localization.AtPrime 𝔭) (f ^ n) =
                    (IsLocalization.mk' (Localization.AtPrime 𝔭) b ⟨f ^ n, 𝔭.primeCompl.pow_mem hf n⟩ *
                      algebraMap A (Localization.AtPrime 𝔭) (f ^ n)) *
                      algebraMap A (Localization.AtPrime 𝔭) (f ^ m) := by ring
                _ = algebraMap A (Localization.AtPrime 𝔭) b * algebraMap A (Localization.AtPrime 𝔭) (f ^ m) := by
                      rw [IsLocalization.mk'_spec]
        _ = algebraMap A (Localization.AtPrime 𝔭) (b * f ^ m) := by rw [map_mul]
    obtain ⟨c, hceq⟩ :=
      (IsLocalization.eq_iff_exists (𝔭.primeCompl) (Localization.AtPrime 𝔭)).mp hcross
    let g : A := (c : A) * f
    have hg : g ∉ 𝔭 := 𝔭.primeCompl.mul_mem c.2 hf
    have hsub : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f := by
      simpa [g] using PrimeSpectrum.basicOpen_mul_le_right (c : A) f
    obtain ⟨_, ρ, hρ, -, hformula⟩ := statement_b f g hsub
    have hpow : g ^ 1 = (c : A) * f := by simp [g]
    have hcrossA : g * ((a * (c : A) ^ m) * g ^ n) =
        g * ((b * (c : A) ^ n) * g ^ m) := by
      dsimp [g]
      calc
        ((c : A) * f) * ((a * (c : A) ^ m) * ((c : A) * f) ^ n) =
            (c : A) ^ (m + n) * f * ((c : A) * (a * f ^ n)) := by
              simp only [mul_pow, pow_add]
              ring
        _ = (c : A) ^ (m + n) * f * ((c : A) * (b * f ^ m)) := by
              exact congrArg (fun x : A => (c : A) ^ (m + n) * f * x) hceq
        _ = ((c : A) * f) * ((b * (c : A) ^ n) * ((c : A) * f) ^ m) := by
              simp only [mul_pow, pow_add]
              ring
    have hcrossAway : algebraMap A (Localization.Away g)
          ((a * (c : A) ^ m) * g ^ n) =
        algebraMap A (Localization.Away g) ((b * (c : A) ^ n) * g ^ m) := by
      apply (IsLocalization.eq_iff_exists (Submonoid.powers g) (Localization.Away g)).2
      exact ⟨⟨g, ⟨1, by simp⟩⟩, hcrossA⟩
    have hleftUnit : IsUnit (algebraMap A (Localization.Away g) (g ^ m)) :=
      IsLocalization.map_units (Localization.Away g) ⟨g ^ m, pow_mem (Submonoid.mem_powers g) m⟩
    have hrightUnit : IsUnit (algebraMap A (Localization.Away g) (g ^ n)) :=
      IsLocalization.map_units (Localization.Away g) ⟨g ^ n, pow_mem (Submonoid.mem_powers g) n⟩
    have hfraction :
        IsLocalization.mk' (Localization.Away g) (a * (c : A) ^ m)
          ⟨g ^ m, pow_mem (Submonoid.mem_powers g) m⟩ =
        IsLocalization.mk' (Localization.Away g) (b * (c : A) ^ n)
          ⟨g ^ n, pow_mem (Submonoid.mem_powers g) n⟩ := by
      apply (IsUnit.mul_left_inj (hleftUnit.mul hrightUnit)).1
      calc
        IsLocalization.mk' (Localization.Away g) (a * (c : A) ^ m)
            ⟨g ^ m, pow_mem (Submonoid.mem_powers g) m⟩ *
            (algebraMap A (Localization.Away g) (g ^ m) * algebraMap A (Localization.Away g) (g ^ n)) =
            algebraMap A (Localization.Away g) ((a * (c : A) ^ m) * g ^ n) := by
              calc
                _ = (IsLocalization.mk' (Localization.Away g) (a * (c : A) ^ m)
                    ⟨g ^ m, pow_mem (Submonoid.mem_powers g) m⟩ *
                    algebraMap A (Localization.Away g) (g ^ m)) *
                    algebraMap A (Localization.Away g) (g ^ n) := by ring
                _ = algebraMap A (Localization.Away g) (a * (c : A) ^ m) *
                    algebraMap A (Localization.Away g) (g ^ n) := by rw [IsLocalization.mk'_spec]
                _ = _ := by simp only [map_mul]
        _ = algebraMap A (Localization.Away g) ((b * (c : A) ^ n) * g ^ m) := hcrossAway
        _ = IsLocalization.mk' (Localization.Away g) (b * (c : A) ^ n)
            ⟨g ^ n, pow_mem (Submonoid.mem_powers g) n⟩ *
            (algebraMap A (Localization.Away g) (g ^ m) * algebraMap A (Localization.Away g) (g ^ n)) := by
              calc
                _ = algebraMap A (Localization.Away g) (b * (c : A) ^ n) *
                    algebraMap A (Localization.Away g) (g ^ m) := by rw [map_mul]
                _ = (IsLocalization.mk' (Localization.Away g) (b * (c : A) ^ n)
                    ⟨g ^ n, pow_mem (Submonoid.mem_powers g) n⟩ *
                    algebraMap A (Localization.Away g) (g ^ n)) *
                    algebraMap A (Localization.Away g) (g ^ m) := by rw [IsLocalization.mk'_spec]
                _ = _ := by ring
    have hformZ : ρ (IsLocalization.mk' (Localization.Away f) a dm) =
        IsLocalization.mk' (Localization.Away g) (a * (c : A) ^ m)
          ⟨g ^ m, pow_mem (Submonoid.mem_powers g) m⟩ := by
      simpa [Localization.mk_eq_mk', Nat.mul_one] using hformula 1 (c : A) hpow a m
    have hformW : ρ (IsLocalization.mk' (Localization.Away f) b en) =
        IsLocalization.mk' (Localization.Away g) (b * (c : A) ^ n)
          ⟨g ^ n, pow_mem (Submonoid.mem_powers g) n⟩ := by
      simpa [Localization.mk_eq_mk', Nat.mul_one] using hformula 1 (c : A) hpow b n
    refine ⟨g, hg, ρ, hsub, hρ, ?_⟩
    rw [← hz, ← hw, hformZ, hformW]
    exact hfraction

end AM_3_ex23
