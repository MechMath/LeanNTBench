/- @problem
id:          NT-0305
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_IV_6_Ex3.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/315
upstream:
reviewed_by:
defects:     corrected-source-integral-unit-rescaling
-/
import Mathlib
import Common.ClassField.PValuation

namespace Neukirch_ANT_IV_6_Ex3



namespace Sec6A

open scoped BigOperators

universe u v

namespace IV_6_ex3

open LeanNTBench.ClassField

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]
variable (A : Type*) [CommGroup A] [MulDistribMulAction G A]

/-- The actual fixed subgroup of the coefficient module. -/
abbrev fixedSub (U : Subgroup G) : Subgroup A := fixedSubgroup G A U

/-- The finite norm with explicit inclusion and openness witnesses. -/
noncomputable def transNorm (U V : Subgroup G) (hVU : V ≤ U)
    (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G)) :
    fixedSub G A V →* fixedSub G A U := by
  letI : Finite (U ⧸ V.subgroupOf U) :=
    Subgroup.quotient_finite_of_isOpen' U _ hU
      (hV.preimage continuous_subtype_val)
  exact relativeNorm G A U V hVU

/-- The genuine norm image inside `A^U`. -/
noncomputable def normGroup (U V : Subgroup G) (hVU : V ≤ U)
    (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G)) :
    Subgroup (fixedSub G A U) :=
  (transNorm G A U V hVU hU hV).range

/-- The augmentation subgroup `I_{G(L|K)}A_L` (see `IV_6_ex1.augGroup`). -/
def augGroup (U V : Subgroup G) : Subgroup A :=
  Subgroup.closure {x : A | ∃ σ ∈ U, ∃ a ∈ fixedSub G A V, x = (σ • a) * a⁻¹}

/-- The class field axiom (see `IV_6_ex1.ClassFieldAxiom`); it concerns only
`(G, A)` and is common to all pairs `(d, v)`. -/
noncomputable def ClassFieldAxiom : Prop :=
  ∀ U V : Subgroup G,
    (∀ σ ∈ U, ∀ τ ∈ V, σ * τ * σ⁻¹ ∈ V) →
    (∃ σ₀ ∈ U, ∀ τ ∈ U, ∃ m : ℤ, τ⁻¹ * σ₀ ^ m ∈ V) →
    ∀ (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G)) (hVU : V ≤ U),
      (normGroup G A U V hVU hU hV).index = (V.subgroupOf U).index ∧
      (∀ a : fixedSub G A V,
        (transNorm G A U V hVU hU hV a = 1 ↔ (a : A) ∈ augGroup G A U V))

/-- `f_K = (d(G) : d(G_K))` for a `p`-valued `d` (index in `ℤ_p`). -/
noncomputable def dIndexP (p : ℕ) [Fact p.Prime] (d : G → ℤ_[p]) (U : Subgroup G) : ℕ :=
  (AddSubgroup.closure (d '' (U : Set G))).index

/-- Henselian `P`-valuation for `P = {p}` (§5, Exercise 2), with the integer
normalization considered up to one `p`-adic unit `c`: the image of `v`
contains `cℤ`, and the residue condition uses that same lattice. This is
the editorial normalization used for integral unit rescaling in the
revised Exercise 3; see `metadata/NT-0305-source-audit.md`. The norm-image condition
is `v(N_{K|k}A_K) = f_K v(A_k)` for finite `K|k`, where
`f_K = (d(G) : d(G_K))`. -/
noncomputable def IsHenselianP (p : ℕ) [Fact p.Prime] (d : G → ℤ_[p]) (v : A → ℤ_[p]) : Prop :=
  (∃ c : ℤ_[p]ˣ,
    (∀ m : ℤ, ∃ a ∈ fixedSub G A (⊤ : Subgroup G),
      v a = (c : ℤ_[p]) * (m : ℤ_[p])) ∧
    ∀ e : ℕ,
      (∀ a ∈ fixedSub G A (⊤ : Subgroup G), ∃ (m : ℤ) (b : A),
          b ∈ fixedSub G A (⊤ : Subgroup G) ∧
            v a = (c : ℤ_[p]) * (m : ℤ_[p]) + (p : ℤ_[p]) ^ e * v b) ∧
      (∀ (m : ℤ) (b : A), b ∈ fixedSub G A (⊤ : Subgroup G) →
          (c : ℤ_[p]) * (m : ℤ_[p]) = (p : ℤ_[p]) ^ e * v b →
            ((p : ℤ) ^ e) ∣ m)) ∧
  (∀ U : Subgroup G, (hU : IsOpen (U : Set G)) →
    Set.range (fun a : fixedSub G A U =>
      v ((transNorm G A ⊤ U le_top isOpen_univ hU a : fixedSub G A ⊤) : A)) =
      (fun z : ℤ_[p] => dIndexP G p d U • z) ''
        Set.range (fun a : fixedSub G A ⊤ => v (a : A)))

/-- The "level-`m`" subgroup `d⁻¹(p^m ℤ_p) ≤ G`; its fixed field is the `m`-th
layer of the `ℤ_p`-extension cut out by `d`. -/
def levelSub (p : ℕ) [Fact p.Prime] (d : G → ℤ_[p])
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ) (m : ℕ) : Subgroup G where
  carrier := {σ : G | ∃ z : ℤ_[p], d σ = (p : ℤ_[p]) ^ m * z}
  one_mem' := by
    have h1 : d 1 = 0 := by
      have h := hd 1 1
      rw [one_mul] at h
      linear_combination -h
    exact ⟨0, by rw [h1, mul_zero]⟩
  mul_mem' := by
    rintro a b ⟨za, hza⟩ ⟨zb, hzb⟩
    exact ⟨za + zb, by rw [hd a b, hza, hzb, mul_add]⟩
  inv_mem' := by
    rintro a ⟨z, hz⟩
    have h1 : d 1 = 0 := by
      have h := hd 1 1
      rw [one_mul] at h
      linear_combination -h
    have h2 : d a + d a⁻¹ = 0 := by
      have h := hd a a⁻¹
      rw [mul_inv_cancel, h1] at h
      exact h.symm
    refine ⟨-z, ?_⟩
    have h3 : d a⁻¹ = -(d a) := by linear_combination h2
    rw [h3, hz, mul_neg]

/-- The kernel subgroup `ker d' ≤ G`; its fixed field is the `ℤ_p`-extension
`K̂'` of the base field defined by `d'`. -/
def kerSub (p : ℕ) [Fact p.Prime] (d : G → ℤ_[p])
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ) : Subgroup G where
  carrier := {σ : G | d σ = 0}
  one_mem' := by
    show d (1 : G) = 0
    have h := hd 1 1
    rw [one_mul] at h
    linear_combination -h
  mul_mem' := by
    intro a b ha hb
    show d (a * b) = 0
    rw [hd a b, ha, hb, add_zero]
  inv_mem' := by
    intro a ha
    show d a⁻¹ = 0
    have h1 : d 1 = 0 := by
      have h := hd 1 1
      rw [one_mul] at h
      linear_combination -h
    have h := hd a a⁻¹
    rw [mul_inv_cancel, h1, ha, zero_add] at h
    exact h.symm

/-- The structural axioms of the family of **norm residue symbols**
`Φ U V : A → G` (`Φ U V a` a representative of `(a, L|K) ∈ G(L|K) = U/V`)
attached to a `p`-class field theory `(d, v)`, for abelian extensions `L|K`
(pairs `V ≤ U` with `V` normal in `U` and `U/V` abelian):
(1) values: `Φ U V a ∈ U` for `a ∈ A_K`;
(2) homomorphism modulo `V`;
(3) for finite (`U`, `V` open) extensions: kernel = norm group `N_{L|K}A_L`
    and surjectivity onto `U/V`;
(4) consistency in the tower: for `W ≤ V` the symbol at level `W` refines the
    symbol at level `V`;
(5) base normalization pinning the family to `(d, v)`: on `A_k`, along the
    layers `d⁻¹(p^mℤ_p)` of the `ℤ_p`-extension cut out by `d`,
    `d((a, ·)) ≡ v(a) mod p^m` (the Frobenius normalization `(a, K̃|k) = φ^{v(a)}`). -/
noncomputable def IsSymbolFamily (p : ℕ) [Fact p.Prime] (d : G → ℤ_[p])
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ) (v : A → ℤ_[p])
    (Φ : Subgroup G → Subgroup G → A → G) : Prop :=
  (∀ (U V : Subgroup G) (hVU : V ≤ U),
    (∀ σ ∈ U, ∀ τ ∈ V, σ * τ * σ⁻¹ ∈ V) →
    (∀ σ ∈ U, ∀ τ ∈ U, σ * τ * σ⁻¹ * τ⁻¹ ∈ V) →
    (∀ a ∈ fixedSub G A U, Φ U V a ∈ U) ∧
    (∀ a b : A, a ∈ fixedSub G A U → b ∈ fixedSub G A U →
      (Φ U V (a * b))⁻¹ * (Φ U V a * Φ U V b) ∈ V) ∧
    (∀ (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G)),
      (∀ (a : A) (ha : a ∈ fixedSub G A U),
        ((⟨a, ha⟩ : fixedSub G A U) ∈
          normGroup G A U V hVU hU hV ↔ Φ U V a ∈ V)) ∧
      (∀ σ ∈ U, ∃ a ∈ fixedSub G A U, (Φ U V a)⁻¹ * σ ∈ V)) ∧
    (∀ W : Subgroup G, W ≤ V → (∀ σ ∈ U, ∀ τ ∈ W, σ * τ * σ⁻¹ ∈ W) →
      (∀ σ ∈ U, ∀ τ ∈ U, σ * τ * σ⁻¹ * τ⁻¹ ∈ W) →
      ∀ a ∈ fixedSub G A U, (Φ U V a)⁻¹ * Φ U W a ∈ V)) ∧
  (∀ m : ℕ, ∀ a ∈ fixedSub G A (⊤ : Subgroup G),
    ∃ z : ℤ_[p], d (Φ ⊤ (levelSub G p d hd m) a) - v a = (p : ℤ_[p]) ^ m * z)

/-- The defining Frobenius norm value of the norm residue symbol. This is
the inverse form of the reciprocity characterization in IV.5, Exercise 2:
when `S` is generated by the Frobenius lift and `V ∩ ker d`, the symbol of
the norm of a base-normalized element is the prescribed coset in `U/V`.
The base norm is the actual coset-product norm. The law applies only to
normal abelian finite quotients, the domain of the norm residue symbol. -/
def FrobeniusNormLaw (p : ℕ) [Fact p.Prime] (d : G → ℤ_[p])
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (v : A → ℤ_[p]) (Φ : Subgroup G → Subgroup G → A → G) : Prop :=
  ∀ (U V : OpenSubgroup G) (_hVU : V ≤ U),
    (∀ σ ∈ U, ∀ τ ∈ V, σ * τ * σ⁻¹ ∈ V) →
    (∀ σ ∈ U, ∀ τ ∈ U, σ * τ * σ⁻¹ * τ⁻¹ ∈ V) →
    ∀
    (σ st : U) (n : ℕ), 0 < n →
      d st = ((n * dIndexP G p d U.toSubgroup : ℕ) : ℤ_[p]) →
      (st : G) * (σ : G)⁻¹ ∈ V.toSubgroup →
    ∀ (S : OpenSubgroup G) (hSU : S ≤ U),
      closure ((Subgroup.zpowers (st : G) ⊔
        (V.toSubgroup ⊓ kerSub G p d hd) : Subgroup G) : Set G) = (S : Set G) →
      ∀ π : Fixed (A := A) S,
        v ((openNorm S ⊤ le_top π : Fixed (A := A) ⊤) : A) = d st →
        (Φ U.toSubgroup V.toSubgroup
          ((openNorm S U hSU π : Fixed (A := A) U) : A))⁻¹ * (σ : G) ∈ V.toSubgroup

/-- A canonical family is characterized, modulo each finite Galois level,
by the structural class-field axioms and the preceding Frobenius norm law.
Uniqueness here is the previously established reciprocity theorem, not the
change-of-valuation assertion of Exercise 3. -/
def IsCanonicalSymbolFamily (p : ℕ) [Fact p.Prime] (d : G → ℤ_[p])
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ) (v : A → ℤ_[p])
    (Φ : Subgroup G → Subgroup G → A → G) : Prop :=
  IsSymbolFamily G A p d hd v Φ ∧
  FrobeniusNormLaw G A p d hd v Φ ∧
  ∀ Ψ : Subgroup G → Subgroup G → A → G,
    IsSymbolFamily G A p d hd v Ψ →
    FrobeniusNormLaw G A p d hd v Ψ →
    ∀ (U V : OpenSubgroup G) (_ : V ≤ U),
      (∀ σ ∈ U, ∀ τ ∈ V, σ * τ * σ⁻¹ ∈ V) →
      (∀ σ ∈ U, ∀ τ ∈ U, σ * τ * σ⁻¹ * τ⁻¹ ∈ V) →
      ∀
      (a : Fixed (A := A) U),
      (Ψ U.toSubgroup V.toSubgroup (a : A))⁻¹ *
        Φ U.toSubgroup V.toSubgroup (a : A) ∈ V.toSubgroup

/-- `d'` applied to the infinite norm residue symbol; the value outside
`A_k` is immaterial to the class-field axioms and fixed to zero. -/
noncomputable def inducedValuation (p : ℕ) [Fact p.Prime]
    (d' : G → ℤ_[p])
    (rhoInf : fixedSub G A (⊤ : Subgroup G) → G) : A → ℤ_[p] := by
  classical
  exact fun a => if ha : a ∈ fixedSub G A (⊤ : Subgroup G) then
    d' (rhoInf ⟨a, ha⟩) else 0

/-- **Neukirch IV.§6, Exercise 3** (book p. 305).

"Let `p` be a prime number and `(d : G → ℤ_p, v : A_k → ℤ_p)` a `p`-class
field theory in the sense of §5, exercise 2.  Let `d' : G → ℤ_p` be another
surjective homomorphism, and `K̂'|K` the `ℤ_p`-extension defined by `d'`.  Let
`v' : A_k → ℤ_p` be the composite of
`A_k → G(K̂'|K)` (the norm residue symbol `( ·, K̂'|K)`) followed by `d'`.
Then `(d', v')` is also a `p`-class field theory.  The norm residue symbols
associated to `(d, v)` and `(d', v')` coincide.  (No analogous statement
holds in the case of `Ẑ`-class field theories — this parenthetical negative
remark is recorded here but not formalized.)"

Encoding/deviations.
* "`p`-class field theory in the sense of §5 ex. 2" is carried as: `G` a
  pro-`p` group, `d` a continuous surjective homomorphism onto `ℤ_p`, `v` a
  henselian `p`-valuation normalized up to one `ℤₚ`-unit (an explicit
  editorial correction to §5 Exercise 2), and the class field axiom for
  `(G, A)`. The unit is shared by the lattice and residue conditions.
* The finite symbols of `(d, v)` are the unique family modulo every open
  Galois level satisfying the class-field axioms and the concrete Frobenius
  norm formula from §5, Exercise 2. The infinite symbol is a compatible
  representative of those finite symbols along the `d'`-tower; its image
  under `d'` defines `v'`.
* The second degree map is `d' = m*d` for a positive ordinary integer `m`
  prime to `p`. This is an explicit editorial restriction on the printed
  quantifier; such `m` is a `p`-adic unit, so both maps cut out the same
  `ℤ_p`-extension and the pinned infinite symbol gives `v' = m*v`.
* The conclusion says the same finite family is canonical for `(d', v')`.
* The book's `K̂'|K` (capital `K`) is read with base field `k` (transcription
  note 2 in the source records the capital-vs-lowercase ambiguity of the
  scan; the domain of `v'` is `A_k`, which forces base `k`).
The unit correction removes the explicit rescaling counterexample. The
integral-unit restriction transports the Henselian conditions and makes the
positive-integer Frobenius law stable under taking `m`-th powers. -/
private theorem unit_natCast_of_not_dvd (p m : ℕ) [Fact p.Prime]
    (hm : ¬ p ∣ m) : IsUnit (m : ℤ_[p]) := by
  apply PadicInt.isUnit_iff.mpr
  rw [PadicInt.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hm

private theorem scaled_levelSub
    (G : Type*) [Group G] [TopologicalSpace G]
    (p : ℕ) [Fact p.Prime]
    (d d' : G → ℤ_[p])
    (hd : ∀ σ τ, d (σ * τ) = d σ + d τ)
    (hd' : ∀ σ τ, d' (σ * τ) = d' σ + d' τ)
    (m : ℕ) (hm : ¬ p ∣ m)
    (hscale : ∀ σ, d' σ = (m : ℤ_[p]) * d σ)
    (e : ℕ) :
    levelSub G p d hd e = levelSub G p d' hd' e := by
  have hu := unit_natCast_of_not_dvd p m hm
  ext σ
  change (∃ z : ℤ_[p], d σ = (p : ℤ_[p]) ^ e * z) ↔
    (∃ z : ℤ_[p], d' σ = (p : ℤ_[p]) ^ e * z)
  rw [hscale σ]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨(m : ℤ_[p]) * z, by rw [hz]; ring⟩
  · rintro ⟨z, hz⟩
    obtain ⟨w, hw⟩ := (hu.dvd : (m : ℤ_[p]) ∣ z)
    refine ⟨w, ?_⟩
    rw [hw] at hz
    have hne : (m : ℤ_[p]) ≠ 0 := hu.ne_zero
    apply mul_left_cancel₀ hne
    calc
      (m : ℤ_[p]) * d σ = (p : ℤ_[p]) ^ e * ((m : ℤ_[p]) * w) := hz
      _ = (m : ℤ_[p]) * ((p : ℤ_[p]) ^ e * w) := by ring

private theorem scaled_kerSub
    (G : Type*) [Group G] [TopologicalSpace G]
    (p : ℕ) [Fact p.Prime]
    (d d' : G → ℤ_[p])
    (hd : ∀ σ τ, d (σ * τ) = d σ + d τ)
    (hd' : ∀ σ τ, d' (σ * τ) = d' σ + d' τ)
    (m : ℕ) (hm : 0 < m)
    (hscale : ∀ σ, d' σ = (m : ℤ_[p]) * d σ) :
    kerSub G p d hd = kerSub G p d' hd' := by
  ext σ
  change d σ = 0 ↔ d' σ = 0
  rw [hscale σ]
  simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)]

private theorem padic_eq_zero_of_pow_dvd (p : ℕ) [Fact p.Prime]
    (x : ℤ_[p]) (hx : ∀ e : ℕ, (p : ℤ_[p]) ^ e ∣ x) : x = 0 := by
  by_contra hzero
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hzero
  obtain ⟨e, he⟩ := PadicInt.exists_pow_neg_lt p hpos
  have hle : ‖x‖ ≤ (p : ℝ) ^ (-(e : ℤ)) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow x e).mpr
      (Ideal.mem_span_singleton.mpr (hx e))
  exact (not_lt_of_ge hle) he

private theorem additive_inv
    (G : Type*) [Group G] (p : ℕ) [Fact p.Prime] (d : G → ℤ_[p])
    (hd : ∀ σ τ, d (σ * τ) = d σ + d τ) (σ : G) :
    d σ⁻¹ = -(d σ) := by
  have h1 : d 1 = 0 := by
    have h := hd 1 1
    rw [one_mul] at h
    linear_combination -h
  have h := hd σ σ⁻¹
  rw [mul_inv_cancel, h1] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private theorem additive_pow
    (G : Type*) [Group G] (p : ℕ) [Fact p.Prime] (d : G → ℤ_[p])
    (hd : ∀ σ τ, d (σ * τ) = d σ + d τ) (σ : G) (m : ℕ) :
    d (σ ^ m) = (m : ℤ_[p]) * d σ := by
  induction m with
  | zero =>
    have h1 : d 1 = 0 := by
      have h := hd 1 1
      rw [one_mul] at h
      linear_combination -h
    simp [h1]
  | succ m ih =>
    rw [pow_succ, hd, ih]
    push_cast
    ring

private theorem induced_eq_scaled
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]
    (A : Type*) [CommGroup A] [MulDistribMulAction G A]
    (p : ℕ) [Fact p.Prime]
    (d d' : G → ℤ_[p])
    (hd : ∀ σ τ, d (σ * τ) = d σ + d τ)
    (hd' : ∀ σ τ, d' (σ * τ) = d' σ + d' τ)
    (v : A → ℤ_[p]) (Φ : Subgroup G → Subgroup G → A → G)
    (hΦ : IsSymbolFamily G A p d hd v Φ)
    (m : ℕ) (hmunit : ¬ p ∣ m)
    (hscale : ∀ σ, d' σ = (m : ℤ_[p]) * d σ)
    (rhoInf : fixedSub G A (⊤ : Subgroup G) → G)
    (hrhoInf : ∀ (e : ℕ) (a : fixedSub G A (⊤ : Subgroup G)),
      (rhoInf a)⁻¹ * Φ ⊤ (levelSub G p d' hd' e) (a : A) ∈
        levelSub G p d' hd' e)
    (a : A) (ha : a ∈ fixedSub G A (⊤ : Subgroup G)) :
    inducedValuation G A p d' rhoInf a = (m : ℤ_[p]) * v a := by
  have hv' : inducedValuation G A p d' rhoInf a = d' (rhoInf ⟨a, ha⟩) := by
    simp [inducedValuation, ha]
  rw [hv']
  apply sub_eq_zero.mp
  apply padic_eq_zero_of_pow_dvd p
  intro e
  have hlevels := scaled_levelSub G p d d' hd hd' m hmunit hscale e
  obtain ⟨z, hz⟩ := hΦ.2 e a ha
  have hcompat := hrhoInf e ⟨a, ha⟩
  change ∃ w : ℤ_[p],
    d' ((rhoInf ⟨a, ha⟩)⁻¹ * Φ ⊤ (levelSub G p d' hd' e) a) =
      (p : ℤ_[p]) ^ e * w at hcompat
  rw [← hlevels, hd' _ _, additive_inv G p d' hd'] at hcompat
  obtain ⟨w, hw⟩ := hcompat
  rw [hscale (Φ ⊤ (levelSub G p d hd e) a)] at hw
  refine ⟨(m : ℤ_[p]) * z - w, ?_⟩
  dsimp only at hz hw ⊢
  linear_combination (m : ℤ_[p]) * hz - hw

private noncomputable def scaleAddEquiv (p m : ℕ) [Fact p.Prime] (hm : ¬ p ∣ m) :
    ℤ_[p] ≃+ ℤ_[p] := by
  let u : ℤ_[p]ˣ := (unit_natCast_of_not_dvd p m hm).unit
  exact
    { toFun := fun z => (m : ℤ_[p]) * z
      invFun := fun z => (↑(u⁻¹) : ℤ_[p]) * z
      left_inv := by
        intro z
        change (↑(u⁻¹) : ℤ_[p]) * ((u : ℤ_[p]) * z) = z
        simp
      right_inv := by
        intro z
        change (u : ℤ_[p]) * ((↑(u⁻¹) : ℤ_[p]) * z) = z
        simp
      map_add' := by intro x y; ring }

private theorem scaled_dIndexP
    (G : Type*) [Group G] [TopologicalSpace G]
    (p : ℕ) [Fact p.Prime] (d d' : G → ℤ_[p])
    (m : ℕ) (hm : ¬ p ∣ m)
    (hscale : ∀ σ, d' σ = (m : ℤ_[p]) * d σ)
    (U : Subgroup G) :
    dIndexP G p d U = dIndexP G p d' U := by
  let e := scaleAddEquiv p m hm
  have himage : d' '' (U : Set G) = e '' (d '' (U : Set G)) := by
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨d σ, ⟨σ, hσ, rfl⟩, by change (m : ℤ_[p]) * d σ = d' σ; exact (hscale σ).symm⟩
    · rintro ⟨y, ⟨σ, hσ, rfl⟩, rfl⟩
      exact ⟨σ, hσ, by change d' σ = (m : ℤ_[p]) * d σ; exact hscale σ⟩
  have hclosure :
      AddSubgroup.closure (d' '' (U : Set G)) =
        (AddSubgroup.closure (d '' (U : Set G))).map e.toAddMonoidHom := by
    rw [himage]
    exact (AddMonoidHom.map_closure e.toAddMonoidHom _).symm
  change (AddSubgroup.closure (d '' (U : Set G))).index =
    (AddSubgroup.closure (d' '' (U : Set G))).index
  rw [hclosure]
  let H : AddSubgroup ℤ_[p] := AddSubgroup.closure (d '' (U : Set G))
  have hindex : (H.map e.toAddMonoidHom).index = H.index :=
    AddSubgroup.index_map_of_bijective e.bijective H
  exact hindex.symm

private theorem scaled_henselian
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]
    (A : Type*) [CommGroup A] [MulDistribMulAction G A]
    (p : ℕ) [Fact p.Prime]
    (d d' : G → ℤ_[p]) (v v' : A → ℤ_[p])
    (m : ℕ) (hm : ¬ p ∣ m)
    (hindex : ∀ U : Subgroup G, dIndexP G p d U = dIndexP G p d' U)
    (hv' : ∀ a ∈ fixedSub G A (⊤ : Subgroup G), v' a = (m : ℤ_[p]) * v a)
    (hhens : IsHenselianP G A p d v) :
    IsHenselianP G A p d' v' := by
  let u : ℤ_[p]ˣ := (unit_natCast_of_not_dvd p m hm).unit
  have hu : (u : ℤ_[p]) = (m : ℤ_[p]) := rfl
  rcases hhens with ⟨⟨c, hlat, hres⟩, hnorm⟩
  refine ⟨⟨u * c, ?_, ?_⟩, ?_⟩
  · intro z
    obtain ⟨a, ha, hval⟩ := hlat z
    refine ⟨a, ha, ?_⟩
    rw [hv' a ha, hval]
    change (m : ℤ_[p]) * ((c : ℤ_[p]) * (z : ℤ_[p])) =
      ((u : ℤ_[p]) * (c : ℤ_[p])) * (z : ℤ_[p])
    rw [hu]
    ring
  · intro e
    obtain ⟨hex, huniq⟩ := hres e
    constructor
    · intro a ha
      obtain ⟨z, b, hb, hval⟩ := hex a ha
      refine ⟨z, b, hb, ?_⟩
      rw [hv' a ha, hv' b hb, hval]
      change (m : ℤ_[p]) * ((c : ℤ_[p]) * (z : ℤ_[p]) +
          (p : ℤ_[p]) ^ e * v b) =
        ((u : ℤ_[p]) * (c : ℤ_[p])) * (z : ℤ_[p]) +
          (p : ℤ_[p]) ^ e * ((m : ℤ_[p]) * v b)
      rw [hu]
      ring
    · intro z b hb heq
      rw [hv' b hb] at heq
      have heq' : (m : ℤ_[p]) * ((c : ℤ_[p]) * (z : ℤ_[p])) =
          (m : ℤ_[p]) * ((p : ℤ_[p]) ^ e * v b) := by
        calc
          _ = ((u * c : ℤ_[p]ˣ) : ℤ_[p]) * (z : ℤ_[p]) := by
            change (m : ℤ_[p]) * ((c : ℤ_[p]) * (z : ℤ_[p])) =
              ((u : ℤ_[p]) * (c : ℤ_[p])) * (z : ℤ_[p])
            rw [hu]
            ring
          _ = (p : ℤ_[p]) ^ e * ((m : ℤ_[p]) * v b) := heq
          _ = _ := by ring
      have hne : (m : ℤ_[p]) ≠ 0 := (unit_natCast_of_not_dvd p m hm).ne_zero
      exact huniq z b hb (mul_left_cancel₀ hne heq')
  · intro U hU
    have hnormU := hnorm U hU
    rw [← hindex U]
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      change v' ((transNorm G A ⊤ U le_top isOpen_univ hU a :
          fixedSub G A ⊤) : A) ∈ _
      have ha : ((transNorm G A ⊤ U le_top isOpen_univ hU a : fixedSub G A ⊤) : A) ∈
          fixedSub G A (⊤ : Subgroup G) :=
        (transNorm G A ⊤ U le_top isOpen_univ hU a).property
      rw [hv' _ ha]
      have hmem : v ((transNorm G A ⊤ U le_top isOpen_univ hU a :
          fixedSub G A ⊤) : A) ∈
          Set.range (fun x : fixedSub G A U =>
            v ((transNorm G A ⊤ U le_top isOpen_univ hU x : fixedSub G A ⊤) : A)) :=
        ⟨a, rfl⟩
      rw [hnormU] at hmem
      obtain ⟨w, ⟨b, rfl⟩, heq⟩ := hmem
      refine ⟨v' b, ⟨b, rfl⟩, ?_⟩
      change (dIndexP G p d U) • v' b =
        (m : ℤ_[p]) * v ((transNorm G A ⊤ U le_top isOpen_univ hU a :
          fixedSub G A ⊤) : A)
      rw [hv' b b.property, ← heq]
      simp only [nsmul_eq_mul]
      ring
    · rintro ⟨w, ⟨b, hb⟩, rfl⟩
      have hmem : (dIndexP G p d U) • v b ∈
          Set.range (fun x : fixedSub G A U =>
            v ((transNorm G A ⊤ U le_top isOpen_univ hU x : fixedSub G A ⊤) : A)) := by
        rw [hnormU]
        exact ⟨v b, ⟨b, rfl⟩, rfl⟩
      obtain ⟨a, ha⟩ := hmem
      refine ⟨a, ?_⟩
      change v' ((transNorm G A ⊤ U le_top isOpen_univ hU a :
          fixedSub G A ⊤) : A) = (dIndexP G p d U) • w
      rw [hv' _ (transNorm G A ⊤ U le_top isOpen_univ hU a).property]
      change v' b = w at hb
      change v ((transNorm G A ⊤ U le_top isOpen_univ hU a :
          fixedSub G A ⊤) : A) = (dIndexP G p d U) • v b at ha
      rw [ha, ← hb, hv' b b.property]
      simp only [nsmul_eq_mul]
      ring

private theorem scaled_symbolFamily
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]
    (A : Type*) [CommGroup A] [MulDistribMulAction G A]
    (p : ℕ) [Fact p.Prime]
    (d d' : G → ℤ_[p])
    (hd : ∀ σ τ, d (σ * τ) = d σ + d τ)
    (hd' : ∀ σ τ, d' (σ * τ) = d' σ + d' τ)
    (v v' : A → ℤ_[p]) (Φ : Subgroup G → Subgroup G → A → G)
    (m : ℕ) (hm : ¬ p ∣ m)
    (hscale : ∀ σ, d' σ = (m : ℤ_[p]) * d σ)
    (hv' : ∀ a ∈ fixedSub G A (⊤ : Subgroup G), v' a = (m : ℤ_[p]) * v a)
    (hΦ : IsSymbolFamily G A p d hd v Φ) :
    IsSymbolFamily G A p d' hd' v' Φ := by
  refine ⟨hΦ.1, ?_⟩
  intro e a ha
  obtain ⟨z, hz⟩ := hΦ.2 e a ha
  refine ⟨(m : ℤ_[p]) * z, ?_⟩
  rw [← scaled_levelSub G p d d' hd hd' m hm hscale e]
  rw [hscale, hv' a ha]
  linear_combination (m : ℤ_[p]) * hz

private theorem symbolFamily_reverse
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]
    (A : Type*) [CommGroup A] [MulDistribMulAction G A]
    (p : ℕ) [Fact p.Prime]
    (d d' : G → ℤ_[p])
    (hd : ∀ σ τ, d (σ * τ) = d σ + d τ)
    (hd' : ∀ σ τ, d' (σ * τ) = d' σ + d' τ)
    (v v' : A → ℤ_[p]) (Ψ : Subgroup G → Subgroup G → A → G)
    (m : ℕ) (hm : ¬ p ∣ m)
    (hscale : ∀ σ, d' σ = (m : ℤ_[p]) * d σ)
    (hv' : ∀ a ∈ fixedSub G A (⊤ : Subgroup G), v' a = (m : ℤ_[p]) * v a)
    (hΨ : IsSymbolFamily G A p d' hd' v' Ψ) :
    IsSymbolFamily G A p d hd v Ψ := by
  refine ⟨hΨ.1, ?_⟩
  intro e a ha
  obtain ⟨z, hz⟩ := hΨ.2 e a ha
  rw [← scaled_levelSub G p d d' hd hd' m hm hscale e] at hz
  rw [hscale, hv' a ha] at hz
  obtain ⟨w, hw⟩ := ((unit_natCast_of_not_dvd p m hm).dvd :
    (m : ℤ_[p]) ∣ z)
  rw [hw] at hz
  refine ⟨w, ?_⟩
  have hmul : (m : ℤ_[p]) *
      (d (Ψ ⊤ (levelSub G p d hd e) a) - v a) =
      (m : ℤ_[p]) * ((p : ℤ_[p]) ^ e * w) := by
    linear_combination hz
  exact mul_left_cancel₀ (unit_natCast_of_not_dvd p m hm).ne_zero hmul

private theorem frobenius_reverse
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]
    (A : Type*) [CommGroup A] [MulDistribMulAction G A]
    (p : ℕ) [Fact p.Prime]
    (d d' : G → ℤ_[p])
    (hd : ∀ σ τ, d (σ * τ) = d σ + d τ)
    (hd' : ∀ σ τ, d' (σ * τ) = d' σ + d' τ)
    (v v' : A → ℤ_[p]) (Ψ : Subgroup G → Subgroup G → A → G)
    (m : ℕ) (hmpos : 0 < m) (hmunit : ¬ p ∣ m)
    (hscale : ∀ σ, d' σ = (m : ℤ_[p]) * d σ)
    (hv' : ∀ a ∈ fixedSub G A (⊤ : Subgroup G), v' a = (m : ℤ_[p]) * v a)
    (hΨ : FrobeniusNormLaw G A p d' hd' v' Ψ) :
    FrobeniusNormLaw G A p d hd v Ψ := by
  intro U V hVU hnormal hcomm σ st n hn hdst hstσ S hSU hS π hπ
  have hindex := scaled_dIndexP G p d d' m hmunit hscale U.toSubgroup
  have hdst' : d' st = (((m * n) * dIndexP G p d' U.toSubgroup : ℕ) : ℤ_[p]) := by
    rw [hscale, hdst, ← hindex]
    norm_cast
    ring
  have hS' : closure ((Subgroup.zpowers (st : G) ⊔
      (V.toSubgroup ⊓ kerSub G p d' hd') : Subgroup G) : Set G) = (S : Set G) := by
    rwa [← scaled_kerSub G p d d' hd hd' m hmpos hscale]
  have hπ' : v' ((openNorm S ⊤ le_top π : Fixed (A := A) ⊤) : A) = d' st := by
    rw [hv' _ (openNorm S ⊤ le_top π).property, hπ, hscale]
  exact hΨ U V hVU hnormal hcomm σ st (m * n) (Nat.mul_pos hmpos hn)
    hdst' hstσ S hSU hS' π hπ'

private theorem mem_of_coprime_powers
    (G : Type*) [Group G] (K : Subgroup G) (g : G)
    (a b : ℕ) (hab : a.Coprime b)
    (ha : g ^ a ∈ K) (hb : g ^ b ∈ K) : g ∈ K := by
  have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a b +
      (b : ℤ) * Nat.gcdB a b := by
    simpa only [hab.gcd_eq_one] using Nat.gcd_eq_gcd_ab a b
  have ha' : g ^ ((a : ℤ) * Nat.gcdA a b) ∈ K := by
    rw [zpow_mul, zpow_natCast]
    exact K.zpow_mem ha _
  have hb' : g ^ ((b : ℤ) * Nat.gcdB a b) ∈ K := by
    rw [zpow_mul, zpow_natCast]
    exact K.zpow_mem hb _
  have hmul := K.mul_mem ha' hb'
  rw [← zpow_add, ← hbez, zpow_one] at hmul
  exact hmul

private theorem closed_mem_of_unit_power
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (p : ℕ) [Fact p.Prime]
    (hproP : ∀ N : Subgroup G, IsOpen (N : Set G) →
      (∀ g : G, ∀ n ∈ N, g * n * g⁻¹ ∈ N) → ∃ e : ℕ, N.index = p ^ e)
    (K : Subgroup G) (hK : IsClosed (K : Set G))
    (g : G) (m : ℕ) (hm : ¬ p ∣ m) (hgm : g ^ m ∈ K) : g ∈ K := by
  let C : ClosedSubgroup G := ⟨K, hK⟩
  have hC : g ∈ C := by
    change g ∈ C.toSubgroup
    rw [ProfiniteGrp.closedSubgroup_eq_sInf_open C]
    apply Subgroup.mem_sInf.mpr
    intro L hL
    obtain ⟨hLopen, hKL⟩ := hL
    letI : Finite (G ⧸ L) := L.quotient_finite_of_isOpen hLopen
    letI : L.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    let N := L.normalCore
    haveI : N.Normal := L.normalCore_normal
    have hNclosed : IsClosed (N : Set G) :=
      L.normalCore_isClosed (L.isClosed_of_isOpen hLopen)
    have hNopen : IsOpen (N : Set G) :=
      Subgroup.isOpen_of_isClosed_of_finiteIndex N hNclosed
    obtain ⟨e, hindex⟩ := hproP N hNopen (by
      intro x n hn
      exact (inferInstance : N.Normal).conj_mem n hn x)
    have hpowN : g ^ (p ^ e) ∈ N := by
      rw [← hindex]
      exact N.pow_index_mem g
    have hpowL : g ^ (p ^ e) ∈ L := L.normalCore_le hpowN
    have hmL : g ^ m ∈ L := hKL hgm
    have hcop : m.Coprime (p ^ e) :=
      (((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hm).pow_left e).symm
    exact mem_of_coprime_powers G L g m (p ^ e) hcop hmL hpowL
  exact hC

private theorem closure_zpowers_pow_unit
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (p : ℕ) [Fact p.Prime]
    (hproP : ∀ N : Subgroup G, IsOpen (N : Set G) →
      (∀ g : G, ∀ n ∈ N, g * n * g⁻¹ ∈ N) → ∃ e : ℕ, N.index = p ^ e)
    (g : G) (H : Subgroup G) (m : ℕ) (hm : ¬ p ∣ m) :
    closure ((Subgroup.zpowers (g ^ m) ⊔ H : Subgroup G) : Set G) =
      closure ((Subgroup.zpowers g ⊔ H : Subgroup G) : Set G) := by
  let K : Subgroup G := (Subgroup.zpowers (g ^ m) ⊔ H).topologicalClosure
  have hgK : g ∈ K := closed_mem_of_unit_power G p hproP K
    (Subgroup.isClosed_topologicalClosure _) g m hm
    (Subgroup.le_topologicalClosure _
      ((le_sup_left : Subgroup.zpowers (g ^ m) ≤
        Subgroup.zpowers (g ^ m) ⊔ H) (Subgroup.mem_zpowers (g ^ m))))
  have hle : (Subgroup.zpowers g ⊔ H : Subgroup G) ≤ K := by
    apply sup_le
    · exact Subgroup.zpowers_le_of_mem hgK
    · exact le_trans le_sup_right (Subgroup.le_topologicalClosure _)
  have hle' : (Subgroup.zpowers (g ^ m) ⊔ H : Subgroup G) ≤
      (Subgroup.zpowers g ⊔ H : Subgroup G) := by
    apply sup_le
    · exact le_trans (Subgroup.zpowers_le_of_mem
        (Subgroup.npow_mem_zpowers g m)) le_sup_left
    · exact le_sup_right
  change (K : Set G) = _
  apply Set.Subset.antisymm
  · exact closure_mono (SetLike.coe_mono hle')
  · exact (Subgroup.topologicalClosure_minimal _ hle
      (Subgroup.isClosed_topologicalClosure _))

private theorem normal_subgroupOf
    (G : Type*) [Group G] (U V : Subgroup G)
    (hnormal : ∀ x ∈ U, ∀ y ∈ V, x * y * x⁻¹ ∈ V) :
    (V.subgroupOf U).Normal := by
  constructor
  intro y hy x
  change (x : G) * (y : G) * (x : G)⁻¹ ∈ V
  exact hnormal x x.property y hy

private theorem pow_congr_mod
    (G : Type*) [Group G] (U V : Subgroup G) (_hVU : V ≤ U)
    (hnormal : ∀ x ∈ U, ∀ y ∈ V, x * y * x⁻¹ ∈ V)
    (x y : G) (hx : x ∈ U) (hy : y ∈ U)
    (hxy : x * y⁻¹ ∈ V) (m : ℕ) : x ^ m * (y ^ m)⁻¹ ∈ V := by
  letI : (V.subgroupOf U).Normal := normal_subgroupOf G U V hnormal
  let xU : U := ⟨x, hx⟩
  let yU : U := ⟨y, hy⟩
  have hq : (xU : U ⧸ V.subgroupOf U) = (yU : U ⧸ V.subgroupOf U) := by
    apply QuotientGroup.eq_iff_div_mem.mpr
    simpa [xU, yU, div_eq_mul_inv] using hxy
  have hqm := congrArg (fun q : U ⧸ V.subgroupOf U => q ^ m) hq
  have hqpow : ((xU ^ m : U) : U ⧸ V.subgroupOf U) =
      ((yU ^ m : U) : U ⧸ V.subgroupOf U) := by simpa using hqm
  have hmem := QuotientGroup.eq_iff_div_mem.mp hqpow
  simpa [xU, yU, div_eq_mul_inv] using hmem

private theorem quotient_eq_of_inv_mul
    (G : Type*) [Group G] (U V : Subgroup G)
    (hnormal : ∀ x ∈ U, ∀ y ∈ V, x * y * x⁻¹ ∈ V)
    (x y : U) (hxy : (x : G)⁻¹ * (y : G) ∈ V) :
    letI : (V.subgroupOf U).Normal := normal_subgroupOf G U V hnormal
    (x : U ⧸ V.subgroupOf U) = (y : U ⧸ V.subgroupOf U) := by
  letI : (V.subgroupOf U).Normal := normal_subgroupOf G U V hnormal
  have hmem : (x⁻¹ * y : U) ∈ V.subgroupOf U := by simpa using hxy
  have heq : ((x⁻¹ * y : U) : U ⧸ V.subgroupOf U) = 1 :=
    QuotientGroup.eq_one_iff _ |>.mpr hmem
  have heq' : (x : U ⧸ V.subgroupOf U)⁻¹ * (y : U ⧸ V.subgroupOf U) = 1 := by
    simpa using heq
  exact inv_mul_eq_one.mp heq'

private theorem symbol_pow_congr
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]
    (A : Type*) [CommGroup A] [MulDistribMulAction G A]
    (p : ℕ) [Fact p.Prime]
    (d : G → ℤ_[p])
    (hd : ∀ σ τ, d (σ * τ) = d σ + d τ)
    (v : A → ℤ_[p]) (Φ : Subgroup G → Subgroup G → A → G)
    (hΦ : IsSymbolFamily G A p d hd v Φ)
    (U V : Subgroup G) (hVU : V ≤ U)
    (hnormal : ∀ x ∈ U, ∀ y ∈ V, x * y * x⁻¹ ∈ V)
    (hcomm : ∀ x ∈ U, ∀ y ∈ U, x * y * x⁻¹ * y⁻¹ ∈ V)
    (a : fixedSub G A U) (m : ℕ) :
    (Φ U V ((a : A) ^ m))⁻¹ * (Φ U V (a : A)) ^ m ∈ V := by
  letI : (V.subgroupOf U).Normal := normal_subgroupOf G U V hnormal
  obtain ⟨hval, hmul, _, _⟩ := hΦ.1 U V hVU hnormal hcomm
  let q (b : fixedSub G A U) : U ⧸ V.subgroupOf U :=
    (⟨Φ U V (b : A), hval (b : A) b.property⟩ : U)
  have hqmul (b c : fixedSub G A U) : q (b * c) = q b * q c := by
    have hcong := hmul (b : A) (c : A) b.property c.property
    have heq := quotient_eq_of_inv_mul G U V hnormal
      (⟨Φ U V ((b : A) * (c : A)), hval _ (by simpa using (b * c).property)⟩ : U)
      (⟨Φ U V (b : A) * Φ U V (c : A),
        U.mul_mem (hval _ b.property) (hval _ c.property)⟩ : U) hcong
    simpa [q] using heq
  have hqone : q 1 = 1 := by
    have h := hqmul 1 1
    simp only [one_mul] at h
    have h' : q 1 * q 1 = q 1 * 1 := by simpa using h.symm
    exact mul_left_cancel h'
  have hqpow (b : fixedSub G A U) (n : ℕ) : q (b ^ n) = (q b) ^ n := by
    induction n with
    | zero => simpa using hqone
    | succ n ih => rw [pow_succ, hqmul, ih, pow_succ]
  let symPow : U := ⟨Φ U V ((a : A) ^ m),
    hval _ (by simpa using (a ^ m).property)⟩
  let symA : U := ⟨Φ U V (a : A), hval _ a.property⟩
  have hqe : (symPow : U ⧸ V.subgroupOf U) =
      (symA : U ⧸ V.subgroupOf U) ^ m := by
    simpa [q, symPow, symA] using hqpow a m
  have hqone' : (((symPow⁻¹ * symA ^ m : U) : U ⧸ V.subgroupOf U)) = 1 := by
    simp [hqe]
  have hmem := QuotientGroup.eq_one_iff _ |>.mp hqone'
  simpa [symPow, symA] using hmem

private theorem valuation_pow
    (G : Type*) [Group G] [TopologicalSpace G]
    (A : Type*) [CommGroup A] [MulDistribMulAction G A]
    (p : ℕ) [Fact p.Prime] (v : A → ℤ_[p])
    (hv : ∀ a b : A, a ∈ fixedSub G A (⊤ : Subgroup G) →
      b ∈ fixedSub G A (⊤ : Subgroup G) → v (a * b) = v a + v b)
    (a : fixedSub G A (⊤ : Subgroup G)) (m : ℕ) :
    v ((a : A) ^ m) = (m : ℤ_[p]) * v a := by
  have h1 : v (1 : A) = 0 := by
    have h := hv 1 1 (fixedSub G A ⊤).one_mem (fixedSub G A ⊤).one_mem
    rw [one_mul] at h
    linear_combination -h
  induction m with
  | zero => simp [h1]
  | succ m ih =>
    rw [pow_succ, hv _ _ (by simpa using (a ^ m).property) a.property, ih]
    push_cast
    ring

@[reducible] private noncomputable def quotientCommGroup
    (G : Type*) [Group G] (U V : Subgroup G)
    (hnormal : ∀ x ∈ U, ∀ y ∈ V, x * y * x⁻¹ ∈ V)
    (hcomm : ∀ x ∈ U, ∀ y ∈ U, x * y * x⁻¹ * y⁻¹ ∈ V) :
    letI : (V.subgroupOf U).Normal := normal_subgroupOf G U V hnormal
    CommGroup (U ⧸ V.subgroupOf U) := by
  letI : (V.subgroupOf U).Normal := normal_subgroupOf G U V hnormal
  have hcommutator : _root_.commutator U ≤ V.subgroupOf U := by
    rw [commutator_def]
    rw [Subgroup.commutator_le]
    intro x hx y hy
    change (x : G) * (y : G) * (x : G)⁻¹ * (y : G)⁻¹ ∈ V
    exact hcomm x x.property y y.property
  letI : Std.Commutative (· * · : U ⧸ V.subgroupOf U → _ → _) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hcommutator
  letI : IsMulCommutative (U ⧸ V.subgroupOf U) := ⟨inferInstance⟩
  exact CommGroup.ofIsMulCommutative

private theorem frobenius_forward
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (A : Type*) [CommGroup A] [MulDistribMulAction G A]
    (p : ℕ) [Fact p.Prime]
    (hproP : ∀ N : Subgroup G, IsOpen (N : Set G) →
      (∀ g : G, ∀ n ∈ N, g * n * g⁻¹ ∈ N) → ∃ e : ℕ, N.index = p ^ e)
    (d d' : G → ℤ_[p])
    (hd : ∀ σ τ, d (σ * τ) = d σ + d τ)
    (hd' : ∀ σ τ, d' (σ * τ) = d' σ + d' τ)
    (v v' : A → ℤ_[p])
    (hv : ∀ a b : A, a ∈ fixedSub G A (⊤ : Subgroup G) →
      b ∈ fixedSub G A (⊤ : Subgroup G) → v (a * b) = v a + v b)
    (Φ : Subgroup G → Subgroup G → A → G)
    (hΦsym : IsSymbolFamily G A p d hd v Φ)
    (hΦfrob : FrobeniusNormLaw G A p d hd v Φ)
    (m : ℕ) (hmpos : 0 < m) (hmunit : ¬ p ∣ m)
    (hscale : ∀ σ, d' σ = (m : ℤ_[p]) * d σ)
    (hv' : ∀ a ∈ fixedSub G A (⊤ : Subgroup G), v' a = (m : ℤ_[p]) * v a) :
    FrobeniusNormLaw G A p d' hd' v' Φ := by
  intro U V hVU hnormal hcomm σ st n hn hdst' hstσ S hSU hS π hπ
  let stPow : U := st ^ m
  let σPow : U := σ ^ m
  have hindex := scaled_dIndexP G p d d' m hmunit hscale U.toSubgroup
  have hdst : d stPow = ((n * dIndexP G p d U.toSubgroup : ℕ) : ℤ_[p]) := by
    change d ((st : G) ^ m) = _
    rw [additive_pow G p d hd, ← hscale, hdst', ← hindex]
  have hstσpow : (stPow : G) * (σPow : G)⁻¹ ∈ V.toSubgroup := by
    simpa [stPow, σPow] using pow_congr_mod G U.toSubgroup V.toSubgroup
      hVU hnormal st σ st.property σ.property hstσ m
  have hS' : closure ((Subgroup.zpowers (stPow : G) ⊔
      (V.toSubgroup ⊓ kerSub G p d hd) : Subgroup G) : Set G) = (S : Set G) := by
    change closure ((Subgroup.zpowers ((st : G) ^ m) ⊔
      (V.toSubgroup ⊓ kerSub G p d hd) : Subgroup G) : Set G) = _
    rw [closure_zpowers_pow_unit G p hproP (st : G)
      (V.toSubgroup ⊓ kerSub G p d hd) m hmunit]
    rwa [scaled_kerSub G p d d' hd hd' m hmpos hscale]
  let πBase : Fixed (A := A) ⊤ := openNorm S ⊤ le_top π
  have hπBase : v (πBase : A) = d st := by
    have hmul : (m : ℤ_[p]) * v (πBase : A) = (m : ℤ_[p]) * d st := by
      rw [← hv' _ πBase.property, hπ, hscale]
    exact mul_left_cancel₀ (unit_natCast_of_not_dvd p m hmunit).ne_zero hmul
  have hπPow : v ((openNorm S ⊤ le_top (π ^ m) : Fixed (A := A) ⊤) : A) =
      d stPow := by
    rw [map_pow]
    change v ((πBase : A) ^ m) = d ((st : G) ^ m)
    rw [valuation_pow G A p v hv πBase m, additive_pow G p d hd, hπBase]
  have hOld := hΦfrob U V hVU hnormal hcomm σPow stPow n hn hdst
    hstσpow S hSU hS' (π ^ m) hπPow
  let a : Fixed (A := A) U := openNorm S U hSU π
  have hSymPow := symbol_pow_congr G A p d hd v Φ hΦsym U.toSubgroup
    V.toSubgroup hVU hnormal hcomm a m
  have hOld' : (Φ U.toSubgroup V.toSubgroup ((a : A) ^ m))⁻¹ *
      ((σ : G) ^ m) ∈ V.toSubgroup := by
    simpa [a, map_pow] using hOld
  letI : (V.toSubgroup.subgroupOf U.toSubgroup).Normal :=
    normal_subgroupOf G U.toSubgroup V.toSubgroup hnormal
  letI : CommGroup (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup) :=
    quotientCommGroup G U.toSubgroup V.toSubgroup hnormal hcomm
  obtain ⟨hval, _, _, _⟩ := hΦsym.1 U.toSubgroup V.toSubgroup hVU hnormal hcomm
  let b : U.toSubgroup := ⟨Φ U.toSubgroup V.toSubgroup (a : A),
    hval (a : A) a.property⟩
  let bPow : U.toSubgroup := ⟨Φ U.toSubgroup V.toSubgroup ((a : A) ^ m),
    hval _ (by simpa using (a ^ m).property)⟩
  have hOldQ : (bPow : U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup) =
      (σ : U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup) ^ m := by
    simpa [bPow] using quotient_eq_of_inv_mul G U.toSubgroup V.toSubgroup
      hnormal bPow σPow hOld'
  have hSymQ : (bPow : U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup) =
      (b : U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup) ^ m := by
    have hmem : (bPow⁻¹ * b ^ m : U.toSubgroup) ∈
        V.toSubgroup.subgroupOf U.toSubgroup := by simpa [bPow, b] using hSymPow
    have heq := QuotientGroup.eq_one_iff _ |>.mpr hmem
    have heq' :
        (bPow : U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup)⁻¹ *
          (b : U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup) ^ m = 1 := by
      simpa using heq
    exact inv_mul_eq_one.mp heq'
  have hPowEq := hSymQ.symm.trans hOldQ
  have hpowmem : ((b⁻¹ * σ : U.toSubgroup) ^ m) ∈
      V.toSubgroup.subgroupOf U.toSubgroup := by
    apply (QuotientGroup.eq_one_iff _).mp
    change ((b : U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup)⁻¹ *
      (σ : U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup)) ^ m = 1
    rw [mul_pow, inv_pow, hPowEq]
    exact inv_mul_cancel _
  have hpowmem' : ((Φ U.toSubgroup V.toSubgroup (a : A))⁻¹ * (σ : G)) ^ m ∈
      V.toSubgroup := by simpa [b] using hpowmem
  exact closed_mem_of_unit_power G p hproP V.toSubgroup
    (V.toSubgroup.isClosed_of_isOpen V.isOpen)
    ((Φ U.toSubgroup V.toSubgroup (a : A))⁻¹ * (σ : G)) m hmunit hpowmem'

theorem statement
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (A : Type*) [CommGroup A] [MulDistribMulAction G A]
    (hdisc : ∀ a : A, IsOpen {σ : G | σ • a = a})
    (p : ℕ) [Fact p.Prime]
    -- G is a pro-p group
    (hproP : ∀ N : Subgroup G, IsOpen (N : Set G) →
      (∀ g : G, ∀ n ∈ N, g * n * g⁻¹ ∈ N) → ∃ e : ℕ, N.index = p ^ e)
    -- (d, v) a p-class field theory
    (d : G → ℤ_[p]) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (v : A → ℤ_[p])
    (hv : ∀ a b : A, a ∈ fixedSub G A (⊤ : Subgroup G) →
      b ∈ fixedSub G A (⊤ : Subgroup G) → v (a * b) = v a + v b)
    (hhens : IsHenselianP G A p d v) (hax : ClassFieldAxiom G A)
    -- its norm residue symbols
    (Φ : Subgroup G → Subgroup G → A → G)
    (hΦ : IsCanonicalSymbolFamily G A p d hd v Φ)
    -- another surjective homomorphism d'
    (d' : G → ℤ_[p]) (hd' : ∀ σ τ : G, d' (σ * τ) = d' σ + d' τ)
    (hd'_cont : Continuous d') (hd'_surj : Function.Surjective d')
    (m : ℕ) (hmpos : 0 < m) (hmunit : ¬ p ∣ m)
    (hscale : ∀ σ : G, d' σ = (m : ℤ_[p]) * d σ)
    -- A representative of the symbol in G/ker d', compatible at each finite level.
    (rhoInf : fixedSub G A (⊤ : Subgroup G) → G)
    (hrhoInf : ∀ (m : ℕ) (a : fixedSub G A (⊤ : Subgroup G)),
      (rhoInf a)⁻¹ * Φ ⊤ (levelSub G p d' hd' m) (a : A) ∈
        levelSub G p d' hd' m) :
    let v' : A → ℤ_[p] := inducedValuation G A p d' rhoInf
    ;
    (∀ a b : A, a ∈ fixedSub G A (⊤ : Subgroup G) →
      b ∈ fixedSub G A (⊤ : Subgroup G) → v' (a * b) = v' a + v' b) ∧
    IsHenselianP G A p d' v' ∧
    IsCanonicalSymbolFamily G A p d' hd' v' Φ := by
  let v' : A → ℤ_[p] := inducedValuation G A p d' rhoInf
  have hv' : ∀ a ∈ fixedSub G A (⊤ : Subgroup G),
      v' a = (m : ℤ_[p]) * v a := by
    intro a ha
    exact induced_eq_scaled G A p d d' hd hd' v Φ hΦ.1 m hmunit
      hscale rhoInf hrhoInf a ha
  have hadd : ∀ a b : A, a ∈ fixedSub G A (⊤ : Subgroup G) →
      b ∈ fixedSub G A (⊤ : Subgroup G) → v' (a * b) = v' a + v' b := by
    intro a b ha hb
    rw [hv' _ ((fixedSub G A ⊤).mul_mem ha hb), hv' a ha, hv' b hb,
      hv a b ha hb, mul_add]
  have hindex : ∀ U : Subgroup G, dIndexP G p d U = dIndexP G p d' U := by
    intro U
    exact scaled_dIndexP G p d d' m hmunit hscale U
  have hhens' : IsHenselianP G A p d' v' :=
    scaled_henselian G A p d d' v v' m hmunit hindex hv' hhens
  have hsym' : IsSymbolFamily G A p d' hd' v' Φ :=
    scaled_symbolFamily G A p d d' hd hd' v v' Φ m hmunit hscale hv' hΦ.1
  have hfrob' : FrobeniusNormLaw G A p d' hd' v' Φ :=
    frobenius_forward G A p hproP d d' hd hd' v v' hv Φ hΦ.1 hΦ.2.1
      m hmpos hmunit hscale hv'
  refine ⟨hadd, hhens', hsym', hfrob', ?_⟩
  intro Ψ hΨsym hΨfrob U V hVU hnormal hcomm a
  have hΨold : IsSymbolFamily G A p d hd v Ψ :=
    symbolFamily_reverse G A p d d' hd hd' v v' Ψ m hmunit hscale hv' hΨsym
  have hΨfrobOld : FrobeniusNormLaw G A p d hd v Ψ :=
    frobenius_reverse G A p d d' hd hd' v v' Ψ m hmpos hmunit hscale hv' hΨfrob
  exact hΦ.2.2 Ψ hΨold hΨfrobOld U V hVU hnormal hcomm a

end IV_6_ex3

end Sec6A

end Neukirch_ANT_IV_6_Ex3
