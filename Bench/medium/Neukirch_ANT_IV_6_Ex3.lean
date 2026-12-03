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
  sorry

end IV_6_ex3

end Sec6A

end Neukirch_ANT_IV_6_Ex3
