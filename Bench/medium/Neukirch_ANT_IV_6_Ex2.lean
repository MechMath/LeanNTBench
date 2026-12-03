/- @problem
id:          NT-0304
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex2
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_IV_6_Ex2.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/314
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_6_Ex2



namespace Sec6A

open scoped BigOperators

universe u v

namespace IV_6_ex2

instance (p : Nat.Primes) : Fact (Nat.Prime (p : ℕ)) := ⟨p.2⟩

/-- Model of `Ẑ` as `∏_p ℤ_p` (see `IV_6_ex1.ZHatModel`). -/
abbrev ZHatModel : Type := ∀ p : Nat.Primes, ℤ_[(p : ℕ)]

variable (G : Type*) [Group G] [TopologicalSpace G]
variable (A : Type*) [CommGroup A] [MulDistribMulAction G A]

/-- `A_K = A^{G_K}` (see `IV_6_ex1.fixedSub`). -/
def fixedSub (U : Subgroup G) : Subgroup A where
  carrier := {a : A | ∀ σ ∈ U, σ • a = a}
  one_mem' := fun σ _ => smul_one σ
  mul_mem' := fun {a b} ha hb σ hσ => by rw [smul_mul', ha σ hσ, hb σ hσ]
  inv_mem' := fun {a} ha σ hσ => by rw [smul_inv', ha σ hσ]

/-- The norm `N_{L|K}` (see `IV_6_ex1.transNorm`). -/
noncomputable def transNorm (U V : Subgroup G) (a : A) : A :=
  ∏ᶠ c : ↥U ⧸ V.subgroupOf U, ((c.out : ↥U) : G) • a

/-- The norm group `N_{L|K}A_L` (see `IV_6_ex1.normGroup`). -/
noncomputable def normGroup (U V : Subgroup G) : Subgroup A :=
  Subgroup.closure (transNorm G A U V '' (fixedSub G A V : Set A))

/-- The augmentation subgroup `I_{G(L|K)}A_L` (see `IV_6_ex1.augGroup`). -/
def augGroup (U V : Subgroup G) : Subgroup A :=
  Subgroup.closure {x : A | ∃ σ ∈ U, ∃ a ∈ fixedSub G A V, x = (σ • a) * a⁻¹}

/-- `μ_n` (see `IV_6_ex1.muN`). -/
def muN (n : ℕ) : Subgroup A := MonoidHom.ker (powMonoidHom n : A →* A)

/-- `f_K = (d(G) : d(G_K))` (see `IV_6_ex1.dIndex`). -/
noncomputable def dIndex (d : G → ZHatModel) (U : Subgroup G) : ℕ :=
  (AddSubgroup.closure (d '' (U : Set G))).index

/-- Henselian valuation with respect to `d` (see `IV_6_ex1.IsHenselian`). -/
noncomputable def IsHenselian (d : G → ZHatModel) (v : A → ZHatModel) : Prop :=
  (∀ m : ℤ, ∃ a ∈ fixedSub G A (⊤ : Subgroup G), v a = (m : ZHatModel)) ∧
  (∀ n : ℕ, 0 < n →
    (∀ a ∈ fixedSub G A (⊤ : Subgroup G), ∃ (m : ℤ) (b : A),
        b ∈ fixedSub G A (⊤ : Subgroup G) ∧ v a = (m : ZHatModel) + n • v b) ∧
    (∀ (m : ℤ) (b : A), b ∈ fixedSub G A (⊤ : Subgroup G) →
        (m : ZHatModel) = n • v b → (n : ℤ) ∣ m)) ∧
  (∀ U : Subgroup G, IsOpen (U : Set G) →
    v '' (transNorm G A ⊤ U '' (fixedSub G A U : Set A)) =
      (fun z : ZHatModel => dIndex G d U • z) '' (v '' (fixedSub G A (⊤ : Subgroup G) : Set A)))

/-- The class field axiom (see `IV_6_ex1.ClassFieldAxiom`). -/
noncomputable def ClassFieldAxiom : Prop :=
  ∀ U V : Subgroup G, IsOpen (U : Set G) → IsOpen (V : Set G) → V ≤ U →
    (∀ σ ∈ U, ∀ τ ∈ V, σ * τ * σ⁻¹ ∈ V) →
    (∃ σ₀ ∈ U, ∀ τ ∈ U, ∃ m : ℤ, τ⁻¹ * σ₀ ^ m ∈ V) →
    ((normGroup G A U V).subgroupOf (fixedSub G A U)).index = (V.subgroupOf U).index ∧
    (∀ a ∈ fixedSub G A V, (transNorm G A U V a = 1 ↔ a ∈ augGroup G A U V))

/-- **Neukirch IV.§6, Exercise 2** (book p. 305).

"Under the hypotheses of exercise 1, Kummer theory and class field theory
yield, via Pontryagin duality `G(L|K) × Hom(G(L|K), μ_n) → μ_n`, a
nondegenerate bilinear mapping (the abstract 'Hilbert symbol')
`( , ) : A_K/A_K^n × A_K/A_K^n → μ_n`."

Encoding.  The pairing is presented as a function `P : A → A → A` on
representatives, together with:
* values in `μ_n` on `A_K × A_K`;
* bilinearity (multiplicativity in each slot) on `A_K`;
* invariance under multiplication of either slot by `A_K^n` (so `P` descends
  to `A_K/A_K^n × A_K/A_K^n`);
* nondegeneracy in both slots (`P a · ≡ 1 ⟹ a ∈ A_K^n`, and symmetrically);
* the pinning property of the Hilbert symbol coming from class field theory:
  for `b ∈ A_K` and any `n`-th root `β` of `b` (which exists since `A ⊆ Aⁿ`),
  `(a, b) = 1 ⟺ a ∈ N_{K(β)|K} A_{K(β)}`, where `G_{K(β)} = U ⊓ stab_G(β)`.
  (This standard characterization — see Neukirch V.(3.1)/(3.3) for the local
  case — is added to pin the pairing; it is a deviation from the bare text,
  recorded to prevent a vacuous "some pairing exists" reading.)

All hypotheses of Exercise 1 (ambient class field theory + Kummer setting)
are carried over verbatim, including the finiteness of `L|K`. -/
theorem statement
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (A : Type*) [CommGroup A] [MulDistribMulAction G A]
    (hdisc : ∀ a : A, IsOpen {σ : G | σ • a = a})
    (d : G → ZHatModel) (hd_hom : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (v : A → ZHatModel)
    (hv_hom : ∀ a b : A, a ∈ fixedSub G A (⊤ : Subgroup G) →
      b ∈ fixedSub G A (⊤ : Subgroup G) → v (a * b) = v a + v b)
    (hhens : IsHenselian G A d v) (hax : ClassFieldAxiom G A)
    (n : ℕ) (hn : 0 < n)
    (hμcyc : IsCyclic ↥(muN A n)) (hμcard : Nat.card ↥(muN A n) = n)
    (hApow : ∀ a : A, ∃ b : A, b ^ n = a)
    (U : Subgroup G) (hU : IsOpen (U : Set G))
    (hμK : muN A n ≤ fixedSub G A U)
    (W : Subgroup G) (hWU : W ≤ U) (hWclosed : IsClosed (W : Set G))
    (hWcomm : ∀ σ ∈ U, ∀ τ ∈ U, σ * τ * σ⁻¹ * τ⁻¹ ∈ W)
    (hWpow : ∀ σ ∈ U, σ ^ n ∈ W)
    (hWmax : ∀ W' : Subgroup G, W' ≤ U → IsClosed (W' : Set G) →
      (∀ σ ∈ U, ∀ τ ∈ U, σ * τ * σ⁻¹ * τ⁻¹ ∈ W') → (∀ σ ∈ U, σ ^ n ∈ W') → W ≤ W')
    (hWopen : IsOpen (W : Set G)) :
    ∃ P : A → A → A,
      -- values in μ_n
      (∀ a ∈ fixedSub G A U, ∀ b ∈ fixedSub G A U, P a b ∈ muN A n) ∧
      -- bilinearity
      (∀ a ∈ fixedSub G A U, ∀ a' ∈ fixedSub G A U, ∀ b ∈ fixedSub G A U,
        P (a * a') b = P a b * P a' b) ∧
      (∀ a ∈ fixedSub G A U, ∀ b ∈ fixedSub G A U, ∀ b' ∈ fixedSub G A U,
        P a (b * b') = P a b * P a b') ∧
      -- invariance modulo A_K^n in each slot
      (∀ a ∈ fixedSub G A U, ∀ b ∈ fixedSub G A U, ∀ c ∈ fixedSub G A U,
        P (a * c ^ n) b = P a b) ∧
      (∀ a ∈ fixedSub G A U, ∀ b ∈ fixedSub G A U, ∀ c ∈ fixedSub G A U,
        P a (b * c ^ n) = P a b) ∧
      -- nondegeneracy on A_K/A_K^n in both slots
      (∀ a ∈ fixedSub G A U, (∀ b ∈ fixedSub G A U, P a b = 1) →
        ∃ c ∈ fixedSub G A U, c ^ n = a) ∧
      (∀ b ∈ fixedSub G A U, (∀ a ∈ fixedSub G A U, P a b = 1) →
        ∃ c ∈ fixedSub G A U, c ^ n = b) ∧
      -- class-field-theoretic pinning: (a,b) = 1 ⟺ a is a norm from K(ⁿ√b)
      (∀ a ∈ fixedSub G A U, ∀ b ∈ fixedSub G A U, ∀ β : A, β ^ n = b →
        (P a b = 1 ↔ a ∈ normGroup G A U (U ⊓ MulAction.stabilizer G β))) := by
  sorry

end IV_6_ex2

end Sec6A

end Neukirch_ANT_IV_6_Ex2
