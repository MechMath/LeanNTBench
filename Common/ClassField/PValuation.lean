import Common.ClassField.Norm

/-! The pro-P valuation data in Neukirch IV.5 Exercise 2. Norms are actual
coset products. Relative valuations are normalized by the base valuation;
reciprocity is not part of these definitions. -/

namespace LeanNTBench.ClassField

noncomputable section

instance primeFact (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

abbrev ZP (P : Set Nat.Primes) := ∀ p : P, ℤ_[(p : Nat.Primes).1]

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

abbrev Fixed (H : OpenSubgroup G) := fixedSubgroup G A H.toSubgroup

/-- Norm for an inclusion of open subgroups, hence a finite abstract extension. -/
def openNorm (L H : OpenSubgroup G) (h : L ≤ H) : Fixed (A := A) L →* Fixed (A := A) H :=
  letI : Finite (H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen' H.toSubgroup _ H.isOpen
      (L.isOpen.preimage continuous_subtype_val)
  relativeNorm G A H.toSubgroup L.toSubgroup h

/-- The residue degree determined by the actual degree homomorphism. -/
def residueDegree {P : Set Nat.Primes} (d : G →* Multiplicative (ZP P))
    (H : OpenSubgroup G) : ℕ := (H.toSubgroup.map d).index

/-- Discrete continuity of the coefficient action is the convention in the
book's term `G-module`. -/
def IsDiscreteModule : Prop := ∀ a : A, IsOpen {g : G | g • a = a}

/-- A Henselian P-valuation, with the indexed valuations fixed by their
normalization against the base valuation. The norm map is not a data field. -/
structure PValuation (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P)) where
  valuation : ∀ H : OpenSubgroup G, Fixed (A := A) H →* Multiplicative (ZP P)
  integers : ∀ m : ℤ, ∃ a : Fixed (A := A) (⊤ : OpenSubgroup G),
    valuation ⊤ a = Multiplicative.ofAdd (m : ZP P)
  mod_integers : ∀ n : ℕ, 0 < n →
    (∀ q : ℕ, q.Prime → q ∣ n → ∃ p ∈ P, (p : Nat.Primes).1 = q) →
    (∀ a : Fixed (A := A) (⊤ : OpenSubgroup G), ∃ m : ℤ,
      ∃ b : Fixed (A := A) (⊤ : OpenSubgroup G),
        valuation ⊤ a = Multiplicative.ofAdd (m : ZP P) * (valuation ⊤ b) ^ n) ∧
    (∀ m : ℤ, (∃ b : Fixed (A := A) (⊤ : OpenSubgroup G),
      Multiplicative.ofAdd (m : ZP P) = (valuation ⊤ b) ^ n) → (n : ℤ) ∣ m)
  norm_image : ∀ H : OpenSubgroup G,
    Set.range ((valuation ⊤).comp (openNorm H ⊤ le_top)) =
      Set.range (fun b : Fixed (A := A) (⊤ : OpenSubgroup G) =>
        (valuation ⊤ b) ^ residueDegree d H)
  normalized : ∀ (H : OpenSubgroup G) (a : Fixed (A := A) H),
    (valuation H a) ^ residueDegree d H = valuation ⊤ (openNorm H ⊤ le_top a)

/-- The cyclic unit-cohomology condition for unramified extensions, written
as norm surjectivity and the norm-one/coboundary condition. -/
def UnitCohomologyVanishes {P : Set Nat.Primes} (d : G →* Multiplicative (ZP P))
    (v : PValuation (A := A) P d) : Prop :=
  ∀ (H L : OpenSubgroup G) (h : L ≤ H),
    (∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L) →
    H.toSubgroup ⊓ d.ker ≤ L.toSubgroup →
    ∀ st : H, d st = Multiplicative.ofAdd (residueDegree d H : ZP P) →
      (∀ u : Fixed (A := A) H, v.valuation H u = 1 →
        ∃ w : Fixed (A := A) L, v.valuation L w = 1 ∧ openNorm L H h w = u) ∧
      (∀ w : Fixed (A := A) L, v.valuation L w = 1 → openNorm L H h w = 1 →
        ∃ a : Fixed (A := A) L, v.valuation L a = 1 ∧
          (w : A) = (st : G) • (a : A) * (a : A)⁻¹)

end
end LeanNTBench.ClassField
