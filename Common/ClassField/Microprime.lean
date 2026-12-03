import Common.ClassField.UnramifiedExtension

/-! Microprimes and norm quotients in Neukirch IV.4 Exercise 1 and IV.5
Exercise 3 (pp. 290, 299). Only objects, maps and defining predicates are
introduced here; existence of the reciprocity mapping is an exercise target. -/
namespace LeanNTBench.ClassField
noncomputable section

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- Positive integral degree relative to K. -/
def IsPositiveFrobenius (d : G →* Multiplicative (ZP Set.univ))
    (H : OpenSubgroup G) (s : G) : Prop :=
  s ∈ H ∧ residueDegree d H ≠ 0 ∧
    ∃ n : ℕ, 0 < n ∧ d s = Multiplicative.ofAdd
      ((n * residueDegree d H : ℕ) : ZP Set.univ)

/-- A Frobenius that is not a proper positive power of another Frobenius. -/
def IsPrimitiveFrobenius (d : G →* Multiplicative (ZP Set.univ))
    (H : OpenSubgroup G) (s : G) : Prop :=
  IsPositiveFrobenius d H s ∧
    ¬ ∃ t : G, IsPositiveFrobenius d H t ∧ ∃ n : ℕ, 1 < n ∧ s = t ^ n

def conjugacyClassIn (H : OpenSubgroup G) (s : G) : Set G :=
  (fun t => t * s * t⁻¹) '' (H : Set G)

/-- The spectrum consists of actual conjugacy classes of primitive Frobenii. -/
def Microprime (d : G →* Multiplicative (ZP Set.univ)) (H : OpenSubgroup G) :=
  {P : Set G // ∃ s, IsPrimitiveFrobenius d H s ∧ P = conjugacyClassIn H s}

def MicroprimeLiesOver {d : G →* Multiplicative (ZP Set.univ)}
    {L H : OpenSubgroup G} (P : Microprime d L) (Q : Microprime d H) : Prop :=
  ∃ s ∈ P.val, ∃ t ∈ Q.val, ∃ n : ℕ, 0 < n ∧ s = t ^ n

/-- The assumption on closed abelian subgroups in IV.4 Exercise 1,
where the spectrum and its restriction mapping are introduced. -/
def ClosedAbelianSubgroupsProcyclic (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ H : Subgroup G, IsClosed (H : Set G) →
    (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) →
    ∃ s ∈ H, closure ((Subgroup.zpowers s : Subgroup G) : Set G) = (H : Set G)

/-- N_{kbar/K} A_{kbar}: the intersection of actual finite-extension norm images. -/
def absoluteNormSubgroup (H : OpenSubgroup G) : Subgroup (Fixed (A := A) H) :=
  ⨅ L : {L : OpenSubgroup G // L ≤ H}, (openNorm L.val H L.property).range

/-- The raw quotient. Its canonical map to the completion below need not be
surjective without an additional completeness theorem. -/
abbrev RawAbsoluteNormQuotient (H : OpenSubgroup G) :=
  Fixed (A := A) H ⧸ absoluteNormSubgroup (A := A) H

/-- A finite collection of extensions of `H`. -/
abbrev NormLevels (H : OpenSubgroup G) := {L : OpenSubgroup G // L ≤ H}

/-- Intersect the genuine norm images at a finite collection of levels. -/
def finiteNormSubgroup (H : OpenSubgroup G) (S : Finset (NormLevels H)) :
    Subgroup (Fixed (A := A) H) where
  carrier := {a | ∀ L ∈ S, a ∈ (openNorm L.val H L.property).range}
  one_mem' := by intro L _; exact Subgroup.one_mem _
  mul_mem' := by
    intro a b ha hb L hL
    exact Subgroup.mul_mem _ (ha L hL) (hb L hL)
  inv_mem' := by
    intro a ha L hL
    exact Subgroup.inv_mem _ (ha L hL)

abbrev FiniteNormQuotient (H : OpenSubgroup G) (S : Finset (NormLevels H)) :=
  Fixed (A := A) H ⧸ finiteNormSubgroup (A := A) H S

/-- Forget some finite norm congruences. -/
def finiteNormTransition (H : OpenSubgroup G)
    (T S : Finset (NormLevels H)) (hTS : T ⊆ S) :
    FiniteNormQuotient (A := A) H S →* FiniteNormQuotient (A := A) H T :=
  QuotientGroup.map _ _ (MonoidHom.id _) (by
    intro a ha L hL
    exact ha L (hTS hL))

/-- The canonical inverse limit over finite collections of actual norm
images. Compatibility is data about coordinates, not an assumed theorem
identifying the limit with the raw quotient. -/
structure CompletedNormQuotient (H : OpenSubgroup G) where
  coord : ∀ S : Finset (NormLevels H), FiniteNormQuotient (A := A) H S
  compatible : ∀ (T S : Finset (NormLevels H)) (hTS : T ⊆ S),
    finiteNormTransition (A := A) H T S hTS (coord S) = coord T

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- Compatible families are equal when every coordinate is equal. -/
theorem CompletedNormQuotient.ext {H : OpenSubgroup G}
    {x y : CompletedNormQuotient (A := A) H}
    (h : ∀ S, x.coord S = y.coord S) : x = y := by
  cases x with
  | mk cx hx =>
    cases y with
    | mk cy hy =>
      have hc : cx = cy := funext h
      subst cy
      rfl

/-- The inverse limit carries its pointwise commutative group law. -/
instance (H : OpenSubgroup G) : CommGroup (CompletedNormQuotient (A := A) H) where
  one := ⟨fun _ => 1, by intros; simp⟩
  mul x y := ⟨fun S => x.coord S * y.coord S, by
    intro T S hTS
    simp [map_mul, x.compatible T S hTS, y.compatible T S hTS]⟩
  inv x := ⟨fun S => (x.coord S)⁻¹, by
    intro T S hTS
    simp [map_inv, x.compatible T S hTS]⟩
  mul_assoc x y z := by
    apply CompletedNormQuotient.ext
    intro S
    exact mul_assoc _ _ _
  one_mul x := by
    apply CompletedNormQuotient.ext
    intro S
    exact one_mul _
  mul_one x := by
    apply CompletedNormQuotient.ext
    intro S
    exact mul_one _
  inv_mul_cancel x := by
    apply CompletedNormQuotient.ext
    intro S
    exact inv_mul_cancel _
  mul_comm x y := by
    apply CompletedNormQuotient.ext
    intro S
    exact mul_comm _ _

/-- An actual fixed element defines compatible finite norm classes. -/
def absoluteNormCompletionOfFixed (H : OpenSubgroup G) (a : Fixed (A := A) H) :
    CompletedNormQuotient (A := A) H where
  coord _ := QuotientGroup.mk a
  compatible T S hTS := by
    simp [finiteNormTransition]

/-- The canonical comparison from the raw quotient to its finite-norm
completion. No surjectivity claim is built into this map. -/
def rawToNormCompletion (H : OpenSubgroup G) :
    RawAbsoluteNormQuotient (A := A) H → CompletedNormQuotient (A := A) H :=
  fun x => Quotient.liftOn' x (fun a => absoluteNormCompletionOfFixed H a) (by
      intro a b hab
      have hcoord : ∀ S : Finset (NormLevels H),
          (absoluteNormCompletionOfFixed H a).coord S =
            (absoluteNormCompletionOfFixed H b).coord S := by
        intro S
        change (QuotientGroup.mk a : FiniteNormQuotient (A := A) H S) =
          QuotientGroup.mk b
        exact QuotientGroup.eq.mpr (by
        change a⁻¹ * b ∈ finiteNormSubgroup H S
        intro L hL
        have hmem : a⁻¹ * b ∈ absoluteNormSubgroup (A := A) H :=
          QuotientGroup.leftRel_apply.mp hab
        exact (show absoluteNormSubgroup (A := A) H ≤
          (openNorm L.val H L.property).range from
            iInf_le (fun L : NormLevels H => (openNorm L.val H L.property).range) L) hmem)
      exact CompletedNormQuotient.ext hcoord
    )

/-- Formula (5.2) at every finite Galois level. The fixed field Σ is taken
inside L-tilde, hence its subgroup contains L ∩ ker d. This is a predicate
on a proposed map, not an assumption that a reciprocity map exists. -/
def IsMicroprimeReciprocity (d : G →* Multiplicative (ZP Set.univ))
    (v : BasePValuation (A := A) Set.univ d) (hd : Function.Surjective d)
    (r : ∀ H : OpenSubgroup G, Microprime d H → CompletedNormQuotient (A := A) H) : Prop :=
  ∀ (H : OpenSubgroup G) (P : Microprime d H) (s : G),
    IsPrimitiveFrobenius d H s → P.val = conjugacyClassIn H s →
    ∀ (L : OpenSubgroup G) (hLH : L ≤ H),
      (∀ g ∈ H, ∀ x ∈ L, g * x * g⁻¹ ∈ L) →
      ∀ (S : OpenSubgroup G) (hSH : S ≤ H),
        closure ((Subgroup.zpowers s ⊔ unramifiedSubgroup d L : Subgroup G) : Set G) =
          (S : Set G) →
        ∀ π : Fixed (A := A) S,
          v.normalizedHom hd S π = Multiplicative.ofAdd (1 : ZP Set.univ) →
          (r H P).coord {⟨L, hLH⟩} = QuotientGroup.mk (openNorm S H hSH π)

/-- Norm compatibility with the residue-degree weight witnessed by
`s = t ^ n`. At each finite collection of base levels, a sufficiently
precise upstairs coordinate controls the norm of every representative. -/
def MicroprimeNormCompatible (d : G →* Multiplicative (ZP Set.univ))
    (r : ∀ H : OpenSubgroup G, Microprime d H → CompletedNormQuotient (A := A) H) : Prop :=
  ∀ (H L : OpenSubgroup G) (hLH : L ≤ H)
    (P : Microprime d L) (Q : Microprime d H)
    (s : G), s ∈ P.val →
    ∀ (t : G), t ∈ Q.val →
    ∀ (n : ℕ), 0 < n → s = t ^ n →
    ∀ S : Finset (NormLevels H), ∃ T : Finset (NormLevels L),
      ∀ a : Fixed (A := A) L,
        (QuotientGroup.mk a : FiniteNormQuotient (A := A) L T) = (r L P).coord T →
        (QuotientGroup.mk (openNorm L H hLH a) : FiniteNormQuotient (A := A) H S) =
          ((r H Q).coord S) ^ n

end
end LeanNTBench.ClassField


namespace LeanNTBench.ClassField

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CommGroup A] [MulDistribMulAction G A]

/-- At each finite cyclic open level, the norm quotient has the degree of the
extension, and every element of norm one is a cyclic coboundary. -/
def RawCyclicClassFieldAxiom : Prop :=
  ∀ (H L : OpenSubgroup G) (hLH : L ≤ H)
    (_hN : (L.toSubgroup.subgroupOf H.toSubgroup).Normal) (s : H),
    (∀ q : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup,
      q ∈ Subgroup.zpowers (QuotientGroup.mk s)) →
    let N := (openNorm (A := A) L H hLH).range
    Finite (Fixed (A := A) H ⧸ N) ∧
      Nat.card (Fixed (A := A) H ⧸ N) =
        Nat.card (H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) ∧
      ∀ a : Fixed (A := A) L,
        openNorm (A := A) L H hLH a = 1 ↔
          ∃ b : Fixed (A := A) L, (a : A) = (s : G) • (b : A) * (b : A)⁻¹


end LeanNTBench.ClassField
