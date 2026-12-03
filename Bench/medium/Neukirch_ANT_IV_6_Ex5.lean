/- @problem
id:          NT-0307
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex5
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_IV_6_Ex5.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/317
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_6_Ex5



namespace Sec6A

open scoped BigOperators

universe u v

namespace IV_6_ex5

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The transfer (Verlagerung) `Ver : G_K → G_L^{ab}` for `V = G_L ≤ U = G_K`
of finite index: Mathlib's `MonoidHom.transfer` composed into the topological
abelianization `G_L^{ab} = G_L / cl[G_L, G_L]` (the profinite abelianization,
as appropriate for closed subgroups of a profinite group).  Since the target
is abelian, it factors through `G_K^{ab}`; the exercise's `Ver` is the induced
map on `G_K^{ab}`. -/
noncomputable def VerHom (U V : Subgroup G) (h : V ≤ U) [(V.subgroupOf U).FiniteIndex] :
    ↥U →* TopologicalAbelianization ↥V :=
  MonoidHom.transfer ((QuotientGroup.mk' ((commutator ↥V).topologicalClosure)).comp
    (Subgroup.subgroupOfEquivOfLe h).toMonoidHom)

/-- `y ∈ G_L^{ab}` is fixed by conjugation with `σ`: for every representative
`τ ∈ G_L` of `y` with `στσ⁻¹ ∈ G_L`, the class of `στσ⁻¹` is again `y`.
(Quantifying over representatives avoids constructing the conjugation
automorphism of the quotient.) -/
def ConjFixed (V : Subgroup G) (σ : G) (y : TopologicalAbelianization ↥V) : Prop :=
  ∀ τ : ↥V, (QuotientGroup.mk τ : TopologicalAbelianization ↥V) = y →
    ∀ h : σ * ↑τ * σ⁻¹ ∈ V,
      (QuotientGroup.mk (⟨σ * ↑τ * σ⁻¹, h⟩ : ↥V) : TopologicalAbelianization ↥V) = y

/-- **Neukirch IV.§6, Exercise 5** (book p. 306).

"If `L|K` is a finite Galois extension, then `G_L^{ab}` is a `G(L|K)`-module
in a canonical way, and the transfer from `G_K` to `G_L` is a homomorphism
`Ver : G_K^{ab} → (G_L^{ab})^{G(L|K)}`."

Encoding.  `U = G_K ⊇ V = G_L` closed subgroups (`K` an arbitrary field of
the theory), `V` normal in `U` (`hGal`) of finite index (instance binder).
`G_L^{ab}` is the topological abelianization.  The three clauses:
(1) conjugation by any `σ ∈ G_K` descends to a well-defined map on
`G_L^{ab}`; (2) `V = G_L` acts trivially — together (1) and (2) are the
"canonical `G(L|K)`-module structure"; (3) every transfer value
`Ver(x) ∈ G_L^{ab}` is `G(L|K)`-invariant, i.e. `Ver` maps into
`(G_L^{ab})^{G(L|K)}` (that `Ver` factors through `G_K^{ab}` is automatic
since the target is abelian). -/
theorem statement
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (U V : Subgroup G) (hU : IsClosed (U : Set G)) (hV : IsClosed (V : Set G))
    (hVU : V ≤ U) (hGal : ∀ σ ∈ U, ∀ τ ∈ V, σ * τ * σ⁻¹ ∈ V)
    [(V.subgroupOf U).FiniteIndex] :
    -- (1) conjugation descends to G_L^{ab}
    (∀ σ ∈ U, ∀ τ τ' : ↥V,
      (QuotientGroup.mk τ : TopologicalAbelianization ↥V) = QuotientGroup.mk τ' →
      ∀ (h : σ * ↑τ * σ⁻¹ ∈ V) (h' : σ * ↑τ' * σ⁻¹ ∈ V),
        (QuotientGroup.mk (⟨σ * ↑τ * σ⁻¹, h⟩ : ↥V) : TopologicalAbelianization ↥V) =
          QuotientGroup.mk (⟨σ * ↑τ' * σ⁻¹, h'⟩ : ↥V)) ∧
    -- (2) inner conjugation (by G_L) is trivial on G_L^{ab}: the action is a
    --     G(L|K) = U/V action
    (∀ σ ∈ V, ∀ τ : ↥V, ∀ h : σ * ↑τ * σ⁻¹ ∈ V,
      (QuotientGroup.mk (⟨σ * ↑τ * σ⁻¹, h⟩ : ↥V) : TopologicalAbelianization ↥V) =
        QuotientGroup.mk τ) ∧
    -- (3) the transfer lands in the G(L|K)-invariants
    (∀ x : ↥U, ∀ σ ∈ U, ConjFixed G V σ (VerHom G U V hVU x)) := by
  sorry

end IV_6_ex5

end Sec6A

end Neukirch_ANT_IV_6_Ex5
