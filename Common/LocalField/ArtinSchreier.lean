import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Norm.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-!
Concrete additive Artin–Schreier operator and multiplicative norm subgroup.
These definitions do not choose a reciprocity map or assume a symbol formula.
-/

namespace LeanNTBench.LocalField

noncomputable section

variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [CharP K p]

/-- Frobenius minus identity, rather than a supplied additive map. -/
def artinSchreier : K →+ K :=
  (frobenius K p).toAddMonoidHom - AddMonoidHom.id K

/-- A root equation specifying the Artin–Schreier extension associated to x. -/
def IsArtinSchreierRoot (L : Type*) [Field L] [Algebra K L] (x : K) (θ : L) : Prop :=
  θ ^ p - θ = algebraMap K L x

/-- The polynomial defining the Artin–Schreier extension attached to x. -/
def artinSchreierPolynomial (x : K) : Polynomial K :=
  Polynomial.X ^ p - Polynomial.X - Polynomial.C x

/-- A concrete splitting-field model; no extension or Galois action is supplied
as an independent parameter. -/
abbrev ArtinSchreierExtension (x : K) :=
  (artinSchreierPolynomial p K x).SplittingField

/-- The actual automorphisms of the splitting field over the base field. -/
abbrev ArtinSchreierGaloisGroup (x : K) :=
  ArtinSchreierExtension p K x ≃ₐ[K] ArtinSchreierExtension p K x

/-- Roots in the chosen splitting-field model. -/
def artinSchreierRoots (x : K) : Set (ArtinSchreierExtension p K x) :=
  {θ | IsArtinSchreierRoot p K (ArtinSchreierExtension p K x) x θ}

omit [CharP K p] in
/-- Nonemptiness needed to choose a root for the displacement character. -/
theorem artinSchreierRoots_nonempty (x : K) : (artinSchreierRoots p K x).Nonempty := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hd : (artinSchreierPolynomial p K x).natDegree = p := by
    unfold artinSchreierPolynomial
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact FiniteField.X_pow_card_sub_X_natDegree_eq K hp
    · rw [Polynomial.natDegree_C, FiniteField.X_pow_card_sub_X_natDegree_eq K hp]
      omega
  obtain ⟨θ, hθ⟩ := (Polynomial.SplittingField.splits
    (artinSchreierPolynomial p K x)).exists_eval_eq_zero
      (Polynomial.degree_ne_of_natDegree_ne (n := 0) (by
        rw [Polynomial.natDegree_map, hd]
        omega))
  refine ⟨θ, ?_⟩
  change θ ^ p - θ = algebraMap K _ x
  unfold artinSchreierPolynomial at hθ
  simpa only [Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] using hθ

/-- A root chosen inside the actual splitting field. -/
def artinSchreierRoot (x : K) : artinSchreierRoots p K x :=
  ⟨(artinSchreierRoots_nonempty p K x).choose,
    (artinSchreierRoots_nonempty p K x).choose_spec⟩

/-- The displacement of a root under an actual field automorphism. Identifying
this with an element of F_p and evaluating it on local reciprocity still require
separate constructions; this definition does not assume the residue formula. -/
def artinSchreierDisplacement (x : K) (σ : ArtinSchreierGaloisGroup p K x)
    (θ : artinSchreierRoots p K x) : ArtinSchreierExtension p K x :=
  σ θ.val - θ.val

/-- The root displacement lies in the prime subfield. This well-definedness
lemma is used only to give the character its correct codomain. -/
theorem artinSchreierDisplacement_mem_primeField (x : K)
    (σ : ArtinSchreierGaloisGroup p K x) (θ : artinSchreierRoots p K x) :
    artinSchreierDisplacement p K x σ θ ∈
      (⊥ : Subfield (ArtinSchreierExtension p K x)) := by
  apply (Subfield.mem_bot_iff_pow_eq_self _ p).mpr
  have hθ : θ.val ^ p - θ.val = algebraMap K _ x := θ.property
  have hσ := congrArg σ hθ
  simp only [map_sub, map_pow, AlgEquiv.commutes] at hσ
  dsimp [artinSchreierDisplacement]
  rw [sub_pow_char]
  linear_combination hσ - hθ

/-- The prime-field-valued displacement character at a root, defined by its
unique image in the splitting field. Local reciprocity is not an input here. -/
def artinSchreierCharacterValue (x : K) (σ : ArtinSchreierGaloisGroup p K x)
    (θ : artinSchreierRoots p K x) : ZMod p :=
  (Classical.choose ((mem_bot_iff_intCast p _).mp
    (artinSchreierDisplacement_mem_primeField p K x σ θ)) : ℤ)

/-- The character value represents the actual displacement, rather than an
arbitrary function with the expected type. -/
theorem artinSchreierCharacterValue_spec (x : K)
    (σ : ArtinSchreierGaloisGroup p K x) (θ : artinSchreierRoots p K x) :
    ZMod.castHom (m := p) dvd_rfl (ArtinSchreierExtension p K x)
      (artinSchreierCharacterValue p K x σ θ) =
        artinSchreierDisplacement p K x σ θ := by
  simp only [artinSchreierCharacterValue, map_intCast]
  exact Classical.choose_spec ((mem_bot_iff_intCast p _).mp
    (artinSchreierDisplacement_mem_primeField p K x σ θ))

/-- Changing the root does not change the displacement character. -/
theorem artinSchreierCharacterValue_root_independent (x : K)
    (σ : ArtinSchreierGaloisGroup p K x) (θ η : artinSchreierRoots p K x) :
    artinSchreierCharacterValue p K x σ θ =
      artinSchreierCharacterValue p K x σ η := by
  have hθ : θ.val ^ p - θ.val = algebraMap K _ x := θ.property
  have hη : η.val ^ p - η.val = algebraMap K _ x := η.property
  have hd : θ.val - η.val ∈ (⊥ : Subfield (ArtinSchreierExtension p K x)) := by
    apply (Subfield.mem_bot_iff_pow_eq_self _ p).mpr
    rw [sub_pow_char]
    linear_combination hθ - hη
  obtain ⟨n, hn⟩ := (mem_bot_iff_intCast p _).mp hd
  have hf : σ (θ.val - η.val) = θ.val - η.val := by
    rw [← hn, map_intCast]
  simp only [map_sub] at hf
  apply (ZMod.castHom (m := p) dvd_rfl (ArtinSchreierExtension p K x)).injective
  rw [artinSchreierCharacterValue_spec, artinSchreierCharacterValue_spec]
  dsimp [artinSchreierDisplacement]
  linear_combination hf

/-- The character evaluated at a fixed chosen root. The preceding lemma
ensures that the choice of root contributes no extra mathematical parameter. -/
def artinSchreierCharacter (x : K) (σ : ArtinSchreierGaloisGroup p K x) : ZMod p :=
  artinSchreierCharacterValue p K x σ (artinSchreierRoot p K x)

/-- The subgroup of nonzero field elements that are actual norms from L. -/
def fieldNormSubgroup (L : Type*) [Field L] [Algebra K L]
    [FiniteDimensional K L] : Subgroup Kˣ :=
  (Units.map (Algebra.norm K : L →* K)).range

end

end LeanNTBench.LocalField
