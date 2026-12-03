/- @problem
id:          NT-0334
book:        Neukirch_I_II
source:      Neukirch, Algebraic Number Theory, Ch. I-II, 12.11
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Neukirch_ANT_I_12_11.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/343
upstream:
reviewed_by:
defects:
-/
import Mathlib

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 1000000

namespace Neukirch_ANT_I_12_11


/- ═══════════════ I.(12.11) Proposition — ⊕_p 𝒪̃_p*/𝒪_p* ≅ (𝒪̃/𝔣)*/(𝒪/𝔣)* ═══════════════ -/

namespace I_12_11

open scoped Classical
open scoped DirectSum

/-! ### (12.11) Proposition (Neukirch, Algebraic Number Theory)

`⊕_p 𝒪̃_p*/𝒪_p* ≅ (𝒪̃/𝔣)*/(𝒪/𝔣)*`

Conventions used below:
* `𝒪` is a one-dimensional noetherian integral domain (an *order*); one-dimensionality
  is encoded by `h_dim_one`.
* `K` is its field of fractions.
* `𝒪̃ := integralClosure 𝒪 K` is the normalization of `𝒪` in `K`.
* Hypothesis `(∗)`: `𝒪̃` is a finite `𝒪`-module (`Module.Finite 𝒪 𝒪̃`).
* For a nonzero prime `p` of `𝒪`, `𝒪_p := Localization.AtPrime p` and
  `𝒪̃_p :=` localization of `𝒪̃` at the image `𝒪 ∖ p` of `p.primeCompl`, which is the
  integral closure of `𝒪_p` in `K` (the book's stated equivalent description).
-/

variable (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsNoetherianRing 𝒪]
variable (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]

/-- The normalization `𝒪̃` of `𝒪` in `K`. -/
abbrev Otilde : Type _ := integralClosure 𝒪 K

/-- The conductor `𝔣 = {a ∈ 𝒪̃ : a · 𝒪̃ ⊆ 𝒪}`, the biggest ideal of `𝒪̃ = integralClosure 𝒪 K`
contained in (the image of) `𝒪`.  Concretely an element `a ∈ 𝒪̃` lies in `𝔣` iff `a * b` lies
in the image of `𝒪` for every `b ∈ 𝒪̃`. -/
def conductor : Ideal (Otilde 𝒪 K) where
  carrier := {a | ∀ b : Otilde 𝒪 K,
    a * b ∈ (algebraMap 𝒪 (Otilde 𝒪 K)).range}
  add_mem' {a a'} ha ha' := fun b => by
    have := (algebraMap 𝒪 (Otilde 𝒪 K)).range.add_mem (ha b) (ha' b)
    simpa [add_mul] using this
  zero_mem' := fun b => by
    simpa only [zero_mul] using (algebraMap 𝒪 (Otilde 𝒪 K)).range.zero_mem
  smul_mem' c a ha := fun b => by
    have : c * a * b = a * (c * b) := by ring
    simpa [Algebra.smul_def, this] using ha (c * b)

/-- The conductor, viewed as an ideal of `𝒪` (its contraction along `𝒪 → 𝒪̃`).
Since `𝔣 ⊆ 𝒪` this is the honest "`𝒪/𝔣`" appearing in the statement. -/
def conductorContracted : Ideal 𝒪 :=
  (conductor 𝒪 K).comap (algebraMap 𝒪 (Otilde 𝒪 K))

/-- The injective ring hom `𝒪/𝔣 ↪ 𝒪̃/𝔣` induced by `𝒪 → 𝒪̃` (kernel is the contraction of `𝔣`). -/
noncomputable def quotInclusion :
    (𝒪 ⧸ conductorContracted 𝒪 K) →+* ((Otilde 𝒪 K) ⧸ conductor 𝒪 K) :=
  Ideal.quotientMap (conductor 𝒪 K) (algebraMap 𝒪 (Otilde 𝒪 K)) le_rfl

/-- Right-hand side `(𝒪̃/𝔣)* / (𝒪/𝔣)*`: the unit group of `𝒪̃/𝔣` modulo the image of the
unit group of `𝒪/𝔣` (regarded as a subgroup of `(𝒪̃/𝔣)*` via `quotInclusion`). -/
abbrev RHS : Type _ :=
  ((Otilde 𝒪 K) ⧸ conductor 𝒪 K)ˣ ⧸
    (Units.map (quotInclusion 𝒪 K).toMonoidHom).range

/-- `CommGroup` structure on the right-hand side (instance synthesis needs the explicit `G`). -/
noncomputable instance : CommGroup (RHS 𝒪 K) :=
  QuotientGroup.Quotient.commGroup (G := ((Otilde 𝒪 K) ⧸ conductor 𝒪 K)ˣ) _

/-- The localization `𝒪̃_p` of `𝒪̃` at the image `𝒪 ∖ p` of `p.primeCompl`; equivalently the
integral closure of `𝒪_p = Localization.AtPrime p` in `K`. -/
abbrev OtildeLoc (p : Ideal 𝒪) [p.IsPrime] : Type _ :=
  Localization (p.primeCompl.map (algebraMap 𝒪 (Otilde 𝒪 K)))

/-- Canonical ring map `𝒪_p = Localization.AtPrime p → 𝒪̃_p` induced by `𝒪 → 𝒪̃`. -/
noncomputable def locMap (p : Ideal 𝒪) [p.IsPrime] :
    Localization.AtPrime p →+* OtildeLoc 𝒪 K p :=
  IsLocalization.map (OtildeLoc 𝒪 K p) (algebraMap 𝒪 (Otilde 𝒪 K))
    (Submonoid.le_comap_map p.primeCompl)

/-- Local factor `𝒪̃_p* / 𝒪_p*`: the unit group of `𝒪̃_p` modulo the image of the unit group of
`𝒪_p = Localization.AtPrime p`, via the canonical map `locMap`. -/
abbrev localFactor (p : Ideal 𝒪) [p.IsPrime] : Type _ :=
  (OtildeLoc 𝒪 K p)ˣ ⧸ (Units.map (locMap 𝒪 K p).toMonoidHom).range

/-- `CommGroup` structure on each local factor (instance synthesis needs the explicit `G`). -/
noncomputable instance (p : Ideal 𝒪) [p.IsPrime] : CommGroup (localFactor 𝒪 K p) :=
  QuotientGroup.Quotient.commGroup (G := (OtildeLoc 𝒪 K p)ˣ) _

/-- The family of local factors `𝒪̃_p* / 𝒪_p*` indexed by the nonzero primes of `𝒪`,
made into a family of additive abelian groups (the summands of the direct sum). -/
abbrev localFactorFamily (q : {p : Ideal 𝒪 // p ≠ ⊥ ∧ p.IsPrime}) : Type _ :=
  haveI : q.1.IsPrime := q.2.2
  Additive (localFactor 𝒪 K q.1)



theorem conductor_le_range :
    (conductor 𝒪 K : Set (Otilde 𝒪 K)) ⊆ (algebraMap 𝒪 (Otilde 𝒪 K)).range := by
  intro x hx
  simpa only [mul_one] using hx 1

theorem conductor_eq_top_iff_surjective :
    conductor 𝒪 K = ⊤ ↔ Function.Surjective (algebraMap 𝒪 (Otilde 𝒪 K)) := by
  constructor
  · intro h x
    apply conductor_le_range 𝒪 K
    rw [h]
    trivial
  · intro h
    apply (Ideal.eq_top_iff_one _).mpr
    intro b
    simpa only [one_mul] using h b


section

variable [Module.Finite 𝒪 (Otilde 𝒪 K)]

noncomputable def finiteGenerators : Fin (Module.Finite.exists_fin (R := 𝒪) (M := Otilde 𝒪 K)).choose → Otilde 𝒪 K :=
  (Module.Finite.exists_fin (R := 𝒪) (M := Otilde 𝒪 K)).choose_spec.choose

lemma finiteGenerators_span :
    Submodule.span 𝒪 (Set.range (finiteGenerators 𝒪 K)) = ⊤ :=
  (Module.Finite.exists_fin (R := 𝒪) (M := Otilde 𝒪 K)).choose_spec.choose_spec

noncomputable def generatorDenom (i : Fin (Module.Finite.exists_fin (R := 𝒪) (M := Otilde 𝒪 K)).choose) :
    nonZeroDivisors 𝒪 :=
  (IsLocalization.exists_mk'_eq (nonZeroDivisors 𝒪) (finiteGenerators 𝒪 K i).1).choose_spec.choose

noncomputable def commonDenom : 𝒪 :=
  ∏ i, (generatorDenom 𝒪 K i : 𝒪)

lemma commonDenom_ne_zero : commonDenom 𝒪 K ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact nonZeroDivisors.ne_zero (generatorDenom 𝒪 K i).2

lemma commonDenom_smul_generator_mem_range
    (i : Fin (Module.Finite.exists_fin (R := 𝒪) (M := Otilde 𝒪 K)).choose) :
    commonDenom 𝒪 K • finiteGenerators 𝒪 K i ∈
      (Algebra.linearMap 𝒪 (Otilde 𝒪 K)).range := by
  let d := generatorDenom 𝒪 K i
  let a : 𝒪 := (IsLocalization.exists_mk'_eq (nonZeroDivisors 𝒪)
    (finiteGenerators 𝒪 K i).1).choose
  have hi : IsLocalization.mk' K a d = (finiteGenerators 𝒪 K i).1 :=
    (IsLocalization.exists_mk'_eq (nonZeroDivisors 𝒪)
      (finiteGenerators 𝒪 K i).1).choose_spec.choose_spec
  have heq : (algebraMap 𝒪 K) a = (finiteGenerators 𝒪 K i).1 * algebraMap 𝒪 K d := by
    rw [← hi]
    exact (IsLocalization.mk'_spec K a d).symm
  have hdvd : (d : 𝒪) ∣ commonDenom 𝒪 K := by
    unfold commonDenom
    exact Finset.dvd_prod_of_mem (fun j : Fin _ => (generatorDenom 𝒪 K j : 𝒪)) (Finset.mem_univ i)
  obtain ⟨e, he⟩ := hdvd
  refine ⟨e * a, Subtype.ext ?_⟩
  simp only [Algebra.linearMap_apply, Algebra.smul_def]
  change algebraMap 𝒪 K (e * a) = algebraMap 𝒪 K (commonDenom 𝒪 K) * (finiteGenerators 𝒪 K i).1
  rw [map_mul, he, map_mul, heq]
  ring

lemma commonDenom_smul_mem_range (b : Otilde 𝒪 K) :
    commonDenom 𝒪 K • b ∈ (Algebra.linearMap 𝒪 (Otilde 𝒪 K)).range := by
  let N : Submodule 𝒪 (Otilde 𝒪 K) :=
    { carrier := {b | commonDenom 𝒪 K • b ∈ (Algebra.linearMap 𝒪 (Otilde 𝒪 K)).range}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        change commonDenom 𝒪 K • (x + y) ∈ (Algebra.linearMap 𝒪 (Otilde 𝒪 K)).range
        rw [smul_add]
        exact Submodule.add_mem _ hx hy
      smul_mem' := fun r b hb => by
        change commonDenom 𝒪 K • (r • b) ∈ (Algebra.linearMap 𝒪 (Otilde 𝒪 K)).range
        rw [smul_smul, mul_comm, ← smul_smul]
        exact Submodule.smul_mem _ r hb }
  have hgen : Set.range (finiteGenerators 𝒪 K) ⊆ N := by
    rw [Set.range_subset_iff]
    exact commonDenom_smul_generator_mem_range 𝒪 K
  have htop : N = ⊤ := by
    apply top_unique
    rw [← finiteGenerators_span 𝒪 K]
    exact Submodule.span_le.mpr hgen
  have : b ∈ N := by rw [htop]; trivial
  exact this

theorem exists_nonzero_mem_conductor :
    ∃ x : Otilde 𝒪 K, x ≠ 0 ∧ x ∈ conductor 𝒪 K := by
  let x : Otilde 𝒪 K := algebraMap 𝒪 (Otilde 𝒪 K) (commonDenom 𝒪 K)
  refine ⟨x, ?_, ?_⟩
  · rw [map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective 𝒪 (Otilde 𝒪 K))]
    exact commonDenom_ne_zero 𝒪 K
  · intro b
    have hb := commonDenom_smul_mem_range 𝒪 K b
    rcases hb with ⟨r, hr⟩
    exact ⟨r, by simpa [x, Algebra.smul_def] using hr⟩

end

lemma primes_over_nonzero_ideal_finite (h_dim_one : ∀ p : Ideal 𝒪, p ≠ ⊥ → p.IsPrime → p.IsMaximal)
    (I : Ideal 𝒪) (hI : I ≠ ⊥) :
    {p : Ideal 𝒪 | p.IsPrime ∧ I ≤ p}.Finite := by
  have hmin := I.finite_minimalPrimes_of_isNoetherianRing 𝒪
  apply hmin.subset
  intro p hp
  letI : p.IsPrime := hp.1
  obtain ⟨q, hqmin, hqp⟩ := Ideal.exists_minimalPrimes_le hp.2
  have hqprime : q.IsPrime := hqmin.1.1
  have hq0 : q ≠ ⊥ := by
    intro hq
    apply hI
    apply le_antisymm
    · simpa [hq] using hqmin.1.2
    · exact bot_le
  have hqmax := h_dim_one q hq0 hqprime
  have : q = p := hqmax.eq_of_le hp.1.ne_top hqp
  simpa [this] using hqmin
lemma conductorContracted_ne_bot [Module.Finite 𝒪 (Otilde 𝒪 K)] :
    conductorContracted 𝒪 K ≠ ⊥ := by
  obtain ⟨x, hx0, hxc⟩ := exists_nonzero_mem_conductor 𝒪 K
  obtain ⟨r, hr⟩ := conductor_le_range 𝒪 K hxc
  intro hbot
  have hrmem : r ∈ conductorContracted 𝒪 K := by
    change algebraMap 𝒪 (Otilde 𝒪 K) r ∈ conductor 𝒪 K
    simpa [hr] using hxc
  rw [hbot] at hrmem
  have hr0 : r = 0 := by simpa using hrmem
  apply hx0
  rw [← hr, hr0, map_zero]

lemma conductor_prime_support_finite [Module.Finite 𝒪 (Otilde 𝒪 K)]
    (h_dim_one : ∀ p : Ideal 𝒪, p ≠ ⊥ → p.IsPrime → p.IsMaximal) :
    {p : Ideal 𝒪 | p.IsPrime ∧
      conductorContracted 𝒪 K ≤ p}.Finite :=
  primes_over_nonzero_ideal_finite (𝒪 := 𝒪) h_dim_one _ (conductorContracted_ne_bot (𝒪 := 𝒪) (K := K))

/-- Multiplying by a conductor element clears the numerator of a fraction in the
normalization.  Consequently localization is unchanged away from the conductor. -/
lemma locMap_bijective_of_not_le_conductor
    (p : Ideal 𝒪) [p.IsPrime] (hp : ¬ conductorContracted 𝒪 K ≤ p) :
    Function.Bijective (locMap 𝒪 K p) := by
  obtain ⟨r, hrf, hrp⟩ := SetLike.not_le_iff_exists.mp hp
  have har : algebraMap 𝒪 (Otilde 𝒪 K) r ∈ conductor 𝒪 K := hrf
  constructor
  · intro x y hxy
    rcases IsLocalization.exists_mk'_eq p.primeCompl x with ⟨a, s, rfl⟩
    rcases IsLocalization.exists_mk'_eq p.primeCompl y with ⟨b, t, rfl⟩
    rw [locMap, IsLocalization.map_mk', IsLocalization.map_mk'] at hxy
    apply IsLocalization.mk'_eq_iff_eq.mpr
    congr 1
    apply (FaithfulSMul.algebraMap_injective 𝒪 (Otilde 𝒪 K))
    rw [map_mul, map_mul]
    apply IsLocalization.injective (OtildeLoc 𝒪 K p)
      (map_le_nonZeroDivisors_of_injective _
        (FaithfulSMul.algebraMap_injective 𝒪 (Otilde 𝒪 K))
        p.primeCompl_le_nonZeroDivisors)
    exact (IsLocalization.mk'_eq_iff_eq.mp hxy)
  · intro y
    rcases IsLocalization.exists_mk'_eq
      (p.primeCompl.map (algebraMap 𝒪 (Otilde 𝒪 K))) y with ⟨b, t, rfl⟩
    obtain ⟨s, hs, hst⟩ := t.2
    obtain ⟨c, hc⟩ := har b
    let u : p.primeCompl := ⟨r * s, p.primeCompl.mul_mem hrp hs⟩
    refine ⟨IsLocalization.mk' (Localization.AtPrime p) c u, ?_⟩
    rw [locMap, IsLocalization.map_mk']
    apply IsLocalization.mk'_eq_iff_eq.mpr
    change algebraMap (Otilde 𝒪 K) (OtildeLoc 𝒪 K p)
        ((t : Otilde 𝒪 K) * algebraMap 𝒪 (Otilde 𝒪 K) c) =
      algebraMap (Otilde 𝒪 K) (OtildeLoc 𝒪 K p)
        (algebraMap 𝒪 (Otilde 𝒪 K) (r * s) * b)
    apply congrArg (algebraMap (Otilde 𝒪 K) (OtildeLoc 𝒪 K p))
    rw [← hst, map_mul, hc]
    ring

/-- A local unit quotient is trivial at every prime not containing the conductor. -/
lemma localFactor_subsingleton_of_not_le_conductor
    (p : Ideal 𝒪) [p.IsPrime] (hp : ¬ conductorContracted 𝒪 K ≤ p) :
    Subsingleton (localFactor 𝒪 K p) := by
  rw [QuotientGroup.subsingleton_iff, Subgroup.eq_top_iff']
  intro u
  let e := RingEquiv.ofBijective (locMap 𝒪 K p)
    (locMap_bijective_of_not_le_conductor 𝒪 K p hp)
  refine ⟨Units.map e.symm.toMonoidHom u, ?_⟩
  exact Units.ext (e.apply_symm_apply u)


/-- Only finitely many summands in the local direct sum can be nontrivial. -/
lemma nontrivial_localFactors_finite [Module.Finite 𝒪 (Otilde 𝒪 K)]
    (h_dim_one : ∀ p : Ideal 𝒪, p ≠ ⊥ → p.IsPrime → p.IsMaximal) :
    {q : {p : Ideal 𝒪 // p ≠ ⊥ ∧ p.IsPrime} |
      ¬ Subsingleton (localFactorFamily 𝒪 K q)}.Finite := by
  let bad : Set (Ideal 𝒪) := {p | p.IsPrime ∧ conductorContracted 𝒪 K ≤ p}
  have hbad : bad.Finite := conductor_prime_support_finite 𝒪 K h_dim_one
  apply (hbad.preimage (fun q₁ q₂ _ _ h => Subtype.ext h)).subset
  intro q hq
  simp only [Set.mem_preimage, bad, Set.mem_setOf_eq]
  refine ⟨q.2.2, ?_⟩
  by_contra hn
  haveI : q.1.IsPrime := q.2.2
  exact hq (localFactor_subsingleton_of_not_le_conductor 𝒪 K q.1 hn)

/-- A direct sum whose nontrivial factors lie in a finite set is the product over that set. -/
private noncomputable def directSumEquivFiniteSupport
    {ι : Type*} (G : ι → Type*) [∀ i, AddCommGroup (G i)]
    (S : Set ι) (hS : S.Finite) (htriv : ∀ i ∉ S, Subsingleton (G i)) :
    (⨁ i, G i) ≃+ ((i : S) → G i) := by
  let f : (⨁ i, G i) →+ ((i : S) → G i) :=
    { toFun := fun x j => x j.1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  apply AddEquiv.ofBijective f
  constructor
  · intro x y hxy
    apply DirectSum.ext
    intro i
    by_cases hi : i ∈ S
    · have := congr_fun hxy ⟨i, hi⟩
      change x i = y i
      exact this
    · letI := htriv i hi
      exact Subsingleton.elim _ _
  · intro y
    classical
    letI : Fintype S := hS.fintype
    refine ⟨∑ i : S, DirectSum.of (fun i => G i) i.1 (y i), ?_⟩
    ext i
    change (∑ c, (DirectSum.of (fun i => G i) c.1 (y c))) i.1 = y i
    rw [DirectSum.sum_apply]
    change (∑ c, (DirectSum.of (fun i => G i) c.1 (y c)) i.1) = y i
    rw [Finset.sum_eq_single i]
    · rw [DirectSum.of_apply]
      simp
    · intro b _ hbi
      rw [DirectSum.of_apply]
      simp [show (b : ι) ≠ i from fun e => hbi (Subtype.ext e)]
    · simp

/-- Units of a dependent product are the product of the unit groups. -/
private noncomputable def unitsPiEquiv {ι : Type*} (R : ι → Type*)
    [∀ i, CommMonoid (R i)] :
    ((i : ι) → R i)ˣ ≃* ((i : ι) → (R i)ˣ) where
  toFun u i := Units.map (Pi.evalMonoidHom R i) u
  invFun u :=
    { val := fun i => u i
      inv := fun i => (u i).inv
      val_inv := funext fun i => (u i).val_inv
      inv_val := funext fun i => (u i).inv_val }
  left_inv _ := Units.ext rfl
  right_inv _ := funext fun _ => Units.ext rfl
  map_mul' _ _ := rfl

/- Reused proof work from `.workspace/tmp/NT0334QuotTransport.lean`. -/
/-- A multiplicative equivalence transports an arbitrary commutative group quotient. -/
private noncomputable def quotientCongrOfEquiv
    {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) (N : Subgroup G) :
    G ⧸ N ≃* H ⧸ N.map e.toMonoidHom := by
  let φ : G →* H ⧸ N.map e.toMonoidHom :=
    (QuotientGroup.mk' (N.map e.toMonoidHom)).comp e.toMonoidHom
  exact QuotientGroup.liftEquiv (φ := φ) N
    (QuotientGroup.mk'_surjective _ |>.comp e.surjective) (by
      ext x
      change x ∈ N ↔ (e x : H ⧸ N.map e.toMonoidHom) = 1
      rw [QuotientGroup.eq_one_iff]
      constructor
      · intro hx
        exact ⟨x, hx, rfl⟩
      · rintro ⟨y, hy, hxy⟩
        exact (e.injective hxy).symm ▸ hy)

/-- Quotients of finite products by componentwise subgroups are products of quotients. -/
private noncomputable def quotientPiEquiv
    {ι : Type*} [Fintype ι]
    (G : ι → Type*) [∀ i, CommGroup (G i)]
    (N : ∀ i, Subgroup (G i)) :
    ((i : ι) → G i) ⧸ (Subgroup.pi Set.univ N) ≃*
      ((i : ι) → G i ⧸ N i) := by
  let φ : ((i : ι) → G i) →* ((i : ι) → G i ⧸ N i) :=
    { toFun := fun x i => (x i : G i ⧸ N i)
      map_one' := funext fun _ => rfl
      map_mul' := fun _ _ => rfl }
  exact QuotientGroup.liftEquiv (φ := φ) (Subgroup.pi Set.univ N)
    (by
      intro y
      refine ⟨fun i => Quotient.out (y i), ?_⟩
      ext i
      change ((Quotient.out (y i) : G i) : G i ⧸ N i) = y i
      exact Quotient.out_eq' _) (by
      ext x
      simp only [Subgroup.mem_pi, Set.mem_univ, forall_const, MonoidHom.mem_ker]
      change (∀ i, x i ∈ N i) ↔ (fun i => (x i : G i ⧸ N i)) = 1
      constructor
      · intro hx
        ext i
        exact (QuotientGroup.eq_one_iff _).mpr (hx i)
      · intro hx i
        exact (QuotientGroup.eq_one_iff _).mp (congr_fun hx i))

/- Reused proof work from `.workspace/tmp/NT0334Artinian.lean`. -/
/-- Quotienting a one-dimensional noetherian domain by a nonzero ideal gives an
Artinian ring. -/
private lemma quotient_artinian_of_dim_one {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (I : Ideal R) (hI : I ≠ ⊥)
    (hdim : ∀ p : Ideal R, p ≠ ⊥ → p.IsPrime → p.IsMaximal) :
    IsArtinianRing (R ⧸ I) := by
  letI : IsNoetherianRing (R ⧸ I) :=
    isNoetherianRing_of_surjective R (R ⧸ I) (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective
  letI : Ring.KrullDimLE 0 (R ⧸ I) := Ring.KrullDimLE.mk₀ fun J hJ => by
    have hp : (J.comap (Ideal.Quotient.mk I)).IsPrime := hJ.comap _
    have hne : J.comap (Ideal.Quotient.mk I) ≠ ⊥ := by
      intro e
      apply hI
      apply le_antisymm
      · intro x hx
        have hx' : x ∈ J.comap (Ideal.Quotient.mk I) := by
          change Ideal.Quotient.mk I x ∈ J
          simpa [Ideal.Quotient.eq_zero_iff_mem.mpr hx] using J.zero_mem
        simpa [e] using hx'
      · exact bot_le
    have hm := hdim _ hne hp
    rw [← Ideal.map_comap_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective J]
    exact hm.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (Ideal.ker_le_comap _)
  exact IsNoetherianRing.isArtinianRing_of_krullDimLE_zero

/- Reused proof work from `.workspace/tmp/NT0334SemilocalUnits.lean`. -/
/-- Units lift modulo every ideal contained in the Jacobson radical.  This is the
semilocal replacement for the familiar local-ring unit-lifting lemma. -/
private lemma unitsMap_surjective_of_le_jacobson
    {R : Type*} [CommRing R] (I : Ideal R)
    (hI : I ≤ Ideal.jacobson (⊥ : Ideal R)) :
    Function.Surjective (Units.map (Ideal.Quotient.mk I).toMonoidHom) := by
  intro u
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective u.1
  obtain ⟨rinv, hrinv⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : R ⧸ I)
  have hprod : r * rinv - 1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hr, hrinv]
    exact sub_eq_zero.mpr u.val_inv
  obtain ⟨s, hs⟩ := Ideal.exists_mul_sub_mem_of_sub_one_mem_jacobson (r * rinv)
    (hI hprod)
  have hsr : IsUnit r := by
    rw [isUnit_iff_exists_inv']
    exact ⟨s * rinv, by
      simpa [mul_comm, mul_left_comm, mul_assoc] using sub_eq_zero.mp hs⟩
  refine ⟨hsr.unit, Units.ext ?_⟩
  exact hr




/-- If an ideal of the target lies in the range of an injective ring map, then
units which become one modulo that ideal already come from source units. -/
private lemma units_ker_quotient_le_range_of_ideal_le_range
    {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Injective f) (I : Ideal B)
    (hI : (I : Set B) ⊆ f.range) :
    (Units.map (Ideal.Quotient.mk I).toMonoidHom).ker ≤
      (Units.map f.toMonoidHom).range := by
  intro u hu
  have huv : Ideal.Quotient.mk I (u : B) = 1 := congrArg Units.val hu
  have humem : (u : B) - 1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, huv, sub_self]
  obtain ⟨a, ha⟩ := hI humem
  have huiv : Ideal.Quotient.mk I (↑u⁻¹ : B) = 1 := by
    have h := congrArg Units.val (congrArg Inv.inv hu)
    simpa using h
  have huimem : (↑u⁻¹ : B) - 1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, huiv, sub_self]
  obtain ⟨b, hb⟩ := hI huimem
  let v : Aˣ :=
    { val := a + 1
      inv := b + 1
      val_inv := hf (by
        rw [map_mul, map_one, map_add, map_add, ha, hb, map_one]
        change ((u : B) - 1 + 1) * ((↑u⁻¹ : B) - 1 + 1) = 1
        simp)
      inv_val := hf (by
        rw [map_mul, map_one, map_add, map_add, hb, ha, map_one]
        change ((↑u⁻¹ : B) - 1 + 1) * ((u : B) - 1 + 1) = 1
        simp) }
  refine ⟨v, Units.ext ?_⟩
  change f (a + 1) = (u : B)
  rw [map_add, map_one, ha]
  simp

/-! The following group lemma is the compatibility step used when reducing a local
unit quotient modulo the localized conductor.  It records precisely that a
surjective quotient square induces the same cokernel once the kernel on the
right already comes from the left. -/
private noncomputable def quotientRangeEquivOfSurjectiveSquare
    {G H G' H' : Type*} [CommGroup G] [CommGroup H]
    [CommGroup G'] [CommGroup H']
    (f : G →* H) (f' : G' →* H') (qG : G →* G') (qH : H →* H')
    (hqG : Function.Surjective qG) (hqH : Function.Surjective qH)
    (hsquare : qH.comp f = f'.comp qG)
    (hker : qH.ker ≤ f.range) :
    H ⧸ f.range ≃* H' ⧸ f'.range := by
  let φ : H →* H' ⧸ f'.range := (QuotientGroup.mk' f'.range).comp qH
  apply QuotientGroup.liftEquiv (φ := φ) f.range
  · exact (QuotientGroup.mk'_surjective _).comp hqH
  · ext h
    change h ∈ f.range ↔ (qH h : H' ⧸ f'.range) = 1
    rw [QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨qG g, ?_⟩
      exact (DFunLike.congr_fun hsquare g).symm
    · rintro ⟨g', hg'⟩
      obtain ⟨g, rfl⟩ := hqG g'
      have hsq : qH (f g) = f' (qG g) := DFunLike.congr_fun hsquare g
      have heq : qH (h * (f g)⁻¹) = 1 := by
        rw [map_mul, map_inv, hsq, hg', mul_inv_cancel]
      have hmem : h * (f g)⁻¹ ∈ qH.ker := heq
      have hk := hker hmem
      rcases hk with ⟨k, hkf⟩
      refine ⟨k * g, ?_⟩
      rw [map_mul, hkf]
      group

/-- A convenient ring-level form of `quotientRangeEquivOfSurjectiveSquare`.
It compares the quotient of unit groups before and after reducing along a
commutative square of ring maps. -/
private noncomputable def unitQuotientEquivOfSurjectiveSquare
    {A B A' B' : Type*} [CommRing A] [CommRing B]
    [CommRing A'] [CommRing B']
    (f : A →+* B) (f' : A' →+* B') (qA : A →+* A') (qB : B →+* B')
    (hqA : Function.Surjective (Units.map qA.toMonoidHom))
    (hqB : Function.Surjective (Units.map qB.toMonoidHom))
    (hsquare : qB.comp f = f'.comp qA)
    (hker : (Units.map qB.toMonoidHom).ker ≤
      (Units.map f.toMonoidHom).range) :
    Bˣ ⧸ (Units.map f.toMonoidHom).range ≃*
      B'ˣ ⧸ (Units.map f'.toMonoidHom).range := by
  apply quotientRangeEquivOfSurjectiveSquare
    (Units.map f.toMonoidHom) (Units.map f'.toMonoidHom)
    (Units.map qA.toMonoidHom) (Units.map qB.toMonoidHom) hqA hqB
  · ext u
    change qB (f (u : A)) = f' (qA (u : A))
    exact DFunLike.congr_fun hsquare (u : A)
  · exact hker



lemma conductor_eq_map_contracted :
    conductor 𝒪 K = Ideal.map (algebraMap 𝒪 (Otilde 𝒪 K))
      (conductorContracted 𝒪 K) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, ha⟩ := conductor_le_range 𝒪 K hx
    have ham : a ∈ conductorContracted 𝒪 K := by
      change algebraMap 𝒪 (Otilde 𝒪 K) a ∈ conductor 𝒪 K
      rw [ha]
      exact hx
    rw [← ha]
    exact Ideal.mem_map_of_mem _ ham
  · exact Ideal.map_comap_le

private abbrev localConductorBase (p : Ideal 𝒪) [p.IsPrime] :
    Ideal (Localization.AtPrime p) :=
  Ideal.map (algebraMap 𝒪 (Localization.AtPrime p)) (conductorContracted 𝒪 K)

private abbrev localConductorNormalization (p : Ideal 𝒪) [p.IsPrime] :
    Ideal (OtildeLoc 𝒪 K p) :=
  Ideal.map (algebraMap (Otilde 𝒪 K) (OtildeLoc 𝒪 K p)) (conductor 𝒪 K)

private lemma localConductor_map_eq (p : Ideal 𝒪) [p.IsPrime] :
    Ideal.map (locMap 𝒪 K p) (localConductorBase 𝒪 K p) =
      localConductorNormalization 𝒪 K p := by
  rw [localConductorBase, localConductorNormalization, Ideal.map_map,
    conductor_eq_map_contracted 𝒪 K, Ideal.map_map]
  congr 1
  ext a
  exact IsLocalization.map_eq
    (Submonoid.le_comap_map p.primeCompl) a

private noncomputable def localQuotientMap (p : Ideal 𝒪) [p.IsPrime] :
    (Localization.AtPrime p ⧸ localConductorBase 𝒪 K p) →+*
      (OtildeLoc 𝒪 K p ⧸ localConductorNormalization 𝒪 K p) :=
  Ideal.quotientMap (localConductorNormalization 𝒪 K p) (locMap 𝒪 K p)
    (Ideal.map_le_iff_le_comap.mp (localConductor_map_eq 𝒪 K p).le)

private lemma localConductorBase_le_maximal
    (p : Ideal 𝒪) [p.IsPrime]
    (hp : conductorContracted 𝒪 K ≤ p) :
    localConductorBase 𝒪 K p ≤
      IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
  rw [localConductorBase, ← Localization.AtPrime.map_eq_maximalIdeal]
  exact Ideal.map_mono hp

private lemma localBase_units_surjective
    (p : Ideal 𝒪) [p.IsPrime]
    (hp : conductorContracted 𝒪 K ≤ p) :
    Function.Surjective
      (Units.map (Ideal.Quotient.mk (localConductorBase 𝒪 K p)).toMonoidHom) := by
  apply unitsMap_surjective_of_le_jacobson
  rw [IsLocalRing.jacobson_eq_maximalIdeal (R := Localization.AtPrime p)]
  · exact localConductorBase_le_maximal 𝒪 K p hp
  · exact bot_ne_top


private lemma locMap_isIntegral (p : Ideal 𝒪) [p.IsPrime] :
    (locMap 𝒪 K p).IsIntegral := by
  exact isIntegral_localization'
    (IsIntegralClosure.isIntegral 𝒪 K) p.primeCompl

private lemma localConductorNormalization_le_jacobson
    (p : Ideal 𝒪) [p.IsPrime]
    (hp : conductorContracted 𝒪 K ≤ p) :
    localConductorNormalization 𝒪 K p ≤
      Ideal.jacobson (⊥ : Ideal (OtildeLoc 𝒪 K p)) := by
  rw [Ideal.jacobson, le_sInf_iff]
  intro M hM
  rcases hM with ⟨_, hMmax⟩
  letI : M.IsMaximal := hMmax
  have hcomap : (M.comap (locMap 𝒪 K p)).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal'
      (locMap 𝒪 K p) (locMap_isIntegral 𝒪 K p) M
  have hcomap_eq : M.comap (locMap 𝒪 K p) =
      IsLocalRing.maximalIdeal (Localization.AtPrime p) :=
    IsLocalRing.eq_maximalIdeal hcomap
  rw [← localConductor_map_eq 𝒪 K p, Ideal.map_le_iff_le_comap,
    hcomap_eq]
  exact localConductorBase_le_maximal 𝒪 K p hp


private lemma localConductorNormalization_le_locMap_range
    (p : Ideal 𝒪) [p.IsPrime] :
    (localConductorNormalization 𝒪 K p : Set (OtildeLoc 𝒪 K p)) ⊆
      (locMap 𝒪 K p).range := by
  intro z hz
  obtain ⟨xt, hzt⟩ :=
    (IsLocalization.mem_map_algebraMap_iff
      (p.primeCompl.map (algebraMap 𝒪 (Otilde 𝒪 K)))
      (OtildeLoc 𝒪 K p)).mp hz
  let x : Otilde 𝒪 K := xt.1.1
  let t : p.primeCompl.map (algebraMap 𝒪 (Otilde 𝒪 K)) := xt.2
  have hx : x ∈ conductor 𝒪 K := xt.1.2
  have hzt' : z * algebraMap _ _ (t : Otilde 𝒪 K) = algebraMap _ _ x := hzt
  obtain ⟨r, hr⟩ := conductor_le_range 𝒪 K hx
  obtain ⟨s, hs, hst⟩ := t.2
  let s' : p.primeCompl := ⟨s, hs⟩
  refine ⟨IsLocalization.mk' (Localization.AtPrime p) r s', ?_⟩
  rw [locMap, IsLocalization.map_mk']
  apply (IsLocalization.map_units (OtildeLoc 𝒪 K p) t).mul_right_cancel
  rw [hzt']
  have hden : algebraMap (Otilde 𝒪 K) (OtildeLoc 𝒪 K p)
      (algebraMap 𝒪 (Otilde 𝒪 K) s) =
      algebraMap (Otilde 𝒪 K) (OtildeLoc 𝒪 K p) (t : Otilde 𝒪 K) := by
    rw [hst]
  rw [← hden]
  rw [IsLocalization.mk'_spec]
  simpa [hr]

private lemma localQuotient_kernel_le_range
    (p : Ideal 𝒪) [p.IsPrime] :
    (Units.map (Ideal.Quotient.mk
      (localConductorNormalization 𝒪 K p)).toMonoidHom).ker ≤
      (Units.map (locMap 𝒪 K p).toMonoidHom).range :=
  units_ker_quotient_le_range_of_ideal_le_range
    (locMap 𝒪 K p)
    (IsLocalization.map_injective_of_injective p.primeCompl
      (Localization.AtPrime p) (OtildeLoc 𝒪 K p)
      (FaithfulSMul.algebraMap_injective 𝒪 (Otilde 𝒪 K)))
    (localConductorNormalization 𝒪 K p)
    (localConductorNormalization_le_locMap_range 𝒪 K p)

private lemma localNormalization_units_surjective
    (p : Ideal 𝒪) [p.IsPrime]
    (hp : conductorContracted 𝒪 K ≤ p) :
    Function.Surjective
      (Units.map (Ideal.Quotient.mk
        (localConductorNormalization 𝒪 K p)).toMonoidHom) := by
  exact unitsMap_surjective_of_le_jacobson _
    (localConductorNormalization_le_jacobson 𝒪 K p hp)


private abbrev localConductorQuotient (p : Ideal 𝒪) [p.IsPrime] :=
  (OtildeLoc 𝒪 K p ⧸ localConductorNormalization 𝒪 K p)ˣ ⧸
    (Units.map (localQuotientMap 𝒪 K p).toMonoidHom).range

private noncomputable instance (p : Ideal 𝒪) [p.IsPrime] :
    CommGroup (localConductorQuotient 𝒪 K p) :=
  QuotientGroup.Quotient.commGroup
    (G := (OtildeLoc 𝒪 K p ⧸ localConductorNormalization 𝒪 K p)ˣ) _

/-- Reduction modulo the localized conductor does not change the local unit
cokernel at a prime containing the conductor. -/
private noncomputable def localFactorEquivConductorQuotient
    (p : Ideal 𝒪) [p.IsPrime]
    (hp : conductorContracted 𝒪 K ≤ p) :
    localFactor 𝒪 K p ≃* localConductorQuotient 𝒪 K p := by
  apply unitQuotientEquivOfSurjectiveSquare
    (locMap 𝒪 K p) (localQuotientMap 𝒪 K p)
    (Ideal.Quotient.mk (localConductorBase 𝒪 K p))
    (Ideal.Quotient.mk (localConductorNormalization 𝒪 K p))
    (localBase_units_surjective 𝒪 K p hp)
    (localNormalization_units_surjective 𝒪 K p hp)
  · ext a
    change Ideal.Quotient.mk (localConductorNormalization 𝒪 K p)
        (locMap 𝒪 K p a) =
      localQuotientMap 𝒪 K p
        (Ideal.Quotient.mk (localConductorBase 𝒪 K p) a)
    exact Ideal.quotientMap_mk.symm
  · exact localQuotient_kernel_le_range 𝒪 K p


/-- The canonical finite local decomposition of a nonzero quotient of a one-dimensional
Noetherian domain.  Its factors are the localizations at all maximal ideals of `R/I`. -/
noncomputable def quotientEquivPiLocalization
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (I : Ideal R) (hI : I ≠ ⊥)
    (hdim : ∀ p : Ideal R, p ≠ ⊥ → p.IsPrime → p.IsMaximal) :
    (R ⧸ I) ≃+* (∀ m : MaximalSpectrum (R ⧸ I), Localization.AtPrime m.asIdeal) := by
  letI : IsArtinianRing (R ⧸ I) := quotient_artinian_of_dim_one I hI hdim
  exact MaximalSpectrum.toPiLocalizationEquiv (R ⧸ I)

/-- The CRT equivalence is the canonical localization map in every component. -/
@[simp] lemma quotientEquivPiLocalization_apply
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (I : Ideal R) (hI : I ≠ ⊥)
    (hdim : ∀ p : Ideal R, p ≠ ⊥ → p.IsPrime → p.IsMaximal)
    (x : R ⧸ I) (m : MaximalSpectrum (R ⧸ I)) :
    quotientEquivPiLocalization I hI hdim x m =
      algebraMap (R ⧸ I) (Localization.AtPrime m.asIdeal) x := by
  letI : IsArtinianRing (R ⧸ I) := quotient_artinian_of_dim_one I hI hdim
  rfl

/-- Compatibility with the original quotient map `R → R/I`. -/
@[simp] lemma quotientEquivPiLocalization_mk
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (I : Ideal R) (hI : I ≠ ⊥)
    (hdim : ∀ p : Ideal R, p ≠ ⊥ → p.IsPrime → p.IsMaximal)
    (r : R) (m : MaximalSpectrum (R ⧸ I)) :
    quotientEquivPiLocalization I hI hdim (Ideal.Quotient.mk I r) m =
      algebraMap (R ⧸ I) (Localization.AtPrime m.asIdeal) (Ideal.Quotient.mk I r) := by
  exact quotientEquivPiLocalization_apply I hI hdim _ _

/-- The maximal spectrum indexing the local CRT decomposition is finite. -/
noncomputable def quotientMaximalSpectrumFintype
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (I : Ideal R) (hI : I ≠ ⊥)
    (hdim : ∀ p : Ideal R, p ≠ ⊥ → p.IsPrime → p.IsMaximal) :
    Fintype (MaximalSpectrum (R ⧸ I)) := by
  letI : IsArtinianRing (R ⧸ I) := quotient_artinian_of_dim_one I hI hdim
  exact Fintype.ofFinite _

/-- The primary component belonging to `m`, pulled back from the kernel of localization
of `R/I` at `m`. -/
noncomputable def primaryComponent
    {R : Type*} [CommRing R] (I : Ideal R) (m : MaximalSpectrum (R ⧸ I)) : Ideal R :=
  (RingHom.ker (algebraMap (R ⧸ I) (Localization.AtPrime m.asIdeal))).comap
    (Ideal.Quotient.mk I)

lemma le_primaryComponent
    {R : Type*} [CommRing R] (I : Ideal R) (m : MaximalSpectrum (R ⧸ I)) :
    I ≤ primaryComponent I m := by
  intro r hr
  change algebraMap (R ⧸ I) (Localization.AtPrime m.asIdeal) (Ideal.Quotient.mk I r) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]


lemma primaryComponent_isPrimary
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (I : Ideal R) (hI : I ≠ ⊥)
    (hdim : ∀ p : Ideal R, p ≠ ⊥ → p.IsPrime → p.IsMaximal)
    (m : MaximalSpectrum (R ⧸ I)) :
    (primaryComponent I m).IsPrimary := by
  letI : IsArtinianRing (R ⧸ I) := quotient_artinian_of_dim_one I hI hdim
  have hker : (RingHom.ker (algebraMap (R ⧸ I)
      (Localization.AtPrime m.asIdeal))).IsPrimary := by
    apply Ideal.isPrimary_of_isMaximal_radical
    rw [RingHom.ker_eq_comap_bot, ← Ideal.comap_radical]
    have hrad : (⊥ : Ideal (Localization.AtPrime m.asIdeal)).radical =
        IsLocalRing.maximalIdeal (Localization.AtPrime m.asIdeal) := by
      change nilradical (Localization.AtPrime m.asIdeal) = _
      exact Ring.KrullDimLE.nilradical_eq_maximalIdeal _
    rw [hrad, Localization.AtPrime.comap_maximalIdeal]
    exact m.isMaximal
  exact hker.comap (Ideal.Quotient.mk I)

lemma primaryComponent_radical
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (I : Ideal R) (hI : I ≠ ⊥)
    (hdim : ∀ p : Ideal R, p ≠ ⊥ → p.IsPrime → p.IsMaximal)
    (m : MaximalSpectrum (R ⧸ I)) :
    (primaryComponent I m).radical = m.asIdeal.comap (Ideal.Quotient.mk I) := by
  letI : IsArtinianRing (R ⧸ I) := quotient_artinian_of_dim_one I hI hdim
  unfold primaryComponent
  rw [← Ideal.comap_radical, RingHom.ker_eq_comap_bot, ← Ideal.comap_radical]
  have hrad : (⊥ : Ideal (Localization.AtPrime m.asIdeal)).radical =
      IsLocalRing.maximalIdeal (Localization.AtPrime m.asIdeal) := by
    change nilradical (Localization.AtPrime m.asIdeal) = _
    exact Ring.KrullDimLE.nilradical_eq_maximalIdeal _
  rw [hrad, Localization.AtPrime.comap_maximalIdeal]

lemma iInf_primaryComponent
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (I : Ideal R) (hI : I ≠ ⊥)
    (hdim : ∀ p : Ideal R, p ≠ ⊥ → p.IsPrime → p.IsMaximal) :
    (⨅ m : MaximalSpectrum (R ⧸ I), primaryComponent I m) = I := by
  letI : IsArtinianRing (R ⧸ I) := quotient_artinian_of_dim_one I hI hdim
  apply le_antisymm
  · intro r hr
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply (quotientEquivPiLocalization I hI hdim).injective
    ext m
    change algebraMap (R ⧸ I) (Localization.AtPrime m.asIdeal)
      (Ideal.Quotient.mk I r) = algebraMap (R ⧸ I)
      (Localization.AtPrime m.asIdeal) 0
    rw [map_zero]
    have hm := (show r ∈ primaryComponent I m from (Ideal.mem_iInf.mp hr) m)
    exact hm
  · exact le_iInf fun m => le_primaryComponent I m


lemma primaryComponent_pairwise_isCoprime
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (I : Ideal R) (hI : I ≠ ⊥)
    (hdim : ∀ p : Ideal R, p ≠ ⊥ → p.IsPrime → p.IsMaximal) :
    Pairwise (fun m n : MaximalSpectrum (R ⧸ I) =>
      IsCoprime (primaryComponent I m) (primaryComponent I n)) := by
  intro m n hmn
  rw [Ideal.isCoprime_iff_sup_eq]
  apply (Ideal.radical_eq_top.mp ?_)
  rw [Ideal.radical_sup, primaryComponent_radical I hI hdim,
    primaryComponent_radical I hI hdim]
  have hmax : m.asIdeal ⊔ n.asIdeal = ⊤ :=
    m.isMaximal.coprime_of_ne n.isMaximal (fun h => hmn (MaximalSpectrum.ext h))
  have hmap : Ideal.map (Ideal.Quotient.mk I)
      (m.asIdeal.comap (Ideal.Quotient.mk I) ⊔
        n.asIdeal.comap (Ideal.Quotient.mk I)) = ⊤ := by
    rw [Ideal.map_sup,
      Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
      Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective, hmax]
  have hker : RingHom.ker (Ideal.Quotient.mk I) ≤
      m.asIdeal.comap (Ideal.Quotient.mk I) ⊔
        n.asIdeal.comap (Ideal.Quotient.mk I) :=
    le_trans (Ideal.ker_le_comap (K := m.asIdeal) _) le_sup_left
  have hcomap : Ideal.comap (Ideal.Quotient.mk I)
      (Ideal.map (Ideal.Quotient.mk I)
        (m.asIdeal.comap (Ideal.Quotient.mk I) ⊔
          n.asIdeal.comap (Ideal.Quotient.mk I))) =
      m.asIdeal.comap (Ideal.Quotient.mk I) ⊔
        n.asIdeal.comap (Ideal.Quotient.mk I) := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    exact sup_eq_left.mpr hker
  have hsup : m.asIdeal.comap (Ideal.Quotient.mk I) ⊔
      n.asIdeal.comap (Ideal.Quotient.mk I) = ⊤ := by
    rw [← hcomap, hmap, Ideal.comap_top]
  rw [hsup, Ideal.radical_top]

/-- Explicit primary Chinese remainder decomposition of `R/I`. -/
noncomputable def quotientEquivPrimaryComponents
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (I : Ideal R) (hI : I ≠ ⊥)
    (hdim : ∀ p : Ideal R, p ≠ ⊥ → p.IsPrime → p.IsMaximal) :
    (R ⧸ I) ≃+* (∀ m : MaximalSpectrum (R ⧸ I), R ⧸ primaryComponent I m) := by
  letI : Fintype (MaximalSpectrum (R ⧸ I)) :=
    quotientMaximalSpectrumFintype I hI hdim
  exact (Ideal.quotEquivOfEq (iInf_primaryComponent I hI hdim).symm).trans
    (Ideal.quotientInfRingEquivPiQuotient (primaryComponent I)
      (primaryComponent_pairwise_isCoprime I hI hdim))

@[simp] lemma quotientEquivPrimaryComponents_mk
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (I : Ideal R) (hI : I ≠ ⊥)
    (hdim : ∀ p : Ideal R, p ≠ ⊥ → p.IsPrime → p.IsMaximal)
    (r : R) (m : MaximalSpectrum (R ⧸ I)) :
    quotientEquivPrimaryComponents I hI hdim (Ideal.Quotient.mk I r) m =
      Ideal.Quotient.mk (primaryComponent I m) r := by
  letI : Fintype (MaximalSpectrum (R ⧸ I)) :=
    quotientMaximalSpectrumFintype I hI hdim
  unfold quotientEquivPrimaryComponents
  rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  rfl



private lemma mappedPrimary_pairwise_isCoprime
    [Module.Finite 𝒪 (Otilde 𝒪 K)]
    (h_dim_one : ∀ p : Ideal 𝒪, p ≠ ⊥ → p.IsPrime → p.IsMaximal) :
    Pairwise (fun m n : MaximalSpectrum (𝒪 ⧸ conductorContracted 𝒪 K) =>
      IsCoprime
        (Ideal.map (algebraMap 𝒪 (Otilde 𝒪 K))
          (primaryComponent (conductorContracted 𝒪 K) m))
        (Ideal.map (algebraMap 𝒪 (Otilde 𝒪 K))
          (primaryComponent (conductorContracted 𝒪 K) n))) := by
  intro m n hmn
  rw [Ideal.isCoprime_iff_sup_eq, ← Ideal.map_sup]
  have hcop := primaryComponent_pairwise_isCoprime (conductorContracted 𝒪 K)
    (conductorContracted_ne_bot (𝒪 := 𝒪) (K := K)) h_dim_one hmn
  change IsCoprime (primaryComponent (conductorContracted 𝒪 K) m)
    (primaryComponent (conductorContracted 𝒪 K) n) at hcop
  rw [Ideal.isCoprime_iff_sup_eq] at hcop
  rw [hcop, Ideal.map_top]

private lemma iInf_mappedPrimary_eq_conductor
    [Module.Finite 𝒪 (Otilde 𝒪 K)]
    (h_dim_one : ∀ p : Ideal 𝒪, p ≠ ⊥ → p.IsPrime → p.IsMaximal) :
    (⨅ m : MaximalSpectrum (𝒪 ⧸ conductorContracted 𝒪 K),
      Ideal.map (algebraMap 𝒪 (Otilde 𝒪 K))
        (primaryComponent (conductorContracted 𝒪 K) m)) = conductor 𝒪 K := by
  letI : Fintype (MaximalSpectrum (𝒪 ⧸ conductorContracted 𝒪 K)) :=
    quotientMaximalSpectrumFintype (conductorContracted 𝒪 K)
      (conductorContracted_ne_bot (𝒪 := 𝒪) (K := K)) h_dim_one
  have hbase := primaryComponent_pairwise_isCoprime
    (conductorContracted 𝒪 K)
    (conductorContracted_ne_bot (𝒪 := 𝒪) (K := K)) h_dim_one
  have hmapped := mappedPrimary_pairwise_isCoprime (𝒪 := 𝒪) (K := K) h_dim_one
  rw [← Finset.inf_univ_eq_iInf]
  rw [Finset.inf_eq_iInf]
  rw [← Ideal.prod_eq_iInf_of_pairwise_isCoprime
      (s := Finset.univ) (J := fun m =>
        Ideal.map (algebraMap 𝒪 (Otilde 𝒪 K))
          (primaryComponent (conductorContracted 𝒪 K) m)) (fun _ _ _ _ hne => hmapped hne)]
  change ∏ i, (Ideal.mapHom (algebraMap 𝒪 (Otilde 𝒪 K)))
      (primaryComponent (conductorContracted 𝒪 K) i) = conductor 𝒪 K
  rw [← map_prod (Ideal.mapHom (algebraMap 𝒪 (Otilde 𝒪 K)))
    (fun m => primaryComponent (conductorContracted 𝒪 K) m) Finset.univ]
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime
      (s := Finset.univ) (J := fun m =>
        primaryComponent (conductorContracted 𝒪 K) m) (fun _ _ _ _ hne => hbase hne)]
  rw [← Finset.inf_eq_iInf, Finset.inf_univ_eq_iInf]
  rw [iInf_primaryComponent (conductorContracted 𝒪 K)
      (conductorContracted_ne_bot (𝒪 := 𝒪) (K := K)) h_dim_one]
  exact (conductor_eq_map_contracted 𝒪 K).symm


private noncomputable def quotientMaxToPrime
    (m : MaximalSpectrum (𝒪 ⧸ conductorContracted 𝒪 K)) : Ideal 𝒪 :=
  m.asIdeal.comap (Ideal.Quotient.mk (conductorContracted 𝒪 K))

private lemma quotientMaxToPrime_isMaximal
    (m : MaximalSpectrum (𝒪 ⧸ conductorContracted 𝒪 K)) :
    (quotientMaxToPrime 𝒪 K m).IsMaximal := by
  exact Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective

private lemma quotientMaxToPrime_ne_bot [Module.Finite 𝒪 (Otilde 𝒪 K)]
    (m : MaximalSpectrum (𝒪 ⧸ conductorContracted 𝒪 K)) :
    quotientMaxToPrime 𝒪 K m ≠ ⊥ := by
  intro h
  apply conductorContracted_ne_bot (𝒪 := 𝒪) (K := K)
  apply le_antisymm
  · intro x hx
    have : x ∈ quotientMaxToPrime 𝒪 K m := by
      change Ideal.Quotient.mk (conductorContracted 𝒪 K) x ∈ m.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact m.asIdeal.zero_mem
    simpa [h] using this
  · exact bot_le

private noncomputable def quotientMaxIndex [Module.Finite 𝒪 (Otilde 𝒪 K)]
    (m : MaximalSpectrum (𝒪 ⧸ conductorContracted 𝒪 K)) :
    {p : Ideal 𝒪 // p ≠ ⊥ ∧ p.IsPrime} :=
  ⟨quotientMaxToPrime 𝒪 K m, quotientMaxToPrime_ne_bot 𝒪 K m,
    (quotientMaxToPrime_isMaximal 𝒪 K m).isPrime⟩

private lemma conductorContracted_le_quotientMaxToPrime
    (m : MaximalSpectrum (𝒪 ⧸ conductorContracted 𝒪 K)) :
    conductorContracted 𝒪 K ≤ quotientMaxToPrime 𝒪 K m := by
  intro x hx
  change Ideal.Quotient.mk (conductorContracted 𝒪 K) x ∈ m.asIdeal
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  exact m.asIdeal.zero_mem



private noncomputable def quotient_localization_equiv_primary
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (I p Q : Ideal R) [p.IsPrime] (hp : p.IsMaximal) (hIp : I ≤ p)
    (hQprim : Q.IsPrimary) (hQrad : Q.radical = p)
    (hQ : Q = RingHom.ker ((Ideal.Quotient.mk
      (Ideal.map (algebraMap R (Localization.AtPrime p)) I)).comp
      (algebraMap R (Localization.AtPrime p)))) :
    (R ⧸ Q) ≃+* (Localization.AtPrime p ⧸
      Ideal.map (algebraMap R (Localization.AtPrime p)) I) := by
  let q : R →+* (Localization.AtPrime p ⧸
      Ideal.map (algebraMap R (Localization.AtPrime p)) I) :=
    (Ideal.Quotient.mk (Ideal.map
      (algebraMap R (Localization.AtPrime p)) I)).comp
      (algebraMap R (Localization.AtPrime p))
  have hjac : Q.jacobson = p := by
    have hloc : Q.IsLocal := Ideal.isLocal_of_isMaximal_radical (hQrad ▸ hp)
    rw [← hQrad]
    exact ((hQrad ▸ hp).eq_of_le hloc.out.ne_top
      (Ideal.radical_le_jacobson (I := Q))).symm
  have hsurj : Function.Surjective q := by
    intro z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl z
    have hsnot : (s : R) ∉ Q.jacobson := by
      rw [hjac]
      exact s.2
    have hloc : Q.IsLocal := Ideal.isLocal_of_isMaximal_radical (hQrad ▸ hp)
    obtain ⟨y, hy⟩ := (hloc.mem_jacobson_or_exists_inv (s : R)).resolve_left hsnot
    refine ⟨x * y, ?_⟩
    have hsunit : IsUnit (Ideal.Quotient.mk
        (Ideal.map (algebraMap R (Localization.AtPrime p)) I)
        (algebraMap R (Localization.AtPrime p) (s : R))) :=
      (IsLocalization.map_units (Localization.AtPrime p) s).map
        (Ideal.Quotient.mk (Ideal.map (algebraMap R (Localization.AtPrime p)) I))
    apply hsunit.mul_right_cancel
    change Ideal.Quotient.mk _ (algebraMap R (Localization.AtPrime p) (x * y)) *
        Ideal.Quotient.mk _ (algebraMap R (Localization.AtPrime p) (s : R)) =
        Ideal.Quotient.mk _ (IsLocalization.mk' (Localization.AtPrime p) x s) *
        Ideal.Quotient.mk _ (algebraMap R (Localization.AtPrime p) (s : R))
    rw [← map_mul, ← map_mul]
    change Ideal.Quotient.mk _ (algebraMap R (Localization.AtPrime p) (x * y * s)) =
        Ideal.Quotient.mk _
          (IsLocalization.mk' (Localization.AtPrime p) x s *
            algebraMap R (Localization.AtPrime p) (s : R))
    rw [IsLocalization.mk'_spec]
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    change q (x * y * (s : R) - x) = 0
    rw [← RingHom.mem_ker, ← hQ]
    have : x * y * (s : R) - x = x * (y * (s : R) - 1) := by ring
    rw [this]
    exact Q.mul_mem_left x hy
  exact (Ideal.quotEquivOfEq hQ).trans
    (RingHom.quotientKerEquivOfSurjective hsurj)


private lemma primaryComponent_eq_localConductorBase_kernel
    (m : MaximalSpectrum (𝒪 ⧸ conductorContracted 𝒪 K))
    [hprime : (quotientMaxToPrime 𝒪 K m).IsPrime] :
    primaryComponent (conductorContracted 𝒪 K) m =
      RingHom.ker ((Ideal.Quotient.mk
        (localConductorBase 𝒪 K (quotientMaxToPrime 𝒪 K m))).comp
        (algebraMap 𝒪 (Localization.AtPrime (quotientMaxToPrime 𝒪 K m)))) := by
  let p : Ideal 𝒪 := quotientMaxToPrime 𝒪 K m
  ext x
  change algebraMap (𝒪 ⧸ conductorContracted 𝒪 K)
      (Localization.AtPrime m.asIdeal)
      (Ideal.Quotient.mk (conductorContracted 𝒪 K) x) = 0 ↔
    Ideal.Quotient.mk (Ideal.map (algebraMap 𝒪 (Localization.AtPrime p))
      (conductorContracted 𝒪 K))
      (algebraMap 𝒪 (Localization.AtPrime p) x) = 0
  rw [← IsLocalization.mk'_one (M := m.asIdeal.primeCompl),
    IsLocalization.mk'_eq_zero_iff]
  rw [Ideal.Quotient.eq_zero_iff_mem,
    IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
      (I := conductorContracted 𝒪 K) (t : 𝒪 ⧸ conductorContracted 𝒪 K)
    refine ⟨r, ?_, ?_⟩
    · change r ∉ p
      change Ideal.Quotient.mk (conductorContracted 𝒪 K) r ∉ m.asIdeal
      rw [hr]
      exact t.2
    · rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa [map_mul, hr] using ht
  · rintro ⟨r, hrp, hr⟩
    have hrt : Ideal.Quotient.mk (conductorContracted 𝒪 K) r ∉ m.asIdeal := hrp
    let t : m.asIdeal.primeCompl :=
      ⟨Ideal.Quotient.mk (conductorContracted 𝒪 K) r, hrt⟩
    refine ⟨t, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem] at hr
    simpa [t, map_mul] using hr

private noncomputable def primaryComponentEquivLocalConductorBase
    [Module.Finite 𝒪 (Otilde 𝒪 K)]
    (h_dim_one : ∀ p : Ideal 𝒪, p ≠ ⊥ → p.IsPrime → p.IsMaximal)
    (m : MaximalSpectrum (𝒪 ⧸ conductorContracted 𝒪 K))
    [hprime : (quotientMaxToPrime 𝒪 K m).IsPrime] :
    (𝒪 ⧸ primaryComponent (conductorContracted 𝒪 K) m) ≃+*
      (Localization.AtPrime (quotientMaxToPrime 𝒪 K m) ⧸
        localConductorBase 𝒪 K (quotientMaxToPrime 𝒪 K m)) := by
  let p : Ideal 𝒪 := quotientMaxToPrime 𝒪 K m
  apply quotient_localization_equiv_primary
    (conductorContracted 𝒪 K) p
    (primaryComponent (conductorContracted 𝒪 K) m)
    (quotientMaxToPrime_isMaximal 𝒪 K m)
    (conductorContracted_le_quotientMaxToPrime 𝒪 K m)
    (primaryComponent_isPrimary (conductorContracted 𝒪 K)
      (conductorContracted_ne_bot (𝒪 := 𝒪) (K := K)) h_dim_one m)
    (primaryComponent_radical (conductorContracted 𝒪 K)
      (conductorContracted_ne_bot (𝒪 := 𝒪) (K := K)) h_dim_one m)
    (primaryComponent_eq_localConductorBase_kernel (𝒪 := 𝒪) (K := K) m)


private lemma mappedPrimary_eq_localConductorNormalization_preimage
    [Module.Finite 𝒪 (Otilde 𝒪 K)]
    (h_dim_one : ∀ p : Ideal 𝒪, p ≠ ⊥ → p.IsPrime → p.IsMaximal)
    (m : MaximalSpectrum (𝒪 ⧸ conductorContracted 𝒪 K))
    [hprime : (quotientMaxToPrime 𝒪 K m).IsPrime] :
    Ideal.map (algebraMap 𝒪 (Otilde 𝒪 K))
        (primaryComponent (conductorContracted 𝒪 K) m) =
      RingHom.ker ((Ideal.Quotient.mk
        (localConductorNormalization 𝒪 K (quotientMaxToPrime 𝒪 K m))).comp
        (algebraMap (Otilde 𝒪 K)
          (OtildeLoc 𝒪 K (quotientMaxToPrime 𝒪 K m)))) := by
  let p : Ideal 𝒪 := quotientMaxToPrime 𝒪 K m
  let P : Ideal 𝒪 := primaryComponent (conductorContracted 𝒪 K) m
  let Q : Ideal (Otilde 𝒪 K) := Ideal.map (algebraMap 𝒪 (Otilde 𝒪 K)) P
  have hrad : P.radical = p := primaryComponent_radical
    (conductorContracted 𝒪 K)
    (conductorContracted_ne_bot (𝒪 := 𝒪) (K := K)) h_dim_one m
  have hprim : P.IsPrimary := primaryComponent_isPrimary
    (conductorContracted 𝒪 K)
    (conductorContracted_ne_bot (𝒪 := 𝒪) (K := K)) h_dim_one m
  have hbase : Ideal.map (algebraMap 𝒪 (Localization.AtPrime p)) P =
      localConductorBase 𝒪 K p := by
    have hk := primaryComponent_eq_localConductorBase_kernel
      (𝒪 := 𝒪) (K := K) m
    have hk' : P = Ideal.comap (algebraMap 𝒪 (Localization.AtPrime p))
        (localConductorBase 𝒪 K p) := by
      change primaryComponent (conductorContracted 𝒪 K) m = _
      rw [hk]
      ext x
      exact Ideal.Quotient.eq_zero_iff_mem
    rw [hk', IsLocalization.map_comap p.primeCompl]
  have hlocal : localConductorNormalization 𝒪 K p =
      Ideal.map (algebraMap (Otilde 𝒪 K) (OtildeLoc 𝒪 K p)) Q := by
    rw [← localConductor_map_eq 𝒪 K p, ← hbase]
    change Ideal.map (locMap 𝒪 K p)
        (Ideal.map (algebraMap 𝒪 (Localization.AtPrime p)) P) =
      Ideal.map (algebraMap (Otilde 𝒪 K) (OtildeLoc 𝒪 K p))
        (Ideal.map (algebraMap 𝒪 (Otilde 𝒪 K)) P)
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
    exact IsLocalization.map_comp
      (Q := OtildeLoc 𝒪 K p) (g := algebraMap 𝒪 (Otilde 𝒪 K))
      (Submonoid.le_comap_map p.primeCompl)
  change Q = RingHom.ker ((Ideal.Quotient.mk
    (localConductorNormalization 𝒪 K p)).comp
    (algebraMap (Otilde 𝒪 K) (OtildeLoc 𝒪 K p)))
  rw [hlocal]
  ext x
  change x ∈ Q ↔ Ideal.Quotient.mk _
    (algebraMap (Otilde 𝒪 K) (OtildeLoc 𝒪 K p) x) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem,
    IsLocalization.algebraMap_mem_map_algebraMap_iff
      (p.primeCompl.map (algebraMap 𝒪 (Otilde 𝒪 K)))]
  constructor
  · intro hx
    exact ⟨1, Submonoid.one_mem _, by simpa using hx⟩
  · rintro ⟨s, hs, hsx⟩
    change s ∈ p.primeCompl.map (algebraMap 𝒪 (Otilde 𝒪 K)) at hs
    rcases hs with ⟨r0, hrp, hrs⟩
    let r : 𝒪 := r0
    have hrnot : r ∉ P.radical := by
      rw [hrad]
      exact hrp
    have hrs' : (s : Otilde 𝒪 K) = algebraMap 𝒪 (Otilde 𝒪 K) r := hrs.symm
    have hmx : algebraMap 𝒪 (Otilde 𝒪 K) r * x ∈ Q := by
      rw [← hrs']
      exact hsx
    have hlocalP : P.IsLocal := Ideal.isLocal_of_isMaximal_radical
      (hrad.symm ▸ quotientMaxToPrime_isMaximal 𝒪 K m)
    have hjac : P.jacobson = p := by
      rw [← hrad]
      have hradmax : P.radical.IsMaximal :=
        hrad.symm ▸ quotientMaxToPrime_isMaximal 𝒪 K m
      exact (hradmax.eq_of_le hlocalP.out.ne_top
        (Ideal.radical_le_jacobson (I := P))).symm
    have hrjac : r ∉ P.jacobson := by simpa [hjac] using hrp
    obtain ⟨y, hy⟩ := (hlocalP.mem_jacobson_or_exists_inv r).resolve_left hrjac
    have hmapyr : algebraMap 𝒪 (Otilde 𝒪 K) (y * r - 1) ∈ Q := by
      exact Ideal.mem_map_of_mem _ hy
    have heq : x = algebraMap 𝒪 (Otilde 𝒪 K) y *
          (algebraMap 𝒪 (Otilde 𝒪 K) r * x) -
        algebraMap 𝒪 (Otilde 𝒪 K) (y * r - 1) * x := by
      rw [map_sub, map_one, map_mul]
      ring
    rw [heq]
    exact Q.sub_mem (Q.mul_mem_left _ hmx) (Q.mul_mem_right _ hmapyr)

private noncomputable def normalizationPrimaryEquivLocalConductorNormalization
    [Module.Finite 𝒪 (Otilde 𝒪 K)]
    (h_dim_one : ∀ p : Ideal 𝒪, p ≠ ⊥ → p.IsPrime → p.IsMaximal)
    (m : MaximalSpectrum (𝒪 ⧸ conductorContracted 𝒪 K))
    [hprime : (quotientMaxToPrime 𝒪 K m).IsPrime] :
    ((Otilde 𝒪 K) ⧸ Ideal.map (algebraMap 𝒪 (Otilde 𝒪 K))
        (primaryComponent (conductorContracted 𝒪 K) m)) ≃+*
      (OtildeLoc 𝒪 K (quotientMaxToPrime 𝒪 K m) ⧸
        localConductorNormalization 𝒪 K (quotientMaxToPrime 𝒪 K m)) := by
  let p : Ideal 𝒪 := quotientMaxToPrime 𝒪 K m
  let Q := Ideal.map (algebraMap 𝒪 (Otilde 𝒪 K))
    (primaryComponent (conductorContracted 𝒪 K) m)
  let q : Otilde 𝒪 K →+*
      (OtildeLoc 𝒪 K p ⧸ localConductorNormalization 𝒪 K p) :=
    (Ideal.Quotient.mk (localConductorNormalization 𝒪 K p)).comp
      (algebraMap (Otilde 𝒪 K) (OtildeLoc 𝒪 K p))
  have hker : Q = RingHom.ker q :=
    mappedPrimary_eq_localConductorNormalization_preimage
      (𝒪 := 𝒪) (K := K) h_dim_one m
  have hsurj : Function.Surjective q := by
    intro z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq
      (p.primeCompl.map (algebraMap 𝒪 (Otilde 𝒪 K))) z
    obtain ⟨r, hrp, hrs⟩ := s.2
    let P := primaryComponent (conductorContracted 𝒪 K) m
    have hrnot : r ∉ P.jacobson := by
      have hrad : P.radical = p := primaryComponent_radical
        (conductorContracted 𝒪 K)
        (conductorContracted_ne_bot (𝒪 := 𝒪) (K := K)) h_dim_one m
      have hpmax : p.IsMaximal := quotientMaxToPrime_isMaximal 𝒪 K m
      have hradmax : P.radical.IsMaximal := hrad.symm ▸ hpmax
      have hlocal : P.IsLocal := Ideal.isLocal_of_isMaximal_radical hradmax
      have hjac : P.jacobson = p := by
        rw [← hrad]
        exact (hradmax.eq_of_le hlocal.out.ne_top
          (Ideal.radical_le_jacobson (I := P))).symm
      rw [hjac]
      exact hrp
    have hrad : P.radical = p := primaryComponent_radical
      (conductorContracted 𝒪 K)
      (conductorContracted_ne_bot (𝒪 := 𝒪) (K := K)) h_dim_one m
    have hpmax : p.IsMaximal := quotientMaxToPrime_isMaximal 𝒪 K m
    have hlocal : P.IsLocal := Ideal.isLocal_of_isMaximal_radical (hrad.symm ▸ hpmax)
    obtain ⟨y, hy⟩ := (hlocal.mem_jacobson_or_exists_inv r).resolve_left hrnot
    refine ⟨x * algebraMap 𝒪 (Otilde 𝒪 K) y, ?_⟩
    have hsunit : IsUnit (Ideal.Quotient.mk
        (localConductorNormalization 𝒪 K p)
        (algebraMap (Otilde 𝒪 K) (OtildeLoc 𝒪 K p) (s : Otilde 𝒪 K))) :=
      (IsLocalization.map_units (OtildeLoc 𝒪 K p) s).map
        (Ideal.Quotient.mk (localConductorNormalization 𝒪 K p))
    apply hsunit.mul_right_cancel
    change q (x * algebraMap 𝒪 (Otilde 𝒪 K) y) *
        Ideal.Quotient.mk _ (algebraMap _ _ (s : Otilde 𝒪 K)) =
      Ideal.Quotient.mk _ (IsLocalization.mk' _ x s) *
        Ideal.Quotient.mk _ (algebraMap _ _ (s : Otilde 𝒪 K))
    change Ideal.Quotient.mk _
        (algebraMap _ _ (x * algebraMap 𝒪 (Otilde 𝒪 K) y) *
          algebraMap _ _ (s : Otilde 𝒪 K)) =
      Ideal.Quotient.mk _
        (IsLocalization.mk' _ x s * algebraMap _ _ (s : Otilde 𝒪 K))
    rw [← map_mul, IsLocalization.mk'_spec]
    rw [← sub_eq_zero, ← map_sub]
    rw [← map_sub]
    change q (x * algebraMap 𝒪 (Otilde 𝒪 K) y * (s : Otilde 𝒪 K) - x) = 0
    rw [← RingHom.mem_ker, ← hker]
    have hrs' : (s : Otilde 𝒪 K) = algebraMap 𝒪 (Otilde 𝒪 K) r := hrs.symm
    rw [hrs']
    have heq : x * algebraMap 𝒪 (Otilde 𝒪 K) y *
        algebraMap 𝒪 (Otilde 𝒪 K) r - x =
        x * algebraMap 𝒪 (Otilde 𝒪 K) (y * r - 1) := by
      rw [map_sub, map_one, map_mul]
      ring
    rw [heq]
    exact Q.mul_mem_left x (Ideal.mem_map_of_mem _ hy)
  exact (Ideal.quotEquivOfEq hker).trans
    (RingHom.quotientKerEquivOfSurjective hsurj)


private lemma primaryComponentEquivLocalConductorBase_mk
    [Module.Finite 𝒪 (Otilde 𝒪 K)]
    (h_dim_one : ∀ p : Ideal 𝒪, p ≠ ⊥ → p.IsPrime → p.IsMaximal)
    (m : MaximalSpectrum (𝒪 ⧸ conductorContracted 𝒪 K))
    [hprime : (quotientMaxToPrime 𝒪 K m).IsPrime] (x : 𝒪) :
    primaryComponentEquivLocalConductorBase 𝒪 K h_dim_one m
      (Ideal.Quotient.mk _ x) =
    Ideal.Quotient.mk _ (algebraMap 𝒪
      (Localization.AtPrime (quotientMaxToPrime 𝒪 K m)) x) := by
  rfl

private lemma normalizationPrimaryEquivLocalConductorNormalization_mk
    [Module.Finite 𝒪 (Otilde 𝒪 K)]
    (h_dim_one : ∀ p : Ideal 𝒪, p ≠ ⊥ → p.IsPrime → p.IsMaximal)
    (m : MaximalSpectrum (𝒪 ⧸ conductorContracted 𝒪 K))
    [hprime : (quotientMaxToPrime 𝒪 K m).IsPrime] (x : Otilde 𝒪 K) :
    normalizationPrimaryEquivLocalConductorNormalization 𝒪 K h_dim_one m
      (Ideal.Quotient.mk _ x) =
    Ideal.Quotient.mk _ (algebraMap (Otilde 𝒪 K)
      (OtildeLoc 𝒪 K (quotientMaxToPrime 𝒪 K m)) x) := by
  rfl

private noncomputable def primaryQuotientInclusion
    (m : MaximalSpectrum (𝒪 ⧸ conductorContracted 𝒪 K)) :
    (𝒪 ⧸ primaryComponent (conductorContracted 𝒪 K) m) →+*
      ((Otilde 𝒪 K) ⧸ Ideal.map (algebraMap 𝒪 (Otilde 𝒪 K))
        (primaryComponent (conductorContracted 𝒪 K) m)) :=
  Ideal.quotientMap _ (algebraMap 𝒪 (Otilde 𝒪 K)) Ideal.le_comap_map

private lemma normalizationPrimary_local_square
    [Module.Finite 𝒪 (Otilde 𝒪 K)]
    (h_dim_one : ∀ p : Ideal 𝒪, p ≠ ⊥ → p.IsPrime → p.IsMaximal)
    (m : MaximalSpectrum (𝒪 ⧸ conductorContracted 𝒪 K))
    [hprime : (quotientMaxToPrime 𝒪 K m).IsPrime] :
    (normalizationPrimaryEquivLocalConductorNormalization 𝒪 K h_dim_one m).toRingHom.comp
        (primaryQuotientInclusion 𝒪 K m) =
      (localQuotientMap 𝒪 K (quotientMaxToPrime 𝒪 K m)).comp
        (primaryComponentEquivLocalConductorBase 𝒪 K h_dim_one m).toRingHom := by
  apply RingHom.ext
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  change normalizationPrimaryEquivLocalConductorNormalization 𝒪 K h_dim_one m
      (primaryQuotientInclusion 𝒪 K m (Ideal.Quotient.mk _ x)) =
    localQuotientMap 𝒪 K (quotientMaxToPrime 𝒪 K m)
      (primaryComponentEquivLocalConductorBase 𝒪 K h_dim_one m
        (Ideal.Quotient.mk _ x))
  change normalizationPrimaryEquivLocalConductorNormalization 𝒪 K h_dim_one m
      (Ideal.Quotient.mk _ (algebraMap 𝒪 (Otilde 𝒪 K) x)) = _
  rw [primaryComponentEquivLocalConductorBase_mk,
    normalizationPrimaryEquivLocalConductorNormalization_mk]
  change Ideal.Quotient.mk _
      (algebraMap (Otilde 𝒪 K) (OtildeLoc 𝒪 K (quotientMaxToPrime 𝒪 K m))
        (algebraMap 𝒪 (Otilde 𝒪 K) x)) =
    localQuotientMap 𝒪 K (quotientMaxToPrime 𝒪 K m)
      (Ideal.Quotient.mk _
        (algebraMap 𝒪 (Localization.AtPrime (quotientMaxToPrime 𝒪 K m)) x))
  change Ideal.Quotient.mk _
    (algebraMap (Otilde 𝒪 K) (OtildeLoc 𝒪 K (quotientMaxToPrime 𝒪 K m))
      (algebraMap 𝒪 (Otilde 𝒪 K) x)) =
    Ideal.Quotient.mk _
      (locMap 𝒪 K (quotientMaxToPrime 𝒪 K m)
        (algebraMap 𝒪 (Localization.AtPrime (quotientMaxToPrime 𝒪 K m)) x))
  congr 1
  exact (IsLocalization.map_eq
    (Q := OtildeLoc 𝒪 K (quotientMaxToPrime 𝒪 K m))
    (g := algebraMap 𝒪 (Otilde 𝒪 K))
    (Submonoid.le_comap_map (quotientMaxToPrime 𝒪 K m).primeCompl) x).symm

#print axioms mappedPrimary_eq_localConductorNormalization_preimage
#print axioms normalizationPrimaryEquivLocalConductorNormalization
#print axioms normalizationPrimary_local_square

#print axioms primaryComponent_eq_localConductorBase_kernel
#print axioms primaryComponentEquivLocalConductorBase


private noncomputable def unitsOfRingEquiv {A B : Type*}
    [CommRing A] [CommRing B] (e : A ≃+* B) : Aˣ ≃* Bˣ :=
  Units.mapEquiv e.toMulEquiv

private noncomputable def unitsCRTEq {ι : Type*} (A : ι → Type*)
    [∀ i, CommRing (A i)] {R : Type*} [CommRing R]
    (e : R ≃+* ((i : ι) → A i)) :
    Rˣ ≃* ((i : ι) → (A i)ˣ) :=
  (unitsOfRingEquiv e).trans (unitsPiEquiv A)

private lemma unitsCRTEq_map_apply
    {ι : Type*} (A B : ι → Type*)
    [∀ i, CommRing (A i)] [∀ i, CommRing (B i)]
    {R S : Type*} [CommRing R] [CommRing S]
    (eA : R ≃+* ((i : ι) → A i))
    (eB : S ≃+* ((i : ι) → B i))
    (f : ∀ i, A i →+* B i) (g : R →+* S)
    (hsquare : eB.toRingHom.comp g = (Pi.ringHom (fun i => (f i).comp (Pi.evalRingHom A i))).comp eA.toRingHom)
    (u : Rˣ) (i : ι) :
    unitsCRTEq B eB (Units.map g.toMonoidHom u) i =
      Units.map (f i).toMonoidHom (unitsCRTEq A eA u i) := by
  apply Units.ext
  change eB (g (u : R)) i = f i (eA (u : R) i)
  exact congr_fun (DFunLike.congr_fun hsquare (u : R)) i

/-- A commuting finite-product ring square carries the image of source units to the
componentwise product of the images of component units. -/
private lemma unitsCRTEq_map_range
    {ι : Type*} (A B : ι → Type*)
    [∀ i, CommRing (A i)] [∀ i, CommRing (B i)]
    {R S : Type*} [CommRing R] [CommRing S]
    (eA : R ≃+* ((i : ι) → A i))
    (eB : S ≃+* ((i : ι) → B i))
    (f : ∀ i, A i →+* B i) (g : R →+* S)
    (hsquare : eB.toRingHom.comp g = (Pi.ringHom (fun i => (f i).comp (Pi.evalRingHom A i))).comp eA.toRingHom) :
    ((Units.map g.toMonoidHom).range).map (unitsCRTEq B eB).toMonoidHom =
      Subgroup.pi Set.univ (fun i => (Units.map (f i).toMonoidHom).range) := by
  ext y
  constructor
  · rintro ⟨x, ⟨u, rfl⟩, rfl⟩
    rw [Subgroup.mem_pi]
    intro i hi
    exact ⟨unitsCRTEq A eA u i, (unitsCRTEq_map_apply A B eA eB f g hsquare u i).symm⟩
  · intro hy
    rw [Subgroup.mem_pi] at hy
    choose ui hui using fun i => hy i (Set.mem_univ i)
    let u : Rˣ := (unitsCRTEq A eA).symm ui
    refine ⟨Units.map g.toMonoidHom u, ⟨u, rfl⟩, ?_⟩
    ext i
    have hu : unitsCRTEq A eA u = ui := by simp [u]
    have h := unitsCRTEq_map_apply A B eA eB f g hsquare u i
    rw [congr_fun hu i] at h
    exact congrArg Units.val (h.trans (hui i))

/-- Quotient of the target unit group by the global source-unit image decomposes
as the product of the corresponding component quotients. -/
private noncomputable def unitQuotientCRTEq
    {ι : Type*} [Fintype ι] (A B : ι → Type*)
    [∀ i, CommRing (A i)] [∀ i, CommRing (B i)]
    {R S : Type*} [CommRing R] [CommRing S]
    (eA : R ≃+* ((i : ι) → A i))
    (eB : S ≃+* ((i : ι) → B i))
    (f : ∀ i, A i →+* B i) (g : R →+* S)
    (hsquare : eB.toRingHom.comp g =
      (Pi.ringHom (fun i => (f i).comp (Pi.evalRingHom A i))).comp eA.toRingHom) :
    Sˣ ⧸ (Units.map g.toMonoidHom).range ≃*
      ((i : ι) → (B i)ˣ ⧸ (Units.map (f i).toMonoidHom).range) :=
  ((quotientCongrOfEquiv (unitsCRTEq B eB) (Units.map g.toMonoidHom).range).trans
    (QuotientGroup.quotientMulEquivOfEq
      (unitsCRTEq_map_range A B eA eB f g hsquare))).trans
    (quotientPiEquiv (fun i => (B i)ˣ)
      (fun i => (Units.map (f i).toMonoidHom).range))



private noncomputable def basePrimaryCRT
    [Module.Finite 𝒪 (Otilde 𝒪 K)]
    (h_dim_one : ∀ p : Ideal 𝒪, p ≠ ⊥ → p.IsPrime → p.IsMaximal) :
    (𝒪 ⧸ conductorContracted 𝒪 K) ≃+*
      (∀ m : MaximalSpectrum (𝒪 ⧸ conductorContracted 𝒪 K),
        𝒪 ⧸ primaryComponent (conductorContracted 𝒪 K) m) :=
  quotientEquivPrimaryComponents (conductorContracted 𝒪 K)
    (conductorContracted_ne_bot (𝒪 := 𝒪) (K := K)) h_dim_one

private noncomputable def normalizationPrimaryCRT
    [Module.Finite 𝒪 (Otilde 𝒪 K)]
    (h_dim_one : ∀ p : Ideal 𝒪, p ≠ ⊥ → p.IsPrime → p.IsMaximal) :
    ((Otilde 𝒪 K) ⧸ conductor 𝒪 K) ≃+*
      (∀ m : MaximalSpectrum (𝒪 ⧸ conductorContracted 𝒪 K),
        (Otilde 𝒪 K) ⧸ Ideal.map (algebraMap 𝒪 (Otilde 𝒪 K))
          (primaryComponent (conductorContracted 𝒪 K) m)) := by
  letI : Fintype (MaximalSpectrum (𝒪 ⧸ conductorContracted 𝒪 K)) :=
    quotientMaximalSpectrumFintype (conductorContracted 𝒪 K)
      (conductorContracted_ne_bot (𝒪 := 𝒪) (K := K)) h_dim_one
  exact (Ideal.quotEquivOfEq (iInf_mappedPrimary_eq_conductor
      (𝒪 := 𝒪) (K := K) h_dim_one).symm).trans
    (Ideal.quotientInfRingEquivPiQuotient
      (fun m => Ideal.map (algebraMap 𝒪 (Otilde 𝒪 K))
        (primaryComponent (conductorContracted 𝒪 K) m))
      (mappedPrimary_pairwise_isCoprime (𝒪 := 𝒪) (K := K) h_dim_one))

private local instance quotientMaxToPrime_isPrime
    (m : MaximalSpectrum (𝒪 ⧸ conductorContracted 𝒪 K)) :
    (quotientMaxToPrime 𝒪 K m).IsPrime :=
  (quotientMaxToPrime_isMaximal 𝒪 K m).isPrime

private noncomputable def baseLocalCRT
    [Module.Finite 𝒪 (Otilde 𝒪 K)]
    (h_dim_one : ∀ p : Ideal 𝒪, p ≠ ⊥ → p.IsPrime → p.IsMaximal) :
    (𝒪 ⧸ conductorContracted 𝒪 K) ≃+*
      (∀ m : MaximalSpectrum (𝒪 ⧸ conductorContracted 𝒪 K),
        Localization.AtPrime (quotientMaxToPrime 𝒪 K m) ⧸
          localConductorBase 𝒪 K (quotientMaxToPrime 𝒪 K m)) :=
  (basePrimaryCRT 𝒪 K h_dim_one).trans
    (RingEquiv.piCongrRight fun m =>
      primaryComponentEquivLocalConductorBase 𝒪 K h_dim_one m)

private noncomputable def normalizationLocalCRT
    [Module.Finite 𝒪 (Otilde 𝒪 K)]
    (h_dim_one : ∀ p : Ideal 𝒪, p ≠ ⊥ → p.IsPrime → p.IsMaximal) :
    ((Otilde 𝒪 K) ⧸ conductor 𝒪 K) ≃+*
      (∀ m : MaximalSpectrum (𝒪 ⧸ conductorContracted 𝒪 K),
        OtildeLoc 𝒪 K (quotientMaxToPrime 𝒪 K m) ⧸
          localConductorNormalization 𝒪 K (quotientMaxToPrime 𝒪 K m)) :=
  (normalizationPrimaryCRT 𝒪 K h_dim_one).trans
    (RingEquiv.piCongrRight fun m =>
      normalizationPrimaryEquivLocalConductorNormalization 𝒪 K h_dim_one m)

private lemma global_local_crt_square
    [Module.Finite 𝒪 (Otilde 𝒪 K)]
    (h_dim_one : ∀ p : Ideal 𝒪, p ≠ ⊥ → p.IsPrime → p.IsMaximal) :
    (normalizationLocalCRT 𝒪 K h_dim_one).toRingHom.comp (quotInclusion 𝒪 K) =
      (Pi.ringHom (fun m => (localQuotientMap 𝒪 K
        (quotientMaxToPrime 𝒪 K m)).comp
          (Pi.evalRingHom (fun m =>
            Localization.AtPrime (quotientMaxToPrime 𝒪 K m) ⧸
              localConductorBase 𝒪 K (quotientMaxToPrime 𝒪 K m)) m))).comp
        (baseLocalCRT 𝒪 K h_dim_one).toRingHom := by
  apply RingHom.ext
  intro z
  obtain ⟨x, hx⟩ := (Ideal.Quotient.mk_surjective z : ∃ x : 𝒪,
    Ideal.Quotient.mk (conductorContracted 𝒪 K) x = z)
  rw [← hx]
  ext m
  change normalizationPrimaryEquivLocalConductorNormalization 𝒪 K h_dim_one m
      (Ideal.Quotient.mk _ (algebraMap 𝒪 (Otilde 𝒪 K) x)) =
    localQuotientMap 𝒪 K (quotientMaxToPrime 𝒪 K m)
      (primaryComponentEquivLocalConductorBase 𝒪 K h_dim_one m
        (Ideal.Quotient.mk _ x))
  rw [primaryComponentEquivLocalConductorBase_mk,
    normalizationPrimaryEquivLocalConductorNormalization_mk]
  change Ideal.Quotient.mk _
      (algebraMap (Otilde 𝒪 K) (OtildeLoc 𝒪 K (quotientMaxToPrime 𝒪 K m))
        (algebraMap 𝒪 (Otilde 𝒪 K) x)) =
    Ideal.Quotient.mk _
      (locMap 𝒪 K (quotientMaxToPrime 𝒪 K m)
        (algebraMap 𝒪 (Localization.AtPrime (quotientMaxToPrime 𝒪 K m)) x))
  congr 1
  exact (IsLocalization.map_eq
    (Q := OtildeLoc 𝒪 K (quotientMaxToPrime 𝒪 K m))
    (g := algebraMap 𝒪 (Otilde 𝒪 K))
    (Submonoid.le_comap_map (quotientMaxToPrime 𝒪 K m).primeCompl) x).symm


private noncomputable def globalUnitQuotientCRT
    [Module.Finite 𝒪 (Otilde 𝒪 K)]
    (h_dim_one : ∀ p : Ideal 𝒪, p ≠ ⊥ → p.IsPrime → p.IsMaximal) :
    RHS 𝒪 K ≃*
      (∀ m : MaximalSpectrum (𝒪 ⧸ conductorContracted 𝒪 K),
        localConductorQuotient 𝒪 K (quotientMaxToPrime 𝒪 K m)) := by
  letI : Fintype (MaximalSpectrum (𝒪 ⧸ conductorContracted 𝒪 K)) :=
    quotientMaximalSpectrumFintype (conductorContracted 𝒪 K)
      (conductorContracted_ne_bot (𝒪 := 𝒪) (K := K)) h_dim_one
  exact unitQuotientCRTEq
    (fun m => Localization.AtPrime (quotientMaxToPrime 𝒪 K m) ⧸
      localConductorBase 𝒪 K (quotientMaxToPrime 𝒪 K m))
    (fun m => OtildeLoc 𝒪 K (quotientMaxToPrime 𝒪 K m) ⧸
      localConductorNormalization 𝒪 K (quotientMaxToPrime 𝒪 K m))
    (baseLocalCRT 𝒪 K h_dim_one) (normalizationLocalCRT 𝒪 K h_dim_one)
    (fun m => localQuotientMap 𝒪 K (quotientMaxToPrime 𝒪 K m))
    (quotInclusion 𝒪 K) (global_local_crt_square 𝒪 K h_dim_one)


private noncomputable def conductorPrimeToMax
    (h_dim_one : ∀ p : Ideal 𝒪, p ≠ ⊥ → p.IsPrime → p.IsMaximal)
    (q : {p : Ideal 𝒪 // p ≠ ⊥ ∧ p.IsPrime})
    (hq : conductorContracted 𝒪 K ≤ q.1) :
    MaximalSpectrum (𝒪 ⧸ conductorContracted 𝒪 K) where
  asIdeal := Ideal.map (Ideal.Quotient.mk (conductorContracted 𝒪 K)) q.1
  isMaximal := by
    letI : q.1.IsMaximal := h_dim_one q.1 q.2.1 q.2.2
    exact Ideal.IsMaximal.map_of_surjective_of_ker_le
      Ideal.Quotient.mk_surjective
      (by
        rw [Ideal.mk_ker]
        exact hq)

private lemma quotientMaxToPrime_conductorPrimeToMax
    (h_dim_one : ∀ p : Ideal 𝒪, p ≠ ⊥ → p.IsPrime → p.IsMaximal)
    (q : {p : Ideal 𝒪 // p ≠ ⊥ ∧ p.IsPrime})
    (hq : conductorContracted 𝒪 K ≤ q.1) :
    quotientMaxToPrime 𝒪 K (conductorPrimeToMax 𝒪 K h_dim_one q hq) = q.1 := by
  unfold quotientMaxToPrime conductorPrimeToMax
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
  rw [sup_eq_left]
  rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  exact hq

private lemma conductorPrimeToMax_quotientMaxIndex
    [Module.Finite 𝒪 (Otilde 𝒪 K)]
    (h_dim_one : ∀ p : Ideal 𝒪, p ≠ ⊥ → p.IsPrime → p.IsMaximal)
    (m : MaximalSpectrum (𝒪 ⧸ conductorContracted 𝒪 K)) :
    conductorPrimeToMax 𝒪 K h_dim_one (quotientMaxIndex 𝒪 K m)
      (conductorContracted_le_quotientMaxToPrime 𝒪 K m) = m := by
  apply MaximalSpectrum.ext
  exact Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _

private noncomputable def quotientMaxIndexEquivSupport
    [Module.Finite 𝒪 (Otilde 𝒪 K)]
    (h_dim_one : ∀ p : Ideal 𝒪, p ≠ ⊥ → p.IsPrime → p.IsMaximal) :
    MaximalSpectrum (𝒪 ⧸ conductorContracted 𝒪 K) ≃
      {q : {p : Ideal 𝒪 // p ≠ ⊥ ∧ p.IsPrime} |
        conductorContracted 𝒪 K ≤ q.1} where
  toFun m := ⟨quotientMaxIndex 𝒪 K m,
    conductorContracted_le_quotientMaxToPrime 𝒪 K m⟩
  invFun q := conductorPrimeToMax 𝒪 K h_dim_one q.1 q.2
  left_inv := conductorPrimeToMax_quotientMaxIndex 𝒪 K h_dim_one
  right_inv := fun q => Subtype.ext (Subtype.ext
    (quotientMaxToPrime_conductorPrimeToMax 𝒪 K h_dim_one q.1 q.2))


private local instance supportPrime
    (q : {q : {p : Ideal 𝒪 // p ≠ ⊥ ∧ p.IsPrime} |
      conductorContracted 𝒪 K ≤ q.1}) : q.1.1.IsPrime := q.1.2.2

private noncomputable def localFactorsToConductorProducts
    [Module.Finite 𝒪 (Otilde 𝒪 K)] :
    (∀ q : {q : {p : Ideal 𝒪 // p ≠ ⊥ ∧ p.IsPrime} |
        conductorContracted 𝒪 K ≤ q.1}, localFactor 𝒪 K q.1.1) ≃*
      (∀ q : {q : {p : Ideal 𝒪 // p ≠ ⊥ ∧ p.IsPrime} |
        conductorContracted 𝒪 K ≤ q.1}, localConductorQuotient 𝒪 K q.1.1) :=
  MulEquiv.piCongrRight fun q =>
    localFactorEquivConductorQuotient 𝒪 K q.1.1 q.2

private noncomputable def supportProductsToMaxProducts
    [Module.Finite 𝒪 (Otilde 𝒪 K)]
    (h_dim_one : ∀ p : Ideal 𝒪, p ≠ ⊥ → p.IsPrime → p.IsMaximal) :
    (∀ q : {q : {p : Ideal 𝒪 // p ≠ ⊥ ∧ p.IsPrime} |
        conductorContracted 𝒪 K ≤ q.1}, localConductorQuotient 𝒪 K q.1.1) ≃*
      (∀ m : MaximalSpectrum (𝒪 ⧸ conductorContracted 𝒪 K),
        localConductorQuotient 𝒪 K (quotientMaxToPrime 𝒪 K m)) := by
  let e := quotientMaxIndexEquivSupport 𝒪 K h_dim_one
  exact
    { (Equiv.piCongrLeft
        (fun q : {q : {p : Ideal 𝒪 // p ≠ ⊥ ∧ p.IsPrime} |
          conductorContracted 𝒪 K ≤ q.1} => localConductorQuotient 𝒪 K q.1.1)
        e).symm with
      map_mul' := fun _ _ => rfl }

private noncomputable def localFactorsOverConductor
    [Module.Finite 𝒪 (Otilde 𝒪 K)]
    (h_dim_one : ∀ p : Ideal 𝒪, p ≠ ⊥ → p.IsPrime → p.IsMaximal) :=
  (localFactorsToConductorProducts 𝒪 K).trans
    (supportProductsToMaxProducts 𝒪 K h_dim_one)

private noncomputable def directSumToConductorProduct
    [Module.Finite 𝒪 (Otilde 𝒪 K)]
    (h_dim_one : ∀ p : Ideal 𝒪, p ≠ ⊥ → p.IsPrime → p.IsMaximal) :
    (⨁ q : {p : Ideal 𝒪 // p ≠ ⊥ ∧ p.IsPrime}, localFactorFamily 𝒪 K q) ≃+
      Additive (∀ q : {q : {p : Ideal 𝒪 // p ≠ ⊥ ∧ p.IsPrime} |
        conductorContracted 𝒪 K ≤ q.1}, localFactor 𝒪 K q.1.1) := by
  let S : Set {p : Ideal 𝒪 // p ≠ ⊥ ∧ p.IsPrime} :=
    {q | conductorContracted 𝒪 K ≤ q.1}
  let hS : S.Finite := by
    let T : Set (Ideal 𝒪) := {p | p.IsPrime ∧ conductorContracted 𝒪 K ≤ p}
    have hT : T.Finite := conductor_prime_support_finite 𝒪 K h_dim_one
    exact (hT.preimage (fun q₁ q₂ _ _ h => Subtype.ext h)).subset
      (fun q hq => ⟨q.2.2, hq⟩)
  apply directSumEquivFiniteSupport (localFactorFamily 𝒪 K) S hS
  intro q hq
  haveI : q.1.IsPrime := q.2.2
  exact localFactor_subsingleton_of_not_le_conductor 𝒪 K q.1 hq

/-- **(12.11) Proposition.** For an order `𝒪` (a one-dimensional noetherian integral domain)
whose normalization `𝒪̃` is a finite `𝒪`-module, there is a canonical group isomorphism
`⊕_p 𝒪̃_p*/𝒪_p*  ≅  (𝒪̃/𝔣)*/(𝒪/𝔣)*`,
where the direct sum runs over the nonzero prime ideals `p` of `𝒪` and `𝔣` is the conductor. -/
theorem statement
    (h_dim_one : ∀ p : Ideal 𝒪, p ≠ ⊥ → p.IsPrime → p.IsMaximal)
    (h_fin : Module.Finite 𝒪 (Otilde 𝒪 K)) :
    Nonempty
      ((⨁ q : {p : Ideal 𝒪 // p ≠ ⊥ ∧ p.IsPrime}, localFactorFamily 𝒪 K q)
        ≃+ Additive (RHS 𝒪 K)) := by
  letI : Module.Finite 𝒪 (Otilde 𝒪 K) := h_fin
  let e₁ := directSumToConductorProduct 𝒪 K h_dim_one
  let e₂ := MulEquiv.toAdditive
    (localFactorsOverConductor 𝒪 K h_dim_one)
  let e₃ := MulEquiv.toAdditive (globalUnitQuotientCRT 𝒪 K h_dim_one).symm
  exact ⟨e₁.trans (e₂.trans e₃)⟩

#print axioms statement

end I_12_11
end Neukirch_ANT_I_12_11
