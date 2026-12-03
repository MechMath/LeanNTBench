/- @problem
id:          NT-0341
book:        Neukirch_I_II
source:      Neukirch, Algebraic Number Theory, Ch. I-II, 12.12
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_I_12_12.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/350
upstream:
reviewed_by:
defects:
-/

/- Standalone proof. The I.12.11 local-to-conductor construction and I.12.9/NT-0335
conductor-square arguments below are adapted from their respective benchmark solutions;
all proof-only support is included here for this problem. -/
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
noncomputable def quotientCongrOfEquiv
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

open scoped Classical

namespace NT0335LocalNorm

@[reducible] noncomputable def locAlg
    (R : Type*) [CommRing R] [IsDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (p : Ideal R) [p.IsPrime] : Algebra (Localization.AtPrime p) K :=
  (IsLocalization.lift (M := p.primeCompl) (g := algebraMap R K)
    (fun y => IsLocalization.map_units (M := nonZeroDivisors R) K
      ⟨y.1, Ideal.primeCompl_le_nonZeroDivisors p y.2⟩)).toAlgebra
attribute [instance] locAlg

noncomputable instance locScalarTower
    (R : Type*) [CommRing R] [IsDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (p : Ideal R) [p.IsPrime] : IsScalarTower R (Localization.AtPrime p) K := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  exact (IsLocalization.lift_eq (fun y => IsLocalization.map_units
    (M := nonZeroDivisors R) K
    ⟨y.1, Ideal.primeCompl_le_nonZeroDivisors p y.2⟩) x).symm


variable {R : Type*} [CommRing R] [IsDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
variable (p : Ideal R) [p.IsPrime]

noncomputable local instance :
    IsLocalization (Algebra.algebraMapSubmonoid K p.primeCompl) K :=
  IsLocalization.self (fun y hy => by
    obtain ⟨x, hx, hxy⟩ := hy
    rw [← hxy]
    exact IsLocalization.map_units (M := nonZeroDivisors R) K
      ⟨x, Ideal.primeCompl_le_nonZeroDivisors p hx⟩)

noncomputable def normMap :
    integralClosure R K →+* integralClosure (Localization.AtPrime p) K :=
  RingHom.codRestrict (integralClosure R K).val.toRingHom
    (integralClosure (Localization.AtPrime p) K) fun z => by
      apply IsIntegral.map_of_comp_eq
        (algebraMap R (Localization.AtPrime p)) (RingHom.id K)
      · ext x
        simp [IsScalarTower.algebraMap_apply R (Localization.AtPrime p) K]
      · exact z.2

noncomputable def localNormalizationEquiv :
    Localization (Algebra.algebraMapSubmonoid (integralClosure R K) p.primeCompl) ≃+*
      integralClosure (Localization.AtPrime p) K := by
  letI algLocal : Algebra (Localization.AtPrime p) K := locAlg R K p
  letI towerLocal : IsScalarTower R (Localization.AtPrime p) K := locScalarTower R K p
  letI algNorm : Algebra (integralClosure R K)
      (integralClosure (Localization.AtPrime p) K) := (normMap p).toAlgebra
  letI : IsScalarTower (integralClosure R K)
      (integralClosure (Localization.AtPrime p) K) K := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rfl
  letI : IsScalarTower R (integralClosure R K)
      (integralClosure (Localization.AtPrime p) K) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    apply Subtype.ext
    change algebraMap R K x = algebraMap R K x
    rfl
  letI : IsLocalization
      (Algebra.algebraMapSubmonoid (integralClosure R K) p.primeCompl)
      (integralClosure (Localization.AtPrime p) K) :=
    IsLocalization.integralClosure (S := K) (Rf := Localization.AtPrime p)
      (Sf := K) p.primeCompl
  exact (IsLocalization.algEquiv
    (Algebra.algebraMapSubmonoid (integralClosure R K) p.primeCompl)
    (Localization (Algebra.algebraMapSubmonoid (integralClosure R K) p.primeCompl))
    (integralClosure (Localization.AtPrime p) K)).toRingEquiv

noncomputable def localNormalizationUnitsEquiv :
    (Localization (Algebra.algebraMapSubmonoid
      (integralClosure R K) p.primeCompl))ˣ ≃*
      (integralClosure (Localization.AtPrime p) K)ˣ :=
  Units.mapEquiv (localNormalizationEquiv (K := K) p)

noncomputable def localNormalizationUnitsAddEquiv :
    Additive (Localization (Algebra.algebraMapSubmonoid
      (integralClosure R K) p.primeCompl))ˣ ≃+
      Additive (integralClosure (Localization.AtPrime p) K)ˣ :=
  MulEquiv.toAdditive (localNormalizationUnitsEquiv (K := K) p)

end NT0335LocalNorm

namespace NT0335LocalNorm

variable {R : Type*} [CommRing R] [IsDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
variable (p : Ideal R) [p.IsPrime]

lemma localNormalizationEquiv_algebraMap
    (x : integralClosure R K) :
    localNormalizationEquiv (K := K) p
        (algebraMap (integralClosure R K)
          (Localization (Algebra.algebraMapSubmonoid
            (integralClosure R K) p.primeCompl)) x) =
      normMap (K := K) p x := by
  letI : IsLocalization (Algebra.algebraMapSubmonoid K p.primeCompl) K :=
    IsLocalization.self (fun y hy => by
      obtain ⟨r, hr, hry⟩ := hy
      rw [← hry]
      exact IsLocalization.map_units (M := nonZeroDivisors R) K
        ⟨r, Ideal.primeCompl_le_nonZeroDivisors p hr⟩)
  letI algLocal : Algebra (Localization.AtPrime p) K := locAlg R K p
  letI towerLocal : IsScalarTower R (Localization.AtPrime p) K := locScalarTower R K p
  letI algNorm : Algebra (integralClosure R K)
      (integralClosure (Localization.AtPrime p) K) := (normMap p).toAlgebra
  letI : IsScalarTower (integralClosure R K)
      (integralClosure (Localization.AtPrime p) K) K := by
    apply IsScalarTower.of_algebraMap_eq
    intro y
    rfl
  letI : IsScalarTower R (integralClosure R K)
      (integralClosure (Localization.AtPrime p) K) := by
    apply IsScalarTower.of_algebraMap_eq
    intro y
    apply Subtype.ext
    rfl
  letI : IsLocalization
      (Algebra.algebraMapSubmonoid (integralClosure R K) p.primeCompl)
      (integralClosure (Localization.AtPrime p) K) :=
    IsLocalization.integralClosure (S := K) (Rf := Localization.AtPrime p)
      (Sf := K) p.primeCompl
  change (IsLocalization.algEquiv
    (Algebra.algebraMapSubmonoid (integralClosure R K) p.primeCompl)
    (Localization (Algebra.algebraMapSubmonoid
      (integralClosure R K) p.primeCompl))
    (integralClosure (Localization.AtPrime p) K))
      (algebraMap (integralClosure R K)
        (Localization (Algebra.algebraMapSubmonoid
          (integralClosure R K) p.primeCompl)) x) = normMap (K := K) p x
  rw [show algebraMap (integralClosure R K)
      (Localization (Algebra.algebraMapSubmonoid
        (integralClosure R K) p.primeCompl)) x =
      IsLocalization.mk' (Localization (Algebra.algebraMapSubmonoid
        (integralClosure R K) p.primeCompl)) x 1 by
        exact (IsLocalization.mk'_one
          (M := Algebra.algebraMapSubmonoid
            (integralClosure R K) p.primeCompl)
          (Localization (Algebra.algebraMapSubmonoid
            (integralClosure R K) p.primeCompl)) x).symm]
  rw [IsLocalization.algEquiv_mk']
  rw [IsLocalization.mk'_one
    (M := Algebra.algebraMapSubmonoid
      (integralClosure R K) p.primeCompl)]
  rfl

lemma localNormalizationUnitsEquiv_map
    (u : (integralClosure R K)ˣ) :
    localNormalizationUnitsEquiv (K := K) p
        (Units.map (algebraMap (integralClosure R K)
          (Localization (Algebra.algebraMapSubmonoid
            (integralClosure R K) p.primeCompl))).toMonoidHom u) =
      Units.map (normMap (K := K) p).toMonoidHom u := by
  apply Units.ext
  exact localNormalizationEquiv_algebraMap (K := K) p u

end NT0335LocalNorm


namespace NT0335Bridge
open scoped Classical

@[reducible] noncomputable def locAlg
    (R : Type*) [CommRing R] [IsDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (p : Ideal R) [p.IsPrime] : Algebra (Localization.AtPrime p) K :=
  NT0335LocalNorm.locAlg R K p
attribute [instance] locAlg

abbrev OldNorm (R K : Type*) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (p : Ideal R) [p.IsPrime] :=
  Localization (p.primeCompl.map (algebraMap R (integralClosure R K)))

noncomputable def oldLocMap
    (R : Type*) [CommRing R] [IsDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (p : Ideal R) [p.IsPrime] : Localization.AtPrime p →+* OldNorm R K p :=
  IsLocalization.map (OldNorm R K p) (algebraMap R (integralClosure R K))
    (Submonoid.le_comap_map p.primeCompl)

noncomputable def oldQuot
    (R : Type*) [CommRing R] [IsDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (p : Ideal R) [p.IsPrime] :=
  (OldNorm R K p)ˣ ⧸ (Units.map (oldLocMap R K p).toMonoidHom).range
noncomputable instance oldQuotCommGroup
    (R : Type*) [CommRing R] [IsDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (p : Ideal R) [p.IsPrime] : CommGroup (oldQuot R K p) := by unfold oldQuot; infer_instance

noncomputable def newQuot
    (R : Type*) [CommRing R] [IsDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (p : Ideal R) [p.IsPrime] :=
  (integralClosure (Localization.AtPrime p) K)ˣ ⧸
    (Units.map (algebraMap (Localization.AtPrime p)
      (integralClosure (Localization.AtPrime p) K)).toMonoidHom).range
noncomputable instance newQuotCommGroup
    (R : Type*) [CommRing R] [IsDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (p : Ideal R) [p.IsPrime] : CommGroup (newQuot R K p) := by unfold newQuot; infer_instance

variable {R : Type*} [CommRing R] [IsDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

lemma localNormalizationEquiv_oldLocMap
    (p : Ideal R) [p.IsPrime] (x : Localization.AtPrime p) :
    NT0335LocalNorm.localNormalizationEquiv (K := K) p (oldLocMap R K p x) =
      algebraMap (Localization.AtPrime p)
        (integralClosure (Localization.AtPrime p) K) x := by
  let f : Localization.AtPrime p →+* integralClosure (Localization.AtPrime p) K :=
    (NT0335LocalNorm.localNormalizationEquiv (K := K) p).toRingHom.comp
      (oldLocMap R K p)
  let g : Localization.AtPrime p →+* integralClosure (Localization.AtPrime p) K :=
    algebraMap (Localization.AtPrime p) _
  change f x = g x
  suffices f = g by rw [this]
  apply IsLocalization.ringHom_ext p.primeCompl
  apply RingHom.ext
  intro r
  change NT0335LocalNorm.localNormalizationEquiv (K := K) p
      (oldLocMap R K p (algebraMap R (Localization.AtPrime p) r)) = _
  rw [show oldLocMap R K p (algebraMap R (Localization.AtPrime p) r) =
      algebraMap (integralClosure R K) (OldNorm R K p)
        (algebraMap R (integralClosure R K) r) by
      exact IsLocalization.map_eq (Q := OldNorm R K p)
        (g := algebraMap R (integralClosure R K))
        (Submonoid.le_comap_map p.primeCompl) r]
  change NT0335LocalNorm.localNormalizationEquiv (K := K) p
      (algebraMap (integralClosure R K)
        (Localization (Algebra.algebraMapSubmonoid
          (integralClosure R K) p.primeCompl))
        (algebraMap R (integralClosure R K) r)) = _
  rw [NT0335LocalNorm.localNormalizationEquiv_algebraMap]
  change NT0335LocalNorm.normMap (K := K) p
      (algebraMap R (integralClosure R K) r) =
    algebraMap (Localization.AtPrime p)
      (integralClosure (Localization.AtPrime p) K)
      (algebraMap R (Localization.AtPrime p) r)
  apply Subtype.ext
  change algebraMap R K r =
    algebraMap (Localization.AtPrime p) K
      (algebraMap R (Localization.AtPrime p) r)
  exact (NT0335LocalNorm.locScalarTower R K p).algebraMap_apply R
    (Localization.AtPrime p) K r

lemma localNormalizationUnitsEquiv_oldLocMap
    (p : Ideal R) [p.IsPrime] (u : (Localization.AtPrime p)ˣ) :
    NT0335LocalNorm.localNormalizationUnitsEquiv (K := K) p
        (Units.map (oldLocMap R K p).toMonoidHom u) =
      Units.map (algebraMap (Localization.AtPrime p)
        (integralClosure (Localization.AtPrime p) K)).toMonoidHom u := by
  apply Units.ext
  exact localNormalizationEquiv_oldLocMap (K := K) p u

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
      · intro hx; exact ⟨x, hx, rfl⟩
      · rintro ⟨y, hy, hxy⟩; exact (e.injective hxy).symm ▸ hy)

noncomputable def localQuotEquiv (p : Ideal R) [p.IsPrime] :
    oldQuot R K p ≃* newQuot R K p := by
  let e := NT0335LocalNorm.localNormalizationUnitsEquiv (K := K) p
  refine (quotientCongrOfEquiv e
    (Units.map (oldLocMap R K p).toMonoidHom).range).trans
      (QuotientGroup.quotientMulEquivOfEq ?_)
  ext y
  constructor
  · rintro ⟨x, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, (localNormalizationUnitsEquiv_oldLocMap (K := K) p u).symm⟩
  · rintro ⟨u, rfl⟩
    refine ⟨Units.map (oldLocMap R K p).toMonoidHom u, ⟨u, rfl⟩, ?_⟩
    exact localNormalizationUnitsEquiv_oldLocMap (K := K) p u

end NT0335Bridge

open scoped Classical
open CommRing Pic

-- NT-0335 conductor exactness and Picard lifting.

open scoped Classical
open CommRing Pic

namespace NT0335

abbrev normalization (R K : Type*) [CommRing R] [Field K] [Algebra R K] :=
  integralClosure R K

universe u
variable {R K : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K]

abbrev B := normalization R K

def conductor : Ideal (B (R := R) (K := K)) where
  carrier := {b | b ∈ Set.range (algebraMap R (B (R := R) (K := K))) ∧
    ∀ z : B (R := R) (K := K), b * z ∈ Set.range (algebraMap R (B (R := R) (K := K)))}
  zero_mem' := ⟨⟨0, map_zero _⟩, fun z => ⟨0, by simp⟩⟩
  add_mem' := by
    rintro x y ⟨⟨a, rfl⟩, hx⟩ ⟨⟨b, rfl⟩, hy⟩
    refine ⟨⟨a + b, map_add _ _ _⟩, fun z => ?_⟩
    obtain ⟨c, hc⟩ := hx z
    obtain ⟨d, hd⟩ := hy z
    exact ⟨c + d, by rw [map_add, add_mul, hc, hd]⟩
  smul_mem' := by
    rintro c x ⟨_, hx⟩
    refine ⟨?_, fun z => ?_⟩
    · obtain ⟨a, ha⟩ := hx c
      exact ⟨a, by simpa [mul_comm] using ha⟩
    · obtain ⟨a, ha⟩ := hx (c * z)
      exact ⟨a, by simpa [mul_assoc, mul_left_comm] using ha⟩

lemma conductor_mem_range {b : B (R := R) (K := K)} (hb : b ∈ conductor (R := R) (K := K)) :
    b ∈ Set.range (algebraMap R (B (R := R) (K := K))) := hb.1

lemma finite_maximalSpectrum_quotient_of_dim_one
    (hd : ∀ p : Ideal R, p ≠ ⊥ → p.IsPrime → p.IsMaximal)
    (I : Ideal R) (hI : I ≠ ⊥) : Finite (MaximalSpectrum (R ⧸ I)) := by
  letI : Ring.DimensionLEOne R := ⟨fun {p} => hd p⟩
  let e : MaximalSpectrum (R ⧸ I) ↪ {p : Ideal R // p.IsPrime ∧ I ≤ p} :=
    ⟨fun m => ⟨m.asIdeal.comap (Ideal.Quotient.mk I),
      ⟨Ideal.comap_isPrime _ _, fun x hx => by
        change Ideal.Quotient.mk I x ∈ m.asIdeal
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact m.asIdeal.zero_mem⟩⟩,
     fun a b h => MaximalSpectrum.ext (by
       have hc : a.asIdeal.comap (Ideal.Quotient.mk I) =
           b.asIdeal.comap (Ideal.Quotient.mk I) := congrArg Subtype.val h
       rw [← Ideal.map_comap_of_surjective (Ideal.Quotient.mk I)
           Ideal.Quotient.mk_surjective a.asIdeal, hc,
         Ideal.map_comap_of_surjective (Ideal.Quotient.mk I)
           Ideal.Quotient.mk_surjective b.asIdeal])⟩
  have hfin : {p : Ideal R | p.IsPrime ∧ I ≤ p}.Finite := by
    apply I.finite_minimalPrimes_of_isNoetherianRing R |>.subset
    rintro p ⟨hp, hIp⟩
    obtain ⟨q, hqmin, hqp⟩ := Ideal.exists_minimalPrimes_le hIp
    have hq0 : q ≠ ⊥ := fun hq => hI (le_antisymm (by simpa [hq] using hqmin.1.2) bot_le)
    have hqmax := hqmin.1.1.isMaximal hq0
    simpa [hqmax.eq_of_le hp.ne_top hqp] using hqmin
  letI : Fintype {p : Ideal R // p.IsPrime ∧ I ≤ p} := hfin.fintype
  exact Finite.of_injective e e.injective

lemma exists_commonDenominator
    (hfg : Module.Finite R (B (R := R) (K := K))) :
    ∃ D : R, D ≠ 0 ∧ ∀ z : B (R := R) (K := K),
      algebraMap R (B (R := R) (K := K)) D * z ∈
        Set.range (algebraMap R (B (R := R) (K := K))) := by
  let n := (Module.Finite.exists_fin (R := R) (M := B (R := R) (K := K))).choose
  let s : Fin n → B (R := R) (K := K) :=
    (Module.Finite.exists_fin (R := R) (M := B (R := R) (K := K))).choose_spec.choose
  have hs : Submodule.span R (Set.range s) = ⊤ :=
    (Module.Finite.exists_fin (R := R) (M := B (R := R) (K := K))).choose_spec.choose_spec
  choose a d hd using fun i : Fin n => IsLocalization.exists_mk'_eq (nonZeroDivisors R) (s i : K)
  let D : R := ∏ i : Fin n, (d i : R)
  refine ⟨D, ?_, fun z => ?_⟩
  · apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact nonZeroDivisors.ne_zero (d i).2
  · let N : Submodule R (B (R := R) (K := K)) :=
      { carrier := {z | algebraMap R (B (R := R) (K := K)) D * z ∈
          Set.range (algebraMap R (B (R := R) (K := K)))}
        zero_mem' := by simp
        add_mem' := by
          rintro x y ⟨r, hr⟩ ⟨q, hq⟩
          exact ⟨r + q, by rw [map_add, mul_add, hr, hq]⟩
        smul_mem' := by
          rintro r x ⟨q, hq⟩
          refine ⟨r * q, ?_⟩
          rw [map_mul, hq, Algebra.smul_def]
          ring }
    have hgen : Set.range s ⊆ N := by
      rintro _ ⟨i, rfl⟩
      have hdi : (d i : R) ∣ D :=
        Finset.dvd_prod_of_mem (fun j : Fin n => (d j : R)) (Finset.mem_univ i)
      obtain ⟨e, he⟩ := hdi
      refine ⟨e * a i, Subtype.ext ?_⟩
      change algebraMap R K (e * a i) = algebraMap R K D * (s i : K)
      rw [map_mul, he, map_mul]
      have hm := IsLocalization.mk'_spec K (a i) (d i)
      rw [hd i] at hm
      calc
        _ = algebraMap R K e * ((s i : K) * algebraMap R K (d i : R)) := by rw [hm]
        _ = _ := by ring
    have htop : N = ⊤ := by
      apply top_unique
      rw [← hs]
      exact Submodule.span_le.mpr hgen
    have : z ∈ N := by rw [htop]; trivial
    exact this

lemma conductor_ne_bot
    (hfg : Module.Finite R (B (R := R) (K := K))) : conductor (R := R) (K := K) ≠ ⊥ := by
  obtain ⟨D, hD0, hmul⟩ := exists_commonDenominator (R := R) (K := K) hfg
  intro hbot
  have hmem : algebraMap R (B (R := R) (K := K)) D ∈ conductor (R := R) (K := K) :=
    ⟨⟨D, rfl⟩, hmul⟩
  rw [hbot] at hmem
  have : algebraMap R (B (R := R) (K := K)) D = 0 := by simpa using hmem
  exact hD0 ((FaithfulSMul.algebraMap_injective R (B (R := R) (K := K)))
    (this.trans (map_zero _).symm))


open scoped Classical

open Ideal

namespace Neukirch_ANT_I_12_9.I_12_9

variable {A : Type*} [CommRing A] [IsDedekindDomain A]

/-- A nonzero ideal can be multiplied by an ideal coprime to a prescribed nonzero
ideal so that the product is principal.  This is the ideal avoidance input used
to lift Picard classes across the normalization. -/
private theorem Ideal.exists_isCoprime_mul_isPrincipal
    (I a : Ideal A) (hI : I ≠ ⊥) (ha : a ≠ ⊥) :
    ∃ J : Ideal A, IsCoprime J a ∧ Submodule.IsPrincipal (I * J) := by
  have hle : I * a ≤ I := Ideal.mul_le_right
  have hne : I * a ≠ ⊥ := mul_ne_zero hI ha
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_sup_span_eq hle hne
  have hx_le : Ideal.span {x} ≤ I := by
    rw [← hx]
    exact le_sup_right
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hx_le
  refine ⟨J, ?_, ?_⟩
  · have hmul : I * (a ⊔ J) = I * ⊤ := by
      rw [Ideal.mul_sup, Ideal.mul_top, ← hJ, hx]
    have hsup : a ⊔ J = ⊤ := mul_left_cancel₀ hI hmul
    exact Ideal.isCoprime_iff_sup_eq.mpr (by simpa [sup_comm] using hsup)
  · rw [← hJ]
    exact ⟨⟨x, rfl⟩⟩

/-- Every ideal class in a Dedekind domain has a nonzero integral representative
coprime to any prescribed nonzero ideal. -/
theorem exists_coprime_ideal_representative
    (c : ClassGroup A) (a : Ideal A) (ha : a ≠ ⊥) :
    ∃ (J : Ideal A) (hJ : J ≠ ⊥),
      ClassGroup.mk0 ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ⟩ = c ∧
        IsCoprime J a := by
  obtain ⟨⟨I, hI_mem⟩, hI_class⟩ := ClassGroup.mk0_surjective c⁻¹
  have hI : I ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp hI_mem
  obtain ⟨J, hJ_coprime, hIJ_principal⟩ :=
    Ideal.exists_isCoprime_mul_isPrincipal I a hI ha
  by_cases hJ : J = ⊥
  · have ha_top : a = ⊤ := by
      have hsup := Ideal.isCoprime_iff_sup_eq.mp hJ_coprime
      simpa [hJ] using hsup
    obtain ⟨⟨J', hJ'_mem⟩, hJ'_class⟩ := ClassGroup.mk0_surjective c
    have hJ' : J' ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp hJ'_mem
    refine ⟨J', hJ', hJ'_class, ?_⟩
    exact Ideal.isCoprime_iff_sup_eq.mpr (by simp [ha_top])
  · refine ⟨J, hJ, ?_, hJ_coprime⟩
    have hIJ : I * J ≠ ⊥ := mul_ne_zero hI hJ
    have hprincipal :
        ClassGroup.mk0
            ⟨I * J, mem_nonZeroDivisors_iff_ne_zero.mpr hIJ⟩ = 1 := by
      rwa [ClassGroup.mk0_eq_one_iff]
    have hmul :
        ClassGroup.mk0
            ⟨I * J, mem_nonZeroDivisors_iff_ne_zero.mpr hIJ⟩ =
          ClassGroup.mk0 ⟨I, hI_mem⟩ *
            ClassGroup.mk0
              ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ⟩ := by
      rw [← MonoidHom.map_mul]
      congr 1
    rw [hmul, hI_class] at hprincipal
    exact (eq_of_inv_mul_eq_one hprincipal).symm

end Neukirch_ANT_I_12_9.I_12_9

open scoped Classical

namespace Neukirch_ANT_I_12_9.I_12_9

namespace ConductorIdeal

variable {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
variable [Algebra A B]

lemma span_helper
    {c I : Ideal A}
    (hc : ∀ a ∈ c, ∀ b : B, algebraMap A B a * b ∈ (algebraMap A B).range)
    {s : A} (hs : s ∈ c) {x : B} (hx : x ∈ I.map (algebraMap A B)) :
    ∃ n : ℕ, ∃ q ∈ I, algebraMap A B q = (algebraMap A B s) ^ n * x := by
  let f := algebraMap A B
  change x ∈ Ideal.span (f '' ↑I) at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨p, hp, rfl⟩ := hy
      exact ⟨0, p, hp, by simp [f]⟩
  | zero => exact ⟨0, 0, I.zero_mem, by simp⟩
  | add x y _ _ ihx ihy =>
      obtain ⟨nx, qx, hqx, hfqx⟩ := ihx
      obtain ⟨ny, qy, hqy, hfqy⟩ := ihy
      refine ⟨max nx ny, s ^ (max nx ny - nx) * qx + s ^ (max nx ny - ny) * qy,
        I.add_mem (I.mul_mem_left _ hqx) (I.mul_mem_left _ hqy), ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, hfqx, hfqy, mul_add]
      congr 1
      · rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_left nx ny)]
      · rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_right nx ny)]
  | smul b x _ ihx =>
      obtain ⟨n, q, hq, hfq⟩ := ihx
      obtain ⟨r, hr⟩ := hc s hs b
      refine ⟨n + 1, r * q, I.mul_mem_left r hq, ?_⟩
      simp only [map_mul, pow_succ, smul_eq_mul]
      rw [hfq, hr]
      ring

lemma comap_map_eq_of_coprime
    (hf : Function.Injective (algebraMap A B))
    {c I : Ideal A}
    (hc : ∀ a ∈ c, ∀ b : B, algebraMap A B a * b ∈ (algebraMap A B).range)
    (hcop : IsCoprime I c) :
    (I.map (algebraMap A B)).comap (algebraMap A B) = I := by
  apply le_antisymm
  · intro x hx
    have hone : (1 : A) ∈ I ⊔ c := by
      rw [Ideal.isCoprime_iff_sup_eq.mp hcop]
      exact Submodule.mem_top
    obtain ⟨i, hi, s, hs, his⟩ := Submodule.mem_sup.mp hone
    obtain ⟨n, q, hq, hqeq⟩ := span_helper hc hs hx
    have hpow : s ^ n * x = q := hf (by rw [map_mul, map_pow, hqeq])
    have his' : i + s = 1 := his
    let t := ∑ k ∈ Finset.range n, s ^ k
    have ht : i * t = 1 - s ^ n := by
      rw [show i = 1 - s by linear_combination his']
      rw [mul_comm, show t = ∑ k ∈ Finset.range n, s ^ k by rfl, geom_sum_mul_neg]
    have hdecomp : x = s ^ n * x + t * (i * x) := by
      calc
        x = s ^ n * x + (1 - s ^ n) * x := by ring
        _ = s ^ n * x + (i * t) * x := by rw [ht]
        _ = s ^ n * x + t * (i * x) := by ring
    rw [hdecomp, hpow]
    exact I.add_mem hq (I.mul_mem_left t (I.mul_mem_right x hi))
  · exact Ideal.le_comap_map

lemma map_comap_eq_of_coprime
    {c J : Ideal B}
    (hc_range : ∀ b ∈ c, b ∈ (algebraMap A B).range)
    (hc_mul : ∀ b ∈ c, ∀ z : B, b * z ∈ (algebraMap A B).range)
    (hcop : IsCoprime J c) :
    (J.comap (algebraMap A B)).map (algebraMap A B) = J := by
  apply le_antisymm Ideal.map_comap_le
  intro x hx
  have hone : (1 : B) ∈ J ⊔ c := by
    rw [Ideal.isCoprime_iff_sup_eq.mp hcop]
    exact Submodule.mem_top
  obtain ⟨j, hj, d, hd, hjd⟩ := Submodule.mem_sup.mp hone
  obtain ⟨a, ha⟩ := hc_range d hd
  have hj_range : j ∈ (algebraMap A B).range := by
    refine ⟨1 - a, ?_⟩
    rw [map_sub, map_one, ha, ← hjd]
    ring
  obtain ⟨r, hr⟩ := hj_range
  obtain ⟨s, hs⟩ := hc_mul d hd x
  have hr_mem : r ∈ J.comap (algebraMap A B) := by
    change algebraMap A B r ∈ J
    rwa [hr]
  have hs_mem : s ∈ J.comap (algebraMap A B) := by
    change algebraMap A B s ∈ J
    rw [hs]
    exact J.mul_mem_left d hx
  have hx' : x = x * j + d * x := by rw [mul_comm x j, ← add_mul, hjd, one_mul]
  rw [hx', ← hr]
  have hdx : d * x = algebraMap A B s := hs.symm
  rw [hdx]
  exact (J.comap (algebraMap A B)).map (algebraMap A B) |>.add_mem
    (Ideal.mul_mem_left _ x (Ideal.mem_map_of_mem _ hr_mem)) (Ideal.mem_map_of_mem _ hs_mem)

lemma comap_coprime_of_coprime
    (hf : Function.Injective (algebraMap A B))
    {c J : Ideal B}
    (hc_range : ∀ b ∈ c, b ∈ (algebraMap A B).range)
    (hcop : IsCoprime J c) :
    IsCoprime (J.comap (algebraMap A B)) (c.comap (algebraMap A B)) := by
  rw [Ideal.isCoprime_iff_sup_eq] at hcop ⊢
  have hone : (1 : B) ∈ J ⊔ c := hcop.ge Submodule.mem_top
  obtain ⟨j, hj, d, hd, hjd⟩ := Submodule.mem_sup.mp hone
  obtain ⟨a, ha⟩ := hc_range d hd
  have hj_range : j ∈ (algebraMap A B).range := by
    refine ⟨1 - a, ?_⟩
    rw [map_sub, map_one, ha, ← hjd]
    ring
  obtain ⟨r, hr⟩ := hj_range
  apply top_unique
  intro x hx
  have hx' : x = x * r + x * a := by
    apply hf
    rw [map_add, map_mul, map_mul, hr, ha, ← mul_add, hjd, mul_one]
  rw [hx']
  apply Submodule.add_mem
  · exact (J.comap (algebraMap A B) ⊔ c.comap (algebraMap A B)).mul_mem_left x
      (show r ∈ J.comap (algebraMap A B) ⊔ c.comap (algebraMap A B) from
        le_sup_left (a := J.comap (algebraMap A B)) (b := c.comap (algebraMap A B))
          (show r ∈ J.comap (algebraMap A B) by simpa [Ideal.mem_comap, hr]))
  · exact (J.comap (algebraMap A B) ⊔ c.comap (algebraMap A B)).mul_mem_left x
      (show a ∈ J.comap (algebraMap A B) ⊔ c.comap (algebraMap A B) from
        le_sup_right (a := J.comap (algebraMap A B)) (b := c.comap (algebraMap A B))
          (show a ∈ c.comap (algebraMap A B) by simpa [Ideal.mem_comap, ha]))

end ConductorIdeal

end Neukirch_ANT_I_12_9.I_12_9


namespace Neukirch_ANT_I_12_9.I_12_9.ConductorIdeal

open scoped Classical

variable {A B K : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
variable [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
variable [IsScalarTower A B K] [IsFractionRing A K] [IsFractionRing B K]
variable [IsDedekindDomain B]

lemma coeIdeal_comap_isUnit_of_coprime
    {c J : Ideal B}
    (hc_range : ∀ b ∈ c, b ∈ (algebraMap A B).range)
    (hc_mul : ∀ b ∈ c, ∀ z : B, b * z ∈ (algebraMap A B).range)
    (hcop : IsCoprime J c) (hJ : J ≠ ⊥) :
    IsUnit ((J.comap (algebraMap A B)) : FractionalIdeal (nonZeroDivisors A) K) := by
  let I : Ideal A := J.comap (algebraMap A B)
  let JB : FractionalIdeal (nonZeroDivisors B) K := J
  let IA : FractionalIdeal (nonZeroDivisors A) K := I
  have hJB0 : JB ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hJ
  have hIA0 : IA ≠ 0 := by
    rw [FractionalIdeal.coeIdeal_ne_zero]
    intro hI
    apply hJ
    rw [eq_bot_iff]
    intro z hz
    have hone : (1 : B) ∈ J ⊔ c := by
      rw [Ideal.isCoprime_iff_sup_eq.mp hcop]
      exact Submodule.mem_top
    obtain ⟨j, hj, d, hd, hjd⟩ := Submodule.mem_sup.mp hone
    obtain ⟨a, ha⟩ := hc_range d hd
    have hj_range : j ∈ (algebraMap A B).range := by
      refine ⟨1 - a, ?_⟩
      rw [map_sub, map_one, ha, ← hjd]
      ring
    obtain ⟨r, hr⟩ := hj_range
    have hrI : r ∈ I := by
      change algebraMap A B r ∈ J
      rwa [hr]
    rw [hI] at hrI
    have hr0 : r = 0 := by simpa using hrI
    have hj0 : j = 0 := by rw [← hr, hr0, map_zero]
    rw [hj0, zero_add] at hjd
    have hzrange := hc_mul d hd z
    obtain ⟨s, hs⟩ := hzrange
    have hsI : s ∈ I := by
      change algebraMap A B s ∈ J
      rw [hs]
      exact J.mul_mem_left d hz
    rw [hI] at hsI
    have hs0 : s = 0 := by simpa using hsI
    have hd1 : d = 1 := hjd
    have hdz0 : d * z = 0 := by rw [← hs, hs0, map_zero]
    have : z = 0 := by simpa [hd1] using hdz0
    simpa [this]
  rw [← FractionalIdeal.mul_inv_cancel_iff_isUnit K]
  apply le_antisymm FractionalIdeal.mul_one_div_le_one
  rw [FractionalIdeal.one_le]
  have hone : (1 : B) ∈ J ⊔ c := by
    rw [Ideal.isCoprime_iff_sup_eq.mp hcop]
    exact Submodule.mem_top
  obtain ⟨j, hj, d, hd, hjd⟩ := Submodule.mem_sup.mp hone
  obtain ⟨a, ha⟩ := hc_range d hd
  have hj_range : j ∈ (algebraMap A B).range := by
    refine ⟨1 - a, ?_⟩
    rw [map_sub, map_one, ha, ← hjd]
    ring
  obtain ⟨r, hr⟩ := hj_range
  have hrI : r ∈ I := by
    change algebraMap A B r ∈ J
    rwa [hr]
  have h1inv : (1 : K) ∈ IA⁻¹ := by
    rw [FractionalIdeal.mem_inv_iff hIA0]
    intro y hy
    rw [one_mul]
    exact FractionalIdeal.coeIdeal_le_one hy
  have hj_mem : algebraMap B K j ∈ IA * IA⁻¹ := by
    rw [← hr, ← IsScalarTower.algebraMap_apply A B K]
    have := FractionalIdeal.mul_mem_mul
      (FractionalIdeal.mem_coeIdeal_of_mem (nonZeroDivisors A) hrI) h1inv
    rwa [mul_one] at this
  have hdj_mem : algebraMap B K (d * j) ∈ IA * IA⁻¹ := by
    obtain ⟨s, hs⟩ := hc_mul d hd j
    have hsI : s ∈ I := by
      change algebraMap A B s ∈ J
      rw [hs]
      exact J.mul_mem_left d hj
    rw [← hs, ← IsScalarTower.algebraMap_apply A B K]
    change algebraMap A K s ∈ IA * IA⁻¹
    have := FractionalIdeal.mul_mem_mul
      (FractionalIdeal.mem_coeIdeal_of_mem (nonZeroDivisors A) hsI) h1inv
    rwa [mul_one] at this
  have hJB : JB * JB⁻¹ = 1 := mul_inv_cancel₀ hJB0
  have honeJB : (1 : K) ∈ JB * JB⁻¹ := by rw [hJB, FractionalIdeal.mem_one_iff]; exact ⟨1, map_one _⟩
  have hd2_mem : algebraMap B K (d ^ 2) ∈ IA * IA⁻¹ := by
    rw [← one_mul (algebraMap B K (d ^ 2))]
    rw [← FractionalIdeal.mem_coe, FractionalIdeal.coe_mul] at honeJB
    refine Submodule.mul_induction_on honeJB ?_ ?_
    · intro z hz x hx
      obtain ⟨zB, hzB, hz_eq⟩ :=
        (FractionalIdeal.mem_coeIdeal (nonZeroDivisors B)).mp hz
      rw [← hz_eq, map_pow, pow_two]
      ring_nf
      have hdz_range := hc_mul d hd zB
      obtain ⟨q, hq⟩ := hdz_range
      have hqI : q ∈ I := by
        change algebraMap A B q ∈ J
        rw [hq]
        exact J.mul_mem_left d hzB
      have hdx_inv : algebraMap B K d * x ∈ IA⁻¹ := by
        rw [FractionalIdeal.mem_inv_iff hIA0]
        intro y hy
        obtain ⟨yA, hyA, hy_eq⟩ :=
          (FractionalIdeal.mem_coeIdeal (nonZeroDivisors A)).mp hy
        have hyJ : algebraMap B K (algebraMap A B yA) ∈ JB := by
          exact FractionalIdeal.mem_coeIdeal_of_mem (nonZeroDivisors B)
            (show algebraMap A B yA ∈ J from hyA)
        have hxy : x * algebraMap B K (algebraMap A B yA) ∈ (1 : FractionalIdeal (nonZeroDivisors B) K) :=
          (FractionalIdeal.mem_inv_iff hJB0).mp hx _ hyJ
        obtain ⟨w, hw⟩ := (FractionalIdeal.mem_one_iff (nonZeroDivisors B)).mp hxy
        obtain ⟨q, hq'⟩ := hc_mul d hd w
        rw [FractionalIdeal.mem_one_iff]
        refine ⟨q, ?_⟩
        calc
          algebraMap A K q = algebraMap B K (algebraMap A B q) :=
            IsScalarTower.algebraMap_apply A B K q
          _ = algebraMap B K (d * w) := by rw [hq']
          _ = algebraMap B K d * algebraMap B K w := by rw [map_mul]
          _ = algebraMap B K d * (x * algebraMap B K (algebraMap A B yA)) := by rw [hw]
          _ = algebraMap B K d * x * y := by
            rw [← IsScalarTower.algebraMap_apply A B K yA, hy_eq]
            ring
      have hprod := FractionalIdeal.mul_mem_mul
        (FractionalIdeal.mem_coeIdeal_of_mem (nonZeroDivisors A) hqI) hdx_inv
      have hqK : algebraMap A K q = algebraMap B K d * algebraMap B K zB := by
        calc
          algebraMap A K q = algebraMap B K (algebraMap A B q) :=
            IsScalarTower.algebraMap_apply A B K q
          _ = algebraMap B K (d * zB) := by rw [hq]
          _ = _ := by rw [map_mul]
      rw [hqK] at hprod
      convert hprod using 1 <;> ring
    · intro x y ihx ihy
      rw [add_mul]
      exact (IA * IA⁻¹ : FractionalIdeal (nonZeroDivisors A) K).1.add_mem ihx ihy
  have hsum : (1 : B) = j + d * j + d ^ 2 := by
    calc
      (1 : B) = (j + d) ^ 2 := by rw [hjd, one_pow]
      _ = j + d * j + d ^ 2 := by rw [show j = 1 - d by linear_combination hjd]; ring
  rw [← map_one (algebraMap B K), hsum, map_add, map_add]
  exact (IA * IA⁻¹ : FractionalIdeal (nonZeroDivisors A) K).1.add_mem
    ((IA * IA⁻¹ : FractionalIdeal (nonZeroDivisors A) K).1.add_mem hj_mem hdj_mem) hd2_mem

end Neukirch_ANT_I_12_9.I_12_9.ConductorIdeal

variable {A B K : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
  [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
  [IsScalarTower A B K] [IsFractionRing A K] [IsFractionRing B K]

set_option maxHeartbeats 800000 in
lemma equivPic_mk0 [IsDedekindDomain B] (J : Ideal B) (hJ : J ≠ ⊥) :
    (ClassGroup.equivPic B) (ClassGroup.mk0 ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ⟩) =
      Submodule.unitsToPic B (FractionRing B) (FractionalIdeal.unitsMulEquivSubmodule
        (FractionalIdeal.mk0 (FractionRing B) ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ⟩)) := by
  let U := FractionalIdeal.mk0 (FractionRing B)
    ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ⟩
  change (ClassGroup.equivPic B) (ClassGroup.mk U) = _
  rw [← ClassGroup.Quot_mk_eq_mk]
  unfold ClassGroup.equivPic
  simp only [MulEquiv.trans_apply]
  unfold ClassGroup.mulEquivUnitsSubmoduleQuotRange
  rw [show Quot.mk _ U = (QuotientGroup.mk' _) U by rfl]
  unfold QuotientGroup.congr
  rfl

noncomputable def contractionToIdeal {I : Ideal A} {J : Ideal B}
    (hmap : I.map (algebraMap A B) = J) : I →ₗ[A] J where
  toFun x := ⟨algebraMap A B x, by rw [← hmap]; exact Ideal.mem_map_of_mem _ x.2⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' r x := Subtype.ext (by simp [Algebra.smul_def])

lemma contractionToIdeal_surjective {I : Ideal A} {J : Ideal B}
    (hmap : I.map (algebraMap A B) = J) :
    Function.Surjective ((contractionToIdeal hmap).liftBaseChange B) := by
  rintro ⟨y, hy⟩
  have hy' : y ∈ I.map (algebraMap A B) := by simpa [hmap] using hy
  change y ∈ Ideal.span (algebraMap A B '' (I : Set A)) at hy'
  let P : ∀ z : B, z ∈ Ideal.span (algebraMap A B '' (I : Set A)) → Prop :=
    fun z hz => ∀ hzJ : z ∈ J,
      ∃ w, (contractionToIdeal hmap).liftBaseChange B w = (⟨z, hzJ⟩ : J)
  have hP : P y hy' := by
    induction hy' using Submodule.span_induction with
    | mem z hz =>
        rintro hzJ
        obtain ⟨x, hx, rfl⟩ := hz
        refine ⟨1 ⊗ₜ (⟨x, hx⟩ : I), ?_⟩
        apply Subtype.ext
        simp [contractionToIdeal]
    | zero => intro hzJ; refine ⟨0, ?_⟩; apply Subtype.ext; simp
    | add x y _ _ ihx ihy =>
        intro hxyJ
        obtain ⟨x', hx'⟩ := ihx (by
          have : x ∈ I.map (algebraMap A B) := by assumption
          simpa [hmap] using this) (by
          have : x ∈ I.map (algebraMap A B) := by assumption
          simpa [hmap] using this)
        obtain ⟨y', hy'⟩ := ihy (by
          have : y ∈ I.map (algebraMap A B) := by assumption
          simpa [hmap] using this) (by
          have : y ∈ I.map (algebraMap A B) := by assumption
          simpa [hmap] using this)
        refine ⟨x' + y', ?_⟩
        apply Subtype.ext
        simp only [map_add, hx', hy', Submodule.coe_add]
    | smul b x _ ihx =>
        intro hbxJ
        obtain ⟨x', hx'⟩ := ihx (by
          have : x ∈ I.map (algebraMap A B) := by assumption
          simpa [hmap] using this) (by
          have : x ∈ I.map (algebraMap A B) := by assumption
          simpa [hmap] using this)
        refine ⟨b • x', ?_⟩
        apply Subtype.ext
        simp only [map_smul, hx', Submodule.coe_smul, Algebra.smul_def]
  exact hP hy

noncomputable def idealLocalizationEquiv (J : Ideal B) :
    (↑(J : FractionalIdeal (nonZeroDivisors B) K) : Submodule B K) ≃ₗ[B] J where
  toFun x := ⟨Classical.choose ((FractionalIdeal.mem_coeIdeal (nonZeroDivisors B)).mp x.2),
    (Classical.choose_spec ((FractionalIdeal.mem_coeIdeal (nonZeroDivisors B)).mp x.2)).1⟩
  invFun y := ⟨algebraMap B K y, FractionalIdeal.mem_coeIdeal_of_mem _ y.2⟩
  left_inv x := by
    apply Subtype.ext
    exact (Classical.choose_spec ((FractionalIdeal.mem_coeIdeal (nonZeroDivisors B)).mp x.2)).2
  right_inv y := by
    apply Subtype.ext
    exact (FaithfulSMul.algebraMap_injective B K)
      (Classical.choose_spec ((FractionalIdeal.mem_coeIdeal (nonZeroDivisors B)).mp
        (FractionalIdeal.mem_coeIdeal_of_mem (nonZeroDivisors B) y.2))).2
  map_add' x y := by
    apply Subtype.ext
    apply (FaithfulSMul.algebraMap_injective B K)
    simp only [Submodule.coe_add, map_add]
    rw [(Classical.choose_spec ((FractionalIdeal.mem_coeIdeal (nonZeroDivisors B)).mp (x+y).2)).2,
      (Classical.choose_spec ((FractionalIdeal.mem_coeIdeal (nonZeroDivisors B)).mp x.2)).2,
      (Classical.choose_spec ((FractionalIdeal.mem_coeIdeal (nonZeroDivisors B)).mp y.2)).2]
    rfl
  map_smul' r x := by
    apply Subtype.ext
    apply (FaithfulSMul.algebraMap_injective B K)
    have hleft := (Classical.choose_spec
      ((FractionalIdeal.mem_coeIdeal (nonZeroDivisors B)).mp (r • x).2)).2
    have hx := (Classical.choose_spec
      ((FractionalIdeal.mem_coeIdeal (nonZeroDivisors B)).mp x.2)).2
    calc
      algebraMap B K (Classical.choose
          ((FractionalIdeal.mem_coeIdeal (nonZeroDivisors B)).mp (r • x).2))
          = (r • x : K) := hleft
      _ = algebraMap B K r * (x : K) := by rw [Algebra.smul_def]
      _ = algebraMap B K r *
          algebraMap B K (Classical.choose
            ((FractionalIdeal.mem_coeIdeal (nonZeroDivisors B)).mp x.2)) := by rw [hx]
      _ = algebraMap B K
          (r * Classical.choose ((FractionalIdeal.mem_coeIdeal (nonZeroDivisors B)).mp x.2)) := by rw [map_mul]
      _ = _ := by rfl

lemma pic_map_of_ideal
    [IsDedekindDomain B]
    {I : Ideal A} {J : Ideal B} (hI : IsUnit ((I : FractionalIdeal (nonZeroDivisors A) K)))
    (hJ : J ≠ ⊥) (hmap : I.map (algebraMap A B) = J) :
    CommRing.Pic.mapAlgebra A B
      (Submodule.unitsToPic A K (FractionalIdeal.unitsMulEquivSubmodule hI.unit)) =
      (ClassGroup.equivPic B) (ClassGroup.mk0 ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ⟩) := by
  rw [equivPic_mk0 J hJ]
  rw [CommRing.Pic.mapAlgebra_apply, Submodule.unitsToPic_apply,
    Submodule.unitsToPic_apply, CommRing.Pic.mk_eq_iff]
  let eJ : (FractionalIdeal.unitsMulEquivSubmodule
      (FractionalIdeal.mk0 (FractionRing B) ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ⟩) :
      Submodule B (FractionRing B)) ≃ₗ[B] J := idealLocalizationEquiv (K := FractionRing B) J
  have hfrac : (hI.unit : FractionalIdeal (nonZeroDivisors A) K) = I := hI.unit_spec
  have hsub : (FractionalIdeal.unitsMulEquivSubmodule hI.unit : Submodule A K) =
      ((I : FractionalIdeal (nonZeroDivisors A) K) : Submodule A K) :=
    congrArg FractionalIdeal.coeToSubmodule hfrac
  have eI : (FractionalIdeal.unitsMulEquivSubmodule hI.unit : Submodule A K) ≃ₗ[A] I :=
    LinearEquiv.ofEq _ _ hsub ≪≫ₗ idealLocalizationEquiv (B := A) (K := K) I
  letI : Module.Invertible A I := .congr eI
  letI : Module.Invertible B J := .congr eJ
  let eSrc :
      (Submodule.unitsToPic A K (FractionalIdeal.unitsMulEquivSubmodule hI.unit)).AsModule ≃ₗ[A]
        (FractionalIdeal.unitsMulEquivSubmodule hI.unit : Submodule A K) :=
    (CommRing.Pic.mk_eq_iff.mp rfl).some.symm
  let eTgt :
      (Submodule.unitsToPic B (FractionRing B)
        (FractionalIdeal.unitsMulEquivSubmodule
          (FractionalIdeal.mk0 (FractionRing B)
            ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ⟩))).AsModule ≃ₗ[B]
        (FractionalIdeal.unitsMulEquivSubmodule
          (FractionalIdeal.mk0 (FractionRing B)
            ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ⟩) : Submodule B (FractionRing B)) :=
    (CommRing.Pic.mk_eq_iff.mp rfl).some.symm
  exact ⟨LinearEquiv.baseChange A B _ _ eSrc ≪≫ₗ
    LinearEquiv.baseChange A B _ _ eI ≪≫ₗ
    LinearEquiv.ofBijective ((contractionToIdeal hmap).liftBaseChange B)
      (Module.Invertible.bijective_of_surjective (contractionToIdeal_surjective hmap)) ≪≫ₗ
    eJ.symm ≪≫ₗ eTgt.symm⟩


variable {R K : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K]

set_option synthInstance.maxHeartbeats 100000 in
lemma pic_mapAlgebra_surjective
    (hd : ∀ p : Ideal R, p ≠ ⊥ → p.IsPrime → p.IsMaximal)
    (hfg : Module.Finite R (integralClosure R K)) :
    Function.Surjective (CommRing.Pic.mapAlgebra R (integralClosure R K)) := by
  let S := integralClosure R K
  let 𝔠 := conductor (R := R) (K := K)
  have h𝔠0 : 𝔠 ≠ ⊥ := conductor_ne_bot (R := R) (K := K) hfg
  letI : Ring.DimensionLEOne R := ⟨fun {p} => hd p⟩
  letI : IsNoetherianRing S := IsNoetherianRing.of_finite R S
  letI : Algebra.IsAlgebraic R K :=
    (IsFractionRing.comap_isAlgebraic_iff (A := R) (K := K) (C := K)).mpr inferInstance
  letI : IsFractionRing S K := integralClosure.isFractionRing_of_algebraic (A := R)
    (fun x hx => IsFractionRing.injective R K (hx.trans (map_zero _).symm))
  letI : IsIntegrallyClosed S := (isIntegrallyClosed_iff K).mpr fun {x} hx =>
    IsIntegralClosure.isIntegral_iff.mp hx
  letI : IsDedekindRing S := (isDedekindRing_iff (A := S) K).mpr
    ⟨inferInstance, inferInstance, fun {x} => (isIntegrallyClosed_iff K).mp inferInstance⟩
  letI : IsDedekindDomain S := inferInstance
  intro P
  let c : ClassGroup S := (ClassGroup.equivPic S).symm P
  obtain ⟨J, hJ, hJclass, hJcop⟩ :=
    Neukirch_ANT_I_12_9.I_12_9.exists_coprime_ideal_representative c 𝔠 h𝔠0
  let I := J.comap (algebraMap R S)
  have hIunit : IsUnit ((I : Ideal R) : FractionalIdeal (nonZeroDivisors R) K) :=
    Neukirch_ANT_I_12_9.I_12_9.ConductorIdeal.coeIdeal_comap_isUnit_of_coprime
      (K := K) (c := 𝔠) (J := J)
      (fun b hb => conductor_mem_range hb)
      (fun b hb z => hb.2 z) hJcop hJ
  have hmap : I.map (algebraMap R S) = J :=
    Neukirch_ANT_I_12_9.I_12_9.ConductorIdeal.map_comap_eq_of_coprime
      (c := 𝔠) (J := J) (fun b hb => conductor_mem_range hb)
      (fun b hb z => hb.2 z) hJcop
  refine ⟨Submodule.unitsToPic R K
    (FractionalIdeal.unitsMulEquivSubmodule hIunit.unit), ?_⟩
  rw [pic_map_of_ideal hIunit hJ hmap, hJclass]
  exact (ClassGroup.equivPic S).apply_symm_apply P


namespace ConductorSquare

open TensorProduct

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

def glueSubmodule (𝔠 : Ideal B) (u : B ⧸ 𝔠) : Submodule A B where
  carrier := {x | ∃ a : A, u * Ideal.Quotient.mk 𝔠 x = Ideal.Quotient.mk 𝔠 (algebraMap A B a)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨a', ha'⟩
    exact ⟨a + a', by rw [map_add, mul_add, ha, ha', map_add, map_add]⟩
  smul_mem' := by
    rintro r x ⟨a, ha⟩
    refine ⟨r * a, ?_⟩
    rw [Algebra.smul_def, map_mul, mul_left_comm, ha, ← map_mul, ← map_mul]

variable (𝔠 : Ideal B)

lemma mem_glueSubmodule {u : B ⧸ 𝔠} {x : B} :
    x ∈ glueSubmodule (A := A) 𝔠 u ↔
      ∃ a : A, u * Ideal.Quotient.mk 𝔠 x = Ideal.Quotient.mk 𝔠 (algebraMap A B a) :=
  Iff.rfl

lemma mem_glueSubmodule_of_mem {u : B ⧸ 𝔠} {x : B} (hx : x ∈ 𝔠) :
    x ∈ glueSubmodule (A := A) 𝔠 u :=
  ⟨0, by rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, mul_zero, map_zero, map_zero]⟩

lemma glueSubmodule_mul_le (u v : B ⧸ 𝔠) :
    glueSubmodule (A := A) 𝔠 u * glueSubmodule 𝔠 v ≤ glueSubmodule 𝔠 (u * v) := by
  rw [Submodule.mul_le]
  rintro x ⟨a, ha⟩ y ⟨b, hb⟩
  refine ⟨a * b, ?_⟩
  rw [map_mul, mul_mul_mul_comm, ha, hb, ← map_mul, ← map_mul]

section conductor

variable {𝔠}
variable (h𝔠 : ∀ b ∈ 𝔠, b ∈ Set.range (algebraMap A B))
include h𝔠

lemma exists_eq_of_mk_eq {x : B} {a : A}
    (h : Ideal.Quotient.mk 𝔠 x = Ideal.Quotient.mk 𝔠 (algebraMap A B a)) :
    ∃ a' : A, algebraMap A B a' = x := by
  rw [Ideal.Quotient.eq] at h
  obtain ⟨c, hc⟩ := h𝔠 _ h
  exact ⟨a + c, by rw [map_add, hc, add_sub_cancel]⟩

lemma glueSubmodule_one : glueSubmodule (A := A) 𝔠 1 = 1 := by
  ext x
  rw [mem_glueSubmodule, Submodule.mem_one]
  constructor
  · rintro ⟨a, ha⟩
    rw [one_mul] at ha
    exact exists_eq_of_mk_eq h𝔠 ha
  · rintro ⟨a, rfl⟩
    exact ⟨a, by rw [one_mul]⟩

variable [FaithfulSMul A B]

omit [FaithfulSMul A B] in

lemma le_glueSubmodule_mul (u : (B ⧸ 𝔠)ˣ) :
    (𝔠.restrictScalars A : Submodule A B) ≤
      glueSubmodule (A := A) 𝔠 (u : B ⧸ 𝔠) * glueSubmodule 𝔠 (↑u⁻¹ : B ⧸ 𝔠) := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : B ⧸ 𝔠)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (u : B ⧸ 𝔠)
  have hxmem : x ∈ glueSubmodule (A := A) 𝔠 (u : B ⧸ 𝔠) :=
    ⟨1, by rw [hx, Units.mul_inv, map_one, map_one]⟩
  have hymem : y ∈ glueSubmodule (A := A) 𝔠 (↑u⁻¹ : B ⧸ 𝔠) :=
    ⟨1, by rw [hy, Units.inv_mul, map_one, map_one]⟩

  have hc : x * y - 1 ∈ 𝔠 := by
    rw [← Ideal.Quotient.eq, map_mul, hx, hy, Units.inv_mul, map_one]
  intro z hz
  change z ∈ 𝔠 at hz
  have hz1 : z * x * y ∈ glueSubmodule (A := A) 𝔠 (u : B ⧸ 𝔠) * glueSubmodule 𝔠 (↑u⁻¹ : B ⧸ 𝔠) :=
    Submodule.mul_mem_mul (mem_glueSubmodule_of_mem 𝔠 (𝔠.mul_mem_right _ hz)) hymem
  have hz2 : z * (x * y - 1) ∈
      glueSubmodule (A := A) 𝔠 (u : B ⧸ 𝔠) * glueSubmodule 𝔠 (↑u⁻¹ : B ⧸ 𝔠) :=
    Submodule.mul_mem_mul (mem_glueSubmodule_of_mem 𝔠 hz) (mem_glueSubmodule_of_mem 𝔠 hc)
  have : z = z * x * y - z * (x * y - 1) := by ring
  rw [this]
  exact sub_mem hz1 hz2

lemma glueSubmodule_mul_inv (u : (B ⧸ 𝔠)ˣ) :
    glueSubmodule (A := A) 𝔠 (u : B ⧸ 𝔠) * glueSubmodule 𝔠 (↑u⁻¹ : B ⧸ 𝔠) = 1 := by
  apply le_antisymm
  · calc _ ≤ glueSubmodule (A := A) 𝔠 ((u : B ⧸ 𝔠) * ↑u⁻¹) := glueSubmodule_mul_le 𝔠 _ _
      _ = 1 := by rw [Units.mul_inv, glueSubmodule_one h𝔠]
  ·
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : B ⧸ 𝔠)
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (u : B ⧸ 𝔠)
    have hxmem : x ∈ glueSubmodule (A := A) 𝔠 (u : B ⧸ 𝔠) :=
      ⟨1, by rw [hx, Units.mul_inv, map_one, map_one]⟩
    have hymem : y ∈ glueSubmodule (A := A) 𝔠 (↑u⁻¹ : B ⧸ 𝔠) :=
      ⟨1, by rw [hy, Units.inv_mul, map_one, map_one]⟩
    have hc : x * y - 1 ∈ 𝔠 := by
      rw [← Ideal.Quotient.eq, map_mul, hx, hy, Units.inv_mul, map_one]
    have h1 : (1 : B) ∈
        glueSubmodule (A := A) 𝔠 (u : B ⧸ 𝔠) * glueSubmodule 𝔠 (↑u⁻¹ : B ⧸ 𝔠) := by
      have : (1 : B) = x * y - (x * y - 1) := by ring
      rw [this]
      exact sub_mem (Submodule.mul_mem_mul hxmem hymem) (le_glueSubmodule_mul h𝔠 u hc)
    rw [Submodule.one_le]
    exact h1

noncomputable def glueUnits : (B ⧸ 𝔠)ˣ →* (Submodule A B)ˣ where
  toFun u :=
    { val := glueSubmodule 𝔠 (u : B ⧸ 𝔠)
      inv := glueSubmodule 𝔠 (↑u⁻¹ : B ⧸ 𝔠)
      val_inv := glueSubmodule_mul_inv h𝔠 u
      inv_val := by rw [mul_comm]; exact glueSubmodule_mul_inv h𝔠 u }
  map_one' := Units.ext (by simp only [Units.val_one]; exact glueSubmodule_one h𝔠)
  map_mul' u v := by
    apply Units.ext
    simp only [Units.val_mul]
    apply le_antisymm
    ·
      have h1 : glueSubmodule (A := A) 𝔠 (↑v⁻¹ : B ⧸ 𝔠) * glueSubmodule 𝔠 (v : B ⧸ 𝔠) = 1 := by
        rw [mul_comm]; exact glueSubmodule_mul_inv h𝔠 v
      calc glueSubmodule (A := A) 𝔠 ((u : B ⧸ 𝔠) * v)
          = glueSubmodule 𝔠 ((u : B ⧸ 𝔠) * v) *
              (glueSubmodule 𝔠 (↑v⁻¹ : B ⧸ 𝔠) * glueSubmodule 𝔠 (v : B ⧸ 𝔠)) := by
            rw [h1, mul_one]
        _ = glueSubmodule 𝔠 ((u : B ⧸ 𝔠) * v) * glueSubmodule 𝔠 (↑v⁻¹ : B ⧸ 𝔠) *
              glueSubmodule 𝔠 (v : B ⧸ 𝔠) := by rw [mul_assoc]
        _ ≤ glueSubmodule 𝔠 ((u : B ⧸ 𝔠) * v * ↑v⁻¹) * glueSubmodule 𝔠 (v : B ⧸ 𝔠) :=
            Submodule.mul_le.mpr fun m hm n hn =>
              Submodule.mul_mem_mul (glueSubmodule_mul_le 𝔠 _ _ hm) hn
        _ = glueSubmodule 𝔠 (u : B ⧸ 𝔠) * glueSubmodule 𝔠 (v : B ⧸ 𝔠) := by
            rw [Units.mul_inv_cancel_right]
    · exact glueSubmodule_mul_le 𝔠 _ _

@[scoped simp] lemma val_glueUnits (u : (B ⧸ 𝔠)ˣ) :
    (glueUnits h𝔠 u : Submodule A B) = glueSubmodule 𝔠 (u : B ⧸ 𝔠) := rfl

noncomputable def boundary : (B ⧸ 𝔠)ˣ →* CommRing.Pic A :=
  (Submodule.unitsToPic A B).comp (glueUnits h𝔠)

lemma boundary_apply (u : (B ⧸ 𝔠)ˣ) :
    boundary h𝔠 u = Submodule.unitsToPic A B (glueUnits h𝔠 u) := rfl

noncomputable def boundaryEquiv (u : (B ⧸ 𝔠)ˣ) :
    (boundary h𝔠 u : CommRing.Pic A) ≃ₗ[A] ↥(glueSubmodule (A := A) 𝔠 (u : B ⧸ 𝔠)) :=
  Submodule.unitsToPicEquiv (glueUnits h𝔠 u)

local notation "𝔠A" => Ideal.comap (algebraMap A B) 𝔠

lemma glueSubmodule_eq_span_of_eq (u : B ⧸ 𝔠) (s : Bˣ) (a : (A ⧸ 𝔠A)ˣ)
    (hu : u = Ideal.quotientMap 𝔠 (algebraMap A B) le_rfl (a : A ⧸ 𝔠A) *
      Ideal.Quotient.mk 𝔠 (s : B)) :
    glueSubmodule (A := A) 𝔠 u = Submodule.span A {((s⁻¹ : Bˣ) : B)} := by
  obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective (a : A ⧸ 𝔠A)
  obtain ⟨a₁, ha₁⟩ := Ideal.Quotient.mk_surjective (↑a⁻¹ : A ⧸ 𝔠A)
  have h01 : Ideal.Quotient.mk 𝔠 (algebraMap A B a₁) * Ideal.Quotient.mk 𝔠 (algebraMap A B a₀) = 1 := by
    rw [← Ideal.quotientMap_mk (I := 𝔠) (f := algebraMap A B) (H := le_rfl),
      ← Ideal.quotientMap_mk (I := 𝔠) (f := algebraMap A B) (H := le_rfl), ha₀, ha₁, ← map_mul,
      Units.inv_mul, map_one]
  ext x
  rw [mem_glueSubmodule, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    rw [hu, ← ha₀, Ideal.quotientMap_mk] at hc

    have hc' : Ideal.Quotient.mk 𝔠 ((s : B) * x) =
        Ideal.Quotient.mk 𝔠 (algebraMap A B (a₁ * c)) := by
      have := congrArg (fun z => Ideal.Quotient.mk 𝔠 (algebraMap A B a₁) * z) hc
      simpa only [← mul_assoc, h01, one_mul, map_mul] using this
    obtain ⟨a', ha'⟩ := exists_eq_of_mk_eq h𝔠 hc'
    refine ⟨a', ?_⟩
    rw [Algebra.smul_def, ha', mul_comm, Units.inv_mul_cancel_left]
  · rintro ⟨c, rfl⟩
    refine ⟨a₀ * c, ?_⟩
    rw [hu, ← ha₀, Ideal.quotientMap_mk, Algebra.smul_def, ← map_mul, ← map_mul,
      mul_mul_mul_comm, Units.mul_inv, mul_one, ← map_mul]

lemma boundary_eq_one_iff (u : (B ⧸ 𝔠)ˣ) :
    boundary h𝔠 u = 1 ↔
      ∃ (t : Bˣ) (a : (A ⧸ 𝔠A)ˣ),
        (u : B ⧸ 𝔠) = Ideal.quotientMap 𝔠 (algebraMap A B) le_rfl (a : A ⧸ 𝔠A) *
          Ideal.Quotient.mk 𝔠 (t : B) := by
  have hker : boundary h𝔠 u = 1 ↔
      glueUnits h𝔠 u ∈ (Units.map (Submodule.spanSingleton A).toMonoidHom).range := by
    rw [← Submodule.ker_unitsToPic A B, MonoidHom.mem_ker]; rfl
  rw [hker]
  constructor
  · rintro ⟨t, ht⟩
    have hval : Submodule.span A {(t : B)} = glueSubmodule (A := A) 𝔠 (u : B ⧸ 𝔠) := by
      simpa using congrArg (fun w : (Submodule A B)ˣ => (w : Submodule A B)) ht
    have hinv : Submodule.span A {((t⁻¹ : Bˣ) : B)} =
        glueSubmodule (A := A) 𝔠 (↑u⁻¹ : B ⧸ 𝔠) := by
      have h__af := (congrArg (fun w : (Submodule A B)ˣ => (w : Submodule A B)) (congrArg (·⁻¹) ht))
      simp at h__af
      exact h__af
    have ht_mem : (t : B) ∈ glueSubmodule (A := A) 𝔠 (u : B ⧸ 𝔠) :=
      hval ▸ Submodule.mem_span_singleton_self _
    have hti_mem : ((t⁻¹ : Bˣ) : B) ∈ glueSubmodule (A := A) 𝔠 (↑u⁻¹ : B ⧸ 𝔠) :=
      hinv ▸ Submodule.mem_span_singleton_self _
    obtain ⟨a₀, ha₀⟩ := ht_mem
    obtain ⟨a₁, ha₁⟩ := hti_mem
    have hprod : Ideal.Quotient.mk (𝔠A) a₀ * Ideal.Quotient.mk (𝔠A) a₁ = 1 := by
      apply Ideal.quotientMap_injective (I := 𝔠) (f := algebraMap A B)
      rw [map_mul, map_one, Ideal.quotientMap_mk, Ideal.quotientMap_mk, ← ha₀, ← ha₁,
        mul_mul_mul_comm, Units.mul_inv, one_mul, ← map_mul, Units.mul_inv, map_one]
    refine ⟨t⁻¹, ⟨Ideal.Quotient.mk (𝔠A) a₀, Ideal.Quotient.mk (𝔠A) a₁, hprod,
      by rw [mul_comm]; exact hprod⟩, ?_⟩
    change (u : B ⧸ 𝔠) = Ideal.quotientMap 𝔠 (algebraMap A B) le_rfl (Ideal.Quotient.mk (𝔠A) a₀) *
      Ideal.Quotient.mk 𝔠 ((t⁻¹ : Bˣ) : B)
    rw [Ideal.quotientMap_mk, ← ha₀, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  · rintro ⟨s, a, hu⟩
    refine ⟨s⁻¹, Units.ext ?_⟩
    change Submodule.span A {((s⁻¹ : Bˣ) : B)} = glueSubmodule 𝔠 (u : B ⧸ 𝔠)
    rw [glueSubmodule_eq_span_of_eq h𝔠 (u : B ⧸ 𝔠) s a hu]

omit [FaithfulSMul A B] in
lemma exists_unit_eq (hinj : Function.Injective (algebraMap A B)) (t : Bˣ) (a : (A ⧸ 𝔠A)ˣ)
    (h : Ideal.Quotient.mk 𝔠 (t : B) =
      Ideal.quotientMap 𝔠 (algebraMap A B) le_rfl (a : A ⧸ 𝔠A)) :
    ∃ s : Aˣ, algebraMap A B s = t := by
  obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective (a : A ⧸ 𝔠A)
  obtain ⟨a₁, ha₁⟩ := Ideal.Quotient.mk_surjective (↑a⁻¹ : A ⧸ 𝔠A)
  have h1 : Ideal.Quotient.mk 𝔠 (t : B) *
      Ideal.quotientMap 𝔠 (algebraMap A B) le_rfl (↑a⁻¹ : A ⧸ 𝔠A) = 1 := by
    rw [h, ← map_mul, Units.mul_inv, map_one]
  have h' : Ideal.Quotient.mk 𝔠 ((t⁻¹ : Bˣ) : B) =
      Ideal.quotientMap 𝔠 (algebraMap A B) le_rfl (↑a⁻¹ : A ⧸ 𝔠A) := by
    calc Ideal.Quotient.mk 𝔠 ((t⁻¹ : Bˣ) : B)
        = Ideal.Quotient.mk 𝔠 ((t⁻¹ : Bˣ) : B) * (Ideal.Quotient.mk 𝔠 (t : B) *
            Ideal.quotientMap 𝔠 (algebraMap A B) le_rfl (↑a⁻¹ : A ⧸ 𝔠A)) := by
          rw [h1, mul_one]
      _ = Ideal.quotientMap 𝔠 (algebraMap A B) le_rfl (↑a⁻¹ : A ⧸ 𝔠A) := by
          rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  rw [← ha₀, Ideal.quotientMap_mk] at h
  rw [← ha₁, Ideal.quotientMap_mk] at h'
  obtain ⟨s₀, hs₀⟩ := exists_eq_of_mk_eq h𝔠 h
  obtain ⟨s₁, hs₁⟩ := exists_eq_of_mk_eq h𝔠 h'
  have hmul : s₀ * s₁ = 1 := hinj (by rw [map_mul, hs₀, hs₁, Units.mul_inv, map_one])
  exact ⟨⟨s₀, s₁, hmul, by rw [mul_comm]; exact hmul⟩, hs₀⟩

lemma mapAlgebra_boundary (u : (B ⧸ 𝔠)ˣ) :
    CommRing.Pic.mapAlgebra A B (boundary h𝔠 u) = 1 := by
  have : boundary h𝔠 u ∈ (Submodule.unitsToPic A B).range := ⟨glueUnits h𝔠 u, rfl⟩
  rw [Submodule.range_unitsToPic] at this
  exact this

omit [FaithfulSMul A B] h𝔠 in
lemma exists_of_coe_glueSubmodule (u : B ⧸ 𝔠) (x : ↥(glueSubmodule (A := A) 𝔠 u)) :
    ∃ a : A, u * Ideal.Quotient.mk 𝔠 (x : B) = Ideal.Quotient.mk 𝔠 (algebraMap A B a) :=
  x.2

omit [FaithfulSMul A B] h𝔠 in

noncomputable def glueValueFun (u : B ⧸ 𝔠) (x : ↥(glueSubmodule (A := A) 𝔠 u)) : A ⧸ 𝔠A :=
  Ideal.Quotient.mk (𝔠A) (Classical.choose (exists_of_coe_glueSubmodule u x))

omit [FaithfulSMul A B] h𝔠 in
lemma quotientMap_glueValueFun (u : B ⧸ 𝔠) (x : ↥(glueSubmodule (A := A) 𝔠 u)) :
    Ideal.quotientMap 𝔠 (algebraMap A B) le_rfl (glueValueFun u x) =
      u * Ideal.Quotient.mk 𝔠 (x : B) := by
  rw [glueValueFun, Ideal.quotientMap_mk]
  exact (Classical.choose_spec (exists_of_coe_glueSubmodule u x)).symm

omit [FaithfulSMul A B] h𝔠 in

noncomputable def glueValue (u : (B ⧸ 𝔠)ˣ) :
    ↥(glueSubmodule (A := A) 𝔠 (u : B ⧸ 𝔠)) →ₗ[A] (A ⧸ 𝔠A) where
  toFun := glueValueFun (u : B ⧸ 𝔠)
  map_add' x y := by
    apply Ideal.quotientMap_injective (I := 𝔠) (f := algebraMap A B)
    rw [map_add, quotientMap_glueValueFun, quotientMap_glueValueFun, quotientMap_glueValueFun,
      Submodule.coe_add, map_add, mul_add]
  map_smul' r x := by
    apply Ideal.quotientMap_injective (I := 𝔠) (f := algebraMap A B)
    rw [RingHom.id_apply, quotientMap_glueValueFun, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      map_mul, Ideal.quotientMap_mk, quotientMap_glueValueFun, Submodule.coe_smul, Algebra.smul_def,
      map_mul, mul_left_comm]

omit [FaithfulSMul A B] h𝔠 in
lemma quotientMap_glueValue (u : (B ⧸ 𝔠)ˣ) (x : ↥(glueSubmodule (A := A) 𝔠 (u : B ⧸ 𝔠))) :
    Ideal.quotientMap 𝔠 (algebraMap A B) le_rfl (glueValue (A := A) u x) =
      (u : B ⧸ 𝔠) * Ideal.Quotient.mk 𝔠 (x : B) :=
  quotientMap_glueValueFun _ x

lemma mem_smul_top_of_mem (u : (B ⧸ 𝔠)ˣ) (x : ↥(glueSubmodule (A := A) 𝔠 (u : B ⧸ 𝔠)))
    (hx : (x : B) ∈ 𝔠) :
    x ∈ (𝔠A) • (⊤ : Submodule A ↥(glueSubmodule (A := A) 𝔠 (u : B ⧸ 𝔠))) := by
  obtain ⟨x₀, hx₀⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : B ⧸ 𝔠)
  obtain ⟨y₀, hy₀⟩ := Ideal.Quotient.mk_surjective (u : B ⧸ 𝔠)
  have hx₀mem : x₀ ∈ glueSubmodule (A := A) 𝔠 (u : B ⧸ 𝔠) :=
    ⟨1, by rw [hx₀, Units.mul_inv, map_one, map_one]⟩
  have hc : x₀ * y₀ - 1 ∈ 𝔠 := by
    rw [← Ideal.Quotient.eq, map_mul, hx₀, hy₀, Units.inv_mul, map_one]
  obtain ⟨c₁, hc₁⟩ := h𝔠 _ (𝔠.mul_mem_right y₀ hx)
  obtain ⟨c₂, hc₂⟩ := h𝔠 _ hx
  have hc₁mem : c₁ ∈ 𝔠A := by
    rw [Ideal.mem_comap, hc₁]; exact 𝔠.mul_mem_right y₀ hx
  have hc₂mem : c₂ ∈ 𝔠A := by rw [Ideal.mem_comap, hc₂]; exact hx
  set X₀ : ↥(glueSubmodule (A := A) 𝔠 (u : B ⧸ 𝔠)) := ⟨x₀, hx₀mem⟩
  set C : ↥(glueSubmodule (A := A) 𝔠 (u : B ⧸ 𝔠)) := ⟨x₀ * y₀ - 1, mem_glueSubmodule_of_mem 𝔠 hc⟩
  have hdecomp : x = c₁ • X₀ - c₂ • C := by
    apply Subtype.ext
    rw [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_smul, Algebra.smul_def,
      Algebra.smul_def, hc₁, hc₂]
    change (x : B) = _ * x₀ - _ * (x₀ * y₀ - 1)
    ring
  rw [hdecomp]
  exact sub_mem (Submodule.smul_mem_smul hc₁mem Submodule.mem_top)
    (Submodule.smul_mem_smul hc₂mem Submodule.mem_top)

lemma bijective_liftBaseChange_glueValue (u : (B ⧸ 𝔠)ˣ) :
    Function.Bijective ((glueValue (A := A) u).liftBaseChange (A ⧸ 𝔠A)) := by
  set M := ↥(glueSubmodule (A := A) 𝔠 (u : B ⧸ 𝔠))
  set Φ := (glueValue (A := A) u).liftBaseChange (A ⧸ 𝔠A)

  have hsurj1 : ∀ z : (A ⧸ 𝔠A) ⊗[A] M, ∃ x : M, z = 1 ⊗ₜ x := fun z => by
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _
      (TensorProduct.quotTensorEquivQuotSMul M (𝔠A) z)
    refine ⟨x, ?_⟩
    apply (TensorProduct.quotTensorEquivQuotSMul M (𝔠A)).injective
    rw [← hx, TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨x, rfl⟩ := hsurj1 z
    rw [LinearMap.liftBaseChange_tmul, one_smul] at hz
    have hx : (x : B) ∈ 𝔠 := by
      have := quotientMap_glueValue (A := A) u x
      rw [hz, map_zero, eq_comm, Units.mul_right_eq_zero, Ideal.Quotient.eq_zero_iff_mem] at this
      exact this
    have hmem := mem_smul_top_of_mem h𝔠 u x hx
    apply (TensorProduct.quotTensorEquivQuotSMul M (𝔠A)).injective
    rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero,
      Submodule.Quotient.mk_eq_zero]
    exact hmem
  · obtain ⟨x₀, hx₀⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : B ⧸ 𝔠)
    have hx₀mem : x₀ ∈ glueSubmodule (A := A) 𝔠 (u : B ⧸ 𝔠) :=
      ⟨1, by rw [hx₀, Units.mul_inv, map_one, map_one]⟩
    have hval : glueValue (A := A) u ⟨x₀, hx₀mem⟩ = 1 := by
      apply Ideal.quotientMap_injective (I := 𝔠) (f := algebraMap A B)
      rw [quotientMap_glueValue, map_one]
      change (u : B ⧸ 𝔠) * Ideal.Quotient.mk 𝔠 x₀ = 1
      rw [hx₀, Units.mul_inv]
    intro a
    refine ⟨a ⊗ₜ ⟨x₀, hx₀mem⟩, ?_⟩
    rw [LinearMap.liftBaseChange_tmul, hval, smul_eq_mul, mul_one]

lemma mapAlgebra_quotient_boundary (u : (B ⧸ 𝔠)ˣ) :
    CommRing.Pic.mapAlgebra A (A ⧸ 𝔠A) (boundary h𝔠 u) = 1 := by
  rw [CommRing.Pic.mapAlgebra_apply, CommRing.Pic.mk_eq_one_iff]
  exact ⟨(LinearEquiv.baseChange A (A ⧸ 𝔠A) _ _ (boundaryEquiv h𝔠 u)) ≪≫ₗ
    LinearEquiv.ofBijective _ (bijective_liftBaseChange_glueValue h𝔠 u)⟩

lemma exists_glueSubmodule_eq (J : Submodule A B) (hJB : ⊤ * J = ⊤)
    (hfree : Nonempty ((A ⧸ 𝔠A) ⊗[A] ↥J ≃ₗ[A ⧸ 𝔠A] (A ⧸ 𝔠A))) :
    ∃ u : (B ⧸ 𝔠)ˣ, glueSubmodule (A := A) 𝔠 (u : B ⧸ 𝔠) = J := by
  obtain ⟨e'⟩ := hfree
  set q := TensorProduct.quotTensorEquivQuotSMul (↥J) (𝔠A)

  obtain ⟨g, hg⟩ := Submodule.Quotient.mk_surjective _ (q (e'.symm 1))
  have hg' : e'.symm 1 = 1 ⊗ₜ g := by
    apply q.injective; rw [← hg, TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]

  have hsmul : ∀ y : ↥J, y ∈ (𝔠A) • (⊤ : Submodule A ↥J) → (y : B) ∈ 𝔠 := by
    intro y hy
    refine Submodule.smul_induction_on hy (fun c hc j _ => ?_) (fun y z hy hz => ?_)
    · rw [Submodule.coe_smul, Algebra.smul_def]
      exact 𝔠.mul_mem_right _ (Ideal.mem_comap.mp hc)
    · rw [Submodule.coe_add]; exact add_mem hy hz

  have star : ∀ x : ↥J, ∃ a : A, (x : B) - algebraMap A B a * g ∈ 𝔠 := by
    intro x
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (e' (1 ⊗ₜ x))
    refine ⟨a, ?_⟩
    have h1 : (1 : A ⧸ 𝔠A) ⊗ₜ[A] x = Ideal.Quotient.mk (𝔠A) a ⊗ₜ[A] g := by
      calc (1 : A ⧸ 𝔠A) ⊗ₜ[A] x = e'.symm (e' (1 ⊗ₜ x)) := (e'.symm_apply_apply _).symm
        _ = e'.symm (Ideal.Quotient.mk (𝔠A) a • 1) := by rw [← ha, smul_eq_mul, mul_one]
        _ = Ideal.Quotient.mk (𝔠A) a • (1 ⊗ₜ g) := by rw [map_smul, hg']
        _ = Ideal.Quotient.mk (𝔠A) a ⊗ₜ[A] g := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have h2 : Submodule.Quotient.mk (p := (𝔠A) • (⊤ : Submodule A ↥J)) x =
        Submodule.Quotient.mk (a • g) := by
      rw [← TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, h1,
        TensorProduct.quotTensorEquivQuotSMul_mk_tmul]
    rw [Submodule.Quotient.eq] at h2
    have := hsmul _ h2
    rwa [Submodule.coe_sub, Submodule.coe_smul, Algebra.smul_def] at this

  have hone : (1 : B) ∈ ⊤ * J := by rw [hJB]; exact Submodule.mem_top
  have hunit : IsUnit (Ideal.Quotient.mk 𝔠 (g : B)) := by
    have key : ∀ r ∈ ⊤ * J, ∃ y : B ⧸ 𝔠, Ideal.Quotient.mk 𝔠 r = y * Ideal.Quotient.mk 𝔠 (g : B) := by
      intro r hr
      refine Submodule.mul_induction_on hr (fun m _ n hn => ?_) (fun x y hx hy => ?_)
      · obtain ⟨a, ha⟩ := star ⟨n, hn⟩
        refine ⟨Ideal.Quotient.mk 𝔠 m * Ideal.Quotient.mk 𝔠 (algebraMap A B a), ?_⟩
        rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem] at ha
        change Ideal.Quotient.mk 𝔠 n = _ at ha
        rw [map_mul (Ideal.Quotient.mk 𝔠) m n, ha, map_mul (Ideal.Quotient.mk 𝔠) _ (g : B),
          mul_assoc]
      · obtain ⟨y₁, h₁⟩ := hx
        obtain ⟨y₂, h₂⟩ := hy
        exact ⟨y₁ + y₂, by rw [map_add, h₁, h₂, add_mul]⟩
    obtain ⟨y, hy⟩ := key 1 hone
    rw [map_one] at hy
    exact IsUnit.of_mul_eq_one_right _ hy.symm

  have hcJ : ∀ c ∈ 𝔠, c ∈ J := by
    intro c hc
    have key : ∀ r ∈ ⊤ * J, c * r ∈ J := by
      intro r hr
      refine Submodule.mul_induction_on hr (fun m _ n hn => ?_) (fun x y hx hy => ?_)
      · obtain ⟨c', hc'⟩ := h𝔠 _ (𝔠.mul_mem_right m hc)
        rw [← mul_assoc, ← hc', ← Algebra.smul_def]
        exact J.smul_mem c' hn
      · rw [mul_add]; exact add_mem hx hy
    simpa using key 1 hone
  refine ⟨hunit.unit⁻¹, ?_⟩
  ext x
  rw [mem_glueSubmodule]
  constructor
  · rintro ⟨a, ha⟩
    rw [Units.inv_mul_eq_iff_eq_mul, IsUnit.unit_spec, ← map_mul, mul_comm,
      Ideal.Quotient.mk_eq_mk_iff_sub_mem] at ha
    have : x = (x - algebraMap A B a * g) + a • (g : B) := by rw [Algebra.smul_def]; ring
    rw [this]
    exact add_mem (hcJ _ ha) (J.smul_mem a g.2)
  · intro hx
    obtain ⟨a, ha⟩ := star ⟨x, hx⟩
    refine ⟨a, ?_⟩
    rw [Units.inv_mul_eq_iff_eq_mul, IsUnit.unit_spec, ← map_mul, mul_comm,
      Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    exact ha

lemma exists_boundary_eq (P : CommRing.Pic A) (hB : CommRing.Pic.mapAlgebra A B P = 1)
    (hA : CommRing.Pic.mapAlgebra A (A ⧸ 𝔠A) P = 1) : ∃ u, boundary h𝔠 u = P := by
  rw [CommRing.Pic.mapAlgebra_apply, CommRing.Pic.mk_eq_one_iff] at hB hA
  obtain ⟨e⟩ := hB
  set J := Module.Flat.submoduleAlgebra e
  have eJ : ↥J ≃ₗ[A] ↥P := Module.Flat.submoduleAlgebraEquiv e
  have hJB : ⊤ * J = ⊤ := Module.Flat.top_mul_submoduleAlgebra e
  have hfree : Nonempty ((A ⧸ 𝔠A) ⊗[A] ↥J ≃ₗ[A ⧸ 𝔠A] (A ⧸ 𝔠A)) :=
    ⟨LinearEquiv.baseChange A (A ⧸ 𝔠A) _ _ eJ ≪≫ₗ hA.some⟩
  obtain ⟨u, hu⟩ := exists_glueSubmodule_eq h𝔠 J hJB hfree
  refine ⟨u, ?_⟩
  rw [boundary_apply, Submodule.unitsToPic_apply, CommRing.Pic.mk_eq_iff]
  exact ⟨LinearEquiv.ofEq _ _ hu ≪≫ₗ eJ⟩

end conductor

end ConductorSquare


namespace ConductorExact

open ConductorSquare

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [FaithfulSMul A B]
variable {c : Ideal B}
variable (hc : ∀ b ∈ c, b ∈ Set.range (algebraMap A B))

local notation "cA" => c.comap (algebraMap A B)
abbrev QuotientUnits : Type _ := (B ⧸ c)ˣ ⧸
  (Units.map (Ideal.quotientMap c (algebraMap A B) le_rfl).toMonoidHom).range
noncomputable instance : CommGroup (QuotientUnits (A := A) (B := B) (c := c)) := by
  unfold QuotientUnits; infer_instance

noncomputable def unitToQuotient : Bˣ →* QuotientUnits (A := A) (c := c) :=
  (QuotientGroup.mk' _).comp (Units.map (Ideal.Quotient.mk c).toMonoidHom)

lemma boundary_kills_baseQuotient (a : (A ⧸ cA)ˣ) :
    boundary hc
      (Units.map (Ideal.quotientMap c (algebraMap A B) le_rfl).toMonoidHom a) = 1 := by
  rw [boundary_eq_one_iff hc]
  refine ⟨1, a, ?_⟩
  simp

noncomputable def quotientBoundary : QuotientUnits (A := A) (c := c) →* CommRing.Pic A :=
  QuotientGroup.lift _ (boundary hc) (by
    rintro u ⟨a, rfl⟩
    exact boundary_kills_baseQuotient hc a)

lemma quotientBoundary_mk (u : (B ⧸ c)ˣ) :
    quotientBoundary hc (u : QuotientUnits (A := A) (c := c)) = boundary hc u := rfl

lemma ker_unitToQuotient (hc : ∀ b ∈ c, b ∈ Set.range (algebraMap A B)) : (unitToQuotient (A := A) (c := c)).ker =
    (Units.map (algebraMap A B).toMonoidHom).range := by
  ext t
  change (((Units.map (Ideal.Quotient.mk c).toMonoidHom t : (B ⧸ c)ˣ) :
    (B ⧸ c)ˣ ⧸ (Units.map (Ideal.quotientMap c (algebraMap A B) le_rfl).toMonoidHom).range) = 1) ↔ _
  constructor
  · intro ht
    have ht' := (QuotientGroup.eq_one_iff
      (N := (Units.map (Ideal.quotientMap c (algebraMap A B) le_rfl).toMonoidHom).range)
      (Units.map (Ideal.Quotient.mk c).toMonoidHom t)).mp ht
    revert ht'
    rintro ⟨a, ha⟩
    obtain ⟨s, hs⟩ := exists_unit_eq hc (FaithfulSMul.algebraMap_injective A B) t a
      (by exact congrArg Units.val ha.symm)
    exact ⟨s, Units.ext hs⟩
  · rintro ⟨s, rfl⟩
    apply (QuotientGroup.eq_one_iff
      (N := (Units.map (Ideal.quotientMap c (algebraMap A B) le_rfl).toMonoidHom).range)
      (Units.map (Ideal.Quotient.mk c).toMonoidHom
        (Units.map (algebraMap A B).toMonoidHom s))).mpr
    refine ⟨Units.map (Ideal.Quotient.mk cA).toMonoidHom s, ?_⟩
    apply Units.ext
    simp [Ideal.quotientMap_mk]

lemma ker_quotientBoundary : (quotientBoundary hc).ker =
    (unitToQuotient (A := A) (c := c)).range := by
  ext q
  induction q using QuotientGroup.induction_on with
  | _ u =>
    change boundary hc u = 1 ↔ ∃ t, unitToQuotient (A := A) (c := c) t =
      (u : QuotientUnits (A := A) (c := c))
    rw [boundary_eq_one_iff hc]
    constructor
    · rintro ⟨t, a, hu⟩
      refine ⟨t, ?_⟩
      change (((Units.map (Ideal.Quotient.mk c).toMonoidHom t : (B ⧸ c)ˣ) :
        (B ⧸ c)ˣ ⧸ (Units.map (Ideal.quotientMap c (algebraMap A B) le_rfl).toMonoidHom).range) =
        (u : (B ⧸ c)ˣ ⧸ (Units.map (Ideal.quotientMap c (algebraMap A B) le_rfl).toMonoidHom).range))
      rw [QuotientGroup.eq_iff_div_mem]
      refine ⟨a⁻¹, ?_⟩
      have huU : u = Units.map (Ideal.quotientMap c (algebraMap A B) le_rfl).toMonoidHom a *
          Units.map (Ideal.Quotient.mk c).toMonoidHom t := Units.ext hu
      rw [huU]
      simp
    · rintro ⟨t, ht⟩
      have hq : (u / Units.map (Ideal.Quotient.mk c).toMonoidHom t) ∈
          (Units.map (Ideal.quotientMap c (algebraMap A B) le_rfl).toMonoidHom).range :=
        QuotientGroup.eq_iff_div_mem.mp ht.symm
      obtain ⟨a, ha⟩ := hq
      refine ⟨t, a, ?_⟩
      have haU : Units.map (Ideal.quotientMap c (algebraMap A B) le_rfl).toMonoidHom a =
          u / Units.map (Ideal.Quotient.mk c).toMonoidHom t := ha
      have hU : u = Units.map (Ideal.quotientMap c (algebraMap A B) le_rfl).toMonoidHom a *
          Units.map (Ideal.Quotient.mk c).toMonoidHom t := by
        rw [haU]
        simp
      apply congrArg Units.val at hU
      simpa using hU

lemma range_quotientBoundary_eq_picKer
    [Finite (MaximalSpectrum (A ⧸ cA))] :
    (quotientBoundary hc).range = (CommRing.Pic.mapAlgebra A B).ker := by
  ext P
  constructor
  · rintro ⟨q, rfl⟩
    induction q using QuotientGroup.induction_on with
    | _ u =>
      change CommRing.Pic.mapAlgebra A B (boundary hc u) = 1
      exact mapAlgebra_boundary hc u
  · intro hP
    have hB : CommRing.Pic.mapAlgebra A B P = 1 := hP
    have hA : CommRing.Pic.mapAlgebra A (A ⧸ cA) P = 1 :=
      Subsingleton.elim _ _
    obtain ⟨u, hu⟩ := exists_boundary_eq hc P hB hA
    exact ⟨(u : QuotientUnits (A := A) (c := c)), by simpa [quotientBoundary_mk] using hu⟩

end ConductorExact

end NT0335

namespace NT0335AllMapsAfterBridge

open NT0335.ConductorExact

/-- Once arithmetic gives the local-to-conductor presentation, every map in
Neukirch's exact sequence is obtained by transport from the conductor square. -/
theorem exact_sequence_of_local_equiv
    (A B D : Type*) [CommRing A] [CommRing B] [Algebra A B] [FaithfulSMul A B]
    [AddCommGroup D] (c : Ideal B)
    (hc : ∀ b ∈ c, b ∈ Set.range (algebraMap A B))
    [Finite (MaximalSpectrum (A ⧸ c.comap (algebraMap A B)))]
    (e : D ≃+ Additive (QuotientUnits (A := A) (B := B) (c := c)))
    (hPic : Function.Surjective
      (MonoidHom.toAdditive (CommRing.Pic.mapAlgebra A B))) :
    ∃ (f₂ : Additive Bˣ →+ D) (f₃ : D →+ Additive (CommRing.Pic A)),
      Function.Injective
        (MonoidHom.toAdditive (Units.map (algebraMap A B).toMonoidHom)) ∧
      Function.Exact
        (MonoidHom.toAdditive (Units.map (algebraMap A B).toMonoidHom)) f₂ ∧
      Function.Exact f₂ f₃ ∧
      Function.Exact f₃
        (MonoidHom.toAdditive (CommRing.Pic.mapAlgebra A B)) ∧
      Function.Surjective
        (MonoidHom.toAdditive (CommRing.Pic.mapAlgebra A B)) := by
  let q : Additive Bˣ →+ Additive (QuotientUnits (A := A) (B := B) (c := c)) :=
    MonoidHom.toAdditive (unitToQuotient (A := A) (c := c))
  let d : Additive (QuotientUnits (A := A) (B := B) (c := c)) →+
      Additive (CommRing.Pic A) :=
    MonoidHom.toAdditive (quotientBoundary hc)
  let f₂ : Additive Bˣ →+ D := e.symm.toAddMonoidHom.comp q
  let f₃ : D →+ Additive (CommRing.Pic A) := d.comp e.toAddMonoidHom
  refine ⟨f₂, f₃,
    Units.map_injective (FaithfulSMul.algebraMap_injective A B), ?_, ?_, ?_, hPic⟩
  · rw [AddMonoidHom.exact_iff]
    have hq : q.ker =
        (MonoidHom.toAdditive (Units.map (algebraMap A B).toMonoidHom)).range := by
      ext x
      change x.toMul ∈ (unitToQuotient (A := A) (c := c)).ker ↔
        x.toMul ∈ (Units.map (algebraMap A B).toMonoidHom).range
      rw [ker_unitToQuotient (A := A) (B := B) (c := c) hc]
    rw [show f₂.ker = q.ker by
      apply le_antisymm
      · intro x hx
        change e.symm (q x) = 0 at hx
        have h := congrArg e hx
        simpa using h
      · intro x hx
        change q x = 0 at hx
        change e.symm (q x) = 0
        rw [hx, map_zero]]
    exact hq
  · rw [AddMonoidHom.exact_iff]
    have hd : d.ker = q.range := by
      ext x
      change x.toMul ∈ (quotientBoundary hc).ker ↔
        x.toMul ∈ (unitToQuotient (A := A) (c := c)).range
      rw [ker_quotientBoundary (A := A) (B := B) (c := c) hc]
    apply le_antisymm
    · intro x hx
      have hex : e x ∈ d.ker := by
        change d (e x) = 0
        exact hx
      rw [hd] at hex
      obtain ⟨a, ha⟩ := hex
      refine ⟨a, ?_⟩
      change e.symm (q a) = x
      exact (congrArg e.symm ha).trans (e.symm_apply_apply x)
    · rintro x ⟨a, rfl⟩
      change d (e (e.symm (q a))) = 0
      rw [e.apply_symm_apply]
      exact show q a ∈ d.ker by rw [hd]; exact ⟨a, rfl⟩
  · rw [AddMonoidHom.exact_iff]
    have hd : d.range =
        (MonoidHom.toAdditive (CommRing.Pic.mapAlgebra A B)).ker := by
      ext x
      change (∃ y, quotientBoundary hc y = x) ↔
        CommRing.Pic.mapAlgebra A B x = 1
      change x.toMul ∈ (quotientBoundary hc).range ↔
        x.toMul ∈ (CommRing.Pic.mapAlgebra A B).ker
      rw [range_quotientBoundary_eq_picKer (A := A) (B := B) (c := c) hc]
    rw [← hd]
    apply le_antisymm
    · rintro x ⟨y, rfl⟩
      refine ⟨e.symm y, ?_⟩
      change d (e (e.symm y)) = d y
      rw [e.apply_symm_apply]
    · rintro x ⟨y, rfl⟩
      exact ⟨e y, rfl⟩

end NT0335AllMapsAfterBridge

namespace Neukirch_ANT_I_12_9
namespace I_12_9

open scoped Classical

/-- The conductor definition used in Proposition I.12.11. -/
def bookConductor
    (O K : Type u) [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] : Ideal (integralClosure O K) where
  carrier := {b | ∀ z : integralClosure O K,
    b * z ∈ Set.range (algebraMap O (integralClosure O K))}
  zero_mem' := fun z => ⟨0, by simp⟩
  add_mem' := by
    rintro x y hx hy z
    obtain ⟨a, ha⟩ := hx z
    obtain ⟨b, hb⟩ := hy z
    exact ⟨a + b, by rw [map_add, add_mul, ha, hb]⟩
  smul_mem' := by
    rintro z x hx y
    obtain ⟨a, ha⟩ := hx (z * y)
    exact ⟨a, by simpa [mul_assoc, mul_left_comm] using ha⟩

/-- The NT-0335 conductor and the I.12.11 conductor agree definitionally on
membership; the apparent extra range condition follows by multiplying by one. -/
theorem conductor_eq_bookConductor
    (O K : Type u) [CommRing O] [IsDomain O] [IsNoetherianRing O]
    [Field K] [Algebra O K] [IsFractionRing O K] :
    NT0335.conductor (R := O) (K := K) = bookConductor O K := by
  ext b
  constructor
  · exact fun hb => hb.2
  · intro hb
    exact ⟨by simpa only [mul_one] using hb 1, hb⟩

@[reducible] noncomputable def locAlg
    (O : Type u) [CommRing O] [IsDomain O]
    (K : Type u) [Field K] [Algebra O K] [IsFractionRing O K]
    (p : Ideal O) [p.IsPrime] : Algebra (Localization.AtPrime p) K :=
  (IsLocalization.lift (M := p.primeCompl) (g := algebraMap O K)
    (fun y => IsLocalization.map_units (M := nonZeroDivisors O) K
      ⟨y.1, Ideal.primeCompl_le_nonZeroDivisors p y.2⟩)).toAlgebra

attribute [instance] locAlg

noncomputable def localQuot
    (O : Type u) [CommRing O] [IsDomain O]
    (K : Type u) [Field K] [Algebra O K] [IsFractionRing O K]
    (p : Ideal O) [p.IsPrime] : Type _ :=
  (integralClosure (Localization.AtPrime p) K)ˣ ⧸
    (Units.map (algebraMap (Localization.AtPrime p)
      (integralClosure (Localization.AtPrime p) K)).toMonoidHom).range

noncomputable instance localQuotCommGroup
    (O : Type u) [CommRing O] [IsDomain O]
    (K : Type u) [Field K] [Algebra O K] [IsFractionRing O K]
    (p : Ideal O) [p.IsPrime] : CommGroup (localQuot O K p) := by
  unfold localQuot
  infer_instance

/-- Exact target wrapper.  The single placeholder is precisely the arithmetic
local-to-conductor quotient equivalence supplied by Proposition I.12.11. -/
theorem statement_prepared
    (O : Type u) [CommRing O] [IsDomain O] [IsNoetherianRing O]
    (h_dim_one : ∀ p : Ideal O, p ≠ ⊥ → p.IsPrime → p.IsMaximal)
    (K : Type u) [Field K] [Algebra O K] [IsFractionRing O K]
    (h_fg : Module.Finite O (integralClosure O K)) :
    ∃ (φ₂ : Additive (integralClosure O K)ˣ →+
              DirectSum {p : Ideal O // p ≠ ⊥ ∧ p.IsPrime}
                (fun p => haveI : p.1.IsPrime := p.2.2; Additive (localQuot O K p.1)))
       (φ₃ : DirectSum {p : Ideal O // p ≠ ⊥ ∧ p.IsPrime}
                (fun p => haveI : p.1.IsPrime := p.2.2; Additive (localQuot O K p.1)) →+
              Additive (CommRing.Pic O)),
      Function.Injective
        (MonoidHom.toAdditive
          (Units.map (algebraMap O (integralClosure O K)).toMonoidHom)) ∧
      Function.Exact
        (MonoidHom.toAdditive
          (Units.map (algebraMap O (integralClosure O K)).toMonoidHom)) φ₂ ∧
      Function.Exact φ₂ φ₃ ∧
      Function.Exact φ₃
        (MonoidHom.toAdditive (CommRing.Pic.mapAlgebra O (integralClosure O K))) ∧
      Function.Surjective
        (MonoidHom.toAdditive (CommRing.Pic.mapAlgebra O (integralClosure O K))) := by
  let B := integralClosure O K
  let c : Ideal B := NT0335.conductor (R := O) (K := K)
  have hc0 : c ≠ ⊥ := NT0335.conductor_ne_bot (R := O) (K := K) h_fg
  have hcO0 : c.comap (algebraMap O B) ≠ ⊥ := by
    intro hbot
    apply hc0
    apply le_antisymm
    · intro b hb
      obtain ⟨a, ha⟩ := NT0335.conductor_mem_range hb
      subst b
      have hamem : a ∈ c.comap (algebraMap O B) := hb
      rw [hbot] at hamem
      have ha0 : a = 0 := by simpa using hamem
      simpa [ha0]
    · exact bot_le
  letI : Finite (MaximalSpectrum (O ⧸ c.comap (algebraMap O B))) :=
    NT0335.finite_maximalSpectrum_quotient_of_dim_one h_dim_one _ hcO0
  let D := DirectSum {p : Ideal O // p ≠ ⊥ ∧ p.IsPrime}
    (fun p => haveI : p.1.IsPrime := p.2.2; Additive (localQuot O K p.1))
  have eOld : Nonempty
      (DirectSum {p : Ideal O // p ≠ ⊥ ∧ p.IsPrime}
        (fun p => Neukirch_ANT_I_12_11.I_12_11.localFactorFamily O K p) ≃+
        Additive (Neukirch_ANT_I_12_11.I_12_11.RHS O K)) :=
    Neukirch_ANT_I_12_11.I_12_11.statement O K h_dim_one h_fg
  let eLoc : DirectSum {p : Ideal O // p ≠ ⊥ ∧ p.IsPrime}
      (fun p => Neukirch_ANT_I_12_11.I_12_11.localFactorFamily O K p) ≃+ D := by
    apply AddEquiv.ofBijective
      (DirectSum.map fun p => by
        haveI : p.1.IsPrime := p.2.2
        exact (NT0335Bridge.localQuotEquiv (K := K) p.1).toAdditive.toAddMonoidHom)
    constructor
    · intro x y h
      apply DirectSum.ext
      intro p
      haveI : p.1.IsPrime := p.2.2
      have hp := DFunLike.congr_fun h p
      change (NT0335Bridge.localQuotEquiv (K := K) p.1).toAdditive (x p) =
        (NT0335Bridge.localQuotEquiv (K := K) p.1).toAdditive (y p) at hp
      exact (NT0335Bridge.localQuotEquiv (K := K) p.1).toAdditive.injective hp
    · intro y
      refine ⟨DirectSum.map (fun p => by
        haveI : p.1.IsPrime := p.2.2
        exact (NT0335Bridge.localQuotEquiv (K := K) p.1).toAdditive.symm.toAddMonoidHom) y, ?_⟩
      apply DirectSum.ext
      intro p
      haveI : p.1.IsPrime := p.2.2
      simpa only [DirectSum.map_apply] using
        (NT0335Bridge.localQuotEquiv (K := K) p.1).toAdditive.apply_symm_apply (y p)
  have hcEq : Neukirch_ANT_I_12_11.I_12_11.conductor O K = c := by
    ext b
    constructor
    · intro hb
      exact ⟨by simpa only [mul_one] using hb 1, hb⟩
    · exact fun hb => hb.2
  have eRHS : Additive (Neukirch_ANT_I_12_11.I_12_11.RHS O K) ≃+
      Additive (NT0335.ConductorExact.QuotientUnits (A := O) (B := B) (c := c)) := by
    rw [← hcEq]
    let e : Neukirch_ANT_I_12_11.I_12_11.RHS O K ≃*
        NT0335.ConductorExact.QuotientUnits :=
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    exact e.toAdditive
  have e : D ≃+ Additive
      (NT0335.ConductorExact.QuotientUnits (A := O) (B := B) (c := c)) :=
    eLoc.symm.trans (eOld.some.trans eRHS)
  have hPic : Function.Surjective
      (MonoidHom.toAdditive (CommRing.Pic.mapAlgebra O B)) := by
    exact NT0335.pic_mapAlgebra_surjective h_dim_one h_fg
  exact NT0335AllMapsAfterBridge.exact_sequence_of_local_equiv O B D c
    (fun b hb => NT0335.conductor_mem_range hb) e hPic

end I_12_9
end Neukirch_ANT_I_12_9


namespace NT0341OrderNormalizationInstances

open scoped NumberField
open NumberField

variable {K : Type*} [Field K] [NumberField K] (O : Subring K)

lemma moduleFinite
    (hFree : Nonempty (Module.Basis (Fin (Module.finrank ℚ K)) ℤ O)) :
    Module.Finite ℤ O := by
  exact Module.Finite.of_basis hFree.some

lemma subtype_linearIndependent_Q
    (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ O) :
    LinearIndependent ℚ (fun i ↦ (b i : K)) := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
  exact b.linearIndependent.map' (O.subtype.toIntAlgHom.toLinearMap) (by
    rw [LinearMap.ker_eq_bot]
    exact Subtype.val_injective)

noncomputable def basisQ
    (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ O) :
    Module.Basis (Fin (Module.finrank ℚ K)) ℚ K :=
  Module.Basis.mk (subtype_linearIndependent_Q O b)
    ((subtype_linearIndependent_Q O b).span_eq_top_of_card_eq_finrank'
      (Fintype.card_fin _)).ge

lemma exists_order_divisor
    (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ O) (z : K) :
    ∃ x y : O, z = algebraMap O K x / algebraMap O K y := by
  let c := (basisQ O b).repr z
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (R := ℤ) (S := ℚ)
    (nonZeroDivisors ℤ) c.support (fun i ↦ c i)
  let a : Fin (Module.finrank ℚ K) → ℤ := fun i ↦
    if hi : i ∈ c.support then (hd i hi).choose else 0
  let x : O := ∑ i, a i • b i
  let y : O := algebraMap ℤ O d.1
  refine ⟨x, y, ?_⟩
  have hd0K : algebraMap O K y ≠ 0 := by
    change algebraMap ℤ K d.1 ≠ 0
    exact map_ne_zero_of_mem_nonZeroDivisors (algebraMap ℤ K)
      (RingHom.injective_int _) d.2
  apply (eq_div_iff hd0K).2
  have hai (i : Fin (Module.finrank ℚ K)) :
      algebraMap ℤ ℚ (a i) = d.1 • c i := by
    by_cases hi : i ∈ c.support
    · simp only [a, dif_pos hi]
      exact (hd i hi).choose_spec
    · have hci : c i = 0 := Finsupp.notMem_support_iff.mp hi
      simp [a, hci]
  calc
    z * algebraMap O K y = (d.1 : ℚ) • z := by
      simp [y, Algebra.smul_def, mul_comm]
    _ = (d.1 : ℚ) • ∑ i, c i • (b i : K) := by
      congr 1
      simpa only [basisQ, Module.Basis.coe_mk] using (basisQ O b).sum_repr z |>.symm
    _ = ∑ i, ((d.1 : ℚ) * c i) • (b i : K) := by
      simp only [Finset.smul_sum, smul_smul]
    _ = ∑ i, (a i : ℚ) • (b i : K) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hcast : ((d.1 : ℤ) : ℚ) * c i = (a i : ℚ) := by
        simpa [Algebra.smul_def] using (hai i).symm
      rw [hcast]
    _ = algebraMap O K x := by
      simp only [Algebra.smul_def]
      rw [show x = ∑ i, a i • b i from rfl, map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_zsmul]
      rw [zsmul_eq_mul]
      congr 1
      simp only [map_intCast]


lemma isFractionRing
    (hFree : Nonempty (Module.Basis (Fin (Module.finrank ℚ K)) ℤ O)) :
    IsFractionRing O K := by
  apply IsFractionRing.of_field O K
  exact exists_order_divisor O hFree.some

end NT0341OrderNormalizationInstances

namespace More
open scoped NumberField
open NumberField
variable {K : Type*} [Field K] [NumberField K] (O : Subring K)

lemma noetherian
    (hFree : Nonempty (Module.Basis (Fin (Module.finrank ℚ K)) ℤ O)) :
    IsNoetherianRing O := by
  letI : Module.Finite ℤ O := NT0341OrderNormalizationInstances.moduleFinite O hFree
  exact IsNoetherianRing.of_finite ℤ O

lemma dimensionLEOne
    (hFree : Nonempty (Module.Basis (Fin (Module.finrank ℚ K)) ℤ O)) :
    Ring.DimensionLEOne O := by
  letI : IsFractionRing O K := NT0341OrderNormalizationInstances.isFractionRing O hFree
  letI : Module.Finite ℤ O := NT0341OrderNormalizationInstances.moduleFinite O hFree
  letI : Algebra.IsIntegral ℤ O := Algebra.IsIntegral.of_finite ℤ O
  constructor
  intro p hp0 hp
  have hpcomapPrime : (p.comap (algebraMap ℤ O)).IsPrime := hp.comap (algebraMap ℤ O)
  have hpcomap0 : p.comap (algebraMap ℤ O) ≠ ⊥ := by
    intro h
    exact hp0 (Ideal.eq_bot_of_comap_eq_bot h)
  have hpcomapMax : (p.comap (algebraMap ℤ O)).IsMaximal :=
    hpcomapPrime.isMaximal hpcomap0
  letI : p.IsPrime := hp
  exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap p hpcomapMax

def toOK (hInt : ∀ x : O, IsIntegral ℤ (x : K)) : O →+* 𝓞 K where
  toFun x := ⟨x.1, hInt x⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

lemma integralClosure
    (hFree : Nonempty (Module.Basis (Fin (Module.finrank ℚ K)) ℤ O))
    (hInt : ∀ x : O, IsIntegral ℤ (x : K)) :
    letI : Algebra O (𝓞 K) := (toOK O hInt).toAlgebra
    IsIntegralClosure (𝓞 K) O K := by
  letI : IsFractionRing O K := NT0341OrderNormalizationInstances.isFractionRing O hFree
  letI : Algebra O (𝓞 K) := (toOK O hInt).toAlgebra
  letI : IsScalarTower O (𝓞 K) K := IsScalarTower.of_algebraMap_eq fun x ↦ rfl
  letI : Algebra.IsIntegral O (𝓞 K) := Algebra.IsIntegral.tower_top ℤ
  exact IsIntegralClosure.of_isIntegrallyClosed (𝓞 K) O K

noncomputable def normalizationEquiv
    (hFree : Nonempty (Module.Basis (Fin (Module.finrank ℚ K)) ℤ O))
    (hInt : ∀ x : O, IsIntegral ℤ (x : K)) :
    letI : Algebra O (𝓞 K) := (toOK O hInt).toAlgebra
    𝓞 K ≃ₐ[O] _root_.integralClosure O K := by
  letI : IsFractionRing O K := NT0341OrderNormalizationInstances.isFractionRing O hFree
  letI : Algebra O (𝓞 K) := (toOK O hInt).toAlgebra
  letI : IsScalarTower O (𝓞 K) K := IsScalarTower.of_algebraMap_eq fun x ↦ rfl
  letI : Algebra.IsIntegral O (𝓞 K) := Algebra.IsIntegral.tower_top ℤ
  letI : IsIntegralClosure (𝓞 K) O K := integralClosure O hFree hInt
  exact IsIntegralClosure.equiv O (𝓞 K) K (_root_.integralClosure O K)

end More

namespace Krull
open scoped NumberField
variable {K : Type*} [Field K] [NumberField K] (O : Subring K)
lemma krullDimLE
    (hFree : Nonempty (Module.Basis (Fin (Module.finrank ℚ K)) ℤ O)) :
    Ring.KrullDimLE 1 O := by
  apply Ring.KrullDimLE.mk₁'
  letI : Ring.DimensionLEOne O := More.dimensionLEOne O hFree
  intro I hI hp
  exact hp.isMaximal hI
end Krull


open scoped NumberField
open NumberField NumberField.InfinitePlace

noncomputable def testGrpRank (G : Type*) [CommGroup G] : ℕ :=
  Module.finrank ℚ (TensorProduct ℤ ℚ (Additive G))

private lemma tensor_rat_finite_subsingleton
    (A : Type*) [AddCommGroup A] [Finite A] :
    Subsingleton (TensorProduct ℤ ℚ A) := by
  constructor
  intro x y
  suffices ∀ z : TensorProduct ℤ ℚ A, z = 0 by
    rw [this x, this y]
  intro z
  refine TensorProduct.induction_on z rfl ?_ ?_
  · intro q a
    obtain ⟨n, hnpos, hna⟩ :=
      (is_add_torsion_of_finite a).exists_nsmul_eq_zero
    have hn : (n : ℚ) ≠ 0 := by exact_mod_cast hnpos.ne'
    have hna' : (n : ℤ) • a = 0 := by
      simpa only [natCast_zsmul] using hna
    have hq : q = (n : ℤ) • (q / n) := by
      rw [← Int.cast_smul_eq_zsmul ℚ]
      change q = (n : ℚ) * (q / n)
      field_simp
    calc
      q ⊗ₜ[ℤ] a = ((n : ℤ) • (q / n)) ⊗ₜ[ℤ] a := congrArg (fun q' : ℚ => q' ⊗ₜ[ℤ] a) hq
      _ = (q / n) ⊗ₜ[ℤ] ((n : ℤ) • a) := by
        simpa only [Int.cast_smul_eq_zsmul ℚ, Int.cast_smul_eq_zsmul ℤ] using
          (TensorProduct.smul_tmul (R := ℤ) (R' := ℤ) (n : ℤ) (q / n) a)
      _ = 0 := by rw [hna', TensorProduct.tmul_zero]
  · intro x y hx hy
    simp [hx, hy]


private lemma tensor_rat_equiv_of_finite_quotient
    {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (_hf : Function.Surjective f) [Finite B] :
    Nonempty (TensorProduct ℤ ℚ A ≃ₗ[ℚ] TensorProduct ℤ ℚ (f.ker)) := by
  let fz : A →ₗ[ℤ] B := f.toIntLinearMap
  let kz : f.ker →ₗ[ℤ] A := f.ker.subtype.toIntLinearMap
  have hex : Function.Exact kz fz := by
    rw [LinearMap.exact_iff]
    ext x
    simp [fz, kz]
  have htExact : Function.Exact (kz.baseChange ℚ) (fz.baseChange ℚ) :=
    Module.Flat.lTensor_exact ℚ hex
  have hcod : Subsingleton (TensorProduct ℤ ℚ B) := tensor_rat_finite_subsingleton B
  have hsurj : Function.Surjective (kz.baseChange ℚ) := by
    rw [← LinearMap.range_eq_top, ← htExact.linearMap_ker_eq]
    apply top_unique
    intro x hx
    change (fz.baseChange ℚ) x = 0
    exact Subsingleton.elim _ _
  have hinj : Function.Injective (kz.baseChange ℚ) :=
    Module.Flat.lTensor_preserves_injective_linearMap kz f.ker.subtype_injective
  exact ⟨(LinearEquiv.ofBijective (kz.baseChange ℚ) ⟨hinj, hsurj⟩).symm⟩


private lemma grpRank_eq_of_finite_cokernel
    {G H : Type*} [CommGroup G] [CommGroup H]
    (f : G →* H) (hf : Function.Injective f)
    [Finite (H ⧸ f.range)] : testGrpRank G = testGrpRank H := by
  let fa : Additive G →+ Additive H := MonoidHom.toAdditive f
  let q : Additive H →+ Additive (H ⧸ f.range) := MonoidHom.toAdditive (QuotientGroup.mk' f.range)
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective f.range x.toMul
    exact ⟨Additive.ofMul x, rfl⟩
  let eRange : Additive G ≃+ fa.range := AddMonoidHom.ofInjective (by
    intro x y hxy
    exact Additive.toMul.injective (hf (Additive.ofMul.injective hxy)))
  have hker : q.ker = fa.range := by
    ext x
    change QuotientGroup.mk' f.range x.toMul = 1 ↔ ∃ g, fa g = x
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨Additive.ofMul g, Additive.ofMul.injective hg⟩
    · rintro ⟨g, hg⟩
      exact ⟨g.toMul, by simpa using congrArg Additive.toMul hg⟩
  let eKer : fa.range ≃+ q.ker := {
    toFun x := ⟨x, hker.symm ▸ x.2⟩
    invFun x := ⟨x, hker ▸ x.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl }
  let e : Additive G ≃ₗ[ℤ] q.ker := (eRange.trans eKer).toIntLinearEquiv
  obtain ⟨t⟩ := tensor_rat_equiv_of_finite_quotient q hq
  rw [testGrpRank, testGrpRank]
  exact LinearEquiv.finrank_eq ((LinearEquiv.baseChange ℤ ℚ _ _ e).trans t.symm)


private lemma tensor_rat_equiv_of_finite_kernel
    {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Surjective f) [Finite f.ker] :
    Nonempty (TensorProduct ℤ ℚ A ≃ₗ[ℚ] TensorProduct ℤ ℚ B) := by
  let fz : A →ₗ[ℤ] B := f.toIntLinearMap
  let kz : f.ker →ₗ[ℤ] A := f.ker.subtype.toIntLinearMap
  have hex : Function.Exact kz fz := by
    rw [LinearMap.exact_iff]
    ext x
    simp [fz, kz]
  have htExact : Function.Exact (kz.baseChange ℚ) (fz.baseChange ℚ) :=
    Module.Flat.lTensor_exact ℚ hex
  letI : Subsingleton (TensorProduct ℤ ℚ f.ker) := tensor_rat_finite_subsingleton f.ker
  have hinj : Function.Injective (fz.baseChange ℚ) := by
    rw [← LinearMap.ker_eq_bot, htExact.linearMap_ker_eq]
    apply le_antisymm
    · intro x hx
      obtain ⟨y, rfl⟩ := hx
      have hy : y = 0 := @Subsingleton.elim (TensorProduct ℤ ℚ f.ker) (tensor_rat_finite_subsingleton f.ker) _ _
      simp [hy]
    · exact bot_le
  have hsurj : Function.Surjective (fz.baseChange ℚ) :=
    LinearMap.lTensor_surjective ℚ hf
  exact ⟨LinearEquiv.ofBijective (fz.baseChange ℚ) ⟨hinj, hsurj⟩⟩

private lemma maximal_order_grpRank
    (K : Type*) [Field K] [NumberField K] :
    testGrpRank (𝓞 K)ˣ = (nrRealPlaces K + nrComplexPlaces K) - 1 := by
  let q : Additive (𝓞 K)ˣ →+ Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K) :=
    MonoidHom.toAdditive (QuotientGroup.mk' (NumberField.Units.torsion K))
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (NumberField.Units.torsion K) x.toMul
    exact ⟨Additive.ofMul x, rfl⟩
  have hker : q.ker = Subgroup.toAddSubgroup (NumberField.Units.torsion K) := by
    ext x
    change QuotientGroup.mk' (NumberField.Units.torsion K) x.toMul = 1 ↔ _
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    rfl
  have hfinT : Finite (NumberField.Units.torsion K) := inferInstance
  letI : Finite (Subgroup.toAddSubgroup (NumberField.Units.torsion K)) := hfinT
  haveI : Finite q.ker := hker ▸ inferInstance
  obtain ⟨e⟩ := tensor_rat_equiv_of_finite_kernel (A := Additive (𝓞 K)ˣ)
    (B := Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)) q hq
  rw [testGrpRank, LinearEquiv.finrank_eq e, Module.finrank_baseChange,
    NumberField.Units.rank_modTorsion, NumberField.Units.rank,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]



namespace Neukirch_ANT_I_12_12.I_12_12

def toOK_test {K : Type*} [Field K] [NumberField K] (O : Subring K)
    (hInt : ∀ x : O, IsIntegral ℤ (x : K)) : O →+* 𝓞 K where
  toFun x := ⟨(x : K), hInt x⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

def unitsQuot_test {K : Type*} [Field K] [NumberField K] (O : Subring K)
    (hInt : ∀ x : O, IsIntegral ℤ (x : K)) : Type _ :=
  (𝓞 K)ˣ ⧸ (Units.map (toOK_test O hInt : O →* 𝓞 K)).range

private lemma order_and_maximal_unit_rank
    {K : Type*} [Field K] [NumberField K] (O : Subring K)
    (hInt : ∀ x : O, IsIntegral ℤ (x : K))
    [Finite (unitsQuot_test O hInt)] :
    testGrpRank Oˣ = testGrpRank (𝓞 K)ˣ ∧
      testGrpRank (𝓞 K)ˣ = (nrRealPlaces K + nrComplexPlaces K) - 1 := by
  let f : Oˣ →* (𝓞 K)ˣ := Units.map (toOK_test O hInt : O →* 𝓞 K)
  have hto : Function.Injective (toOK_test O hInt) := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : 𝓞 K => (z : K)) hxy
  have hf : Function.Injective f := Units.map_injective hto
  have htype : unitsQuot_test O hInt = ((𝓞 K)ˣ ⧸ f.range) := rfl
  letI : Finite ((𝓞 K)ˣ ⧸ f.range) := htype ▸ inferInstance
  exact ⟨grpRank_eq_of_finite_cokernel f hf, maximal_order_grpRank K⟩


/- @problem
id:          NT-0341
book:        Neukirch_I_II
source:      Neukirch, Algebraic Number Theory, Ch. I-II, 12.12
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_I_12_12.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/350
upstream:
reviewed_by:
defects:
-/

end Neukirch_ANT_I_12_12.I_12_12

namespace Neukirch_ANT_I_12_12


/- ═══════════════ I.(12.12) Theorem — orders: 𝒪_K*/𝒪* & Pic(𝒪) finite, class-number/index formula, rank 𝒪* = r+s−1 ═══════════════ -/

namespace I_12_12

open scoped NumberField
open NumberField NumberField.InfinitePlace

/-! ## Setup: an order `𝒪` in a number field `K`.

We model an order `𝒪` in `K` as a subring of `K` that is contained in the ring of
integers `𝓞 K` (its elements are integral over `ℤ`) and is a free `ℤ`-module of rank
`[K : ℚ]`. Under these hypotheses the normalization of `𝒪` is exactly `𝓞 K` (the maximal
order), as in Neukirch §12. -/

/-- The canonical ring embedding of an order `𝒪 ⊆ K` (every element integral over `ℤ`)
into the maximal order `𝓞 K`. -/
def toOK {K : Type*} [Field K] [NumberField K] (𝒪 : Subring K)
    (hInt : ∀ x : 𝒪, IsIntegral ℤ (x : K)) : 𝒪 →+* 𝓞 K where
  toFun x := ⟨(x : K), hInt x⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

/-- The unit-index quotient `𝒪_K* / 𝒪*`: the cokernel of `𝒪ˣ → (𝓞 K)ˣ`. -/
def unitsQuot {K : Type*} [Field K] [NumberField K] (𝒪 : Subring K)
    (hInt : ∀ x : 𝒪, IsIntegral ℤ (x : K)) : Type _ :=
  (𝓞 K)ˣ ⧸ (Units.map (toOK 𝒪 hInt : 𝒪 →* 𝓞 K)).range

/-- The rank of a (finitely generated) commutative group `G`, i.e. the free rank of the
finitely generated abelian group `Additive G`, computed as the `ℚ`-dimension of
`ℚ ⊗[ℤ] Additive G` (tensoring with `ℚ` kills torsion and leaves the free rank). -/
noncomputable def grpRank (G : Type*) [CommGroup G] : ℕ :=
  Module.finrank ℚ (TensorProduct ℤ ℚ (Additive G))

/-- The conductor `𝔣` of the order, as an ideal of `𝓞 K`: the largest ideal of `𝓞 K`
contained in (the image of) `𝒪`, i.e. `𝔣 = {a ∈ 𝓞 K : a · 𝓞 K ⊆ 𝒪}`. -/
def IsConductor {K : Type*} [Field K] [NumberField K] (𝒪 : Subring K)
    (hInt : ∀ x : 𝒪, IsIntegral ℤ (x : K)) (f : Ideal (𝓞 K)) : Prop :=
  ∀ a : 𝓞 K, a ∈ f ↔ ∀ b : 𝓞 K, ∃ c : 𝒪, toOK 𝒪 hInt c = a * b

/-- The contraction of the conductor to the order `𝒪` (an ideal of `𝒪`), so that the
quotient ring `𝒪 / 𝔣` makes sense. -/
def IsConductorContraction {K : Type*} [Field K] [NumberField K] (𝒪 : Subring K)
    (hInt : ∀ x : 𝒪, IsIntegral ℤ (x : K)) (f : Ideal (𝓞 K)) (f𝒪 : Ideal 𝒪) : Prop :=
  ∀ x : 𝒪, x ∈ f𝒪 ↔ toOK 𝒪 hInt x ∈ f



private lemma test_conductor_ne_bot
    {K : Type*} [Field K] [NumberField K] (O : Subring K)
    (hInt : ∀ x : O, IsIntegral ℤ (x : K))
    (hFree : Nonempty (Module.Basis (Fin (Module.finrank ℚ K)) ℤ O))
    (f : Ideal (𝓞 K)) (hf : IsConductor O hInt f)
    (fO : Ideal O) (hfO : IsConductorContraction O hInt f fO) :
    f ≠ ⊥ ∧ fO ≠ ⊥ := by
  have hO : Module.Finite ℤ O := Module.Finite.of_basis hFree.some
  letI : Module.Finite ℤ O := hO
  letI : IsFractionRing O K := NT0341OrderNormalizationInstances.isFractionRing O hFree
  letI : Algebra O (𝓞 K) := (toOK O hInt).toAlgebra
  letI : IsScalarTower O (𝓞 K) K := IsScalarTower.of_algebraMap_eq fun x => rfl
  letI : IsScalarTower ℤ O (𝓞 K) := IsScalarTower.of_algebraMap_eq fun x => Subtype.ext rfl
  have hBO : Module.Finite O (𝓞 K) := Module.Finite.of_restrictScalars_finite ℤ O (𝓞 K)
  letI : Module.Finite O (𝓞 K) := hBO
  have hmap : Function.Injective (toOK O hInt) := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : 𝓞 K => (z : K)) h
  have hDen : ∃ D : O, D ≠ 0 ∧ ∀ z : 𝓞 K,
        toOK O hInt D * z ∈ Set.range (toOK O hInt) := by
    let n := (Module.Finite.exists_fin (R := O) (M := 𝓞 K)).choose
    let s : Fin n → 𝓞 K :=
      (Module.Finite.exists_fin (R := O) (M := 𝓞 K)).choose_spec.choose
    have hs : Submodule.span O (Set.range s) = ⊤ :=
      (Module.Finite.exists_fin (R := O) (M := 𝓞 K)).choose_spec.choose_spec
    choose a d hd using fun i : Fin n => IsLocalization.exists_mk'_eq (nonZeroDivisors O) (s i : K)
    let D : O := ∏ i : Fin n, (d i : O)
    refine ⟨D, ?_, fun z => ?_⟩
    · apply Finset.prod_ne_zero_iff.mpr
      intro i hi
      exact nonZeroDivisors.ne_zero (d i).2
    · let N : Submodule O (𝓞 K) :=
        { carrier := {z | algebraMap O (𝓞 K) D * z ∈
            Set.range (algebraMap O (𝓞 K))}
          zero_mem' := ⟨0, by simp⟩
          add_mem' := by
            rintro x y ⟨r, hr⟩ ⟨q, hq⟩
            exact ⟨r + q, by rw [map_add, mul_add, hr, hq]⟩
          smul_mem' := by
            rintro r x ⟨q, hq⟩
            refine ⟨r * q, ?_⟩
            rw [map_mul, hq, Algebra.smul_def]
            ring }
      have hgen : Set.range s ⊆ N := by
        rintro _ ⟨i, rfl⟩
        have hdi : (d i : O) ∣ D :=
          Finset.dvd_prod_of_mem (fun j : Fin n => (d j : O)) (Finset.mem_univ i)
        obtain ⟨e, he⟩ := hdi
        refine ⟨e * a i, Subtype.ext ?_⟩
        change algebraMap O K (e * a i) = algebraMap O K D * (s i : K)
        rw [map_mul, he, map_mul]
        have hm := IsLocalization.mk'_spec K (a i) (d i)
        rw [hd i] at hm
        calc
          _ = algebraMap O K e * ((s i : K) * algebraMap O K (d i : O)) := by rw [hm]
          _ = _ := by ring
      have htop : N = ⊤ := by
        apply top_unique
        rw [← hs]
        exact Submodule.span_le.mpr hgen
      have : z ∈ N := by rw [htop]; trivial
      exact this
  obtain ⟨D, hD0, hmul⟩ := hDen
  have hfne : f ≠ ⊥ := by
    intro hbot
    have hmem : toOK O hInt D ∈ f := (hf _).mpr fun z => hmul z
    rw [hbot] at hmem
    have hDmap0 : toOK O hInt D = 0 := by simpa using hmem
    exact hD0 (hmap (hDmap0.trans (map_zero _).symm))
  have hfOne : fO ≠ ⊥ := by
    intro hbot
    apply hfne
    apply le_antisymm
    · intro z hz
      have hzz : ∃ x : O, toOK O hInt x = z := (hf z).mp hz 1 |>.imp fun x hx => by simpa using hx
      obtain ⟨x, hx⟩ := hzz
      have hxO : x ∈ fO := (hfO x).mpr (hx ▸ hz)
      rw [hbot] at hxO
      have hx0 : x = 0 := by simpa using hxO
      have hz0 : z = 0 := by simpa [hx0] using hx.symm
      simpa [hz0]
    · exact bot_le
  exact ⟨hfne, hfOne⟩


private lemma conductor_bridge
    {K : Type*} [Field K] [NumberField K] (O : Subring K)
    (hInt : ∀ x : O, IsIntegral ℤ (x : K))
    (f : Ideal (𝓞 K)) (hf : Neukirch_ANT_I_12_12.I_12_12.IsConductor O hInt f)
    (e : 𝓞 K ≃+* integralClosure O K)
    (he : ∀ z : 𝓞 K, (e z : K) = z) :
    ∀ z : integralClosure O K,
      z ∈ f.map e.toRingHom ↔
        ∀ w : integralClosure O K, ∃ x : O, (x : K) = (z : K) * w := by
  intro z
  have hmap : z ∈ f.map e.toRingHom ↔ e.symm z ∈ f := by
    have hm : (f.map e.toRingHom).comap e.toRingHom = f :=
      Ideal.comap_map_of_bijective (f := e.toRingHom) e.bijective
    conv_rhs => rw [← hm]
    change z ∈ f.map e.toRingHom ↔ e (e.symm z) ∈ f.map e.toRingHom
    rw [e.apply_symm_apply]
  rw [hmap, hf]
  constructor
  · intro hz w
    obtain ⟨x, hx⟩ := hz (e.symm w)
    refine ⟨x, ?_⟩
    have hzK : ((e.symm z : 𝓞 K) : K) = (z : K) := by
      simpa using (he (e.symm z)).symm
    have hwK : ((e.symm w : 𝓞 K) : K) = (w : K) := by
      simpa using (he (e.symm w)).symm
    have h := congrArg (fun q : 𝓞 K => (q : K)) hx
    simpa [Neukirch_ANT_I_12_12.I_12_12.toOK, hzK, hwK] using h
  · intro hz w
    obtain ⟨x, hx⟩ := hz (e w)
    refine ⟨x, ?_⟩
    apply Subtype.ext
    have hzK : ((e.symm z : 𝓞 K) : K) = (z : K) := by
      simpa using (he (e.symm z)).symm
    have hwK : (e w : K) = (w : K) := he w
    change (x : K) = ((e.symm z : 𝓞 K) * w : 𝓞 K)
    change (x : K) = (e.symm z : K) * (w : K)
    rw [hzK, ← hwK]
    exact hx


private lemma test_conductor_bridge
    {K : Type*} [Field K] [NumberField K] (O : Subring K)
    (hInt : ∀ x : O, IsIntegral ℤ (x : K))
    (hFree : Nonempty (Module.Basis (Fin (Module.finrank ℚ K)) ℤ O))
    (f : Ideal (𝓞 K)) (hf : Neukirch_ANT_I_12_12.I_12_12.IsConductor O hInt f) :
    letI : Algebra O (𝓞 K) := (Neukirch_ANT_I_12_12.I_12_12.toOK O hInt).toAlgebra
    letI : IsFractionRing O K := NT0341OrderNormalizationInstances.isFractionRing O hFree
    let e := More.normalizationEquiv O hFree hInt
    f.map e.toRingEquiv.toRingHom = NT0335.conductor (R := O) (K := K) := by
  letI : Algebra O (𝓞 K) := (Neukirch_ANT_I_12_12.I_12_12.toOK O hInt).toAlgebra
  letI : IsFractionRing O K := NT0341OrderNormalizationInstances.isFractionRing O hFree
  letI : IsScalarTower O (𝓞 K) K := IsScalarTower.of_algebraMap_eq fun x => rfl
  letI : IsIntegralClosure (𝓞 K) O K := More.integralClosure O hFree hInt
  let e := More.normalizationEquiv O hFree hInt
  have he : ∀ z : 𝓞 K, (e z : K) = z := by
    intro z
    exact IsIntegralClosure.algebraMap_equiv O (𝓞 K) K (integralClosure O K) z
  ext z
  have hb := conductor_bridge O hInt f hf e.toRingEquiv he z
  rw [hb]
  change (∀ w : integralClosure O K, ∃ x : O, (x : K) = (z : K) * w) ↔
    (∃ x : O, algebraMap O (integralClosure O K) x = z) ∧
      ∀ w : integralClosure O K, ∃ x : O,
        algebraMap O (integralClosure O K) x = z * w
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hx⟩ := h 1
      refine ⟨x, ?_⟩
      apply Subtype.ext
      simpa using hx
    · intro w
      obtain ⟨x, hx⟩ := h w
      refine ⟨x, ?_⟩
      apply Subtype.ext
      exact hx
  · exact fun h w => by
      obtain ⟨x, hx⟩ := h.2 w
      exact ⟨x, congrArg (fun q : integralClosure O K => (q : K)) hx⟩



private lemma finite_square_formula
    {U B Q A H : Type*}
    [CommGroup U] [CommGroup B] [CommGroup Q] [CommGroup A] [CommGroup H]
    [Finite Q] [Finite H]
    (u : U →* B) (b : B →* Q) (c : Q →* A) (d : A →* H)
    (hub : u.range = b.ker) (hbc : b.range = c.ker)
    (hcd : c.range = d.ker) (hd : Function.Surjective d)
    [Finite (B ⧸ u.range)] :
    Finite A ∧
    Nat.card A * Nat.card (B ⧸ u.range) = Nat.card H * Nat.card Q := by
  letI : Fintype Q := Fintype.ofFinite Q
  letI : Fintype H := Fintype.ofFinite H
  letI : Fintype A := Group.fintypeOfKerEqRange c d hcd.symm
  have hVquot : Nat.card (B ⧸ u.range) = Nat.card b.range := by
    rw [hub]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange b).toEquiv
  have hQ : Nat.card Q = Nat.card b.range * Nat.card c.range := by
    calc
      Nat.card Q = Nat.card (Q ⧸ c.ker) * Nat.card c.ker :=
        c.ker.card_eq_card_quotient_mul_card_subgroup
      _ = Nat.card c.range * Nat.card b.range := by
        rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange c).toEquiv, ← hbc]
      _ = _ := Nat.mul_comm _ _
  have hAcard : Nat.card A = Nat.card H * Nat.card d.ker := by
    calc
      Nat.card A = Nat.card d.range * Nat.card d.ker := by
        rw [← d.ker.card_mul_index, Subgroup.index_ker, Nat.mul_comm]
      _ = Nat.card H * Nat.card d.ker := by
        congr 1
        exact Nat.card_congr (Equiv.ofBijective (fun x : d.range => x.1) ⟨Subtype.val_injective, by
          intro y
          obtain ⟨x, rfl⟩ := hd y
          exact ⟨⟨d x, ⟨x, rfl⟩⟩, rfl⟩⟩)
  have hker : Nat.card d.ker = Nat.card c.range := by rw [← hcd]
  refine ⟨inferInstance, ?_⟩
  rw [hAcard, hker, hVquot, hQ]
  ring

private lemma finite_square_full
    {U B Q A H X Y : Type*}
    [CommGroup U] [CommGroup B] [CommGroup Q] [CommGroup A] [CommGroup H]
    [Finite Q] [Finite H] [Finite X] [Finite Y]
    (u : U →* B) (b : B →* Q) (c : Q →* A) (d : A →* H)
    (hub : u.range = b.ker) (hbc : b.range = c.ker)
    (hcd : c.range = d.ker) (hd : Function.Surjective d)
    [Finite (B ⧸ u.range)]
    (hQ : Nat.card Q * Nat.card X = Nat.card Y) :
    Finite A ∧
    Nat.card A * Nat.card (B ⧸ u.range) * Nat.card X = Nat.card H * Nat.card Y := by
  obtain ⟨hA, hcard⟩ := finite_square_formula u b c d hub hbc hcd hd
  refine ⟨hA, ?_⟩
  rw [hcard, mul_assoc, hQ]


private lemma finite_quotient_of_exact
    {A B C : Type*} [CommGroup A] [CommGroup B] [CommGroup C]
    [Finite C] (f : A →* B) (g : B →* C)
    (h : f.range = g.ker) : Finite (B ⧸ f.range) := by
  rw [h]
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange g).symm.toEquiv


private lemma square_quot_card
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (I : Ideal B) [Finite (A ⧸ I.comap (algebraMap A B))] [Finite (B ⧸ I)]
    (hqi : Function.Injective (Ideal.quotientMap I (algebraMap A B) le_rfl)) :
    Nat.card (B ⧸ I)ˣ =
      Nat.card (((B ⧸ I)ˣ) ⧸ (Units.map (Ideal.quotientMap I (algebraMap A B) le_rfl).toMonoidHom).range) *
        Nat.card (A ⧸ I.comap (algebraMap A B))ˣ := by
  let f := Ideal.quotientMap I (algebraMap A B) le_rfl
  let u : (A ⧸ I.comap (algebraMap A B))ˣ →* (B ⧸ I)ˣ := Units.map f.toMonoidHom
  have hu : Function.Injective u := Units.map_injective hqi
  calc
    Nat.card (B ⧸ I)ˣ = Nat.card ((B ⧸ I)ˣ ⧸ u.range) * Nat.card u.range :=
      u.range.card_eq_card_quotient_mul_card_subgroup
    _ = Nat.card ((B ⧸ I)ˣ ⧸ u.range) * Nat.card (A ⧸ I.comap (algebraMap A B))ˣ := by
      congr 1
      exact Nat.card_congr (MonoidHom.ofInjective hu).toEquiv.symm


private lemma finite_pic_max {K : Type*} [Field K] [NumberField K] :
    Finite (CommRing.Pic (𝓞 K)) := by
  exact Finite.of_equiv _ (ClassGroup.equivPic (𝓞 K)).toEquiv

private lemma finite_pic_of_equiv
    {A B : Type*} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    (e : A ≃+* B) [Finite (CommRing.Pic B)] :
    Finite (CommRing.Pic A) ∧ Nat.card (ClassGroup A) = Nat.card (ClassGroup B) := by
  have hgf : (CommRing.Pic.mapRingHom e.toRingHom).comp
      (CommRing.Pic.mapRingHom e.symm.toRingHom) =
      MonoidHom.id (CommRing.Pic B) := by
    rw [CommRing.Pic.mapRingHom_comp_mapRingHom]
    rw [show e.toRingHom.comp e.symm.toRingHom = RingHom.id B by ext x; simp]
    exact CommRing.Pic.mapRingHom_id
  have hfg : (CommRing.Pic.mapRingHom e.symm.toRingHom).comp
      (CommRing.Pic.mapRingHom e.toRingHom) =
      MonoidHom.id (CommRing.Pic A) := by
    rw [CommRing.Pic.mapRingHom_comp_mapRingHom]
    rw [show e.symm.toRingHom.comp e.toRingHom = RingHom.id A by ext x; simp]
    exact CommRing.Pic.mapRingHom_id
  let ee : CommRing.Pic A ≃* CommRing.Pic B :=
    { toFun := CommRing.Pic.mapRingHom e.toRingHom
      invFun := CommRing.Pic.mapRingHom e.symm.toRingHom
      left_inv := fun x => DFunLike.congr_fun hfg x
      right_inv := fun x => DFunLike.congr_fun hgf x
      map_mul' := map_mul _ }
  letI : Finite (CommRing.Pic A) := Finite.of_equiv _ ee.symm.toEquiv
  refine ⟨inferInstance, ?_⟩
  calc
    Nat.card (ClassGroup A) = Nat.card (CommRing.Pic A) :=
      Nat.card_congr (ClassGroup.equivPic A).toEquiv
    _ = Nat.card (CommRing.Pic B) := Nat.card_congr ee.toEquiv
    _ = Nat.card (ClassGroup B) :=
      (Nat.card_congr (ClassGroup.equivPic B).toEquiv).symm


private noncomputable def quotient_units_equiv
    {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (I : Ideal A) (J : Ideal B) (hIJ : I.map e.toRingHom = J) :
    (A ⧸ I)ˣ ≃* (B ⧸ J)ˣ :=
  Units.mapEquiv (Ideal.quotientEquiv I J e hIJ.symm).toMulEquiv

private lemma quotient_units_card
    {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (I : Ideal A) (J : Ideal B) (hIJ : I.map e.toRingHom = J) :
    Nat.card (A ⧸ I)ˣ = Nat.card (B ⧸ J)ˣ :=
  Nat.card_congr (quotient_units_equiv e I J hIJ).toEquiv


private noncomputable def unitQuotTransport
    {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : A →+* C) (e : B ≃+* C)
    (h : e.toRingHom.comp f = g) :
    (Bˣ ⧸ (Units.map f.toMonoidHom).range) ≃*
      (Cˣ ⧸ (Units.map g.toMonoidHom).range) := by
  let eu : Bˣ ≃* Cˣ := Units.mapEquiv e.toMulEquiv
  have hmap : (Units.map f.toMonoidHom).range.map eu.toMonoidHom =
      (Units.map g.toMonoidHom).range := by
    ext y
    constructor
    · rintro ⟨x, ⟨a, rfl⟩, rfl⟩
      refine ⟨a, ?_⟩
      apply Units.ext
      simpa [eu, Units.coe_mapEquiv] using (congrArg (fun q : A →+* C => q (a : A)) h).symm
    · rintro ⟨a, rfl⟩
      refine ⟨Units.map f.toMonoidHom a, ⟨a, rfl⟩, ?_⟩
      apply Units.ext
      simpa [eu, Units.coe_mapEquiv] using (congrArg (fun q : A →+* C => q (a : A)) h)
  exact QuotientGroup.congr _ _ eu hmap


private lemma contraction_from_map
    {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : A →+* C) (e : B ≃+* C)
    (he : e.toRingHom.comp f = g)
    (I : Ideal B) (J : Ideal C) (hIJ : I.map e.toRingHom = J) :
    I.comap f = J.comap g := by
  ext x
  have hi : f x ∈ I ↔ e (f x) ∈ J := by
    rw [← hIJ]
    have hm : (I.map e.toRingHom).comap e.toRingHom = I :=
      Ideal.comap_map_of_bijective (f := e.toRingHom) e.bijective
    conv_lhs => rw [← hm]
    rfl
  exact hi.trans (by simpa only [RingHom.comp_apply] using congrArg (fun q : A →+* C => q x) he ▸ Iff.rfl)


private lemma finite_order_quotients
    {K : Type*} [Field K] [NumberField K] (O : Subring K)
    (hFree : Nonempty (Module.Basis (Fin (Module.finrank ℚ K)) ℤ O))
    (fO : Ideal O) (hfO : fO ≠ ⊥)
    (f : Ideal (𝓞 K)) (hf : f ≠ ⊥) :
    Finite (O ⧸ fO) ∧ Finite (𝓞 K ⧸ f) := by
  have hMO : Module.Finite ℤ O := Module.Finite.of_basis hFree.some
  letI : Module.Finite ℤ O := hMO
  letI : Ring.HasFiniteQuotients O := Ring.HasFiniteQuotients.of_module_finite ℤ O
  exact ⟨Ring.HasFiniteQuotients.finiteQuotient hfO,
    Ring.HasFiniteQuotients.finiteQuotient hf⟩


private lemma finite_pic_normalization
    {K : Type*} [Field K] [NumberField K]
    {O : Type*} [CommRing O] [IsDomain O] [Algebra O K]
    [Finite (CommRing.Pic (integralClosure O K))]
    (e : 𝓞 K ≃+* integralClosure O K) :
    Nat.card (CommRing.Pic (integralClosure O K)) = NumberField.classNumber K := by
  have hgf : (CommRing.Pic.mapRingHom e.toRingHom).comp
      (CommRing.Pic.mapRingHom e.symm.toRingHom) =
      MonoidHom.id (CommRing.Pic (integralClosure O K)) := by
    rw [CommRing.Pic.mapRingHom_comp_mapRingHom]
    rw [show e.toRingHom.comp e.symm.toRingHom = RingHom.id (integralClosure O K) by ext x; simp]
    exact CommRing.Pic.mapRingHom_id
  have hfg : (CommRing.Pic.mapRingHom e.symm.toRingHom).comp
      (CommRing.Pic.mapRingHom e.toRingHom) =
      MonoidHom.id (CommRing.Pic (𝓞 K)) := by
    rw [CommRing.Pic.mapRingHom_comp_mapRingHom]
    rw [show e.symm.toRingHom.comp e.toRingHom = RingHom.id (𝓞 K) by ext x; simp]
    exact CommRing.Pic.mapRingHom_id
  let ee : CommRing.Pic (𝓞 K) ≃* CommRing.Pic (integralClosure O K) :=
    { toFun := CommRing.Pic.mapRingHom e.toRingHom
      invFun := CommRing.Pic.mapRingHom e.symm.toRingHom
      left_inv := fun x => DFunLike.congr_fun hfg x
      right_inv := fun x => DFunLike.congr_fun hgf x
      map_mul' := map_mul _ }
  calc
    Nat.card (CommRing.Pic (integralClosure O K)) = Nat.card (CommRing.Pic (𝓞 K)) :=
      (Nat.card_congr ee.toEquiv).symm
    _ = Nat.card (ClassGroup (𝓞 K)) :=
      (Nat.card_congr (ClassGroup.equivPic (𝓞 K)).toEquiv).symm
    _ = NumberField.classNumber K := by rw [NumberField.classNumber, Nat.card_eq_fintype_card]


private lemma norm_map_comp
    {K : Type*} [Field K] [NumberField K] (O : Subring K)
    (hInt : ∀ x : O, IsIntegral ℤ (x : K))
    [Algebra O (𝓞 K)] [IsScalarTower O (𝓞 K) K]
    [IsIntegralClosure (𝓞 K) O K]
    [IsFractionRing O K] :
    let e : 𝓞 K ≃ₐ[O] integralClosure O K :=
      IsIntegralClosure.equiv O (𝓞 K) K (integralClosure O K)
    e.toRingEquiv.toRingHom.comp (algebraMap O (𝓞 K)) =
      algebraMap O (integralClosure O K) := by
  let e : 𝓞 K ≃ₐ[O] integralClosure O K :=
    IsIntegralClosure.equiv O (𝓞 K) K (integralClosure O K)
  ext x
  exact congrArg (fun y : integralClosure O K => (y : K)) (e.commutes x)
private lemma conductor_range
    {K : Type*} [Field K] [NumberField K] (O : Subring K)
    (hInt : ∀ x : O, IsIntegral ℤ (x : K))
    (hFree : Nonempty (Module.Basis (Fin (Module.finrank ℚ K)) ℤ O))
    (f : Ideal (𝓞 K)) (hf : IsConductor O hInt f) :
    letI : Algebra O (𝓞 K) := (toOK O hInt).toAlgebra
    letI : IsFractionRing O K := NT0341OrderNormalizationInstances.isFractionRing O hFree
    ∀ z ∈ NT0335.conductor (R := O) (K := K),
      z ∈ Set.range (algebraMap O (integralClosure O K)) := by
  letI : Algebra O (𝓞 K) := (toOK O hInt).toAlgebra
  letI : IsFractionRing O K := NT0341OrderNormalizationInstances.isFractionRing O hFree
  letI : IsScalarTower O (𝓞 K) K := IsScalarTower.of_algebraMap_eq fun x => rfl
  letI : IsIntegralClosure (𝓞 K) O K := More.integralClosure O hFree hInt
  let e := More.normalizationEquiv O hFree hInt
  have he : ∀ z : 𝓞 K, (e z : K) = z := by
    intro z
    exact IsIntegralClosure.algebraMap_equiv O (𝓞 K) K (integralClosure O K) z
  have hc := test_conductor_bridge O hInt hFree f hf
  intro z hz
  have hz' : e.symm z ∈ f := by
    have hm : (f.map e.toRingEquiv.toRingHom).comap e.toRingEquiv.toRingHom = f :=
      Ideal.comap_map_of_bijective (f := e.toRingEquiv.toRingHom) e.bijective
    have hz0 : z ∈ f.map e.toRingEquiv.toRingHom := hc ▸ hz
    have : e (e.symm z) ∈ f.map e.toRingEquiv.toRingHom := by simpa using hz0
    exact hm ▸ this
  obtain ⟨x, hx⟩ := (hf (e.symm z)).mp hz' 1
  refine ⟨x, ?_⟩
  apply Subtype.ext
  have hxK : (x : K) = (e.symm z : K) := by
    have h := congrArg (fun q : 𝓞 K => (q : K)) hx
    simpa [toOK] using h
  change (x : K) = (z : K)
  exact hxK.trans (by simpa using (he (e.symm z)).symm)

private lemma statement_core
    {K : Type*} [Field K] [NumberField K] (O : Subring K)
    (hInt : ∀ x : O, IsIntegral ℤ (x : K))
    (hFree : Nonempty (Module.Basis (Fin (Module.finrank ℚ K)) ℤ O))
    (f : Ideal (𝓞 K)) (hf : IsConductor O hInt f)
    (fO : Ideal O) (hfO : IsConductorContraction O hInt f fO) :
    (Finite (unitsQuot O hInt) ∧ Finite (ClassGroup O)) ∧
    (Nat.card (ClassGroup O) * Nat.card (unitsQuot O hInt) * Nat.card ((O ⧸ fO)ˣ)
      = NumberField.classNumber K * Nat.card ((𝓞 K ⧸ f)ˣ)) ∧
    (grpRank Oˣ = grpRank (𝓞 K)ˣ ∧
      grpRank (𝓞 K)ˣ = (nrRealPlaces K + nrComplexPlaces K) - 1) := by
  letI : Module.Finite ℤ O := NT0341OrderNormalizationInstances.moduleFinite O hFree
  letI : IsNoetherianRing O := More.noetherian O hFree
  letI : Ring.DimensionLEOne O := More.dimensionLEOne O hFree
  letI : IsFractionRing O K := NT0341OrderNormalizationInstances.isFractionRing O hFree
  letI : Algebra O (𝓞 K) := (toOK O hInt).toAlgebra
  letI : IsScalarTower O (𝓞 K) K := IsScalarTower.of_algebraMap_eq fun x => rfl
  letI : IsIntegralClosure (𝓞 K) O K := More.integralClosure O hFree hInt
  let e : 𝓞 K ≃ₐ[O] integralClosure O K := More.normalizationEquiv O hFree hInt
  let c : Ideal (integralClosure O K) := NT0335.conductor (R := O) (K := K)
  have hMap : e.toRingEquiv.toRingHom.comp (algebraMap O (𝓞 K)) =
      algebraMap O (integralClosure O K) := norm_map_comp O hInt
  have hc : f.map e.toRingEquiv.toRingHom = c := test_conductor_bridge O hInt hFree f hf
  have hcO : fO = c.comap (algebraMap O (integralClosure O K)) := by
    have h := contraction_from_map (toOK O hInt) (algebraMap O (integralClosure O K))
      e.toRingEquiv hMap f c hc
    ext x
    have hmem : (toOK O hInt x ∈ f) =
        (algebraMap O (integralClosure O K) x ∈ c) := by
      simpa only [Ideal.mem_comap] using congrArg (fun I : Ideal O => x ∈ I) h
    exact (hfO x).trans (by exact hmem ▸ Iff.rfl)
  obtain ⟨hfne, hfOne⟩ := test_conductor_ne_bot O hInt hFree f hf fO hfO
  have hfinite := finite_order_quotients O hFree fO hfOne f hfne
  letI : Finite (O ⧸ c.comap (algebraMap O (integralClosure O K))) := hcO ▸ hfinite.1
  letI : Finite (𝓞 K ⧸ f) := hfinite.2
  have hfinB : Finite (integralClosure O K ⧸ c) := by
    have heq := Ideal.quotientEquiv f c e.toRingEquiv hc.symm
    exact Finite.of_equiv _ heq.toEquiv
  letI : Finite (integralClosure O K ⧸ c) := hfinB
  have hfinSpec : Finite (MaximalSpectrum (O ⧸ c.comap (algebraMap O (integralClosure O K)))) := by
    letI : IsArtinianRing (O ⧸ c.comap (algebraMap O (integralClosure O K))) :=
      isArtinian_of_finite
    infer_instance
  letI : Finite (MaximalSpectrum (O ⧸ c.comap (algebraMap O (integralClosure O K)))) := hfinSpec
  have hcRange : ∀ z ∈ c, z ∈ Set.range (algebraMap O (integralClosure O K)) :=
    conductor_range O hInt hFree f hf
  letI : Finite (NT0335.ConductorExact.QuotientUnits (A := O) (B := integralClosure O K) (c := c)) := by
    letI : Finite (integralClosure O K ⧸ c)ˣ := inferInstance
    infer_instance
  have hpicMax : Finite (CommRing.Pic (𝓞 K)) :=
    Finite.of_equiv _ (ClassGroup.equivPic (𝓞 K)).toEquiv
  have hpicB : Finite (CommRing.Pic (integralClosure O K)) := by
    letI : Finite (CommRing.Pic (𝓞 K)) := hpicMax
    exact (finite_pic_of_equiv e.toRingEquiv.symm).1
  letI : Finite (CommRing.Pic (integralClosure O K)) := hpicB
  have hfgOK : Module.Finite O (𝓞 K) := by
    letI : IsScalarTower ℤ O (𝓞 K) :=
      IsScalarTower.of_algebraMap_eq fun x => Subtype.ext rfl
    exact Module.Finite.of_restrictScalars_finite ℤ O (𝓞 K)
  have hfg : Module.Finite O (integralClosure O K) := by
    letI : Module.Finite O (𝓞 K) := hfgOK
    exact Module.Finite.equiv e.toLinearEquiv
  have hPicSurj : Function.Surjective (CommRing.Pic.mapAlgebra O (integralClosure O K)) :=
    NT0335.pic_mapAlgebra_surjective (fun p hp hprime => hprime.isMaximal hp) hfg
  let u : Oˣ →* (integralClosure O K)ˣ := Units.map (algebraMap O (integralClosure O K)).toMonoidHom
  let b := NT0335.ConductorExact.unitToQuotient (A := O) (B := integralClosure O K) (c := c)
  let q := NT0335.ConductorExact.quotientBoundary (A := O) (B := integralClosure O K) (c := c) hcRange
  let d := CommRing.Pic.mapAlgebra O (integralClosure O K)
  have hUB : u.range = b.ker := (NT0335.ConductorExact.ker_unitToQuotient (A := O)
    (B := integralClosure O K) (c := c) hcRange).symm
  have hBQ : b.range = q.ker := (NT0335.ConductorExact.ker_quotientBoundary (A := O)
    (B := integralClosure O K) (c := c) hcRange).symm
  have hQA : q.range = d.ker := NT0335.ConductorExact.range_quotientBoundary_eq_picKer
    (A := O) (B := integralClosure O K) (c := c) hcRange
  letI : Finite ((integralClosure O K)ˣ ⧸ u.range) := finite_quotient_of_exact u b hUB
  have hqCard : Nat.card (NT0335.ConductorExact.QuotientUnits (A := O)
      (B := integralClosure O K) (c := c)) *
      Nat.card ((O ⧸ c.comap (algebraMap O (integralClosure O K)))ˣ) =
      Nat.card ((integralClosure O K ⧸ c)ˣ) := by
    exact (square_quot_card c Ideal.quotientMap_injective).symm
  obtain ⟨hPicO, hCard⟩ := finite_square_full u b q d hUB hBQ hQA hPicSurj hqCard
  letI : Finite (CommRing.Pic O) := hPicO
  have hClassO : Finite (ClassGroup O) :=
    Finite.of_equiv _ (ClassGroup.equivPic O).toEquiv.symm
  let v : Oˣ →* (𝓞 K)ˣ := Units.map (toOK O hInt).toMonoidHom
  have hqunit : Nat.card ((integralClosure O K)ˣ ⧸ u.range) =
      Nat.card (unitsQuot O hInt) := by
    have eu := unitQuotTransport (toOK O hInt)
      (algebraMap O (integralClosure O K)) e.toRingEquiv hMap
    exact (Nat.card_congr eu.toEquiv).symm
  have hPicCard : Nat.card (CommRing.Pic O) = Nat.card (ClassGroup O) :=
    (Nat.card_congr (ClassGroup.equivPic O).toEquiv).symm
  have hBcard : Nat.card (CommRing.Pic (integralClosure O K)) =
      NumberField.classNumber K := finite_pic_normalization e.toRingEquiv
  have hcA : Nat.card ((O ⧸ c.comap (algebraMap O (integralClosure O K)))ˣ) =
      Nat.card ((O ⧸ fO)ˣ) := by rw [← hcO]
  have hcB : Nat.card ((integralClosure O K ⧸ c)ˣ) =
      Nat.card ((𝓞 K ⧸ f)ˣ) :=
    (quotient_units_card e.toRingEquiv f c hc).symm
  have hquotFinite : Finite (unitsQuot O hInt) := by
    have eu := unitQuotTransport (toOK O hInt)
      (algebraMap O (integralClosure O K)) e.toRingEquiv hMap
    exact Finite.of_equiv _ eu.symm.toEquiv
  have hRank : grpRank Oˣ = grpRank (𝓞 K)ˣ ∧
      grpRank (𝓞 K)ˣ = (nrRealPlaces K + nrComplexPlaces K) - 1 := by
    have hv : Function.Injective v := Units.map_injective (by
      intro x y hxy
      exact Subtype.ext (congrArg (fun z : 𝓞 K => (z : K)) hxy))
    have hvr : v.range = (Units.map (toOK_test O hInt : O →* 𝓞 K)).range := by rfl
    letI : Finite ((𝓞 K)ˣ ⧸ v.range) := hvr ▸ hquotFinite
    exact ⟨grpRank_eq_of_finite_cokernel v hv, maximal_order_grpRank K⟩
  refine ⟨⟨hquotFinite, hClassO⟩, ?_, hRank⟩
  simpa [hPicCard, hqunit, hcA, hBcard, hcB] using hCard

/-- (12.12) Finiteness, class-number formula, and unit rank for an order. -/
theorem statement {K : Type*} [Field K] [NumberField K] (𝒪 : Subring K)
    (hInt : ∀ x : 𝒪, IsIntegral ℤ (x : K))
    (hFree : Nonempty (Module.Basis (Fin (Module.finrank ℚ K)) ℤ 𝒪))
    (f : Ideal (𝓞 K)) (hf : IsConductor 𝒪 hInt f)
    (f𝒪 : Ideal 𝒪) (hf𝒪 : IsConductorContraction 𝒪 hInt f f𝒪) :
    (Finite (unitsQuot 𝒪 hInt) ∧ Finite (ClassGroup 𝒪)) ∧
    (Nat.card (ClassGroup 𝒪) * Nat.card (unitsQuot 𝒪 hInt) * Nat.card ((𝒪 ⧸ f𝒪)ˣ)
      = NumberField.classNumber K * Nat.card ((𝓞 K ⧸ f)ˣ)) ∧
    (grpRank 𝒪ˣ = grpRank (𝓞 K)ˣ ∧
      grpRank (𝓞 K)ˣ = (nrRealPlaces K + nrComplexPlaces K) - 1) := by
  exact statement_core 𝒪 hInt hFree f hf f𝒪 hf𝒪

end I_12_12
end Neukirch_ANT_I_12_12
