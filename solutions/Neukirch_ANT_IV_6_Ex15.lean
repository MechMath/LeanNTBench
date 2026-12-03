/- @problem
id:          NT-0314
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 6.Ex15
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_IV_6_Ex15.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/324
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Common.ClassField.BasePValuation
import Common.ClassField.DegreeModulation
import Common.ClassField.TransferComposition
import Common.ClassField.OrbitAbelianizationMaps
import Common.ClassField.PiAbModulation
import Common.ClassField.OrbitPointPush
import Common.ClassField.OrbitSubobjects

/- NT-0301 proof-only arithmetic through the end of its namespace is copied
   from .workspace/tmp/nt0301-prop/NT0301ProPNormalizedDegreeClassification.lean.
   The NT-0314 bridge follows that existing proof. -/

/-!
# Parameterized degree data for NT-0301

This is the first codomain-independent layer of the abstract reciprocity
development.  The existing `ClassFormation.DegreeData` fixes its codomain to
`Multiplicative ZHat`; here the additive degree target is a parameter.

The finite Frobenius lifting step uses the fact that every class modulo a
finite-index subgroup has a strictly positive integral representative. This
file proves that fact for `ZP P` using a finite Chinese remainder argument
and openness of full-rank multiple subgroups.
-/

set_option autoImplicit false

namespace Neukirch_ANT_IV_5_Ex2.Parameterized

noncomputable section

universe u v

/-- A chosen copy of the integers in an additive degree target. -/
structure IntegralDegreeTarget (C : Type v) [AddCommGroup C] where
  integer : ℤ →+ C

namespace IntegralDegreeTarget

variable {C : Type v} [AddCommGroup C]

/-- The multiplicative degree corresponding to the integer `n`. -/
def positive (T : IntegralDegreeTarget C) (n : ℕ) : Multiplicative C :=
  Multiplicative.ofAdd (T.integer (n : ℤ))

@[simp] theorem positive_zero (T : IntegralDegreeTarget C) : T.positive 0 = 1 := by
  simp [positive]

@[simp] theorem positive_add (T : IntegralDegreeTarget C) (m n : ℕ) :
    T.positive (m + n) = T.positive m * T.positive n := by
  simp [positive, Nat.cast_add]

end IntegralDegreeTarget

/-- The finite-index coset property of the degree target used to produce
strictly positive Frobenius lifts. -/
def PositiveCosetRepresentatives {C : Type v} [AddCommGroup C]
    (T : IntegralDegreeTarget C) : Prop :=
  ∀ J : Subgroup (Multiplicative C), J.index ≠ 0 → ∀ z : Multiplicative C,
    ∃ n : ℕ, 0 < n ∧ z⁻¹ * T.positive n ∈ J

/-- Every prime divisor of an index belongs to `P`. -/
def HasPrimeSupport (P : Set Nat.Primes) (n : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ n → ∃ p ∈ P, (p : Nat.Primes).1 = q

variable {G : Type u} [Group G] [TopologicalSpace G]
variable {C : Type v} [AddCommGroup C] [TopologicalSpace C]

/-- Degree data with a parameterized profinite additive target.  This is the
codomain-general counterpart of `ClassFormation.DegreeData`. -/
structure DegreeData (G : Type u) [Group G] [TopologicalSpace G]
    (C : Type v) [AddCommGroup C] [TopologicalSpace C] where
  target : IntegralDegreeTarget C
  degree : G →ₜ* Multiplicative C
  degree_surjective : Function.Surjective degree

namespace DegreeData

variable (D : DegreeData G C)

/-- The inertia subgroup of a parameterized degree map. -/
def inertia : Subgroup G := D.degree.toMonoidHom.ker

@[simp] theorem mem_inertia_iff (g : G) : g ∈ D.inertia ↔ D.degree g = 1 :=
  Iff.rfl

/-- The image of a subgroup under the actual degree map. -/
def subgroupImage (H : Subgroup G) : Subgroup (Multiplicative C) :=
  H.map D.degree.toMonoidHom

/-- The actual residue degree attached to a subgroup. -/
def residueDegree (H : Subgroup G) : ℕ := (D.subgroupImage H).index

/-- The degree image of the full ambient group is the whole target. -/
@[simp] theorem subgroupImage_top : D.subgroupImage ⊤ = ⊤ := by
  exact Subgroup.map_top_of_surjective D.degree.toMonoidHom D.degree_surjective

@[simp] theorem residueDegree_top : D.residueDegree ⊤ = 1 := by
  simp [residueDegree]

/-- A finite-index subgroup has finite-index degree image.  This is the
group-theoretic input which lets the target's positive-coset property apply. -/
theorem subgroupImage_index_ne_zero (H : Subgroup G) (hH : H.index ≠ 0) :
    (D.subgroupImage H).index ≠ 0 := by
  have hle : H ≤ (D.subgroupImage H).comap D.degree.toMonoidHom :=
    Subgroup.le_comap_map D.degree.toMonoidHom H
  have hdvd : ((D.subgroupImage H).comap D.degree.toMonoidHom).index ∣ H.index :=
    Subgroup.index_dvd_of_le hle
  have hcomap : ((D.subgroupImage H).comap D.degree.toMonoidHom).index =
      (D.subgroupImage H).index :=
    Subgroup.index_comap_of_surjective _ D.degree_surjective
  rw [hcomap] at hdvd
  intro hz
  rw [hz] at hdvd
  exact hH (zero_dvd_iff.mp hdvd)

/-- The index of the degree image divides the original subgroup index. -/
theorem subgroupImage_index_dvd (H : Subgroup G) :
    (D.subgroupImage H).index ∣ H.index := by
  have hle : H ≤ (D.subgroupImage H).comap D.degree.toMonoidHom :=
    Subgroup.le_comap_map D.degree.toMonoidHom H
  have hdvd : ((D.subgroupImage H).comap D.degree.toMonoidHom).index ∣ H.index :=
    Subgroup.index_dvd_of_le hle
  rwa [Subgroup.index_comap_of_surjective _ D.degree_surjective] at hdvd

/-- A representative of a finite quotient whose degree is a strictly positive
integral degree.  This is the parameterized version of the core lifting
calculation in `frobeniusRestriction_surjective`.

It is deliberately stated directly on quotient representatives, so it does
not depend on the later normalized-degree, abstract-field, or valuation APIs. -/
theorem exists_positive_degree_quotientRepresentative
    (hpositive : PositiveCosetRepresentatives D.target)
    (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)] (q : G ⧸ N) :
    ∃ t : G, QuotientGroup.mk t = q ∧
      ∃ n : ℕ, 0 < n ∧ D.degree t = D.target.positive n := by
  refine Quotient.inductionOn' q ?_
  intro s
  have hN0 : N.index ≠ 0 := N.index_ne_zero_of_finite
  have hImage0 : (D.subgroupImage N).index ≠ 0 :=
    D.subgroupImage_index_ne_zero N hN0
  obtain ⟨n, hn, l, hlN, hdl⟩ :=
    hpositive (D.subgroupImage N) hImage0 (D.degree s)
  refine ⟨s * l, ?_, n, hn, ?_⟩
  · apply QuotientGroup.eq.mpr
    change (s * l)⁻¹ * s ∈ N
    simpa [mul_inv_rev, mul_assoc] using N.inv_mem hlN
  · rw [map_mul, show D.degree l = _ from hdl]
    simp

/-- Surjectivity formulation of the positive Frobenius lifting theorem. -/
theorem positiveFrobeniusRestriction_surjective
    (hpositive : PositiveCosetRepresentatives D.target)
    (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)] :
    Function.Surjective
      (fun x : {t : G // ∃ n : ℕ, 0 < n ∧ D.degree t = D.target.positive n} =>
        (QuotientGroup.mk x.1 : G ⧸ N)) := by
  intro q
  obtain ⟨t, htq, n, hn, hdt⟩ :=
    D.exists_positive_degree_quotientRepresentative hpositive N q
  exact ⟨⟨t, n, hn, hdt⟩, htq⟩

end DegreeData

/-! The actual `ZP P` target and its elementary integral-degree formulas. -/

open LeanNTBench.ClassField

/-- The diagonal integer map into the product of the selected `p`-adic
integer rings. -/
def zpIntegralTarget (P : Set Nat.Primes) : IntegralDegreeTarget (ZP P) where
  integer :=
    { toFun := fun m p => (m : ℤ_[(p : Nat.Primes).1])
      map_zero' := by ext p; simp
      map_add' := by intro m n; ext p; simp }

@[simp] theorem zpIntegralTarget_integer_apply (P : Set Nat.Primes) (m : ℤ)
    (p : P) : (zpIntegralTarget P).integer m p = (m : ℤ_[(p : Nat.Primes).1]) :=
  rfl

@[simp] theorem zp_positive_apply (P : Set Nat.Primes) (n : ℕ) (p : P) :
    ((zpIntegralTarget P).positive n).toAdd p = (n : ℤ_[(p : Nat.Primes).1]) :=
  rfl

/-- The positive degrees used in NT-0301 are powers of the diagonal degree
one, just as in the all-prime `ZHat` development. -/
theorem zp_positive_eq_pow_one (P : Set Nat.Primes) (n : ℕ) :
    (zpIntegralTarget P).positive n =
      (Multiplicative.ofAdd ((1 : ℕ) : ZP P)) ^ n := by
  apply Multiplicative.ext
  ext p
  simp [IntegralDegreeTarget.positive, zpIntegralTarget]

/-- The original degree homomorphism packages directly as parameterized
degree data; no equivalence with `ZHat` is used. -/
def zpDegreeData (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d) :
    DegreeData G (ZP P) where
  target := zpIntegralTarget P
  degree :=
    { toMonoidHom := d
      continuous_toFun := hd_cont }
  degree_surjective := hd_surj

@[simp] theorem zpDegreeData_degree (P : Set Nat.Primes)
    (d : G →* Multiplicative (ZP P)) (hd_cont : Continuous d)
    (hd_surj : Function.Surjective d) (g : G) :
    (zpDegreeData P d hd_cont hd_surj).degree g = d g :=
  rfl

/-- The parameterized residue degree agrees definitionally with the
benchmark's actual residue degree on open subgroups. -/
@[simp] theorem zpDegreeData_residueDegree_open
    (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (H : OpenSubgroup G) :
    (zpDegreeData P d hd_cont hd_surj).residueDegree H.toSubgroup =
      residueDegree d H :=
  rfl

/-- The parameterized inertia subgroup is the actual kernel of `d`. -/
@[simp] theorem zpDegreeData_inertia
    (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d) :
    (zpDegreeData P d hd_cont hd_surj).inertia = d.ker :=
  rfl

/-- The base valuation input is converted to the unique normalized family
already constructed in `Common.ClassField.BasePValuation`. -/
def zpValuationData
    {A : Type*} [CommGroup A] [MulDistribMulAction G A]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P))
    (hd_surj : Function.Surjective d)
    (v : BasePValuation (G := G) (A := A) P d) :
    PValuation (G := G) (A := A) P d :=
  v.toPValuation hd_surj

@[simp] theorem zpValuationData_at_top
    {A : Type*} [CommGroup A] [MulDistribMulAction G A]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P))
    (hd_surj : Function.Surjective d)
    (v : BasePValuation (G := G) (A := A) P d)
    (a : Fixed (G := G) (A := A) (⊤ : OpenSubgroup G)) :
    (zpValuationData P d hd_surj v).valuation ⊤ a = v.valuation a := by
  exact v.normalizedHom_top hd_surj a

/-! Adapted from the open-multiples argument in
`solutions/Neukirch_ANT_IV_5_Ex3.lean`, originally by Naganori Yamaguchi
(assisted by OpenAI Codex). -/

theorem zp_nsmul_range_isOpen (P : Set Nat.Primes) (n : ℕ) (hn : n ≠ 0) :
    IsOpen (Set.range (fun z : ZP P => n • z)) := by
  let S : Set {p : Nat.Primes // p ∈ (P : Set Nat.Primes)} :=
    {p | (p.1 : ℕ) ∣ n}
  have hS : S.Finite := by
    refine ((Set.finite_le_nat n).preimage (f := fun p => (p.1 : ℕ)) ?_).subset ?_
    · intro p hp q hq he
      exact Subtype.ext (Subtype.ext he)
    · intro p hp
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hp
  let U : ∀ p : {p : Nat.Primes // p ∈ (P : Set Nat.Primes)}, Set ℤ_[p.1.1] :=
    fun p => if (p.1 : ℕ) ∣ n then (Ideal.span {(n : ℤ_[p.1.1])} : Set ℤ_[p.1.1]) else Set.univ
  have hUopen : ∀ p ∈ S, IsOpen (U p) := by
    intro p hp
    simp only [S, Set.mem_setOf_eq] at hp
    rw [show U p = (Ideal.span {(n : ℤ_[p.1.1])} : Set ℤ_[p.1.1]) by simp [U, hp]]
    apply IsDiscreteValuationRing.isOpen_iff.mpr
    intro heq
    exact (Nat.cast_ne_zero.mpr hn) (Ideal.span_singleton_eq_bot.mp heq)
  have hpi : IsOpen (S.pi U) := isOpen_set_pi hS hUopen
  have hsub : S.pi U ⊆ Set.range (fun z : ZP P => n • z) := by
    intro x hx
    let z : ZP P := fun p =>
      if hp : (p.1 : ℕ) ∣ n then
        Classical.choose (Ideal.mem_span_singleton.mp
          (show x p ∈ Ideal.span {(n : ℤ_[p.1.1])} by
            simpa [U, hp] using hx p (by simpa [S] using hp)))
      else
        Classical.choose (isUnit_iff_exists_inv.mp (PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd p.1.2).mpr hp)))) * x p
    refine ⟨z, funext fun p => ?_⟩
    by_cases hp : (p.1 : ℕ) ∣ n
    · have hz := Classical.choose_spec
        (Ideal.mem_span_singleton.mp
          (show x p ∈ Ideal.span {(n : ℤ_[p.1.1])} by
            simpa [U, hp] using hx p (by simpa [S] using hp)))
      simpa [z, hp, nsmul_eq_mul, mul_comm] using hz.symm
    · have hu : IsUnit (n : ℤ_[p.1.1]) := by
        exact PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
          ((Nat.Prime.coprime_iff_not_dvd p.1.2).mpr hp))
      change (n : ℤ_[p.1.1]) * z p = x p
      rw [show z p = Classical.choose (isUnit_iff_exists_inv.mp hu) * x p by simp [z, hp]]
      rw [← mul_assoc, (Classical.choose_spec (isUnit_iff_exists_inv.mp hu)), one_mul]
  have hzero : (0 : ZP P) ∈ S.pi U := by
    rw [Set.mem_pi]
    intro p hp
    simp [U]
  exact AddSubgroup.isOpen_of_mem_nhds
    (AddMonoidHom.range (nsmulAddMonoidHom (α := ZP P) n))
    (Filter.mem_of_superset (hpi.mem_nhds hzero) hsub)

/-! Adapted from the finite CRT and diagonal-density argument in
`solutions/Neukirch_ANT_IV_5_Ex3.lean`, originally by Naganori Yamaguchi
(assisted by OpenAI Codex).  The index type is now arbitrary `P`. -/

theorem zp_finite_approximation (P : Set Nat.Primes) (s : Finset {p : Nat.Primes // p ∈ (P : Set Nat.Primes)})
    (k : {p : Nat.Primes // p ∈ (P : Set Nat.Primes)} → ℕ)
    (x : ZP P) :
    ∃ a : ℕ, ∀ p ∈ s,
      PadicInt.toZModPow (k p) (a : ℤ_[p.1.1]) =
        PadicInt.toZModPow (k p) (x p) := by
  let m : {p : Nat.Primes // p ∈ (P : Set Nat.Primes)} → ℕ :=
    fun p => p.1.1 ^ k p
  let b : {p : Nat.Primes // p ∈ (P : Set Nat.Primes)} → ℕ :=
    fun p => (x p).appr (k p)
  have hm : ∀ p ∈ s, m p ≠ 0 := by
    intro p _
    exact pow_ne_zero _ p.1.2.ne_zero
  have hcop : (s : Set _).Pairwise (Function.onFun Nat.Coprime m) := by
    intro p hp q hq hpq
    apply Nat.Coprime.pow
    exact (Nat.coprime_primes p.1.2 q.1.2).mpr (fun heq =>
      hpq (Subtype.ext (Subtype.ext heq)))
  let a := Nat.chineseRemainderOfFinset b m s hm hcop
  refine ⟨a.1, ?_⟩
  intro p hp
  have hmod := a.2 p hp
  simp only [m, b] at hmod
  have hcast : (a.1 : ZMod (p.1.1 ^ k p)) = ((x p).appr (k p) : ZMod (p.1.1 ^ k p)) := by
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  simpa [PadicInt.toZModPow, PadicInt.toZModHom] using hcast

private theorem padic_congruence_mem_open
    (P : Set Nat.Primes) (p : {p : Nat.Primes // p ∈ (P : Set Nat.Primes)})
    (x : ℤ_[p.1.1]) (U : Set ℤ_[p.1.1])
    (hU : IsOpen U) (hx : x ∈ U) :
    ∃ k : ℕ, ∀ y : ℤ_[p.1.1],
      PadicInt.toZModPow k y = PadicInt.toZModPow k x → y ∈ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p.1.1 hε
  refine ⟨k, fun y hy => hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  apply lt_of_le_of_lt _ hk
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, hy, sub_self]


/-- The ordinary nonnegative integers are dense in the product of all p-adic
integer rings. The simultaneous approximation is the finite Chinese remainder
theorem, with no imposed compatibility between different primes. -/
theorem zp_nat_diagonal_dense (P : Set Nat.Primes) :
    DenseRange (fun n : ℕ => (n : ZP P)) := by
  rw [DenseRange, dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨x, hx⟩ := hUne
  obtain ⟨s, V, hV, hsU⟩ := isOpen_pi_iff.mp hU x hx
  let k : {p : Nat.Primes // p ∈ (P : Set Nat.Primes)} → ℕ :=
    fun p => if hp : p ∈ s then
      Classical.choose (padic_congruence_mem_open P p (x p) (V p)
        (hV p hp).1 (hV p hp).2)
    else 0
  obtain ⟨a, ha⟩ := zp_finite_approximation P s k x
  refine ⟨(a : ZP P), hsU ?_, ⟨a, rfl⟩⟩
  intro p hp
  have hk := ha p hp
  have hkdef : k p = Classical.choose (padic_congruence_mem_open P p (x p) (V p)
      (hV p hp).1 (hV p hp).2) := by simp [k, Finset.mem_coe.mp hp]
  rw [hkdef] at hk
  have hstep := Classical.choose_spec (padic_congruence_mem_open P p (x p) (V p)
    (hV p hp).1 (hV p hp).2)
  exact hstep _ (by simpa using hk)

/-- Every finite-index subgroup of the selected p-adic product is open.
The exponent `J.index` places an open full-rank multiple subgroup inside it. -/
theorem zp_finiteIndexSubgroup_isOpen (P : Set Nat.Primes)
    (J : Subgroup (Multiplicative (ZP P))) (hJ : J.index ≠ 0) :
    IsOpen (J : Set (Multiplicative (ZP P))) := by
  letI : J.Normal := inferInstance
  have hsubset : Set.range (fun z : ZP P =>
      Multiplicative.ofAdd (J.index • z)) ⊆ (J : Set (Multiplicative (ZP P))) := by
    rintro x ⟨z, rfl⟩
    change (Multiplicative.ofAdd z) ^ J.index ∈ J
    exact J.pow_index_mem _
  have hopen : IsOpen (Set.range (fun z : ZP P =>
      Multiplicative.ofAdd (J.index • z))) := by
    have h := zp_nsmul_range_isOpen P J.index hJ
    convert (isOpenMap_ofAdd _ h) using 1
    ext x
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨J.index • z, ⟨z, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩
  have hone : (1 : Multiplicative (ZP P)) ∈
      Set.range (fun z : ZP P => Multiplicative.ofAdd (J.index • z)) := by
    exact ⟨0, by simp⟩
  exact J.isOpen_of_mem_nhds
    (Filter.mem_of_superset (hopen.mem_nhds hone) hsubset)

/-- The arithmetic coset property needed from `ZP P`, restricted to the
indices which can arise from finite pro-`P` quotients. -/
def ProPPositiveCosetRepresentatives (P : Set Nat.Primes) : Prop :=
  ∀ J : Subgroup (Multiplicative (ZP P)),
    J.index ≠ 0 → HasPrimeSupport P J.index →
    ∀ z : Multiplicative (ZP P),
      ∃ n : ℕ, 0 < n ∧ z⁻¹ * (zpIntegralTarget P).positive n ∈ J

/-- Every finite-index degree coset contains a positive integral
representative.  The proof uses openness and the CRT density of diagonal
naturals; the prime-support restriction is consequently unnecessary here. -/
theorem zp_proPPositiveCosetRepresentatives (P : Set Nat.Primes) :
    ProPPositiveCosetRepresentatives P := by
  intro J hJ _ z
  have hOpenJ : IsOpen (J : Set (Multiplicative (ZP P))) :=
    zp_finiteIndexSubgroup_isOpen P J hJ
  have hOpenCoset : IsOpen {x : Multiplicative (ZP P) | z⁻¹ * x ∈ J} :=
    hOpenJ.preimage (continuous_const.mul continuous_id)
  have hNonempty : {x : Multiplicative (ZP P) | z⁻¹ * x ∈ J}.Nonempty := by
    exact ⟨z, by simp⟩
  have hDense : DenseRange (fun n : ℕ => (zpIntegralTarget P).positive n) := by
    have h := zp_nat_diagonal_dense P
    have hOfAdd : DenseRange (Multiplicative.ofAdd : ZP P → Multiplicative (ZP P)) :=
      (show Function.Surjective (Multiplicative.ofAdd : ZP P → Multiplicative (ZP P)) from
        fun x => ⟨x.toAdd, rfl⟩).denseRange
    have hComp := hOfAdd.comp h continuous_ofAdd
    exact hComp
  obtain ⟨x, hx, n, hn⟩ :=
    (dense_iff_inter_open.mp hDense) _ hOpenCoset hNonempty
  by_cases hn0 : n = 0
  · refine ⟨J.index, Nat.pos_of_ne_zero hJ, ?_⟩
    have hx0 : z⁻¹ ∈ J := by
      rcases hn with rfl
      simpa [hn0, IntegralDegreeTarget.positive] using hx
    have hpow : (zpIntegralTarget P).positive J.index ∈ J := by
      letI : J.Normal := inferInstance
      rw [zp_positive_eq_pow_one]
      exact J.pow_index_mem _
    exact J.mul_mem hx0 hpow
  · refine ⟨n, Nat.pos_of_ne_zero hn0, ?_⟩
    simpa [← hn] using hx

/-- The pro-`P` restriction passes to a subgroup's degree image. -/
theorem degreeImage_hasPrimeSupport
    (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (N : Subgroup G) (hproP : HasPrimeSupport P N.index) :
    HasPrimeSupport P ((zpDegreeData P d hd_cont hd_surj).subgroupImage N).index := by
  intro q hq hqImage
  apply hproP q hq
  exact dvd_trans hqImage
    ((zpDegreeData P d hd_cont hd_surj).subgroupImage_index_dvd N)

/-- Positive Frobenius representatives in a finite pro-`P` quotient. The
arithmetic coset theorem is proved above for arbitrary `P`. -/
theorem exists_proP_positive_degree_quotientRepresentative
    (P : Set Nat.Primes) (d : G →* Multiplicative (ZP P))
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)]
    (hproP : HasPrimeSupport P N.index) (q : G ⧸ N) :
    ∃ t : G, QuotientGroup.mk t = q ∧
      ∃ n : ℕ, 0 < n ∧ d t = Multiplicative.ofAdd ((n : ℕ) : ZP P) := by
  let D := zpDegreeData P d hd_cont hd_surj
  refine Quotient.inductionOn' q ?_
  intro s
  have hN0 : N.index ≠ 0 := N.index_ne_zero_of_finite
  have hImage0 : (D.subgroupImage N).index ≠ 0 :=
    D.subgroupImage_index_ne_zero N hN0
  have hsupport : HasPrimeSupport P (D.subgroupImage N).index :=
    degreeImage_hasPrimeSupport P d hd_cont hd_surj N hproP
  obtain ⟨n, hn, l, hlN, hdl⟩ :=
    (zp_proPPositiveCosetRepresentatives P)
      (D.subgroupImage N) hImage0 hsupport (d s)
  refine ⟨s * l, ?_, n, hn, ?_⟩
  · apply QuotientGroup.eq.mpr
    change (s * l)⁻¹ * s ∈ N
    simpa [mul_inv_rev, mul_assoc] using N.inv_mem hlN
  · rw [map_mul, show d l = _ from hdl]
    apply Multiplicative.ext
    ext p
    simp [IntegralDegreeTarget.positive, zpIntegralTarget]

/-! Finite-index classification for an arbitrary selected set of primes. -/

/-- Every coset of a finite-index subgroup contains a diagonal natural integer. -/
theorem zp_coset_contains_nat (P : Set Nat.Primes)
    (J : AddSubgroup (ZP P)) (hJ : J.index ≠ 0) (x : ZP P) :
    ∃ a : ℕ, x - (a : ZP P) ∈ J := by
  have hOpen : IsOpen (J : Set (ZP P)) := by
    have h := zp_finiteIndexSubgroup_isOpen P J.toSubgroup hJ
    exact h
  have hCoset : IsOpen {y : ZP P | x - y ∈ J} :=
    hOpen.preimage (continuous_const.sub continuous_id)
  have hNonempty : {y : ZP P | x - y ∈ J}.Nonempty :=
    ⟨x, by simp⟩
  obtain ⟨_, hy, a, rfl⟩ :=
    (dense_iff_inter_open.mp (zp_nat_diagonal_dense P)) _ hCoset hNonempty
  exact ⟨a, hy⟩

/-- A finite-index additive subgroup of `ZP P` is the image of
multiplication by its index. -/
theorem zp_addSubgroup_eq_nsmul_range (P : Set Nat.Primes)
    (J : AddSubgroup (ZP P)) (hJ : J.index ≠ 0) :
    J = (nsmulAddMonoidHom (α := ZP P) J.index).range := by
  have hle : (nsmulAddMonoidHom (α := ZP P) J.index).range ≤ J := by
    rintro y ⟨x, rfl⟩
    exact J.nsmul_index_mem x
  have hRangeOpen : IsOpen
      ((nsmulAddMonoidHom (α := ZP P) J.index).range : Set (ZP P)) := by
    simpa [AddMonoidHom.coe_range] using zp_nsmul_range_isOpen P J.index hJ
  have hDense : DenseRange (fun a : ℕ => (a : ZP P)) := zp_nat_diagonal_dense P
  have hInt : ∀ a : ℕ, (a : ZP P) ∈ J →
      (a : ZP P) ∈ (nsmulAddMonoidHom (α := ZP P) J.index).range := by
    intro a ha
    have hdiv : J.index ∣ a := by
      letI : J.Normal := inferInstance
      let q : (ZP P) ⧸ J := ((1 : ℕ) : ZP P)
      have hgen : ∀ y : (ZP P) ⧸ J, y ∈ AddSubgroup.zmultiples q := by
        refine Quotient.ind' (fun x => ?_)
        obtain ⟨b, hb⟩ := zp_coset_contains_nat P J hJ x
        have heq : (x : (ZP P) ⧸ J) = (b : ℕ) • q := by
          apply (QuotientAddGroup.eq_iff_sub_mem).2
          simpa [q, Nat.smul_one_eq_cast] using hb
        change (x : (ZP P) ⧸ J) ∈ AddSubgroup.zmultiples q
        rw [heq]
        exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples q) _
      have horder : addOrderOf q = J.index := by
        rw [addOrderOf_eq_card_of_forall_mem_zmultiples hgen]
        exact (AddSubgroup.index_eq_card J).symm
      have hz : a • q = 0 := by
        have hq : ((a : ZP P) : (ZP P) ⧸ J) = 0 :=
          (QuotientAddGroup.eq_zero_iff (a : ZP P)).mpr ha
        calc
          a • q = ((a • (1 : ZP P) : ZP P) : (ZP P) ⧸ J) := by
            change a • ((1 : ZP P) : (ZP P) ⧸ J) = _
            exact (map_nsmul (QuotientAddGroup.mk' J) a (1 : ZP P)).symm
          _ = ((a : ZP P) : (ZP P) ⧸ J) := by
            congr 1
            ext p
            simp
          _ = 0 := hq
      exact horder ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
    obtain ⟨b, rfl⟩ := hdiv
    exact ⟨(b : ZP P), by ext p; simp [nsmul_eq_mul, Nat.cast_mul]⟩
  apply le_antisymm
  · intro x hx
    have hCoset : IsOpen {y : ZP P | x - y ∈
        (nsmulAddMonoidHom (α := ZP P) J.index).range} :=
      hRangeOpen.preimage (continuous_const.sub continuous_id)
    have hNonempty : {y : ZP P | x - y ∈
        (nsmulAddMonoidHom (α := ZP P) J.index).range}.Nonempty :=
      ⟨x, by
        change x - x ∈
          (nsmulAddMonoidHom (α := ZP P) J.index).range
        rw [sub_self]
        exact AddSubgroup.zero_mem _⟩
    obtain ⟨_, hy, a, rfl⟩ :=
      (dense_iff_inter_open.mp hDense) _ hCoset hNonempty
    have haJ : (a : ZP P) ∈ J := by
      convert J.sub_mem hx (hle hy) using 1
      ext p
      simp
    have haR := hInt a haJ
    have hsum := (nsmulAddMonoidHom (α := ZP P) J.index).range.add_mem hy haR
    simpa using hsum
  · exact hle

/-- Multiplication by a positive integer on the selected p-adic product. -/
def zpMulNat (P : Set Nat.Primes) (n : ℕ) :
    ContinuousAddMonoidHom (ZP P) (ZP P) where
  toFun x := n • x
  map_zero' := nsmul_zero n
  map_add' := fun x y => nsmul_add x y n
  continuous_toFun := continuous_nsmul n

@[simp] theorem zpMulNat_apply (P : Set Nat.Primes) (n : ℕ) (x : ZP P) :
    zpMulNat P n x = n • x := rfl

theorem zpMulNat_injective (P : Set Nat.Primes) {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (zpMulNat P n) := by
  intro x y h
  apply zp_pow_injective (P := P) hn
  exact congrArg Multiplicative.ofAdd h

/-- Continuous division by a positive integer on its image. -/
noncomputable def zpDivide (P : Set Nat.Primes) (n : ℕ) (hn : n ≠ 0) :
    ContinuousAddMonoidHom (zpMulNat P n).toAddMonoidHom.range (ZP P) := by
  let e : ZP P ≃+
      (zpMulNat P n).toAddMonoidHom.range :=
    AddMonoidHom.ofInjective (zpMulNat_injective P hn)
  have he : Continuous e := by
    change Continuous fun x : ZP P =>
      (⟨zpMulNat P n x, ⟨x, rfl⟩⟩ :
        (zpMulNat P n).toAddMonoidHom.range)
    exact Continuous.subtype_mk (map_continuous (zpMulNat P n))
      fun x => ⟨x, rfl⟩
  let h : ZP P ≃ₜ
      (zpMulNat P n).toAddMonoidHom.range :=
    he.homeoOfEquivCompactToT2
  exact
    { e.symm.toAddMonoidHom with
      continuous_toFun := h.symm.continuous }

@[simp] theorem zpMulNat_zpDivide (P : Set Nat.Primes) (n : ℕ)
    (hn : n ≠ 0) (y : (zpMulNat P n).toAddMonoidHom.range) :
    zpMulNat P n (zpDivide P n hn y) = y.1 := by
  obtain ⟨x, hx⟩ := y.2
  have hy : y = ⟨zpMulNat P n x, ⟨x, rfl⟩⟩ :=
    Subtype.ext hx.symm
  rw [hy]
  change zpMulNat P n
    ((AddMonoidHom.ofInjective (zpMulNat_injective P hn)).symm
      ((AddMonoidHom.ofInjective (zpMulNat_injective P hn)) x)) = _
  rw [AddEquiv.symm_apply_apply]

@[simp] theorem zpDivide_zpMulNat (P : Set Nat.Primes) (n : ℕ)
    (hn : n ≠ 0) (x : ZP P) :
    zpDivide P n hn ⟨zpMulNat P n x, ⟨x, rfl⟩⟩ = x := by
  change
    (AddMonoidHom.ofInjective (zpMulNat_injective P hn)).symm
      ((AddMonoidHom.ofInjective (zpMulNat_injective P hn)) x) = x
  exact AddEquiv.symm_apply_apply _ _

namespace DegreeData

variable {P : Set Nat.Primes}
variable (D : DegreeData G (ZP P)) [IsTopologicalGroup G]
  [CompactSpace G]

/-- Additive image of the degree of an open subgroup. -/
def subgroupImageAdd (H : OpenSubgroup G) : AddSubgroup (ZP P) :=
  Subgroup.toAddSubgroup' (D.subgroupImage H.toSubgroup)

omit [IsTopologicalGroup G] [CompactSpace G] in
@[simp] theorem subgroupImageAdd_index (H : OpenSubgroup G) :
    (D.subgroupImageAdd H).index = D.residueDegree H.toSubgroup := by
  exact Subgroup.index_toAddSubgroup

theorem residueDegree_open_ne_zero (H : OpenSubgroup G) :
    D.residueDegree H.toSubgroup ≠ 0 := by
  have hFinite : Finite (G ⧸ H.toSubgroup) :=
    H.toSubgroup.quotient_finite_of_isOpen H.isOpen
  exact D.subgroupImage_index_ne_zero H.toSubgroup
    H.toSubgroup.index_ne_zero_of_finite

/-- Classification of the actual open subgroup degree image. -/
theorem subgroupImageAdd_eq_mulNat_range (H : OpenSubgroup G) :
    D.subgroupImageAdd H =
      (zpMulNat P (D.residueDegree H.toSubgroup)).toAddMonoidHom.range := by
  convert zp_addSubgroup_eq_nsmul_range P
    (D.subgroupImageAdd H)
    (by simpa using D.residueDegree_open_ne_zero H)

/-- The original degree restricted to H, with membership in its indexed
multiple subgroup certified by the image classification. -/
def restrictedDegreeInMulNatRange (H : OpenSubgroup G)
    (k : H.toSubgroup) :
    (zpMulNat P (D.residueDegree H.toSubgroup)).toAddMonoidHom.range := by
  refine ⟨(D.degree k.1).toAdd, ?_⟩
  rw [← D.subgroupImageAdd_eq_mulNat_range H]
  change D.degree k.1 ∈ D.subgroupImage H.toSubgroup
  exact ⟨k.1, k.2, rfl⟩

/-- The normalized degree d_H = d / f_H for every open subgroup. -/
def normalizedDegree (H : OpenSubgroup G) :
    H.toSubgroup →ₜ* Multiplicative (ZP P) where
  toFun k := Multiplicative.ofAdd
    (zpDivide P (D.residueDegree H.toSubgroup)
      (D.residueDegree_open_ne_zero H)
      (D.restrictedDegreeInMulNatRange H k))
  map_one' := by
    apply Multiplicative.ext
    change zpDivide P (D.residueDegree H.toSubgroup)
      (D.residueDegree_open_ne_zero H)
      (D.restrictedDegreeInMulNatRange H 1) = 0
    rw [show D.restrictedDegreeInMulNatRange H 1 = 0 by
      apply Subtype.ext
      exact congrArg Multiplicative.toAdd (map_one D.degree)]
    exact map_zero _
  map_mul' x y := by
    apply Multiplicative.ext
    change zpDivide P (D.residueDegree H.toSubgroup)
        (D.residueDegree_open_ne_zero H)
        (D.restrictedDegreeInMulNatRange H (x * y)) =
      zpDivide P (D.residueDegree H.toSubgroup)
          (D.residueDegree_open_ne_zero H)
          (D.restrictedDegreeInMulNatRange H x) +
      zpDivide P (D.residueDegree H.toSubgroup)
          (D.residueDegree_open_ne_zero H)
          (D.restrictedDegreeInMulNatRange H y)
    rw [show D.restrictedDegreeInMulNatRange H (x * y) =
        D.restrictedDegreeInMulNatRange H x +
          D.restrictedDegreeInMulNatRange H y by
      apply Subtype.ext
      exact congrArg Multiplicative.toAdd
        (map_mul D.degree x.1 y.1)]
    exact map_add _ _ _
  continuous_toFun := by
    apply (continuous_ofAdd.comp
      (map_continuous
        (zpDivide P (D.residueDegree H.toSubgroup)
          (D.residueDegree_open_ne_zero H)))).comp
    exact Continuous.subtype_mk
      (continuous_toAdd.comp
        (D.degree.continuous_toFun.comp continuous_subtype_val))
      (fun k => (D.restrictedDegreeInMulNatRange H k).2)

theorem residueDegree_nsmul_normalizedDegree (H : OpenSubgroup G)
    (k : H.toSubgroup) :
    D.residueDegree H.toSubgroup • (D.normalizedDegree H k).toAdd =
      (D.degree k.1).toAdd := by
  exact zpMulNat_zpDivide P (D.residueDegree H.toSubgroup)
    (D.residueDegree_open_ne_zero H)
    (D.restrictedDegreeInMulNatRange H k)

/-- The normalized degree onto the selected p-adic product. -/
theorem normalizedDegree_surjective (H : OpenSubgroup G) :
    Function.Surjective (D.normalizedDegree H) := by
  intro z
  have hzImageAdd : D.residueDegree H.toSubgroup • z.toAdd ∈
      D.subgroupImageAdd H := by
    rw [D.subgroupImageAdd_eq_mulNat_range H]
    exact ⟨z.toAdd, rfl⟩
  have hzImage : Multiplicative.ofAdd
      (D.residueDegree H.toSubgroup • z.toAdd) ∈
      D.subgroupImage H.toSubgroup := hzImageAdd
  obtain ⟨k, hk⟩ := hzImage
  obtain ⟨hkH, hkD⟩ := hk
  refine ⟨⟨k, hkH⟩, ?_⟩
  apply Multiplicative.ext
  apply zpMulNat_injective P (D.residueDegree_open_ne_zero H)
  change D.residueDegree H.toSubgroup •
    (D.normalizedDegree H ⟨k, hkH⟩).toAdd =
      D.residueDegree H.toSubgroup • z.toAdd
  rw [D.residueDegree_nsmul_normalizedDegree H]
  exact congrArg Multiplicative.toAdd hkD

/-- Kernel of normalized degree equals the inertia inside the open subgroup. -/
theorem normalizedDegree_ker (H : OpenSubgroup G) :
    (D.normalizedDegree H).toMonoidHom.ker =
      (D.inertia).subgroupOf H.toSubgroup := by
  ext k
  constructor
  · intro hk
    change D.degree k.1 = 1
    apply Multiplicative.ext
    rw [← D.residueDegree_nsmul_normalizedDegree H k]
    change D.residueDegree H.toSubgroup •
      (D.normalizedDegree H k).toAdd = 0
    rw [show D.normalizedDegree H k = 1 from hk]
    simp
  · intro hk
    apply Multiplicative.ext
    apply zpMulNat_injective P (D.residueDegree_open_ne_zero H)
    change D.residueDegree H.toSubgroup •
      (D.normalizedDegree H k).toAdd =
        D.residueDegree H.toSubgroup • (1 : Multiplicative (ZP P)).toAdd
    rw [D.residueDegree_nsmul_normalizedDegree H]
    simpa using congrArg Multiplicative.toAdd hk

end DegreeData

end

end Neukirch_ANT_IV_5_Ex2.Parameterized

namespace NT0314ActualUseProvedZHatSubgroupClassification

open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation
open Neukirch_ANT_IV_5_Ex2.Parameterized

noncomputable def modelEquiv : ZHatModel ≃+ ZP Set.univ where
  toFun z p := z p.1
  invFun z p := z ⟨p, Set.mem_univ p⟩
  left_inv z := by funext p; rfl
  right_inv z := by funext p; rfl
  map_add' x y := by funext p; rfl

theorem zhatModel_addSubgroup_eq_nsmul_range
    (J : AddSubgroup ZHatModel) (hJ : J.index ≠ 0) :
    J = (nsmulAddMonoidHom (α := ZHatModel) J.index).range := by
  let K : AddSubgroup (ZP Set.univ) := J.map modelEquiv.toAddMonoidHom
  have hindex : K.index = J.index := J.index_map_equiv modelEquiv
  have hK : K = (nsmulAddMonoidHom (α := ZP Set.univ) K.index).range :=
    zp_addSubgroup_eq_nsmul_range Set.univ K (hindex ▸ hJ)
  apply AddSubgroup.ext
  intro z
  have hz : z ∈ J ↔ modelEquiv z ∈ K := by
    simp [K]
  rw [hz, hK, hindex]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨modelEquiv.symm w, ?_⟩
    simpa only [map_nsmul, AddEquiv.symm_apply_apply] using
      congrArg modelEquiv.symm hw
  · rintro ⟨w, hw⟩
    refine ⟨modelEquiv w, ?_⟩
    simpa only [map_nsmul] using congrArg modelEquiv hw

universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

omit [TotallyDisconnectedSpace G] [T2Space G] in
private theorem degree_index_ne_zero
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hsurj : Function.Surjective d) (X : BSet G) (x : X.carrier) :
    absoluteDegree G d x ≠ 0 := by
  let D : Additive G →+ ZHatModel :=
    AddMonoidHom.mk' (fun g => d g.toMul) (fun a b => hd a.toMul b.toMul)
  have hD : Function.Surjective D := hsurj
  have he : dImg G d x = (MulAction.stabilizer G x).toAddSubgroup.map D := by
    change AddSubgroup.closure _ = _
    rw [← AddSubgroup.closure_eq ((MulAction.stabilizer G x).toAddSubgroup.map D)]
    congr 1
  letI : Finite (G ⧸ MulAction.stabilizer G x) :=
    Subgroup.quotient_finite_of_isOpen _ (X.cont x)
  unfold absoluteDegree
  rw [he]
  have hh := (MulAction.stabilizer G x).toAddSubgroup.index_map_dvd hD
  rw [Subgroup.index_toAddSubgroup] at hh
  exact ne_zero_of_dvd_ne_zero
    (Subgroup.index_ne_zero_of_finite (H := MulAction.stabilizer G x)) hh

omit [TotallyDisconnectedSpace G] [T2Space G] in
/-- The actual stabilizer degree lies in the image of multiplication by its
absolute residue degree. -/
theorem normalized_stabilizer_degree_exists
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hsurj : Function.Surjective d) (X : BSet G) (x : X.carrier)
    (σ : ↥(MulAction.stabilizer G x)) :
    ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G) := by
  have hclass := zhatModel_addSubgroup_eq_nsmul_range (dImg G d x)
    (degree_index_ne_zero G d hd hsurj X x)
  have hmem : d (σ : G) ∈ dImg G d x := by
    apply AddSubgroup.subset_closure
    exact ⟨σ.1, σ.2, rfl⟩
  rw [hclass] at hmem
  rcases hmem with ⟨z, hz⟩
  exact ⟨z, hz⟩

end NT0314ActualUseProvedZHatSubgroupClassification


set_option autoImplicit true



/- Proof-only bridge adapted from `degree_index_ne_zero` in
   solutions/Neukirch_ANT_IV_6_Ex17.lean. -/
namespace NT0314Bridge
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

omit [TotallyDisconnectedSpace G] [T2Space G] in
private theorem degree_index_ne_zero
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hsurj : Function.Surjective d) (X : BSet G) (x : X.carrier) :
    absoluteDegree G d x ≠ 0 := by
  let D : Additive G →+ ZHatModel :=
    AddMonoidHom.mk' (fun g => d g.toMul) (fun a b => hd a.toMul b.toMul)
  have hD : Function.Surjective D := hsurj
  have he : dImg G d x = (MulAction.stabilizer G x).toAddSubgroup.map D := by
    change AddSubgroup.closure _ = _
    rw [← AddSubgroup.closure_eq ((MulAction.stabilizer G x).toAddSubgroup.map D)]
    congr 1
  letI : Finite (G ⧸ MulAction.stabilizer G x) :=
    Subgroup.quotient_finite_of_isOpen _ (X.cont x)
  unfold absoluteDegree
  rw [he]
  have hh := (MulAction.stabilizer G x).toAddSubgroup.index_map_dvd hD
  rw [Subgroup.index_toAddSubgroup] at hh
  exact ne_zero_of_dvd_ne_zero
    (Subgroup.index_ne_zero_of_finite (H := MulAction.stabilizer G x)) hh

end NT0314Bridge

namespace NT0314ActualExistence
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The closure in `dImg` is redundant because the stabilizer image is a subgroup. -/
theorem dImg_eq_stabilizer_image
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X : BSet G} (x : X.carrier) :
    (dImg G d x : Set ZHatModel) =
      d '' (MulAction.stabilizer G x : Set G) := by
  let h : Additive ↥(MulAction.stabilizer G x) →+ ZHatModel := {
    toFun := fun σ => d σ.toMul.1
    map_zero' := by
      have h1 := hd 1 1
      simp only [one_mul] at h1
      change d (1 : G) = 0
      linear_combination -h1
    map_add' := fun σ τ => hd σ.toMul.1 τ.toMul.1 }
  have hr : (h.range : Set ZHatModel) =
      d '' (MulAction.stabilizer G x : Set G) := by
    ext z
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨σ.toMul.1, σ.toMul.2, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨Additive.ofMul ⟨σ, hσ⟩, rfl⟩
  change (AddSubgroup.closure (d '' (MulAction.stabilizer G x : Set G)) :
      Set ZHatModel) = _
  rw [← hr]
  exact congrArg (fun A : AddSubgroup ZHatModel => (A : Set ZHatModel))
    (AddSubgroup.closure_eq h.range)

end NT0314ActualExistence

namespace NT0314Bridge
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation
universe u

theorem zhat_nsmul_injective (n : ℕ) (hn : n ≠ 0) :
    Function.Injective (fun z : ZHatModel => n • z) := by
  intro a b hab
  funext p
  exact (IsAddTorsionFree.nsmul_right_injective hn) (congrFun hab p)

end NT0314Bridge

namespace NT0314Bridge
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

omit [TotallyDisconnectedSpace G] [T2Space G] in
/-- The normalization equation determines values on stabilizer classes. -/
theorem normalized_generator_unique
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hsurj : Function.Surjective d)
    (P Z : GModulation G)
    (ιP : ∀ (X : BSet G), IsConn G X → ∀ x : X.carrier,
      P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)))
    (ιZ : ∀ (X : BSet G), IsConn G X → Z.obj X ≃+ ZHatModel)
    (δ₁ δ₂ : GModulationHom G P Z)
    (h₁ : IsNormalizedDegreeMap G d P Z ιP ιZ δ₁)
    (h₂ : IsNormalizedDegreeMap G d P Z ιP ιZ δ₂)
    (X : BSet G) (hX : IsConn G X) (x : X.carrier)
    (σ : ↥(MulAction.stabilizer G x)) :
    δ₁.app X ((ιP X hX x).symm (Additive.ofMul (QuotientGroup.mk σ))) =
      δ₂.app X ((ιP X hX x).symm (Additive.ofMul (QuotientGroup.mk σ))) := by
  apply (ιZ X hX).injective
  apply zhat_nsmul_injective (absoluteDegree G d x)
    (degree_index_ne_zero G d hd hsurj X x)
  exact (h₁ X hX x σ).trans (h₂ X hX x σ).symm

end NT0314Bridge

namespace NT0314Bridge
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- The normalization equation pins down any pointwise homomorphism completely. -/
theorem normalized_point_hom_unique
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hsurj : Function.Surjective d) (X : BSet G) (x : X.carrier)
    (φ ψ : Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)) →+
      ZHatModel)
    (hφ : ∀ σ : ↥(MulAction.stabilizer G x),
      absoluteDegree G d x • φ (Additive.ofMul (QuotientGroup.mk σ)) = d (σ : G))
    (hψ : ∀ σ : ↥(MulAction.stabilizer G x),
      absoluteDegree G d x • ψ (Additive.ofMul (QuotientGroup.mk σ)) = d (σ : G)) :
    φ = ψ := by
  apply AddMonoidHom.ext
  intro a
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective a.toMul
  have ha : a = Additive.ofMul (QuotientGroup.mk σ) := congrArg Additive.ofMul hσ.symm
  rw [ha]
  apply zhat_nsmul_injective (absoluteDegree G d x)
    (degree_index_ne_zero G d hd hsurj X x)
  exact (hφ σ).trans (hψ σ).symm

end NT0314Bridge

namespace NT0314ActualExistence
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- Algebraic division of the degree on one point stabilizer. The range hypothesis
is supplied by the finite-index subgroup classification of the profinite integers. -/
noncomputable def normalizedStabilizerHom
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (X : BSet G) (x : X.carrier)
    (hn : absoluteDegree G d x ≠ 0)
    (hr : ∀ σ : ↥(MulAction.stabilizer G x),
      ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G)) :
    Additive ↥(MulAction.stabilizer G x) →+ ZHatModel := by
  classical
  let n := absoluteDegree G d x
  have hinj : Function.Injective (fun z : ZHatModel => n • z) :=
    NT0314Bridge.zhat_nsmul_injective n hn
  let φ : Additive ↥(MulAction.stabilizer G x) → ZHatModel :=
    fun σ => Classical.choose (hr σ.toMul)
  have hφ (σ : Additive ↥(MulAction.stabilizer G x)) :
      n • φ σ = d (σ.toMul : G) := Classical.choose_spec (hr σ.toMul)
  exact {
    toFun := φ
    map_zero' := by
      apply hinj
      change n • φ 0 = n • (0 : ZHatModel)
      rw [nsmul_zero, hφ]
      change d (1 : G) = 0
      have h := hd 1 1
      simp only [one_mul] at h
      linear_combination -h
    map_add' := by
      intro a b
      apply hinj
      change n • φ (a + b) = n • (φ a + φ b)
      rw [hφ, nsmul_add, hφ, hφ]
      exact hd (a.toMul : G) (b.toMul : G)
  }

end NT0314ActualExistence

namespace NT0314ActualExistence
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]

private instance stabilizerCompact (X : BSet G) (x : X.carrier) :
    CompactSpace ↥(MulAction.stabilizer G x) :=
  isCompact_iff_compactSpace.mp
    ((MulAction.stabilizer G x).isClosed_of_isOpen (X.cont x)).isCompact

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
theorem normalizedStabilizerHom_continuous
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (X : BSet G) (x : X.carrier)
    (hn : absoluteDegree G d x ≠ 0)
    (hr : ∀ σ : ↥(MulAction.stabilizer G x),
      ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G)) :
    Continuous (normalizedStabilizerHom G d hd X x hn hr) := by
  let n := absoluteDegree G d x
  have he : Topology.IsEmbedding (fun z : ZHatModel => n • z) :=
    ((continuous_nsmul n).isClosedEmbedding
      (NT0314Bridge.zhat_nsmul_injective n hn)).isEmbedding
  apply he.continuous_iff.mpr
  have hfun : (fun σ : Additive ↥(MulAction.stabilizer G x) =>
      n • normalizedStabilizerHom G d hd X x hn hr σ) =
      fun σ => d (σ.toMul : G) := by
    funext σ
    exact Classical.choose_spec (hr σ.toMul)
  change Continuous (fun σ : Additive ↥(MulAction.stabilizer G x) =>
    n • normalizedStabilizerHom G d hd X x hn hr σ)
  rw [hfun]
  exact hd_cont.comp (continuous_subtype_val.comp continuous_toAdd)

noncomputable def normalizedTopAbelianizationHom
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (X : BSet G) (x : X.carrier)
    (hn : absoluteDegree G d x ≠ 0)
    (hr : ∀ σ : ↥(MulAction.stabilizer G x),
      ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G)) :
    Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)) →+
      ZHatModel := by
  let φ := normalizedStabilizerHom G d hd X x hn hr
  let f : ↥(MulAction.stabilizer G x) →* Multiplicative ZHatModel :=
    { toFun := fun σ => Multiplicative.ofAdd (φ (Additive.ofMul σ))
      map_one' := φ.map_zero
      map_mul' := fun σ τ => φ.map_add _ _ }
  have hf : Continuous f := by
    exact continuous_ofAdd.comp
      ((normalizedStabilizerHom_continuous G d hd hd_cont X x hn hr).comp
        continuous_toAdd)
  letI : T1Space (Multiplicative ZHatModel) := inferInstance
  exact (topAbelianizationLift f hf).toAdditive

omit [CompactSpace G] [T2Space G] in
theorem normalizedTopAbelianizationHom_spec
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (X : BSet G) (x : X.carrier)
    (hn : absoluteDegree G d x ≠ 0)
    (hr : ∀ σ : ↥(MulAction.stabilizer G x),
      ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G))
    (σ : ↥(MulAction.stabilizer G x)) :
    absoluteDegree G d x • normalizedTopAbelianizationHom G d hd hd_cont X x hn hr
      (Additive.ofMul (QuotientGroup.mk σ)) = d (σ : G) := by
  change absoluteDegree G d x • normalizedStabilizerHom G d hd X x hn hr
    (Additive.ofMul σ) = d (σ : G)
  exact Classical.choose_spec (hr σ)

end NT0314ActualExistence

namespace NT0314ActualExistence
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem normalizedStabilizerHom_spec
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (X : BSet G) (x : X.carrier)
    (hn : absoluteDegree G d x ≠ 0)
    (hr : ∀ σ : ↥(MulAction.stabilizer G x),
      ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G))
    (σ : ↥(MulAction.stabilizer G x)) :
    absoluteDegree G d x •
      normalizedStabilizerHom G d hd X x hn hr (Additive.ofMul σ) = d (σ : G) := by
  exact Classical.choose_spec (hr σ)

end NT0314ActualExistence


namespace NT0314ActualExistence

theorem transfer_comp_abelian_pow {K B : Type*} [Group K] [CommGroup B]
    (H : Subgroup K) [H.FiniteIndex] (f : K →* B) (g : K) :
    MonoidHom.transfer (f.comp H.subtype) g = f g ^ H.index := by
  classical
  letI : Fintype (K ⧸ H) := H.fintypeQuotientOfFiniteIndex
  rw [LeanNTBench.ClassField.Sec6B.IV_6_ex20.transfer_eq_prod_representatives
    H (f.comp H.subtype) (fun q : K ⧸ H => q.out)
    (fun q => Quotient.out_eq q) g]
  simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, map_mul, map_inv]
  have hperm : (∏ q : K ⧸ H, f (Quotient.out (g⁻¹ • q))) =
      ∏ q : K ⧸ H, f (Quotient.out q) := by
    exact Fintype.prod_equiv (MulAction.toPerm g⁻¹)
      (fun q : K ⧸ H => f (Quotient.out (g⁻¹ • q)))
      (fun q : K ⧸ H => f (Quotient.out q)) (fun q => rfl)
  simp_rw [mul_assoc]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hperm]
  simp [Subgroup.index_eq_card, Nat.card_eq_fintype_card]

end NT0314ActualExistence


namespace NT0314ActualExistence
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem dImg_le_of_map
    (d : G → ZHatModel) {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    dImg G d x ≤ dImg G d (f.1 x) := by
  apply AddSubgroup.closure_mono
  rintro z ⟨σ, hσ, rfl⟩
  exact ⟨σ, stabilizer_le_map G f x hσ, rfl⟩

theorem absoluteDegree_factor
    (d : G → ZHatModel) {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    inertiaDeg G d f x * absoluteDegree G d (f.1 x) =
      absoluteDegree G d x := by
  exact AddSubgroup.relIndex_mul_index (dImg_le_of_map G d f x)

end NT0314ActualExistence


namespace NT0314ActualExistence
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem normalized_push_generator
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) {X Y : BSet G} (f : X ⟶ Y)
    (x : X.carrier)
    (hnX : absoluteDegree G d x ≠ 0)
    (hnY : absoluteDegree G d (f.1 x) ≠ 0)
    (hrX : ∀ σ : ↥(MulAction.stabilizer G x),
      ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G))
    (hrY : ∀ σ : ↥(MulAction.stabilizer G (f.1 x)),
      ∃ z : ZHatModel, absoluteDegree G d (f.1 x) • z = d (σ : G))
    (σ : ↥(MulAction.stabilizer G x)) :
    normalizedTopAbelianizationHom G d hd hd_cont Y (f.1 x) hnY hrY
      ((orbitTopAbelianizationPush G
        (MulAction.stabilizer G (f.1 x)) (MulAction.stabilizer G x)
        (stabilizer_le_map G f x)).toAdditive
        (Additive.ofMul (QuotientGroup.mk σ))) =
      inertiaDeg G d f x •
        normalizedTopAbelianizationHom G d hd hd_cont X x hnX hrX
          (Additive.ofMul (QuotientGroup.mk σ)) := by
  let σY : ↥(MulAction.stabilizer G (f.1 x)) :=
    ⟨σ.1, stabilizer_le_map G f x σ.2⟩
  have hpush : (orbitTopAbelianizationPush G
        (MulAction.stabilizer G (f.1 x)) (MulAction.stabilizer G x)
        (stabilizer_le_map G f x)).toAdditive
        (Additive.ofMul (QuotientGroup.mk σ)) =
      Additive.ofMul (QuotientGroup.mk σY) := rfl
  rw [hpush]
  apply NT0314Bridge.zhat_nsmul_injective (absoluteDegree G d (f.1 x)) hnY
  change absoluteDegree G d (f.1 x) • _ = absoluteDegree G d (f.1 x) •
    (inertiaDeg G d f x • _)
  rw [smul_smul, mul_comm (absoluteDegree G d (f.1 x)) (inertiaDeg G d f x),
    absoluteDegree_factor G d f x]
  exact (normalizedTopAbelianizationHom_spec G d hd hd_cont Y (f.1 x)
    hnY hrY σY).trans
      (normalizedTopAbelianizationHom_spec G d hd hd_cont X x hnX hrX σ).symm

end NT0314ActualExistence




namespace NT0314ExactSequenceIndex

variable {G B : Type*} [Group G] [Group B]

noncomputable def normalSupCosetEquiv (H N : Subgroup G) [N.Normal] :
    (↥N ⧸ H.subgroupOf N) ≃ (↥(H ⊔ N) ⧸ H.subgroupOf (H ⊔ N)) := by
  let i : ↥N → ↥(H ⊔ N) := fun n => ⟨n.val, (le_sup_right : N ≤ H ⊔ N) n.property⟩
  let f : (↥N ⧸ H.subgroupOf N) → (↥(H ⊔ N) ⧸ H.subgroupOf (H ⊔ N)) :=
    Quotient.map i (by
      intro a b hab
      simpa only [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf,
        Subgroup.coe_mul, Subgroup.coe_inv, i] using hab)
  apply Equiv.ofBijective f
  constructor
  · intro a b hab
    induction a using Quotient.inductionOn' with | _ a =>
      induction b using Quotient.inductionOn' with | _ b =>
        apply Quotient.sound'
        simpa only [f, Quotient.map_mk, QuotientGroup.leftRel_apply,
          Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, i] using
          (Quotient.exact' hab)
  · intro q
    induction q using Quotient.inductionOn' with | _ q =>
      obtain ⟨n, hn, h, hh, hnh⟩ :=
        (Subgroup.mem_sup_of_normal_left (s := N) (t := H)).mp
          (by rw [sup_comm]; exact q.property)
      refine ⟨QuotientGroup.mk (⟨n, hn⟩ : ↥N), ?_⟩
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      change n⁻¹ * q.val ∈ H
      rw [← hnh]
      simpa using hh

/-- Finite or infinite indices in a group exact sequence factor without
requiring H normal or the ambient group finite. -/
theorem index_eq_kernel_index_mul_image_index (H : Subgroup G) (f : G →* B) :
    H.index = (H.subgroupOf f.ker).index * (H.map f).relIndex f.range := by
  have hcoset : H.relIndex (H ⊔ f.ker) = H.relIndex f.ker :=
    Nat.card_congr (normalSupCosetEquiv H f.ker).symm
  calc
    H.index = H.relIndex (H ⊔ f.ker) * (H ⊔ f.ker).index :=
      (Subgroup.relIndex_mul_index (show H ≤ H ⊔ f.ker from le_sup_left)).symm
    _ = H.relIndex f.ker * (H ⊔ f.ker).index := by rw [hcoset]
    _ = (H.subgroupOf f.ker).index * (H.map f).relIndex f.range := by
      rw [← Subgroup.comap_map_eq, Subgroup.index_comap]
      rfl

end NT0314ExactSequenceIndex

namespace NT0314ActualIndexAssembly

variable {G B : Type*} [Group G] [Group B]

theorem relIndex_eq_kernel_relIndex_mul_image_relIndex
    (H K : Subgroup G) (hHK : H ≤ K) (hK0 : K.index ≠ 0) (f : G →* B) :
    H.relIndex K = (H ⊓ f.ker).relIndex (K ⊓ f.ker) *
      (H.map f).relIndex (K.map f) := by
  let I := f.ker
  let R := f.range
  have hH := NT0314ExactSequenceIndex.index_eq_kernel_index_mul_image_index H f
  have hK := NT0314ExactSequenceIndex.index_eq_kernel_index_mul_image_index K f
  have hHI : (H.subgroupOf I).index = (H ⊓ I).relIndex I :=
    (Subgroup.inf_relIndex_right H I).symm
  have hKI : (K.subgroupOf I).index = (K ⊓ I).relIndex I :=
    (Subgroup.inf_relIndex_right K I).symm
  rw [hHI] at hH
  rw [hKI] at hK
  have hIK : H ⊓ I ≤ K ⊓ I := inf_le_inf_right I hHK
  have hIR : K.map f ≤ R := Subgroup.map_le_range f K
  have hImage : H.map f ≤ K.map f := Subgroup.map_mono hHK
  have hI := Subgroup.relIndex_mul_relIndex (H ⊓ I) (K ⊓ I) I hIK inf_le_right
  have hR := Subgroup.relIndex_mul_relIndex (H.map f) (K.map f) R hImage hIR
  have hHKindex := Subgroup.relIndex_mul_index hHK
  have hprod : ((H ⊓ I).relIndex (K ⊓ I) * (H.map f).relIndex (K.map f)) * K.index =
      H.relIndex K * K.index := by
    rw [hHKindex, hH, hK]
    simp only [R, I] at hI hR ⊢
    calc
      _ = ((H ⊓ f.ker).relIndex (K ⊓ f.ker) * (K ⊓ f.ker).relIndex f.ker) *
          ((H.map f).relIndex (K.map f) * (K.map f).relIndex f.range) := by ac_rfl
      _ = _ := by rw [hI, hR]
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hK0) hprod.symm

end NT0314ActualIndexAssembly

namespace NT0314ActualIndexAssembly
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B IV_6_common
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

private def dHom (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ) :
    G →* Multiplicative ZHatModel where
  toFun σ := Multiplicative.ofAdd (d σ)
  map_one' := by
    apply Multiplicative.ext
    have h := hd 1 1
    simp only [one_mul] at h
    change d (1 : G) = 0
    linear_combination -h
  map_mul' := hd

private theorem dImg_eq_map
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X : BSet G} (x : X.carrier) :
    (dImg G d x : Set ZHatModel) =
      d '' (MulAction.stabilizer G x : Set G) := by
  let h : Additive ↥(MulAction.stabilizer G x) →+ ZHatModel := {
    toFun := fun σ => d σ.toMul.1
    map_zero' := by
      have h1 := hd 1 1
      simp only [one_mul] at h1
      change d (1 : G) = 0
      linear_combination -h1
    map_add' := fun σ τ => hd σ.toMul.1 τ.toMul.1 }
  have hr : (h.range : Set ZHatModel) =
      d '' (MulAction.stabilizer G x : Set G) := by
    ext z
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨σ.toMul.1, σ.toMul.2, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨Additive.ofMul ⟨σ, hσ⟩, rfl⟩
  change (AddSubgroup.closure (d '' (MulAction.stabilizer G x : Set G)) :
      Set ZHatModel) = _
  rw [← hr]
  exact congrArg (fun A : AddSubgroup ZHatModel => (A : Set ZHatModel))
    (AddSubgroup.closure_eq h.range)

theorem stabilizer_relIndex_eq_ramIdx_mul_inertiaDeg
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    (MulAction.stabilizer G x).relIndex (MulAction.stabilizer G (f.1 x)) =
      ramIdx G d hd f x * inertiaDeg G d f x := by
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f.1 x)
  let F := dHom G d hd
  have hHK : H ≤ K := LeanNTBench.ClassField.Sec6B.IV_6_ex20.stabilizer_le_map G f x
  have hK0 : K.index ≠ 0 := by
    letI : Finite (G ⧸ K) :=
      Subgroup.quotient_finite_of_isOpen K (Y.cont (f.1 x))
    exact K.index_ne_zero_of_finite
  have h := relIndex_eq_kernel_relIndex_mul_image_relIndex H K hHK hK0 F
  have hker : F.ker = dKernel G d hd := by
    ext σ
    change Multiplicative.ofAdd (d σ) = 1 ↔ d σ = 0
    simp
  have himageX : H.map F = (dImg G d x).toSubgroup := by
    ext z
    have he := dImg_eq_map G d hd x
    change z ∈ H.map F ↔ z.toAdd ∈ dImg G d x
    change z ∈ H.map F ↔ z.toAdd ∈ (dImg G d x : Set ZHatModel)
    rw [he]
    constructor
    · rintro ⟨σ, hσ, heq⟩
      exact ⟨σ, hσ, congrArg Multiplicative.toAdd heq⟩
    · rintro ⟨σ, hσ, heq⟩
      exact ⟨σ, hσ, Multiplicative.ext heq⟩
  have himageY : K.map F = (dImg G d (f.1 x)).toSubgroup := by
    ext z
    have he := dImg_eq_map G d hd (f.1 x)
    change z ∈ K.map F ↔ z.toAdd ∈ dImg G d (f.1 x)
    change z ∈ K.map F ↔ z.toAdd ∈ (dImg G d (f.1 x) : Set ZHatModel)
    rw [he]
    constructor
    · rintro ⟨σ, hσ, heq⟩
      exact ⟨σ, hσ, congrArg Multiplicative.toAdd heq⟩
    · rintro ⟨σ, hσ, heq⟩
      exact ⟨σ, hσ, Multiplicative.ext heq⟩
  rw [hker, himageX, himageY] at h
  change H.relIndex K = (H ⊓ dKernel G d hd).relIndex (K ⊓ dKernel G d hd) *
    (dImg G d x).relIndex (dImg G d (f.1 x)) at h
  simpa only [H, K, ramIdx, inertiaDeg, inertiaSub, inf_comm] using h

end NT0314ActualIndexAssembly




namespace NT0314IndexNormalized
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem stabilizer_index_mul_absoluteDegree
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier) :
    (MulAction.stabilizer G x).relIndex (MulAction.stabilizer G (f.1 x)) *
      absoluteDegree G d (f.1 x) =
      ramIdx G d hd f x * absoluteDegree G d x := by
  rw [NT0314ActualIndexAssembly.stabilizer_relIndex_eq_ramIdx_mul_inertiaDeg G d hd f x]
  rw [← NT0314ActualExistence.absoluteDegree_factor G d f x]
  ac_rfl

end NT0314IndexNormalized



namespace NT0314TransferMap

theorem transfer_comp {K A B : Type*} [Group K] [CommGroup A] [CommGroup B]
    (H : Subgroup K) [H.FiniteIndex] (φ : H →* A) (f : A →* B) (g : K) :
    f (MonoidHom.transfer φ g) = MonoidHom.transfer (f.comp φ) g := by
  classical
  let T : H.LeftTransversal := default
  rw [MonoidHom.transfer_def φ T g, MonoidHom.transfer_def (f.comp φ) T g]
  change f (Subgroup.leftTransversals.diff φ T (g • T)) =
    Subgroup.leftTransversals.diff (f.comp φ) T (g • T)
  simp only [Subgroup.leftTransversals.diff, map_prod, MonoidHom.comp_apply]

end NT0314TransferMap



namespace NT0314TransferNorm
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem transfer_degree
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) {X Y : BSet G} (f : X ⟶ Y)
    (x : X.carrier)
    (hnX : absoluteDegree G d x ≠ 0)
    (hrX : ∀ σ : ↥(MulAction.stabilizer G x),
      ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G))
    (σ : ↥(MulAction.stabilizer G (f.1 x))) :
    absoluteDegree G d x •
      NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X x hnX hrX
      ((orbitTopAbelianizationPull G
        (MulAction.stabilizer G (f.1 x)) (MulAction.stabilizer G x)
        (stabilizer_le_map G f x) (Y.cont (f.1 x)) (X.cont x)).toAdditive
        (Additive.ofMul (QuotientGroup.mk σ))) =
    (MulAction.stabilizer G x).relIndex (MulAction.stabilizer G (f.1 x)) • d (σ : G) := by
  let H := MulAction.stabilizer G x
  let K := MulAction.stabilizer G (f.1 x)
  let hHK : H ≤ K := stabilizer_le_map G f x
  letI : (H.subgroupOf K).FiniteIndex :=
    subgroupOf_finiteIndex G K H (Y.cont (f.1 x)) (X.cont x)
  let φ : H →* Multiplicative ZHatModel :=
    { toFun := fun s => Multiplicative.ofAdd (d (s : G))
      map_one' := by
        apply Multiplicative.ext
        have h := hd 1 1
        simp only [one_mul] at h
        change d (1 : G) = 0
        linear_combination -h
      map_mul' := fun a b => hd (a : G) (b : G) }
  let ψ : K →* Multiplicative ZHatModel :=
    { toFun := fun s => Multiplicative.ofAdd (d (s : G))
      map_one' := φ.map_one
      map_mul' := fun a b => hd (a : G) (b : G) }
  have htrans := NT0314ActualExistence.transfer_comp_abelian_pow (H.subgroupOf K) ψ σ
  change MonoidHom.transfer (ψ.comp (H.subgroupOf K).subtype) σ =
      ψ σ ^ (H.subgroupOf K).index at htrans
  let n := absoluteDegree G d x
  let D : TopologicalAbelianization H →* Multiplicative ZHatModel :=
    (nsmulAddMonoidHom (α := ZHatModel) n).toMultiplicative.comp
      (NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X x hnX hrX).toMultiplicativeRight
  have hD (s : H) : D (QuotientGroup.mk s) = φ s := by
    apply Multiplicative.ext
    exact NT0314ActualExistence.normalizedTopAbelianizationHom_spec
      G d hd hd_cont X x hnX hrX s
  let Q : H.subgroupOf K →* TopologicalAbelianization H :=
    (QuotientGroup.mk' ((commutator H).topologicalClosure)).comp
      (Subgroup.subgroupOfEquivOfLe hHK).toMonoidHom
  have hDQ : D.comp Q = ψ.comp (H.subgroupOf K).subtype := by
    apply MonoidHom.ext
    intro s
    exact hD ((Subgroup.subgroupOfEquivOfLe hHK) s)
  have htm := NT0314TransferMap.transfer_comp (H.subgroupOf K) Q D σ
  rw [hDQ] at htm
  have heval : D ((orbitTopAbelianizationPull G K H hHK
      (Y.cont (f.1 x)) (X.cont x)) (QuotientGroup.mk σ)) =
      D (MonoidHom.transfer Q σ) := rfl
  rw [← htm, ← heval] at htrans
  have hadd := congrArg Multiplicative.toAdd htrans
  change n • NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X x hnX hrX
    ((orbitTopAbelianizationPull G K H hHK (Y.cont (f.1 x)) (X.cont x)).toAdditive
      (Additive.ofMul (QuotientGroup.mk σ))) =
    (H.subgroupOf K).index • d (σ : G) at hadd
  simpa only [n, H, K, Subgroup.relIndex] using hadd

end NT0314TransferNorm



namespace NT0314PullArithmetic
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem normalized_pull_of_transfer_degree
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (x : X.carrier)
    (hnX : absoluteDegree G d x ≠ 0)
    (σ : ↥(MulAction.stabilizer G (f.1 x))) (a b : ZHatModel)
    (htransfer : absoluteDegree G d x • a =
      (MulAction.stabilizer G x).relIndex (MulAction.stabilizer G (f.1 x)) • d (σ : G))
    (hnormal : absoluteDegree G d (f.1 x) • b = d (σ : G)) :
    a = ramIdx G d hd f x • b := by
  apply NT0314Bridge.zhat_nsmul_injective (absoluteDegree G d x) hnX
  change absoluteDegree G d x • a = absoluteDegree G d x • (ramIdx G d hd f x • b)
  rw [htransfer, ← hnormal, smul_smul]
  conv_rhs => rw [smul_smul]
  rw [mul_comm (absoluteDegree G d x) (ramIdx G d hd f x)]
  rw [← NT0314IndexNormalized.stabilizer_index_mul_absoluteDegree G d hd f x]

end NT0314PullArithmetic



namespace NT0314NormalizedPull
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem normalized_pull_generator
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) {X Y : BSet G} (f : X ⟶ Y)
    (x : X.carrier)
    (hnX : absoluteDegree G d x ≠ 0)
    (hnY : absoluteDegree G d (f.1 x) ≠ 0)
    (hrX : ∀ σ : ↥(MulAction.stabilizer G x),
      ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G))
    (hrY : ∀ σ : ↥(MulAction.stabilizer G (f.1 x)),
      ∃ z : ZHatModel, absoluteDegree G d (f.1 x) • z = d (σ : G))
    (σ : ↥(MulAction.stabilizer G (f.1 x))) :
    NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X x hnX hrX
      ((orbitTopAbelianizationPull G
        (MulAction.stabilizer G (f.1 x)) (MulAction.stabilizer G x)
        (stabilizer_le_map G f x) (Y.cont (f.1 x)) (X.cont x)).toAdditive
        (Additive.ofMul (QuotientGroup.mk σ))) =
      ramIdx G d hd f x •
        NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont Y (f.1 x) hnY hrY
          (Additive.ofMul (QuotientGroup.mk σ)) := by
  apply NT0314PullArithmetic.normalized_pull_of_transfer_degree G d hd f x hnX σ
  · exact NT0314TransferNorm.transfer_degree G d hd hd_cont f x hnX hrX σ
  · exact NT0314ActualExistence.normalizedTopAbelianizationHom_spec
      G d hd hd_cont Y (f.1 x) hnY hrY σ

end NT0314NormalizedPull



namespace NT0314NormalizedNaturality
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem normalized_pull
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) {X Y : BSet G} (f : X ⟶ Y)
    (x : X.carrier)
    (hnX : absoluteDegree G d x ≠ 0)
    (hnY : absoluteDegree G d (f.1 x) ≠ 0)
    (hrX : ∀ σ : ↥(MulAction.stabilizer G x),
      ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G))
    (hrY : ∀ σ : ↥(MulAction.stabilizer G (f.1 x)),
      ∃ z : ZHatModel, absoluteDegree G d (f.1 x) • z = d (σ : G))
    (a : Additive (TopologicalAbelianization ↥(MulAction.stabilizer G (f.1 x)))) :
    NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X x hnX hrX
      (pointAbelianizationPull G f x a) =
      ramIdx G d hd f x •
        NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont Y (f.1 x) hnY hrY a := by
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective a.toMul
  have ha : a = Additive.ofMul (QuotientGroup.mk σ) := congrArg Additive.ofMul hσ.symm
  rw [ha]
  exact NT0314NormalizedPull.normalized_pull_generator G d hd hd_cont f x
    hnX hnY hrX hrY σ

theorem normalized_push
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) {X Y : BSet G} (f : X ⟶ Y)
    (x : X.carrier)
    (hnX : absoluteDegree G d x ≠ 0)
    (hnY : absoluteDegree G d (f.1 x) ≠ 0)
    (hrX : ∀ σ : ↥(MulAction.stabilizer G x),
      ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G))
    (hrY : ∀ σ : ↥(MulAction.stabilizer G (f.1 x)),
      ∃ z : ZHatModel, absoluteDegree G d (f.1 x) • z = d (σ : G))
    (a : Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x))) :
    NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont Y (f.1 x) hnY hrY
      (pointAbelianizationPush G f x a) =
      inertiaDeg G d f x •
        NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X x hnX hrX a := by
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective a.toMul
  have ha : a = Additive.ofMul (QuotientGroup.mk σ) := congrArg Additive.ofMul hσ.symm
  rw [ha]
  exact NT0314ActualExistence.normalized_push_generator G d hd hd_cont f x
    hnX hnY hrX hrY σ

end NT0314NormalizedNaturality



/- Proof-only quotient construction adapted from the cokernel modulation in
   `solutions/Neukirch_ANT_IV_6_Ex9.lean`. -/
namespace NT0314QuotientModulation
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common CategoryTheory
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]

structure Submodulation (M : GModulation G) where
  obj : ∀ X : BSet G, AddSubgroup (M.obj X)
  pull : ∀ {X Y : BSet G} (f : X ⟶ Y),
    ∀ a ∈ obj Y, M.pull f a ∈ obj X
  push : ∀ {X Y : BSet G} (f : X ⟶ Y),
    ∀ a ∈ obj X, M.push f a ∈ obj Y
  additive : ∀ {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z),
    IsDisjointUnion G X Y Z i j →
    ∀ a : M.obj Z, a ∈ obj Z ↔ M.pull i a ∈ obj X ∧ M.pull j a ∈ obj Y

variable (M : GModulation G) (N : Submodulation M)

private def quotientPull {X Y : BSet G} (f : X ⟶ Y) :
    (M.obj Y ⧸ N.obj Y) →+ (M.obj X ⧸ N.obj X) :=
  QuotientAddGroup.map _ _ (M.pull f) (N.pull f)

private def quotientPush {X Y : BSet G} (f : X ⟶ Y) :
    (M.obj X ⧸ N.obj X) →+ (M.obj Y ⧸ N.obj Y) :=
  QuotientAddGroup.map _ _ (M.push f) (N.push f)

noncomputable def quotientModulation : GModulation G where
  obj X := AddCommGrpCat.of (M.obj X ⧸ N.obj X)
  pull := quotientPull M N
  push := quotientPush M N
  pull_id X := by
    ext q
    exact congrArg (QuotientAddGroup.mk' _) (congrArg (fun k => k q) (M.pull_id X))
  push_id X := by
    ext q
    exact congrArg (QuotientAddGroup.mk' _) (congrArg (fun k => k q) (M.push_id X))
  pull_comp f g := by
    ext q
    exact congrArg (QuotientAddGroup.mk' _) (congrArg (fun k => k q) (M.pull_comp f g))
  push_comp f g := by
    ext q
    exact congrArg (QuotientAddGroup.mk' _) (congrArg (fun k => k q) (M.push_comp f g))
  additive := by
    intro X Y Z i j hij
    constructor
    · intro a b hab
      induction a using QuotientAddGroup.induction_on with | H a =>
       induction b using QuotientAddGroup.induction_on with | H b =>
        apply QuotientAddGroup.eq.mpr
        apply (N.additive i j hij (-a + b)).mpr
        constructor
        · simpa only [map_neg, map_add] using
            QuotientAddGroup.eq.mp (congrArg Prod.fst hab)
        · simpa only [map_neg, map_add] using
            QuotientAddGroup.eq.mp (congrArg Prod.snd hab)
    · rintro ⟨a, b⟩
      induction a using QuotientAddGroup.induction_on with | H a =>
       induction b using QuotientAddGroup.induction_on with | H b =>
        obtain ⟨c, hc⟩ := (M.additive i j hij).2 (a, b)
        refine ⟨QuotientAddGroup.mk' _ c, ?_⟩
        exact Prod.ext
          (congrArg (QuotientAddGroup.mk' _) (congrArg Prod.fst hc))
          (congrArg (QuotientAddGroup.mk' _) (congrArg Prod.snd hc))
  mackey g' f' f g hc := by
    ext q
    exact congrArg (QuotientAddGroup.mk' _) (congrArg (fun k => k q)
      (M.mackey g' f' f g hc))

end NT0314QuotientModulation



namespace NT0314NormalizedSurjective
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem normalizedTopAbelianizationHom_surjective
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hsurj : Function.Surjective d)
    (X : BSet G) (x : X.carrier)
    (hn : absoluteDegree G d x ≠ 0)
    (hr : ∀ σ : ↥(MulAction.stabilizer G x),
      ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G)) :
    Function.Surjective
      (NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X x hn hr) := by
  intro z
  have hclass :=
    NT0314ActualUseProvedZHatSubgroupClassification.zhatModel_addSubgroup_eq_nsmul_range
      (dImg G d x) hn
  have hz : absoluteDegree G d x • z ∈ dImg G d x := by
    rw [hclass]
    exact ⟨z, rfl⟩
  have himg : (dImg G d x : Set ZHatModel) =
      d '' (MulAction.stabilizer G x : Set G) :=
    NT0314ActualExistence.dImg_eq_stabilizer_image G d hd x
  change absoluteDegree G d x • z ∈ (dImg G d x : Set ZHatModel) at hz
  rw [himg] at hz
  obtain ⟨σ, hσ, hσz⟩ := hz
  refine ⟨Additive.ofMul (QuotientGroup.mk (⟨σ, hσ⟩ :
    ↥(MulAction.stabilizer G x))), ?_⟩
  apply NT0314Bridge.zhat_nsmul_injective (absoluteDegree G d x) hn
  change absoluteDegree G d x • _ = absoluteDegree G d x • z
  rw [NT0314ActualExistence.normalizedTopAbelianizationHom_spec
    G d hd hd_cont X x hn hr]
  exact hσz

end NT0314NormalizedSurjective



namespace NT0314OrbitDegreeMap
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/- Adapted from `degree_index_ne_zero` in
   `.workspace/tmp/NT0314ActualExistenceFromReciprocityFamily.lean`. -/
theorem degree_index_ne_zero
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hsurj : Function.Surjective d) (X : BSet G) (x : X.carrier) :
    absoluteDegree G d x ≠ 0 := by
  let D : Additive G →+ ZHatModel :=
    AddMonoidHom.mk' (fun g => d g.toMul) (fun a b => hd a.toMul b.toMul)
  have hD : Function.Surjective D := hsurj
  have he : dImg G d x = (MulAction.stabilizer G x).toAddSubgroup.map D := by
    change AddSubgroup.closure _ = _
    rw [← AddSubgroup.closure_eq ((MulAction.stabilizer G x).toAddSubgroup.map D)]
    congr 1
  letI : Finite (G ⧸ MulAction.stabilizer G x) :=
    Subgroup.quotient_finite_of_isOpen _ (X.cont x)
  unfold absoluteDegree
  rw [he]
  have hh := (MulAction.stabilizer G x).toAddSubgroup.index_map_dvd hD
  rw [Subgroup.index_toAddSubgroup] at hh
  exact ne_zero_of_dvd_ne_zero
    (Subgroup.index_ne_zero_of_finite (H := MulAction.stabilizer G x)) hh

noncomputable def orbitDegreeMap
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (X : BSet G) :
    orbitAbelianization G X →+ (∀ _ : orbitIndex G X, ZHatModel) := by
  classical
  let h (o : orbitIndex G X) :
      Additive (TopologicalAbelianization
        ↥(MulAction.stabilizer G (orbitRepresentative G X o))) →+ ZHatModel :=
    NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X
      (orbitRepresentative G X o)
      (degree_index_ne_zero G d hd hd_surj X (orbitRepresentative G X o))
      (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
        G d hd hd_surj X (orbitRepresentative G X o))
  exact {
    toFun := fun a o => h o (a o)
    map_zero' := by funext o; exact (h o).map_zero
    map_add' := by intro a b; funext o; exact (h o).map_add (a o) (b o)
  }

theorem orbitDegreeMap_surjective
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (X : BSet G) :
    Function.Surjective (orbitDegreeMap G d hd hd_cont hd_surj X) := by
  classical
  intro z
  have h (o : orbitIndex G X) :
      ∃ a : Additive (TopologicalAbelianization
          ↥(MulAction.stabilizer G (orbitRepresentative G X o))),
        NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X
          (orbitRepresentative G X o)
          (degree_index_ne_zero G d hd hd_surj X (orbitRepresentative G X o))
          (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
            G d hd hd_surj X (orbitRepresentative G X o)) a = z o :=
    NT0314NormalizedSurjective.normalizedTopAbelianizationHom_surjective G d hd
      hd_cont hd_surj X (orbitRepresentative G X o) _ _ (z o)
  refine ⟨fun o => Classical.choose (h o), ?_⟩
  funext o
  exact Classical.choose_spec (h o)

end NT0314OrbitDegreeMap



namespace NT0314ConjDegree
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

private theorem d_conj (d : G → ZHatModel)
    (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ) (g s : G) :
    d (g * s * g⁻¹) = d s := by
  have h0 := hd 1 1
  simp only [one_mul] at h0
  rw [hd, hd]
  have : d g + d g⁻¹ = 0 := by
    have h := hd g g⁻¹
    simp only [mul_inv_cancel] at h
    rw [show d (1 : G) = 0 by linear_combination -h0] at h
    exact h.symm
  calc
    d g + d s + d g⁻¹ = (d g + d g⁻¹) + d s := by abel
    _ = d s := by rw [this, zero_add]

theorem dImg_conj
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X : BSet G} (x : X.carrier) (g : G) :
    dImg G d (g • x) = dImg G d x := by
  apply AddSubgroup.ext
  intro z
  change z ∈ (dImg G d (g • x) : Set ZHatModel) ↔
    z ∈ (dImg G d x : Set ZHatModel)
  rw [NT0314ActualExistence.dImg_eq_stabilizer_image G d hd (g • x),
    NT0314ActualExistence.dImg_eq_stabilizer_image G d hd x]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have ht : g⁻¹ * s * g ∈ MulAction.stabilizer G x := by
      change (g⁻¹ * s * g) • x = x
      have hsm : s • (g • x) = g • x := hs
      calc
        (g⁻¹ * s * g) • x = g⁻¹ • (s • (g • x)) := by simp [mul_smul]
        _ = x := by rw [hsm, inv_smul_smul]
    have hz : d s = d (g⁻¹ * s * g) := by
      simpa only [inv_inv] using (d_conj G d hd g⁻¹ s).symm
    rw [hz]
    exact ⟨_, ht, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    have ht : g * s * g⁻¹ ∈ MulAction.stabilizer G (g • x) := by
      exact (stabilizerConj G x g ⟨s, hs⟩).2
    rw [← d_conj G d hd g s]
    exact ⟨_, ht, rfl⟩

theorem absoluteDegree_conj
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X : BSet G} (x : X.carrier) (g : G) :
    absoluteDegree G d (g • x) = absoluteDegree G d x := by
  unfold absoluteDegree
  rw [dImg_conj G d hd x g]

theorem normalized_conj_generator
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) {X : BSet G} (x : X.carrier) (g : G)
    (hnX : absoluteDegree G d x ≠ 0)
    (hnGX : absoluteDegree G d (g • x) ≠ 0)
    (hrX : ∀ σ : ↥(MulAction.stabilizer G x),
      ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G))
    (hrGX : ∀ σ : ↥(MulAction.stabilizer G (g • x)),
      ∃ z : ZHatModel, absoluteDegree G d (g • x) • z = d (σ : G))
    (σ : ↥(MulAction.stabilizer G x)) :
    NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X (g • x) hnGX hrGX
      ((orbitTopAbelianizationConj G x g).toAdditive
        (Additive.ofMul (QuotientGroup.mk σ))) =
    NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X x hnX hrX
      (Additive.ofMul (QuotientGroup.mk σ)) := by
  have hq : (orbitTopAbelianizationConj G x g).toAdditive
      (Additive.ofMul (QuotientGroup.mk σ)) =
    Additive.ofMul (QuotientGroup.mk (stabilizerConj G x g σ)) := rfl
  rw [hq]
  apply NT0314Bridge.zhat_nsmul_injective (absoluteDegree G d (g • x)) hnGX
  change absoluteDegree G d (g • x) • _ = absoluteDegree G d (g • x) • _
  have hleft := NT0314ActualExistence.normalizedTopAbelianizationHom_spec
    G d hd hd_cont X (g • x) hnGX hrGX (stabilizerConj G x g σ)
  rw [absoluteDegree_conj G d hd x g] at hleft ⊢
  rw [hleft, NT0314ActualExistence.normalizedTopAbelianizationHom_spec
    G d hd hd_cont X x hnX hrX]
  exact d_conj G d hd g σ

theorem normalized_conj
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) {X : BSet G} (x : X.carrier) (g : G)
    (hnX : absoluteDegree G d x ≠ 0)
    (hnGX : absoluteDegree G d (g • x) ≠ 0)
    (hrX : ∀ σ : ↥(MulAction.stabilizer G x),
      ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G))
    (hrGX : ∀ σ : ↥(MulAction.stabilizer G (g • x)),
      ∃ z : ZHatModel, absoluteDegree G d (g • x) • z = d (σ : G))
    (a : Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x))) :
    NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X (g • x) hnGX hrGX
      ((orbitTopAbelianizationConj G x g).toAdditive a) =
    NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X x hnX hrX a := by
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective a.toMul
  have ha : a = Additive.ofMul (QuotientGroup.mk σ) := congrArg Additive.ofMul hσ.symm
  rw [ha]
  exact normalized_conj_generator G d hd hd_cont x g hnX hnGX hrX hrGX σ

theorem normalized_pointConjEquiv
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) {X : BSet G} (x y : X.carrier)
    (hxy : MulAction.orbitRel G X.carrier x y)
    (hnX : absoluteDegree G d x ≠ 0)
    (hnY : absoluteDegree G d y ≠ 0)
    (hrX : ∀ σ : ↥(MulAction.stabilizer G x),
      ∃ z : ZHatModel, absoluteDegree G d x • z = d (σ : G))
    (hrY : ∀ σ : ↥(MulAction.stabilizer G y),
      ∃ z : ZHatModel, absoluteDegree G d y • z = d (σ : G))
    (a : Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x))) :
    NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X y hnY hrY
      (pointConjEquiv G x y hxy a) =
    NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X x hnX hrX a := by
  let g := (Classical.choose hxy)⁻¹
  have hy : g • x = y := by
    have h := Classical.choose_spec hxy
    change Classical.choose hxy • y = x at h
    rw [← h, inv_smul_smul]
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective a.toMul
  have ha : a = Additive.ofMul (QuotientGroup.mk σ) := congrArg Additive.ofMul hσ.symm
  rw [ha]
  have hq : pointConjEquiv G x y hxy (Additive.ofMul (QuotientGroup.mk σ)) =
      Additive.ofMul (QuotientGroup.mk
        ((MulAction.stabilizerEquivStabilizer
          (Classical.choose_spec hxy).symm).symm σ)) := rfl
  rw [hq]
  apply NT0314Bridge.zhat_nsmul_injective (absoluteDegree G d y) hnY
  change absoluteDegree G d y • _ = absoluteDegree G d y • _
  have hdeg : absoluteDegree G d y = absoluteDegree G d x := by
    rw [← hy]
    exact absoluteDegree_conj G d hd x g
  have hleft := NT0314ActualExistence.normalizedTopAbelianizationHom_spec
    G d hd hd_cont X y hnY hrY
      ((MulAction.stabilizerEquivStabilizer (Classical.choose_spec hxy).symm).symm σ)
  rw [hdeg] at hleft ⊢
  rw [hleft, NT0314ActualExistence.normalizedTopAbelianizationHom_spec
    G d hd hd_cont X x hnX hrX]
  simp only [MulAction.stabilizerEquivStabilizer_symm_apply]
  change d (g * (σ : G) * g⁻¹) = d (σ : G)
  exact d_conj G d hd g σ

end NT0314ConjDegree



namespace NT0314OrbitDegreePoint
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem orbitDegreeMap_at_point
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (X : BSet G) (x : X.carrier) (a : orbitAbelianization G X) :
    NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj X a (Quotient.mk _ x) =
      NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X x
        (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj X x)
        (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
          G d hd hd_surj X x)
        (orbitPointProjection G X x a) := by
  let o : orbitIndex G X := Quotient.mk _ x
  let r := orbitRepresentative G X o
  have hr : MulAction.orbitRel G X.carrier r x :=
    Quotient.exact (Quotient.out_eq o)
  exact (NT0314ConjDegree.normalized_pointConjEquiv G d hd hd_cont r x hr
    (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj X r)
    (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj X x)
    (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
      G d hd hd_surj X r)
    (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
      G d hd hd_surj X x) (a o)).symm

end NT0314OrbitDegreePoint



namespace NT0314DegreeKernel
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem mem_orbitDegreeMap_ker_iff
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (X : BSet G) (a : orbitAbelianization G X) :
    a ∈ (NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj X).ker ↔
      ∀ x : X.carrier,
        NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X x
          (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj X x)
          (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
            G d hd hd_surj X x)
          (orbitPointProjection G X x a) = 0 := by
  constructor
  · intro ha x
    have hp := NT0314OrbitDegreePoint.orbitDegreeMap_at_point G d hd hd_cont hd_surj X x a
    rw [show NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj X a = 0
      from ha] at hp
    exact hp.symm
  · intro ha
    change NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj X a = 0
    funext o
    have hp := NT0314OrbitDegreePoint.orbitDegreeMap_at_point G d hd hd_cont hd_surj
      X (orbitRepresentative G X o) a
    have ho : (Quotient.mk _ (orbitRepresentative G X o) : orbitIndex G X) = o :=
      Quotient.out_eq o
    rw [ho] at hp
    simpa using hp.trans (ha (orbitRepresentative G X o))

theorem orbitDegreeKernel_pull
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {X Y : BSet G} (f : X ⟶ Y) (a : orbitAbelianization G Y)
    (ha : a ∈ (NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj Y).ker) :
    orbitAbelianizationPull G f a ∈
      (NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj X).ker := by
  apply (mem_orbitDegreeMap_ker_iff G d hd hd_cont hd_surj X _).mpr
  intro x
  rw [orbitPointProjection_pull G f x a]
  rw [NT0314NormalizedNaturality.normalized_pull G d hd hd_cont f x
    (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj X x)
    (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj Y (f.1 x))
    (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
      G d hd hd_surj X x)
    (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
      G d hd hd_surj Y (f.1 x))]
  rw [(mem_orbitDegreeMap_ker_iff G d hd hd_cont hd_surj Y a).mp ha (f.1 x)]
  exact smul_zero _

end NT0314DegreeKernel



namespace NT0314DegreeKernelPush
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem component_degree_push
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {X Y : BSet G} (f : X ⟶ Y) (o : orbitIndex G X)
    (a : Additive (TopologicalAbelianization
      ↥(MulAction.stabilizer G (orbitRepresentative G X o)))) :
    NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont Y
      (orbitRepresentative G Y (orbitIndexMap G f o))
      (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj Y
        (orbitRepresentative G Y (orbitIndexMap G f o)))
      (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
        G d hd hd_surj Y (orbitRepresentative G Y (orbitIndexMap G f o)))
      (orbitComponentPush G f o a) =
    inertiaDeg G d f (orbitRepresentative G X o) •
      NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X
        (orbitRepresentative G X o)
        (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj X
          (orbitRepresentative G X o))
        (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
          G d hd hd_surj X (orbitRepresentative G X o)) a := by
  let x := orbitRepresentative G X o
  let y := orbitRepresentative G Y (orbitIndexMap G f o)
  have hxy := orbitRepresentative_map_related G f o
  change NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont Y y _ _
    (pointConjEquiv G (f.1 x) y hxy (pointAbelianizationPush G f x a)) = _
  rw [NT0314ConjDegree.normalized_pointConjEquiv G d hd hd_cont (f.1 x) y hxy
    (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj Y (f.1 x))
    (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj Y y)
    (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
      G d hd hd_surj Y (f.1 x))
    (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
      G d hd hd_surj Y y)]
  exact NT0314NormalizedNaturality.normalized_push G d hd hd_cont f x
    (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj X x)
    (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj Y (f.1 x))
    (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
      G d hd hd_surj X x)
    (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
      G d hd hd_surj Y (f.1 x)) a

theorem orbitDegreeKernel_push
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {X Y : BSet G} (f : X ⟶ Y) (a : orbitAbelianization G X)
    (ha : a ∈ (NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj X).ker) :
    orbitAbelianizationPush G f a ∈
      (NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj Y).ker := by
  classical
  letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
  change NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj Y
    (orbitAbelianizationPush G f a) = 0
  funext p
  let ψ := NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont Y
    (orbitRepresentative G Y p)
    (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj Y (orbitRepresentative G Y p))
    (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
      G d hd hd_surj Y (orbitRepresentative G Y p))
  change ψ ((orbitAbelianizationPush G f a) p) = 0
  unfold orbitAbelianizationPush finiteDependentPush
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro o _
  split_ifs with h
  · subst p
    rw [component_degree_push G d hd hd_cont hd_surj f o (a o)]
    have hs : NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj X a o = 0 :=
      congrFun (show NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj X a = 0
        from ha) o
    change NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X
      (orbitRepresentative G X o) _ _ (a o) = 0 at hs
    rw [hs, smul_zero]
  · exact map_zero ψ

end NT0314DegreeKernelPush



namespace NT0314DegreeKernelAdditive
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem ramIdx_of_injective
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    {X Y : BSet G} (f : X ⟶ Y) (hf : Function.Injective f.1) (x : X.carrier) :
    ramIdx G d hd f x = 1 := by
  have hs : MulAction.stabilizer G x = MulAction.stabilizer G (f.1 x) := by
    apply le_antisymm (stabilizer_le_map G f x)
    intro σ hσ
    apply hf
    rw [f.2 σ x]
    exact hσ
  unfold ramIdx inertiaSub
  rw [← hs]
  exact Subgroup.relIndex_self _

theorem orbitDegreeKernel_additive
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    {X Y Z : BSet G} (i : X ⟶ Z) (j : Y ⟶ Z)
    (hij : IsDisjointUnion G X Y Z i j) (a : orbitAbelianization G Z) :
    a ∈ (NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj Z).ker ↔
      orbitAbelianizationPull G i a ∈
        (NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj X).ker ∧
      orbitAbelianizationPull G j a ∈
        (NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj Y).ker := by
  constructor
  · intro ha
    exact ⟨NT0314DegreeKernel.orbitDegreeKernel_pull G d hd hd_cont hd_surj i a ha,
      NT0314DegreeKernel.orbitDegreeKernel_pull G d hd hd_cont hd_surj j a ha⟩
  · rintro ⟨hi, hj⟩
    apply (NT0314DegreeKernel.mem_orbitDegreeMap_ker_iff G d hd hd_cont hd_surj Z a).mpr
    intro z
    rcases hij.2.2.1 z with ⟨x, hx⟩ | ⟨y, hy⟩
    · subst z
      have hp := (NT0314DegreeKernel.mem_orbitDegreeMap_ker_iff G d hd hd_cont
        hd_surj X (orbitAbelianizationPull G i a)).mp hi x
      rw [orbitPointProjection_pull G i x a] at hp
      rw [NT0314NormalizedNaturality.normalized_pull G d hd hd_cont i x
        (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj X x)
        (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj Z (i.1 x))
        (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
          G d hd hd_surj X x)
        (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
          G d hd hd_surj Z (i.1 x))] at hp
      rw [ramIdx_of_injective G d hd i hij.1 x, one_smul] at hp
      exact hp
    · subst z
      have hp := (NT0314DegreeKernel.mem_orbitDegreeMap_ker_iff G d hd hd_cont
        hd_surj Y (orbitAbelianizationPull G j a)).mp hj y
      rw [orbitPointProjection_pull G j y a] at hp
      rw [NT0314NormalizedNaturality.normalized_pull G d hd hd_cont j y
        (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj Y y)
        (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj Z (j.1 y))
        (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
          G d hd hd_surj Y y)
        (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
          G d hd hd_surj Z (j.1 y))] at hp
      rw [ramIdx_of_injective G d hd j hij.2.1 y, one_smul] at hp
      exact hp

end NT0314DegreeKernelAdditive



namespace NT0314ZModulation
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

noncomputable def degreeKernelSubmodulation
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d) :
    NT0314QuotientModulation.Submodulation (piAbModulation G) where
  obj X := (NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj X).ker
  pull f a ha := NT0314DegreeKernel.orbitDegreeKernel_pull G d hd hd_cont hd_surj f a ha
  push f a ha := NT0314DegreeKernelPush.orbitDegreeKernel_push G d hd hd_cont hd_surj f a ha
  additive i j hij a := NT0314DegreeKernelAdditive.orbitDegreeKernel_additive
    G d hd hd_cont hd_surj i j hij a

noncomputable def zModulation
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d) : GModulation G :=
  NT0314QuotientModulation.quotientModulation (piAbModulation G)
    (degreeKernelSubmodulation G d hd hd_cont hd_surj)

noncomputable def zOrbitEquiv
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (X : BSet G) :
    (zModulation G d hd hd_cont hd_surj).obj X ≃+
      (∀ _ : orbitIndex G X, ZHatModel) :=
  QuotientAddGroup.liftEquiv _
    (NT0314OrbitDegreeMap.orbitDegreeMap_surjective G d hd hd_cont hd_surj X) rfl

noncomputable def zConnectedEquiv
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (X : BSet G) (hX : IsConn G X) :
    (zModulation G d hd hd_cont hd_surj).obj X ≃+ ZHatModel := by
  letI := orbitIndex_subsingleton G X hX
  let o : orbitIndex G X := Quotient.mk _ hX.1.some
  letI : Unique (orbitIndex G X) := ⟨⟨o⟩, fun _ => Subsingleton.elim _ _⟩
  exact (zOrbitEquiv G d hd hd_cont hd_surj X).trans
    (AddEquiv.piUnique (fun _ : orbitIndex G X => ZHatModel))

end NT0314ZModulation

namespace NT0314ZModulation
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem zConnectedEquiv_mk
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (X : BSet G) (hX : IsConn G X) (x : X.carrier)
    (a : orbitAbelianization G X) :
    zConnectedEquiv G d hd hd_cont hd_surj X hX
      (QuotientAddGroup.mk' _ a) =
      NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj X a
        (Quotient.mk _ x) := by
  letI := orbitIndex_subsingleton G X hX
  simp only [zConnectedEquiv, zOrbitEquiv, AddEquiv.trans_apply]
  exact congrArg (NT0314OrbitDegreeMap.orbitDegreeMap G d hd hd_cont hd_surj X a)
    (Subsingleton.elim _ _)

end NT0314ZModulation

namespace NT0314ZModulation
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem zModulation_isZHatMod
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d) :
    IV_6_ex15.IsZHatMod G d hd (zModulation G d hd hd_cont hd_surj)
      (zConnectedEquiv G d hd hd_cont hd_surj) := by
  intro X Y hX hY f x
  constructor
  · intro c
    induction c using QuotientAddGroup.induction_on with | H a =>
      change zConnectedEquiv G d hd hd_cont hd_surj X hX
        (QuotientAddGroup.mk' _ (orbitAbelianizationPull G f a)) =
          ramIdx G d hd f x • zConnectedEquiv G d hd hd_cont hd_surj Y hY
            (QuotientAddGroup.mk' _ a)
      rw [zConnectedEquiv_mk G d hd hd_cont hd_surj X hX x,
        zConnectedEquiv_mk G d hd hd_cont hd_surj Y hY (f.1 x)]
      rw [NT0314OrbitDegreePoint.orbitDegreeMap_at_point G d hd hd_cont hd_surj X x]
      rw [NT0314OrbitDegreePoint.orbitDegreeMap_at_point G d hd hd_cont hd_surj Y (f.1 x)]
      rw [orbitPointProjection_pull G f x a]
      exact NT0314NormalizedNaturality.normalized_pull G d hd hd_cont f x
        (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj X x)
        (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj Y (f.1 x))
        (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
          G d hd hd_surj X x)
        (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
          G d hd hd_surj Y (f.1 x)) (orbitPointProjection G Y (f.1 x) a)
  · intro c
    induction c using QuotientAddGroup.induction_on with | H a =>
      change zConnectedEquiv G d hd hd_cont hd_surj Y hY
        (QuotientAddGroup.mk' _ (orbitAbelianizationPush G f a)) =
          inertiaDeg G d f x • zConnectedEquiv G d hd hd_cont hd_surj X hX
            (QuotientAddGroup.mk' _ a)
      rw [zConnectedEquiv_mk G d hd hd_cont hd_surj Y hY (f.1 x),
        zConnectedEquiv_mk G d hd hd_cont hd_surj X hX x]
      rw [NT0314OrbitDegreePoint.orbitDegreeMap_at_point G d hd hd_cont hd_surj Y (f.1 x)]
      rw [NT0314OrbitDegreePoint.orbitDegreeMap_at_point G d hd hd_cont hd_surj X x]
      rw [orbitPointProjection_push_connected G hX f x a]
      exact NT0314NormalizedNaturality.normalized_push G d hd hd_cont f x
        (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj X x)
        (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj Y (f.1 x))
        (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
          G d hd hd_surj X x)
        (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
          G d hd hd_surj Y (f.1 x)) (orbitPointProjection G X x a)

end NT0314ZModulation




/- Adapted from the finite-orbit comparison proof in
   `solutions/Neukirch_ANT_IV_6_Ex11.lean`. -/
namespace NT0314ArbitraryOrbitDecomposition
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common IV_6_ex20 CategoryTheory
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]

private noncomputable instance (X : BSet G) : Fintype (orbitIndex G X) :=
  Fintype.ofFinite _

private noncomputable def orbitPartCarrier (X : BSet G) (S : Finset (orbitIndex G X)) :
    SubMulAction G X.carrier where
  carrier := {x | (Quotient.mk _ x : orbitIndex G X) ∈ S}
  smul_mem' g x hx := by
    have h : (Quotient.mk _ (g • x) : orbitIndex G X) = Quotient.mk _ x :=
      Quotient.sound ⟨g, rfl⟩
    change (Quotient.mk _ (g • x) : orbitIndex G X) ∈ S
    rw [h]
    exact hx

private noncomputable def orbitPart (X : BSet G) (S : Finset (orbitIndex G X)) :
    BSet G where
  carrier := orbitPartCarrier X S
  fin := inferInstance
  act := inferInstance
  cont x := by
    have he : {s : G | s • x = x} = {s : G | s • x.1 = x.1} := by
      ext s
      exact Subtype.ext_iff
    rw [he]
    exact X.cont x.1

private def orbitPartInclusion (X : BSet G) (S : Finset (orbitIndex G X)) :
    orbitPart X S ⟶ X := ⟨Subtype.val, fun _ _ => rfl⟩

private def orbitToPart (X : BSet G) (S : Finset (orbitIndex G X))
    (o : orbitIndex G X) (ho : o ∈ S) :
    orbitSubobject G X o ⟶ orbitPart X S :=
  ⟨fun x => ⟨x.1, by
      change (Quotient.mk _ x.1 : orbitIndex G X) ∈ S
      have h := orbitSubobjectInclusion_orbit G X o x
      change (Quotient.mk _ x.1 : orbitIndex G X) = o at h
      rw [h]
      exact ho⟩,
    fun _ _ => Subtype.ext rfl⟩

private def orbitPartInsertLeft (X : BSet G) (S : Finset (orbitIndex G X))
    (o : orbitIndex G X) (ho : o ∉ S) :
    orbitSubobject G X o ⟶ orbitPart X (Finset.cons o S ho) :=
  orbitToPart X (Finset.cons o S ho) o (Finset.mem_cons_self o S)

private def orbitPartInsertRight (X : BSet G) (S : Finset (orbitIndex G X))
    (o : orbitIndex G X) (ho : o ∉ S) :
    orbitPart X S ⟶ orbitPart X (Finset.cons o S ho) :=
  ⟨fun x => ⟨x.1, Finset.mem_cons_of_mem x.2⟩, fun _ _ => Subtype.ext rfl⟩

private theorem orbitPartInsert_disjoint (X : BSet G) (S : Finset (orbitIndex G X))
    (o : orbitIndex G X) (ho : o ∉ S) :
    IsDisjointUnion G (orbitSubobject G X o) (orbitPart X S)
      (orbitPart X (Finset.cons o S ho))
      (orbitPartInsertLeft X S o ho) (orbitPartInsertRight X S o ho) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b h
    apply Subtype.ext
    simpa only [orbitPartInsertLeft, orbitToPart] using congrArg Subtype.val h
  · intro a b h
    apply Subtype.ext
    simpa only [orbitPartInsertRight] using congrArg Subtype.val h
  · intro z
    by_cases hz : (Quotient.mk _ z.1 : orbitIndex G X) = o
    · left
      refine ⟨⟨z.1, ?_⟩, Subtype.ext rfl⟩
      exact Quotient.exact (hz.trans (Quotient.out_eq o).symm)
    · right
      refine ⟨⟨z.1, ?_⟩, rfl⟩
      exact (Finset.mem_cons.mp z.2).resolve_left hz
  · intro q y h
    have hq := orbitSubobjectInclusion_orbit G X o q
    have hy : (Quotient.mk _ y.1 : orbitIndex G X) ∈ S := y.2
    apply ho
    have heq : q.1 = y.1 := congrArg Subtype.val h
    change (Quotient.mk _ q.1 : orbitIndex G X) = o at hq
    rw [← heq, hq] at hy
    exact hy

private theorem orbitPart_empty_subsingleton (B : GModulation G) (X : BSet G) :
    Subsingleton (B.obj (orbitPart X ∅)) := by
  constructor
  intro a b
  let E := orbitPart X ∅
  have hempty (x : E.carrier) : False := by
    have hx : (Quotient.mk _ x.1 : orbitIndex G X) ∈ (∅ : Finset (orbitIndex G X)) := x.2
    simpa using hx
  have hu : IsDisjointUnion G E E E (𝟙 E) (𝟙 E) := by
    refine ⟨fun _ _ h => h, fun _ _ h => h, ?_, ?_⟩
    · intro z; exact False.elim (hempty z)
    · intro x; exact False.elim (hempty x)
  have hs := (B.additive (𝟙 E) (𝟙 E) hu).2 (a, b)
  obtain ⟨c, hc⟩ := hs
  have ha : c = a := by
    have := congrArg Prod.fst hc
    simpa [B.pull_id] using this
  have hb : c = b := by
    have := congrArg Prod.snd hc
    simpa [B.pull_id] using this
  exact ha.symm.trans hb

private noncomputable def orbitPartPullTuple (B : GModulation G) (X : BSet G)
    (S : Finset (orbitIndex G X)) :
    B.obj (orbitPart X S) →
      (∀ o : {o : orbitIndex G X // o ∈ S}, B.obj (orbitSubobject G X o.1)) :=
  fun b o => B.pull (orbitToPart X S o.1 o.2) b

private theorem orbitPartPullTuple_bijective (B : GModulation G) (X : BSet G)
    (S : Finset (orbitIndex G X)) :
    Function.Bijective (orbitPartPullTuple B X S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      constructor
      · intro a b _
        exact (orbitPart_empty_subsingleton B X).elim a b
      · intro f
        exact ⟨0, by funext o; exact False.elim (Finset.notMem_empty o.1 o.2)⟩
  | @insert o S ho ih =>
      rw [← Finset.cons_eq_insert o S ho]
      let L := orbitPartInsertLeft X S o ho
      let R := orbitPartInsertRight X S o ho
      let split : B.obj (orbitPart X (Finset.cons o S ho)) →
          B.obj (orbitSubobject G X o) × B.obj (orbitPart X S) :=
        fun b => (B.pull L b, B.pull R b)
      have hsplit : Function.Bijective split :=
        B.additive L R (orbitPartInsert_disjoint X S o ho)
      let tail : B.obj (orbitPart X S) →
          (∀ p : {p : orbitIndex G X // p ∈ S}, B.obj (orbitSubobject G X p.1)) :=
        orbitPartPullTuple B X S
      have htail : Function.Bijective tail := ih
      let pack : B.obj (orbitSubobject G X o) ×
          (∀ p : {p : orbitIndex G X // p ∈ S}, B.obj (orbitSubobject G X p.1)) →
          (∀ p : {p : orbitIndex G X // p ∈ Finset.cons o S ho},
            B.obj (orbitSubobject G X p.1)) := fun z p =>
        if hpo : p.1 = o then hpo.symm ▸ z.1
        else z.2 ⟨p.1, (Finset.mem_cons.mp p.2).resolve_left hpo⟩
      have hpack : Function.Bijective pack := by
        constructor
        · intro a b hab
          apply Prod.ext
          · have h := congr_fun hab ⟨o, Finset.mem_cons_self o S⟩
            simpa [pack] using h
          · funext p
            have h := congr_fun hab ⟨p.1, Finset.mem_cons_of_mem p.2⟩
            have hne : p.1 ≠ o := fun hp => ho (hp ▸ p.2)
            simpa only [pack, dif_neg hne] using h
        · intro f
          let z0 := f ⟨o, Finset.mem_cons_self o S⟩
          let zS : ∀ p : {p : orbitIndex G X // p ∈ S},
              B.obj (orbitSubobject G X p.1) :=
            fun p => f ⟨p.1, Finset.mem_cons_of_mem p.2⟩
          refine ⟨(z0, zS), ?_⟩
          funext p
          simp only [pack]
          split_ifs with hp
          · have peq : p = ⟨o, Finset.mem_cons_self o S⟩ := Subtype.ext hp
            subst p
            rfl
          · rfl
      have hcomposite : Function.Bijective
          (fun b => pack ((fun z => (z.1, tail z.2)) (split b))) :=
        hpack.comp ((Function.bijective_id.prodMap htail).comp hsplit)
      rw [show orbitPartPullTuple B X (Finset.cons o S ho) =
          (fun b => pack ((fun z => (z.1, tail z.2)) (split b))) from ?_]
      · exact hcomposite
      · funext b p
        simp only [orbitPartPullTuple, split, tail, pack]
        split_ifs with hp
        · have peq : p = ⟨o, Finset.mem_cons_self o S⟩ := Subtype.ext hp
          subst p
          rfl
        · have hpS : p.1 ∈ S := (Finset.mem_cons.mp p.2).resolve_left hp
          change B.pull (orbitToPart X (Finset.cons o S ho) p.1 p.2) b =
            B.pull (orbitToPart X S p.1 hpS) (B.pull R b)
          have hc : orbitToPart X S p.1 hpS ≫ R =
              orbitToPart X (Finset.cons o S ho) p.1 p.2 := by
            apply Subtype.ext
            rfl
          have hcomp := DFunLike.congr_fun (B.pull_comp (orbitToPart X S p.1 hpS) R) b
          rw [hc] at hcomp
          exact hcomp

private noncomputable def orbitPartFullTo (X : BSet G) : orbitPart X Finset.univ ⟶ X :=
  orbitPartInclusion X Finset.univ

private noncomputable def orbitPartFullFrom (X : BSet G) : X ⟶ orbitPart X Finset.univ :=
  ⟨fun x => ⟨x, Finset.mem_univ _⟩, fun _ _ => Subtype.ext rfl⟩

private theorem orbitPartFull_left (X : BSet G) :
    orbitPartFullFrom X ≫ orbitPartFullTo X = 𝟙 X := rfl

private theorem orbitPartFull_right (X : BSet G) :
    orbitPartFullTo X ≫ orbitPartFullFrom X = 𝟙 (orbitPart X Finset.univ) := rfl

private theorem orbitPartFull_pull_bijective (B : GModulation G) (X : BSet G) :
    Function.Bijective (B.pull (orbitPartFullTo X)) := by
  let f := B.pull (orbitPartFullTo X)
  let g := B.pull (orbitPartFullFrom X)
  have hfg : f.comp g = AddMonoidHom.id _ := by
    change (B.pull (orbitPartFullTo X)).comp (B.pull (orbitPartFullFrom X)) = _
    rw [← B.pull_comp, orbitPartFull_right, B.pull_id]
  have hgf : g.comp f = AddMonoidHom.id _ := by
    change (B.pull (orbitPartFullFrom X)).comp (B.pull (orbitPartFullTo X)) = _
    rw [← B.pull_comp, orbitPartFull_left, B.pull_id]
  exact ⟨fun a b h => by
      have := congrArg g h
      have ha := DFunLike.congr_fun hgf a
      have hb := DFunLike.congr_fun hgf b
      simpa only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply] using
        ha.symm.trans (this.trans hb),
    fun b => ⟨g b, DFunLike.congr_fun hfg b⟩⟩

noncomputable def allOrbitPullTuple (B : GModulation G) (X : BSet G) :
    B.obj X → (∀ o : orbitIndex G X, B.obj (orbitSubobject G X o)) :=
  fun b o => B.pull (orbitSubobjectInclusion G X o) b

theorem allOrbitPullTuple_bijective (B : GModulation G) (X : BSet G) :
    Function.Bijective (allOrbitPullTuple B X) := by
  classical
  letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
  let p := B.pull (orbitPartFullTo X)
  let t := orbitPartPullTuple B X Finset.univ
  let drop : (∀ o : {o : orbitIndex G X // o ∈ (Finset.univ : Finset (orbitIndex G X))},
      B.obj (orbitSubobject G X o.1)) →
      (∀ o : orbitIndex G X, B.obj (orbitSubobject G X o)) :=
    fun a o => a ⟨o, Finset.mem_univ o⟩
  have hdrop : Function.Bijective drop := by
    constructor
    · intro a b h
      funext o
      have := congr_fun h o.1
      simpa only [drop] using this
    · intro a
      exact ⟨fun o => a o.1, by funext o; rfl⟩
  have hc : allOrbitPullTuple B X = fun b => drop (t (p b)) := by
    funext b o
    change B.pull (orbitSubobjectInclusion G X o) b =
      B.pull (orbitToPart X Finset.univ o (Finset.mem_univ o))
        (B.pull (orbitPartFullTo X) b)
    have hp := DFunLike.congr_fun
      (B.pull_comp (orbitToPart X Finset.univ o (Finset.mem_univ o))
        (orbitPartFullTo X)) b
    have hm : orbitToPart X Finset.univ o (Finset.mem_univ o) ≫
        orbitPartFullTo X = orbitSubobjectInclusion G X o := rfl
    rw [hm] at hp
    exact hp
  rw [hc]
  exact hdrop.comp ((orbitPartPullTuple_bijective B X Finset.univ).comp
    (orbitPartFull_pull_bijective B X))

private theorem self_cartesian_of_injective {X Z : BSet G} (i : X ⟶ Z)
    (hi : Function.Injective i.1) :
    IsCartesianSq G X Z X X (𝟙 X) (𝟙 X) i i := by
  refine ⟨fun _ => rfl, ?_⟩
  intro a b hab
  exact ⟨a, ⟨rfl, hi hab ▸ rfl⟩, fun w hw => hw.1⟩

theorem pull_push_self_of_injective (B : GModulation G) {X Z : BSet G}
    (i : X ⟶ Z) (hi : Function.Injective i.1) :
    (B.pull i).comp (B.push i) = AddMonoidHom.id _ := by
  have hm := B.mackey (𝟙 X) (𝟙 X) i i (self_cartesian_of_injective i hi)
  symm
  simpa only [B.pull_id, B.push_id, AddMonoidHom.comp_id,
    AddMonoidHom.id_comp] using hm

private theorem orbitPart_empty_map (B : GModulation G) (X Y : BSet G)
    (f : orbitPart X ∅ ⟶ Y) (a : B.obj (orbitPart X ∅)) :
    B.push f a = 0 := by
  have ha : a = 0 := (orbitPart_empty_subsingleton B X).elim a 0
  rw [ha, map_zero]

private def orbitPartEmptyTo (X Y : BSet G) : orbitPart X ∅ ⟶ Y :=
  ⟨fun x => False.elim (by
      have hx : (Quotient.mk _ x.1 : orbitIndex G X) ∈
          (∅ : Finset (orbitIndex G X)) := x.2
      simpa using hx),
    fun _ x => False.elim (by
      have hx : (Quotient.mk _ x.1 : orbitIndex G X) ∈
          (∅ : Finset (orbitIndex G X)) := x.2
      simpa using hx)⟩

private theorem disjoint_cartesian_empty (X : BSet G) {L R Z : BSet G}
    (i : L ⟶ Z) (j : R ⟶ Z)
    (h : ∀ (l : L.carrier) (r : R.carrier), i.1 l ≠ j.1 r) :
    IsCartesianSq G R Z (orbitPart X ∅) L
      (orbitPartEmptyTo X R) (orbitPartEmptyTo X L) j i := by
  refine ⟨fun x => False.elim (by
    have hx : (Quotient.mk _ x.1 : orbitIndex G X) ∈
        (∅ : Finset (orbitIndex G X)) := x.2
    simpa using hx), ?_⟩
  intro a b hab
  exact False.elim (h b a hab.symm)

theorem pull_push_disjoint_eq_zero (B : GModulation G) (X : BSet G)
    {L R Z : BSet G} (i : L ⟶ Z) (j : R ⟶ Z)
    (h : ∀ (l : L.carrier) (r : R.carrier), i.1 l ≠ j.1 r) (a : B.obj R) :
    B.pull i (B.push j a) = 0 := by
  have hm := DFunLike.congr_fun
    (B.mackey (orbitPartEmptyTo X R) (orbitPartEmptyTo X L) j i
      (disjoint_cartesian_empty X i j h)) a
  change B.push (orbitPartEmptyTo X L) (B.pull (orbitPartEmptyTo X R) a) =
    B.pull i (B.push j a) at hm
  rw [orbitPart_empty_map B X L _] at hm
  exact hm.symm

theorem allOrbitPullTuple_push_self (B : GModulation G) (X : BSet G)
    (o : orbitIndex G X) (a : B.obj (orbitSubobject G X o)) :
    B.pull (orbitSubobjectInclusion G X o)
      (B.push (orbitSubobjectInclusion G X o) a) = a :=
  DFunLike.congr_fun
    (pull_push_self_of_injective B (orbitSubobjectInclusion G X o)
      (orbitSubobjectInclusion_injective G X o)) a

theorem allOrbitPullTuple_push_other (B : GModulation G) (X : BSet G)
    (o p : orbitIndex G X) (h : p ≠ o) (a : B.obj (orbitSubobject G X o)) :
    B.pull (orbitSubobjectInclusion G X p)
      (B.push (orbitSubobjectInclusion G X o) a) = 0 := by
  apply pull_push_disjoint_eq_zero B X
  intro x y heq
  apply h
  have hx := orbitSubobjectInclusion_orbit G X p x
  have hy := orbitSubobjectInclusion_orbit G X o y
  change (Quotient.mk _ x.1 : orbitIndex G X) = p at hx
  change (Quotient.mk _ y.1 : orbitIndex G X) = o at hy
  rw [← hx, ← hy]
  exact congrArg (fun z : X.carrier => (Quotient.mk _ z : orbitIndex G X)) heq

theorem sum_orbit_push (B : GModulation G) (X : BSet G) (a : B.obj X) :
    ∑ o : orbitIndex G X,
      B.push (orbitSubobjectInclusion G X o)
        (B.pull (orbitSubobjectInclusion G X o) a) = a := by
  apply (allOrbitPullTuple_bijective B X).1
  funext p
  change B.pull (orbitSubobjectInclusion G X p) _ = _
  rw [map_sum, Finset.sum_eq_single p]
  · exact allOrbitPullTuple_push_self B X p _
  · intro o _ h
    exact allOrbitPullTuple_push_other B X o p (Ne.symm h) _
  · simp

end NT0314ArbitraryOrbitDecomposition



namespace NT0314ConnectedDegreeApp
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20 CategoryTheory
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

noncomputable def connectedDegreeApp
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (P Z : GModulation G)
    (ιP : ∀ (X : BSet G), IsConn G X → ∀ x : X.carrier,
      P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)))
    (ιZ : ∀ (X : BSet G), IsConn G X → Z.obj X ≃+ ZHatModel)
    (X : BSet G) (hX : IsConn G X) (x : X.carrier) :
    P.obj X →+ Z.obj X :=
  (ιZ X hX).symm.toAddMonoidHom.comp
    ((NT0314ActualExistence.normalizedTopAbelianizationHom G d hd hd_cont X x
      (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj X x)
      (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
        G d hd hd_surj X x)).comp (ιP X hX x).toAddMonoidHom)

theorem connectedDegreeApp_normalized
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (P Z : GModulation G)
    (ιP : ∀ (X : BSet G), IsConn G X → ∀ x : X.carrier,
      P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)))
    (ιZ : ∀ (X : BSet G), IsConn G X → Z.obj X ≃+ ZHatModel)
    (X : BSet G) (hX : IsConn G X) (x : X.carrier)
    (σ : ↥(MulAction.stabilizer G x)) :
    absoluteDegree G d x •
      ιZ X hX (connectedDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ X hX x
        ((ιP X hX x).symm (Additive.ofMul (QuotientGroup.mk σ)))) = d (σ : G) := by
  simp only [connectedDegreeApp, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
  exact NT0314ActualExistence.normalizedTopAbelianizationHom_spec
    G d hd hd_cont X x _ _ σ

theorem connectedDegreeApp_smul_point
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (P Z : GModulation G)
    (ιP : ∀ (X : BSet G), IsConn G X → ∀ x : X.carrier,
      P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)))
    (ιZ : ∀ (X : BSet G), IsConn G X → Z.obj X ≃+ ZHatModel)
    (hP : IV_6_ex20.IsPiAbModulation G P ιP)
    (X : BSet G) (hX : IsConn G X) (x : X.carrier) (g : G) :
    connectedDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ X hX (g • x) =
      connectedDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ X hX x := by
  apply AddMonoidHom.ext
  intro a
  apply (ιZ X hX).injective
  simp only [connectedDegreeApp, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
  rw [hP.1 X hX x g a]
  exact NT0314ConjDegree.normalized_conj G d hd hd_cont x g
    (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj X x)
    (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj X (g • x))
    (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
      G d hd hd_surj X x)
    (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
      G d hd hd_surj X (g • x)) (ιP X hX x a)

theorem connectedDegreeApp_point_independent
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (P Z : GModulation G)
    (ιP : ∀ (X : BSet G), IsConn G X → ∀ x : X.carrier,
      P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)))
    (ιZ : ∀ (X : BSet G), IsConn G X → Z.obj X ≃+ ZHatModel)
    (hP : IV_6_ex20.IsPiAbModulation G P ιP)
    (X : BSet G) (hX : IsConn G X) (x y : X.carrier) :
    connectedDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ X hX x =
      connectedDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ X hX y := by
  obtain ⟨g, hg⟩ := hX.2 x y
  rw [← hg]
  exact (connectedDegreeApp_smul_point G d hd hd_cont hd_surj P Z ιP ιZ hP X hX x g).symm

theorem connectedDegreeApp_pull
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (P Z : GModulation G)
    (ιP : ∀ (X : BSet G), IsConn G X → ∀ x : X.carrier,
      P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)))
    (ιZ : ∀ (X : BSet G), IsConn G X → Z.obj X ≃+ ZHatModel)
    (hP : IV_6_ex20.IsPiAbModulation G P ιP)
    (hZ : IV_6_ex15.IsZHatMod G d hd Z ιZ)
    {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (x : X.carrier) (a : P.obj Y) :
    connectedDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ X hX x (P.pull f a) =
      Z.pull f (connectedDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ Y hY (f.1 x) a) := by
  apply (ιZ X hX).injective
  rw [(hZ X Y hX hY f x).1]
  simp only [connectedDegreeApp, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
  rw [(hP.2 X Y hX hY f x).1]
  exact NT0314NormalizedNaturality.normalized_pull G d hd hd_cont f x
    (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj X x)
    (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj Y (f.1 x))
    (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
      G d hd hd_surj X x)
    (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
      G d hd hd_surj Y (f.1 x)) (ιP Y hY (f.1 x) a)

theorem connectedDegreeApp_push
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (P Z : GModulation G)
    (ιP : ∀ (X : BSet G), IsConn G X → ∀ x : X.carrier,
      P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)))
    (ιZ : ∀ (X : BSet G), IsConn G X → Z.obj X ≃+ ZHatModel)
    (hP : IV_6_ex20.IsPiAbModulation G P ιP)
    (hZ : IV_6_ex15.IsZHatMod G d hd Z ιZ)
    {X Y : BSet G} (hX : IsConn G X) (hY : IsConn G Y)
    (f : X ⟶ Y) (x : X.carrier) (a : P.obj X) :
    connectedDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ Y hY (f.1 x) (P.push f a) =
      Z.push f (connectedDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ X hX x a) := by
  apply (ιZ Y hY).injective
  rw [(hZ X Y hX hY f x).2]
  simp only [connectedDegreeApp, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
  rw [(hP.2 X Y hX hY f x).2]
  exact NT0314NormalizedNaturality.normalized_push G d hd hd_cont f x
    (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj X x)
    (NT0314OrbitDegreeMap.degree_index_ne_zero G d hd hd_surj Y (f.1 x))
    (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
      G d hd hd_surj X x)
    (NT0314ActualUseProvedZHatSubgroupClassification.normalized_stabilizer_degree_exists
      G d hd hd_surj Y (f.1 x)) (ιP X hX x a)

end NT0314ConnectedDegreeApp



namespace NT0314GlobalDegreeApp
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation IV_6_ex20 CategoryTheory
open scoped BigOperators
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

private noncomputable def orbitPoint (X : BSet G) (o : orbitIndex G X) :
    (orbitSubobject G X o).carrier :=
  ⟨o.out, MulAction.mem_orbit_self _⟩

private noncomputable def orbitDegreeApp
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (P Z : GModulation G)
    (ιP : ∀ (X : BSet G), IsConn G X → ∀ x : X.carrier,
      P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)))
    (ιZ : ∀ (X : BSet G), IsConn G X → Z.obj X ≃+ ZHatModel)
    (X : BSet G) (o : orbitIndex G X) :
    P.obj (orbitSubobject G X o) →+ Z.obj (orbitSubobject G X o) :=
  NT0314ConnectedDegreeApp.connectedDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ
    (orbitSubobject G X o) (orbitSubobject_connected G X o) (orbitPoint G X o)

noncomputable def globalDegreeApp
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (P Z : GModulation G)
    (ιP : ∀ (X : BSet G), IsConn G X → ∀ x : X.carrier,
      P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)))
    (ιZ : ∀ (X : BSet G), IsConn G X → Z.obj X ≃+ ZHatModel)
    (X : BSet G) : P.obj X →+ Z.obj X := by
  classical
  letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
  exact ∑ o : orbitIndex G X,
    (Z.push (orbitSubobjectInclusion G X o)).comp
      ((orbitDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ X o).comp
        (P.pull (orbitSubobjectInclusion G X o)))

theorem globalDegreeApp_component
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (P Z : GModulation G)
    (ιP : ∀ (X : BSet G), IsConn G X → ∀ x : X.carrier,
      P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)))
    (ιZ : ∀ (X : BSet G), IsConn G X → Z.obj X ≃+ ZHatModel)
    (X : BSet G) (o : orbitIndex G X) (a : P.obj X) :
    Z.pull (orbitSubobjectInclusion G X o)
      (globalDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ X a) =
      orbitDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ X o
        (P.pull (orbitSubobjectInclusion G X o) a) := by
  classical
  letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
  let F (p : orbitIndex G X) : P.obj X →+ Z.obj X :=
    (Z.push (orbitSubobjectInclusion G X p)).comp
      ((orbitDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ X p).comp
        (P.pull (orbitSubobjectInclusion G X p)))
  have hsum (s : Finset (orbitIndex G X)) :
      (∑ p ∈ s, F p) a = ∑ p ∈ s, F p a := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih => simp [hp, ih, AddMonoidHom.add_apply]
  change Z.pull (orbitSubobjectInclusion G X o) ((∑ p, F p) a) = _
  rw [hsum Finset.univ]
  change Z.pull (orbitSubobjectInclusion G X o)
    (∑ p : orbitIndex G X,
      Z.push (orbitSubobjectInclusion G X p)
        (orbitDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ X p
          (P.pull (orbitSubobjectInclusion G X p) a))) = _
  rw [map_sum, Finset.sum_eq_single o]
  · exact NT0314ArbitraryOrbitDecomposition.allOrbitPullTuple_push_self Z X o _
  · intro p _ hp
    exact NT0314ArbitraryOrbitDecomposition.allOrbitPullTuple_push_other Z X p o
      (Ne.symm hp) _
  · simp

theorem globalDegreeApp_pull
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (P Z : GModulation G)
    (ιP : ∀ (X : BSet G), IsConn G X → ∀ x : X.carrier,
      P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)))
    (ιZ : ∀ (X : BSet G), IsConn G X → Z.obj X ≃+ ZHatModel)
    (hP : IV_6_ex20.IsPiAbModulation G P ιP)
    (hZ : IV_6_ex15.IsZHatMod G d hd Z ιZ)
    {X Y : BSet G} (f : X ⟶ Y) (a : P.obj Y) :
    globalDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ X (P.pull f a) =
      Z.pull f (globalDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ Y a) := by
  apply (NT0314ArbitraryOrbitDecomposition.allOrbitPullTuple_bijective Z X).1
  funext o
  let p := orbitIndexMap G f o
  let g := orbitSubobjectMap G f o
  let iX := orbitSubobjectInclusion G X o
  let iY := orbitSubobjectInclusion G Y p
  let x := orbitPoint G X o
  change Z.pull iX (globalDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ X (P.pull f a)) =
    Z.pull iX (Z.pull f (globalDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ Y a))
  rw [globalDegreeApp_component]
  have hp : P.pull iX (P.pull f a) = P.pull g (P.pull iY a) := by
    have hleft := DFunLike.congr_fun (P.pull_comp iX f) a
    have hright := DFunLike.congr_fun (P.pull_comp g iY) a
    rw [orbitSubobjectMap_square] at hright
    exact hleft.symm.trans hright
  rw [hp]
  have hz : Z.pull iX (Z.pull f
      (globalDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ Y a)) =
      Z.pull g (Z.pull iY
        (globalDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ Y a)) := by
    have hleft := DFunLike.congr_fun (Z.pull_comp iX f)
      (globalDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ Y a)
    have hright := DFunLike.congr_fun (Z.pull_comp g iY)
      (globalDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ Y a)
    rw [orbitSubobjectMap_square] at hright
    exact hleft.symm.trans hright
  rw [hz, globalDegreeApp_component]
  change orbitDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ X o
      (P.pull g (P.pull iY a)) =
    Z.pull g (orbitDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ Y p (P.pull iY a))
  have hy := NT0314ConnectedDegreeApp.connectedDegreeApp_point_independent
    G d hd hd_cont hd_surj P Z ιP ιZ hP
    (orbitSubobject G Y p) (orbitSubobject_connected G Y p)
    (orbitPoint G Y p) (g.1 x)
  rw [show orbitDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ Y p =
      NT0314ConnectedDegreeApp.connectedDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ
        (orbitSubobject G Y p) (orbitSubobject_connected G Y p) (g.1 x) from hy]
  exact NT0314ConnectedDegreeApp.connectedDegreeApp_pull G d hd hd_cont hd_surj
    P Z ιP ιZ hP hZ (orbitSubobject_connected G X o)
    (orbitSubobject_connected G Y p) g x (P.pull iY a)

theorem globalDegreeApp_connected
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (P Z : GModulation G)
    (ιP : ∀ (X : BSet G), IsConn G X → ∀ x : X.carrier,
      P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)))
    (ιZ : ∀ (X : BSet G), IsConn G X → Z.obj X ≃+ ZHatModel)
    (hP : IV_6_ex20.IsPiAbModulation G P ιP)
    (hZ : IV_6_ex15.IsZHatMod G d hd Z ιZ)
    (X : BSet G) (hX : IsConn G X) (x : X.carrier) (a : P.obj X) :
    globalDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ X a =
      NT0314ConnectedDegreeApp.connectedDegreeApp G d hd hd_cont hd_surj
        P Z ιP ιZ X hX x a := by
  apply (NT0314ArbitraryOrbitDecomposition.allOrbitPullTuple_bijective Z X).1
  funext o
  let i := orbitSubobjectInclusion G X o
  let xo := orbitPoint G X o
  change Z.pull i (globalDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ X a) =
    Z.pull i (NT0314ConnectedDegreeApp.connectedDegreeApp G d hd hd_cont hd_surj
      P Z ιP ιZ X hX x a)
  rw [globalDegreeApp_component]
  change orbitDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ X o
      (P.pull i a) =
    Z.pull i (NT0314ConnectedDegreeApp.connectedDegreeApp G d hd hd_cont hd_surj
      P Z ιP ιZ X hX x a)
  have hy := NT0314ConnectedDegreeApp.connectedDegreeApp_point_independent
    G d hd hd_cont hd_surj P Z ιP ιZ hP X hX x (i.1 xo)
  rw [show NT0314ConnectedDegreeApp.connectedDegreeApp G d hd hd_cont hd_surj
      P Z ιP ιZ X hX x =
      NT0314ConnectedDegreeApp.connectedDegreeApp G d hd hd_cont hd_surj
        P Z ιP ιZ X hX (i.1 xo) from hy]
  exact NT0314ConnectedDegreeApp.connectedDegreeApp_pull G d hd hd_cont hd_surj
    P Z ιP ιZ hP hZ (orbitSubobject_connected G X o) hX i xo a

private def connectedMapToOrbit {X Y : BSet G} (hX : IsConn G X)
    (f : X ⟶ Y) (x : X.carrier) :
    X ⟶ orbitSubobject G Y (Quotient.mk _ (f.1 x)) :=
  ⟨fun a => ⟨f.1 a, by
      obtain ⟨g, hg⟩ := hX.2 x a
      have hfa : g • f.1 x = f.1 a := by rw [← f.2 g x, hg]
      have hq : (Quotient.mk _ (f.1 a) : orbitIndex G Y) =
        Quotient.mk _ (Quotient.out (Quotient.mk _ (f.1 x) : orbitIndex G Y))
          := by rw [Quotient.out_eq]; exact Quotient.sound ⟨g, hfa⟩
      exact Quotient.exact hq⟩,
    fun g a => Subtype.ext (f.2 g a)⟩

private theorem connectedMapToOrbit_square {X Y : BSet G} (hX : IsConn G X)
    (f : X ⟶ Y) (x : X.carrier) :
    connectedMapToOrbit G hX f x ≫
        orbitSubobjectInclusion G Y (Quotient.mk _ (f.1 x)) = f := rfl

theorem globalDegreeApp_connected_push
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (P Z : GModulation G)
    (ιP : ∀ (X : BSet G), IsConn G X → ∀ x : X.carrier,
      P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)))
    (ιZ : ∀ (X : BSet G), IsConn G X → Z.obj X ≃+ ZHatModel)
    (hP : IV_6_ex20.IsPiAbModulation G P ιP)
    (hZ : IV_6_ex15.IsZHatMod G d hd Z ιZ)
    {X Y : BSet G} (hX : IsConn G X) (f : X ⟶ Y)
    (x : X.carrier) (a : P.obj X) :
    globalDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ Y (P.push f a) =
      Z.push f (NT0314ConnectedDegreeApp.connectedDegreeApp G d hd hd_cont hd_surj
        P Z ιP ιZ X hX x a) := by
  apply (NT0314ArbitraryOrbitDecomposition.allOrbitPullTuple_bijective Z Y).1
  funext q
  let p : orbitIndex G Y := Quotient.mk _ (f.1 x)
  let i := orbitSubobjectInclusion G Y q
  change Z.pull i (globalDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ Y
    (P.push f a)) = Z.pull i (Z.push f
      (NT0314ConnectedDegreeApp.connectedDegreeApp G d hd hd_cont hd_surj
        P Z ιP ιZ X hX x a))
  rw [globalDegreeApp_component]
  by_cases hqp : q = p
  · subst q
    let g := connectedMapToOrbit G hX f x
    have hf : g ≫ orbitSubobjectInclusion G Y p = f :=
      connectedMapToOrbit_square G hX f x
    have hPpush : P.pull (orbitSubobjectInclusion G Y p) (P.push f a) =
        P.push g a := by
      change P.pull (orbitSubobjectInclusion G Y p)
        (P.push (g ≫ orbitSubobjectInclusion G Y p) a) = _
      rw [P.push_comp]
      change P.pull (orbitSubobjectInclusion G Y p)
        (P.push (orbitSubobjectInclusion G Y p) (P.push g a)) = _
      exact NT0314ArbitraryOrbitDecomposition.allOrbitPullTuple_push_self P Y p _
    have hZpush : Z.pull (orbitSubobjectInclusion G Y p)
        (Z.push f (NT0314ConnectedDegreeApp.connectedDegreeApp G d hd hd_cont hd_surj
          P Z ιP ιZ X hX x a)) =
        Z.push g (NT0314ConnectedDegreeApp.connectedDegreeApp G d hd hd_cont hd_surj
          P Z ιP ιZ X hX x a) := by
      change Z.pull (orbitSubobjectInclusion G Y p)
        (Z.push (g ≫ orbitSubobjectInclusion G Y p)
          (NT0314ConnectedDegreeApp.connectedDegreeApp G d hd hd_cont hd_surj
            P Z ιP ιZ X hX x a)) = _
      rw [Z.push_comp]
      exact NT0314ArbitraryOrbitDecomposition.allOrbitPullTuple_push_self Z Y p _
    rw [hPpush, hZpush]
    have hy := NT0314ConnectedDegreeApp.connectedDegreeApp_point_independent
      G d hd hd_cont hd_surj P Z ιP ιZ hP (orbitSubobject G Y p)
      (orbitSubobject_connected G Y p) (orbitPoint G Y p) (g.1 x)
    change orbitDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ Y p (P.push g a) = _
    rw [show orbitDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ Y p =
      NT0314ConnectedDegreeApp.connectedDegreeApp G d hd hd_cont hd_surj
        P Z ιP ιZ (orbitSubobject G Y p) (orbitSubobject_connected G Y p)
          (g.1 x) from hy]
    exact NT0314ConnectedDegreeApp.connectedDegreeApp_push G d hd hd_cont hd_surj
      P Z ιP ιZ hP hZ hX (orbitSubobject_connected G Y p) g x a
  · have hdisj : ∀ (z : (orbitSubobject G Y q).carrier) (w : X.carrier),
        i.1 z ≠ f.1 w := by
      intro z w heq
      apply hqp
      have hz := orbitSubobjectInclusion_orbit G Y q z
      change (Quotient.mk _ z.1 : orbitIndex G Y) = q at hz
      obtain ⟨t, ht⟩ := hX.2 x w
      have hw : (Quotient.mk _ (f.1 w) : orbitIndex G Y) = p := by
        have hfw : f.1 w = t • f.1 x := by rw [← f.2 t x, ht]
        rw [hfw]
        exact Quotient.sound ⟨t, rfl⟩
      exact hz.symm.trans ((congrArg
        (fun y : Y.carrier => (Quotient.mk _ y : orbitIndex G Y)) heq).trans hw)
    have hPzero := NT0314ArbitraryOrbitDecomposition.pull_push_disjoint_eq_zero
      P Y i f hdisj a
    have hZzero := NT0314ArbitraryOrbitDecomposition.pull_push_disjoint_eq_zero
      Z Y i f hdisj
      (NT0314ConnectedDegreeApp.connectedDegreeApp G d hd hd_cont hd_surj
        P Z ιP ιZ X hX x a)
    rw [hPzero, map_zero, hZzero]

theorem globalDegreeApp_push
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (P Z : GModulation G)
    (ιP : ∀ (X : BSet G), IsConn G X → ∀ x : X.carrier,
      P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)))
    (ιZ : ∀ (X : BSet G), IsConn G X → Z.obj X ≃+ ZHatModel)
    (hP : IV_6_ex20.IsPiAbModulation G P ιP)
    (hZ : IV_6_ex15.IsZHatMod G d hd Z ιZ)
    {X Y : BSet G} (f : X ⟶ Y) (a : P.obj X) :
    globalDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ Y (P.push f a) =
      Z.push f (globalDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ X a) := by
  classical
  letI : Fintype (orbitIndex G X) := Fintype.ofFinite _
  let A := globalDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ
  calc
    A Y (P.push f a) =
        A Y (P.push f (∑ o : orbitIndex G X,
          P.push (orbitSubobjectInclusion G X o)
            (P.pull (orbitSubobjectInclusion G X o) a))) := by
      rw [NT0314ArbitraryOrbitDecomposition.sum_orbit_push P X a]
    _ = ∑ o : orbitIndex G X,
        A Y (P.push (orbitSubobjectInclusion G X o ≫ f)
          (P.pull (orbitSubobjectInclusion G X o) a)) := by
      rw [map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro o _
      rw [P.push_comp]
      rfl
    _ = ∑ o : orbitIndex G X,
        Z.push (orbitSubobjectInclusion G X o ≫ f)
          (A (orbitSubobject G X o)
            (P.pull (orbitSubobjectInclusion G X o) a)) := by
      apply Finset.sum_congr rfl
      intro o _
      let i := orbitSubobjectInclusion G X o
      let x := orbitPoint G X o
      rw [globalDegreeApp_connected G d hd hd_cont hd_surj P Z ιP ιZ hP hZ
        (orbitSubobject G X o) (orbitSubobject_connected G X o) x]
      exact globalDegreeApp_connected_push G d hd hd_cont hd_surj P Z ιP ιZ
        hP hZ (orbitSubobject_connected G X o) (i ≫ f) x (P.pull i a)
    _ = Z.push f (A X a) := by
      simp only [Z.push_comp, AddMonoidHom.comp_apply, ← map_sum]
      apply congrArg (Z.push f)
      calc
        (∑ o : orbitIndex G X,
          Z.push (orbitSubobjectInclusion G X o)
            (A (orbitSubobject G X o)
              (P.pull (orbitSubobjectInclusion G X o) a))) =
            ∑ o : orbitIndex G X,
              Z.push (orbitSubobjectInclusion G X o)
                (Z.pull (orbitSubobjectInclusion G X o) (A X a)) := by
          apply Finset.sum_congr rfl
          intro o _
          rw [globalDegreeApp_component]
          rw [globalDegreeApp_connected G d hd hd_cont hd_surj P Z ιP ιZ hP hZ
            (orbitSubobject G X o) (orbitSubobject_connected G X o)
            (orbitPoint G X o)]
          rfl
        _ = A X a := NT0314ArbitraryOrbitDecomposition.sum_orbit_push Z X (A X a)

noncomputable def globalDegreeHom
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (P Z : GModulation G)
    (ιP : ∀ (X : BSet G), IsConn G X → ∀ x : X.carrier,
      P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)))
    (ιZ : ∀ (X : BSet G), IsConn G X → Z.obj X ≃+ ZHatModel)
    (hP : IV_6_ex20.IsPiAbModulation G P ιP)
    (hZ : IV_6_ex15.IsZHatMod G d hd Z ιZ) :
    GModulationHom G P Z where
  app := globalDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ
  natural_pull := by
    intro X Y f
    apply AddMonoidHom.ext
    intro a
    exact globalDegreeApp_pull G d hd hd_cont hd_surj P Z ιP ιZ hP hZ f a
  natural_push := by
    intro X Y f
    apply AddMonoidHom.ext
    intro a
    exact globalDegreeApp_push G d hd hd_cont hd_surj P Z ιP ιZ hP hZ f a

theorem globalDegreeHom_normalized
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (P Z : GModulation G)
    (ιP : ∀ (X : BSet G), IsConn G X → ∀ x : X.carrier,
      P.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)))
    (ιZ : ∀ (X : BSet G), IsConn G X → Z.obj X ≃+ ZHatModel)
    (hP : IV_6_ex20.IsPiAbModulation G P ιP)
    (hZ : IV_6_ex15.IsZHatMod G d hd Z ιZ) :
    IsNormalizedDegreeMap G d P Z ιP ιZ
      (globalDegreeHom G d hd hd_cont hd_surj P Z ιP ιZ hP hZ) := by
  intro X hX x σ
  change absoluteDegree G d x • ιZ X hX
    (globalDegreeApp G d hd hd_cont hd_surj P Z ιP ιZ X
      ((ιP X hX x).symm (Additive.ofMul (QuotientGroup.mk σ)))) = _
  rw [globalDegreeApp_connected G d hd hd_cont hd_surj P Z ιP ιZ hP hZ X hX x]
  exact NT0314ConnectedDegreeApp.connectedDegreeApp_normalized G d hd hd_cont
    hd_surj P Z ιP ιZ X hX x σ

end NT0314GlobalDegreeApp


namespace Neukirch_ANT_IV_6_Ex15
namespace Sec6B.IV_6_ex15
open LeanNTBench.ClassField LeanNTBench.ClassField.Sec6B
open IV_6_common DegreeModulation
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- Neukirch IV.6 Exercise 15, first assertion: the degree homomorphism
induces the profinite-integer modulation, with pull given by ramification
index and push by residue degree on connected finite G-sets. -/
theorem statement_a
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d) :
    ∃ (Zmod : GModulation G)
      (ι : ∀ (X : BSet G), IsConn G X → (Zmod.obj X ≃+ ZHatModel)),
      LeanNTBench.ClassField.Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ι := by
  exact ⟨NT0314ZModulation.zModulation G d hd hd_cont hd_surj,
    NT0314ZModulation.zConnectedEquiv G d hd hd_cont hd_surj,
    NT0314ZModulation.zModulation_isZHatMod G d hd hd_cont hd_surj⟩

/-- Neukirch IV.6 Exercise 15, second assertion (printed p. 309).
The source πᵃᵇ-modulation uses actual stabilizer abelianizations, transfer,
inclusion and conjugation maps. Its degree morphism has component
`d_x = d / [Ẑ : d(G_x)]`, as shown in the book's commutative triangle.
The defining equation is multiplied by the index to avoid chosen division.
No existence of this morphism is included in the input. -/
theorem statement_b
    (d : G → ZHatModel) (hd : ∀ σ τ : G, d (σ * τ) = d σ + d τ)
    (hd_cont : Continuous d) (hd_surj : Function.Surjective d)
    (Zmod : GModulation G)
    (ιZ : ∀ (X : BSet G), IsConn G X → (Zmod.obj X ≃+ ZHatModel))
    (hZ : LeanNTBench.ClassField.Sec6B.IV_6_ex15.IsZHatMod G d hd Zmod ιZ)
    (Pmod : GModulation G)
    (ιP : ∀ (X : BSet G), IsConn G X → ∀ x : X.carrier,
      Pmod.obj X ≃+ Additive (TopologicalAbelianization ↥(MulAction.stabilizer G x)))
    (hP : LeanNTBench.ClassField.Sec6B.IV_6_ex20.IsPiAbModulation G Pmod ιP) :
    ∃ δ : GModulationHom G Pmod Zmod,
      IsNormalizedDegreeMap G d Pmod Zmod ιP ιZ δ := by
  exact ⟨NT0314GlobalDegreeApp.globalDegreeHom G d hd hd_cont hd_surj
    Pmod Zmod ιP ιZ hP hZ,
    NT0314GlobalDegreeApp.globalDegreeHom_normalized G d hd hd_cont hd_surj
      Pmod Zmod ιP ιZ hP hZ⟩

end Sec6B.IV_6_ex15
end Neukirch_ANT_IV_6_Ex15

#print axioms Neukirch_ANT_IV_6_Ex15.Sec6B.IV_6_ex15.statement_a
#print axioms Neukirch_ANT_IV_6_Ex15.Sec6B.IV_6_ex15.statement_b
