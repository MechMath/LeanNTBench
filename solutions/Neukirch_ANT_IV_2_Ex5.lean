/- @problem
id:          NT-0281
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 2.Ex5
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_2_Ex5.lean
status:      in-review
targets:     statement_a, statement_b, statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/291
upstream:
reviewed_by:
defects:
-/
import Mathlib
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Instances.ZMod

set_option maxHeartbeats 1000000

namespace Neukirch_ANT_IV_2_Ex5




namespace Sec2

open Filter Topology

/- ═══════════════ Preliminary: Ẑ = lim ℤ/nℤ (book p. 273–274) ═══════════════ -/

namespace IV_2_ZHat

/-- The projective limit `lim ℤ/nℤ` (over `n ∈ ℕ+`, ordered by divisibility), realized
concretely as the subring of `Π n : ℕ+, ZMod n` consisting of the families that are
compatible under the canonical projections `ℤ/nℤ → ℤ/dℤ` for `d ∣ n`. -/
def compatibleSubring : Subring (Π n : ℕ+, ZMod n) where
  carrier := {f | ∀ (d n : ℕ+) (h : (d : ℕ) ∣ (n : ℕ)), ZMod.castHom h (ZMod d) (f n) = f d}
  zero_mem' := by intro d n h; simp
  one_mem' := by intro d n h; simp only [Pi.one_apply, map_one]
  add_mem' := fun {a b} ha hb => by
    intro d n h
    simp only [Pi.add_apply, map_add, ha d n h, hb d n h]
  neg_mem' := fun {a} ha => by
    intro d n h
    simp only [Pi.neg_apply, map_neg, ha d n h]
  mul_mem' := fun {a b} ha hb => by
    intro d n h
    simp only [Pi.mul_apply, map_mul, ha d n h, hb d n h]

/-- `Ẑ = lim ℤ/nℤ`, the profinite completion of `ℤ` (Neukirch IV.§2, Example 9).
As a type it carries the commutative ring structure of the subring `compatibleSubring`
and the subspace topology of the product topology (each `ZMod n` discrete); the canonical
map `ℤ → Ẑ` is the integer cast (diagonal embedding `n ↦ (n mod m)ₘ`). -/
abbrev ZHat : Type := compatibleSubring

private theorem compatibleSubring_isClosed :
    IsClosed (compatibleSubring : Set (Π n : ℕ+, ZMod n)) := by
  change IsClosed {f : Π n : ℕ+, ZMod n |
    ∀ (d n : ℕ+) (h : (d : ℕ) ∣ (n : ℕ)),
      ZMod.castHom h (ZMod d) (f n) = f d}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun d => isClosed_iInter fun n => isClosed_iInter fun h =>
    isClosed_eq ((continuous_of_discreteTopology.comp (continuous_apply n)))
      (continuous_apply d)

private instance : CompactSpace ZHat :=
  isCompact_iff_compactSpace.mp compatibleSubring_isClosed.isCompact

end IV_2_ZHat

namespace IV_2_ex4

/-- `K` is a `p`-Sylow subgroup of the (finite) group `Q`: a `p`-subgroup that is maximal
among `p`-subgroups. (For finite `Q` this is the classical notion; it matches the fields of
Mathlib's `Sylow p Q`. It is applied below only to the finite quotients `G/N`.) -/
def IsSylowOf (p : ℕ) {Q : Type*} [Group Q] (K : Subgroup Q) : Prop :=
  IsPGroup p K ∧ ∀ L : Subgroup Q, IsPGroup p L → K ≤ L → K = L

end IV_2_ex4

namespace IV_2_ex5

open IV_2_ZHat

/-- Additive analogue of `IsPGroup`: every element is killed by a power of `p`. -/
def IsAddPGroup (p : ℕ) (Q : Type*) [AddGroup Q] : Prop :=
  ∀ a : Q, ∃ k : ℕ, (p ^ k) • a = 0

/-- Additive analogue of `IV_2_ex4.IsSylowOf`: an additive `p`-subgroup maximal among
additive `p`-subgroups (applied below only to the finite quotients). -/
def IsAddSylowOf (p : ℕ) {Q : Type*} [AddGroup Q] (K : AddSubgroup Q) : Prop :=
  IsAddPGroup p K ∧ ∀ L : AddSubgroup Q, IsAddPGroup p L → K ≤ L → K = L

/-- The Exercise-4 notion of `p`-Sylow subgroup, for the (additively written) abelian
profinite group `Ẑ`: a closed additive subgroup `H` such that for every open (automatically
normal) subgroup `N`, the image `(H + N)/N` of `H` in `Ẑ/N` is a `p`-Sylow subgroup. -/
def IsPSylowAddSubgroup (p : ℕ) (H : AddSubgroup ZHat) : Prop :=
  IsClosed (H : Set ZHat) ∧
    ∀ N : AddSubgroup ZHat,
      IsOpen (N : Set ZHat) → IsAddSylowOf p (H.map (QuotientAddGroup.mk' N))

/-- The `p`-part of `Ẑ`: the additive subgroup of all `a ∈ Ẑ ⊆ Π_n ℤ/nℤ` whose components
at all `n` prime to `p` vanish. (Under `Ẑ ≅ Π_q ℤ_q` this is exactly the factor `ℤ_p`.) -/
def pPart (p : ℕ) : AddSubgroup ZHat where
  carrier := {a | ∀ n : ℕ+, p.Coprime n → a.1 n = 0}
  zero_mem' := by intro n hn; rfl
  add_mem' := fun {a b} ha hb => by
    intro n hn
    show a.1 n + b.1 n = 0
    rw [ha n hn, hb n hn, add_zero]
  neg_mem' := fun {a} ha => by
    intro n hn
    show -(a.1 n) = 0
    rw [ha n hn, neg_zero]

private theorem pPart_isClosed (p : ℕ) : IsClosed (pPart p : Set ZHat) := by
  change IsClosed {a : ZHat | ∀ n : ℕ+, p.Coprime n → a.1 n = 0}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun n => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply n |>.comp continuous_subtype_val) continuous_const

private def pPowerCoordinate (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ZHat →+* ZMod (p ^ n) where
  toFun a := a.1 ⟨p ^ n, pow_pos (Fact.out : p.Prime).pos _⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem pPowerCoordinate_compat (p : ℕ) [Fact p.Prime] (m n : ℕ)
    (h : m ≤ n) :
    (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))).comp
      (pPowerCoordinate p n) = pPowerCoordinate p m := by
  ext a
  exact a.2 ⟨p ^ m, pow_pos (Fact.out : p.Prime).pos _⟩
    ⟨p ^ n, pow_pos (Fact.out : p.Prime).pos _⟩ (pow_dvd_pow p h)

private def pPartToPadicInt (p : ℕ) [Fact p.Prime] : ZHat →+* ℤ_[p] :=
  PadicInt.lift (pPowerCoordinate_compat p)

private theorem pPart_eq_zero_of_power_zero (p : ℕ) [Fact p.Prime]
    (a : pPart p) (ha : ∀ k, pPowerCoordinate p k a.1 = 0) : a = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  funext n
  let k := (n : ℕ).factorization p
  let q := p ^ k
  let r := ordCompl[p] (n : ℕ)
  have hqr : q * r = (n : ℕ) := Nat.ordProj_mul_ordCompl_eq_self n p
  have hqpos : 0 < q := pow_pos (Fact.out : p.Prime).pos _
  have hrpos : 0 < r := Nat.ordCompl_pos p n.property.ne'
  let qn : ℕ+ := ⟨q, hqpos⟩
  let rn : ℕ+ := ⟨r, hrpos⟩
  have hq : ZMod.castHom (show (qn : ℕ) ∣ (n : ℕ) from
      Nat.ordProj_dvd (n : ℕ) p) (ZMod qn) (a.1.1 n) = 0 := by
    simpa [qn, q, k, pPowerCoordinate] using
      (a.1.2 qn n (Nat.ordProj_dvd (n : ℕ) p)).trans (ha k)
  have hr : ZMod.castHom (show (rn : ℕ) ∣ (n : ℕ) from
      Nat.ordCompl_dvd (n : ℕ) p) (ZMod rn) (a.1.1 n) = 0 := by
    simpa [rn] using (a.1.2 rn n (Nat.ordCompl_dvd (n : ℕ) p)).trans
      (a.2 rn (Nat.coprime_ordCompl (Fact.out : p.Prime) n.property.ne'))
  have hqdiv : q ∣ (a.1.1 n).val := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [ZMod.natCast_zmod_val, qn] using hq
  have hrdiv : r ∣ (a.1.1 n).val := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [ZMod.natCast_zmod_val, rn] using hr
  have hcop : q.Coprime r :=
    (Nat.coprime_ordCompl (Fact.out : p.Prime) n.property.ne').pow_left k
  have hnval : (n : ℕ) ∣ (a.1.1 n).val := by
    have hmul : q * r ∣ (a.1.1 n).val :=
      hcop.mul_dvd_of_dvd_of_dvd hqdiv hrdiv
    simpa only [hqr] using hmul
  simpa only [ZMod.natCast_zmod_val] using
    ((ZMod.natCast_eq_zero_iff _ _).mpr hnval)

private theorem pPartToPadicInt_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (fun a : pPart p => pPartToPadicInt p a.1) := by
  intro a b hab
  have hzero : a - b = 0 := by
    apply pPart_eq_zero_of_power_zero p
    intro k
    have ha := congrArg (fun f : ZHat →+* ZMod (p ^ k) => f a.1)
      (PadicInt.lift_spec (pPowerCoordinate_compat p) k)
    have hb := congrArg (fun f : ZHat →+* ZMod (p ^ k) => f b.1)
      (PadicInt.lift_spec (pPowerCoordinate_compat p) k)
    change pPowerCoordinate p k (a.1 - b.1) = 0
    rw [map_sub]
    have hk := congrArg (PadicInt.toZModPow k) hab
    have ha' : (PadicInt.toZModPow k) (pPartToPadicInt p a.1) =
        pPowerCoordinate p k a.1 := ha
    have hb' : (PadicInt.toZModPow k) (pPartToPadicInt p b.1) =
        pPowerCoordinate p k b.1 := hb
    rw [← ha', ← hb', hk, sub_self]
  exact sub_eq_zero.mp hzero

private def awayModulus (p k : ℕ) : ℕ := ordCompl[p] k.factorial

private theorem awayModulus_pos (p k : ℕ) : 0 < awayModulus p k :=
  Nat.ordCompl_pos p (Nat.factorial_pos k).ne'

private theorem awayModulus_coprime (p k : ℕ) [Fact p.Prime] :
    p.Coprime (awayModulus p k) :=
  Nat.coprime_ordCompl (Fact.out : p.Prime) (Nat.factorial_pos k).ne'

private theorem awayModulus_dvd_of_le (p : ℕ) {k l : ℕ} (h : k ≤ l) :
    awayModulus p k ∣ awayModulus p l :=
  Nat.ordCompl_dvd_ordCompl_of_dvd (Nat.factorial_dvd_factorial h) p

private theorem coprime_dvd_awayModulus (p : ℕ) [Fact p.Prime]
    (n : ℕ+) : (p.Coprime n) → (n : ℕ) ∣ awayModulus p (n : ℕ) := by
  intro hn
  exact Nat.dvd_ordCompl_of_dvd_not_dvd
    (Nat.dvd_factorial n.property (le_refl _))
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hn)

private def awayIndex (p k : ℕ) : ℕ+ :=
  ⟨awayModulus p k, awayModulus_pos p k⟩

private def pApproxSet (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) (k : ℕ) : Set ZHat :=
  {a | pPowerCoordinate p k a = PadicInt.toZModPow k x ∧
    a.1 (awayIndex p k) = 0}

private theorem pApproxSet_closed (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) (k : ℕ) :
    IsClosed (pApproxSet p x k) := by
  change IsClosed ({a : ZHat | pPowerCoordinate p k a = PadicInt.toZModPow k x} ∩
    {a : ZHat | a.1 (awayIndex p k) = 0})
  apply IsClosed.inter
  · have hc : Continuous (pPowerCoordinate p k) := by
      change Continuous (fun a : ZHat =>
        a.1 ⟨p ^ k, pow_pos (Fact.out : p.Prime).pos _⟩)
      exact (continuous_apply _).comp continuous_subtype_val
    exact isClosed_eq hc continuous_const
  · exact isClosed_eq ((continuous_apply (awayIndex p k)).comp
      continuous_subtype_val) continuous_const

private theorem pApproxSet_nonempty (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) (k : ℕ) :
    (pApproxSet p x k).Nonempty := by
  let q := p ^ k
  let r := awayModulus p k
  have hqpos : 0 < q := pow_pos (Fact.out : p.Prime).pos _
  have hrpos : 0 < r := awayModulus_pos p k
  letI : NeZero (q * r) := ⟨(mul_pos hqpos hrpos).ne'⟩
  have hcop : q.Coprime r := (awayModulus_coprime p k).pow_left k
  let z : ZMod (q * r) :=
    (ZMod.chineseRemainder hcop).symm (PadicInt.toZModPow k x, 0)
  let a : ZHat := (z.val : ZHat)
  refine ⟨a, ?_, ?_⟩
  · change (z.val : ZMod q) = PadicInt.toZModPow k x
    have hz := congrArg Prod.fst ((ZMod.chineseRemainder hcop).apply_symm_apply
      (PadicInt.toZModPow k x, 0))
    change ((ZMod.chineseRemainder hcop) z).1 = PadicInt.toZModPow k x at hz
    change ((ZMod.castHom (by simp : q.lcm r ∣ q * r)
      (ZMod q × ZMod r)) z).1 = PadicInt.toZModPow k x at hz
    rw [ZMod.castHom_apply, Prod.fst_zmod_cast] at hz
    rw [← ZMod.natCast_zmod_val z,
      ZMod.cast_natCast (show q ∣ q * r from ⟨r, rfl⟩)] at hz
    exact hz
  · change (z.val : ZMod r) = 0
    have hz := congrArg Prod.snd ((ZMod.chineseRemainder hcop).apply_symm_apply
      (PadicInt.toZModPow k x, 0))
    change ((ZMod.chineseRemainder hcop) z).2 = 0 at hz
    change ((ZMod.castHom (by simp : q.lcm r ∣ q * r)
      (ZMod q × ZMod r)) z).2 = 0 at hz
    rw [ZMod.castHom_apply, Prod.snd_zmod_cast] at hz
    rw [← ZMod.natCast_zmod_val z,
      ZMod.cast_natCast (show r ∣ q * r from ⟨q, by ac_rfl⟩)] at hz
    exact hz

private theorem pApproxSet_mono (p : ℕ) [Fact p.Prime] (x : ℤ_[p])
    {k l : ℕ} (hkl : k ≤ l) : pApproxSet p x l ⊆ pApproxSet p x k := by
  intro a ha
  constructor
  · have hcompat := congrArg (fun f : ZHat →+* ZMod (p ^ k) => f a)
      (pPowerCoordinate_compat p k l hkl)
    have hpadic := congrArg (fun f : ℤ_[p] →+* ZMod (p ^ k) => f x)
      (PadicInt.zmod_cast_comp_toZModPow k l hkl)
    change ZMod.castHom (pow_dvd_pow p hkl) (ZMod (p ^ k))
      (pPowerCoordinate p l a) = pPowerCoordinate p k a at hcompat
    change ZMod.castHom (pow_dvd_pow p hkl) (ZMod (p ^ k))
      (PadicInt.toZModPow l x) = PadicInt.toZModPow k x at hpadic
    rw [← hcompat, ha.1, hpadic]
  · have hdiv : (awayIndex p k : ℕ) ∣ (awayIndex p l : ℕ) :=
      awayModulus_dvd_of_le p hkl
    have hcast := a.2 (awayIndex p k) (awayIndex p l) hdiv
    rw [ha.2, map_zero] at hcast
    exact hcast.symm

private theorem pPartToPadicInt_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (fun a : pPart p => pPartToPadicInt p a.1) := by
  intro x
  have hdirected : Directed (· ⊇ ·) (pApproxSet p x) := by
    intro k l
    exact ⟨max k l, pApproxSet_mono p x (le_max_left _ _),
      pApproxSet_mono p x (le_max_right _ _)⟩
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (pApproxSet p x) hdirected (pApproxSet_nonempty p x)
    (fun k => (pApproxSet_closed p x k).isCompact) (pApproxSet_closed p x)
  have haw: ∀ n : ℕ+, p.Coprime n → a.1 n = 0 := by
    intro n hn
    have hdiv := coprime_dvd_awayModulus p n hn
    have hcompat := a.2 n (awayIndex p (n : ℕ)) hdiv
    rw [(Set.mem_iInter.mp ha (n : ℕ)).2, map_zero] at hcompat
    exact hcompat.symm
  refine ⟨⟨a, haw⟩, ?_⟩
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  have hspec := congrArg (fun f : ZHat →+* ZMod (p ^ k) => f a)
    (PadicInt.lift_spec (pPowerCoordinate_compat p) k)
  calc
    PadicInt.toZModPow k (pPartToPadicInt p a) =
        pPowerCoordinate p k a := hspec
    _ = PadicInt.toZModPow k x := (Set.mem_iInter.mp ha k).1

private theorem pPartToPadicInt_continuous (p : ℕ) [Fact p.Prime] :
    Continuous (pPartToPadicInt p) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
  have hc : Continuous (pPowerCoordinate p k) := by
    change Continuous (fun a : ZHat =>
      a.1 ⟨p ^ k, pow_pos (Fact.out : p.Prime).pos _⟩)
    exact (continuous_apply _).comp continuous_subtype_val
  have hlocal : {z : ZHat | pPowerCoordinate p k z = pPowerCoordinate p k a} ∈ 𝓝 a := by
    apply IsOpen.mem_nhds
    · exact (isOpen_discrete ({pPowerCoordinate p k a} : Set (ZMod (p ^ k)))).preimage hc
    · rfl
  filter_upwards [hlocal] with z hz
  have hspec (w : ZHat) : PadicInt.toZModPow k (pPartToPadicInt p w) =
      pPowerCoordinate p k w := by
    exact congrArg (fun f : ZHat →+* ZMod (p ^ k) => f w)
      (PadicInt.lift_spec (pPowerCoordinate_compat p) k)
  have hker : PadicInt.toZModPow k (pPartToPadicInt p z - pPartToPadicInt p a) = 0 := by
    rw [map_sub, hspec, hspec, hz, sub_self]
  have hnorm : ‖pPartToPadicInt p z - pPartToPadicInt p a‖ ≤
      (p : ℝ) ^ (-k : ℤ) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow,
      ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    exact hker
  exact lt_of_le_of_lt (by simpa only [dist_eq_norm] using hnorm) hk

private noncomputable def pPartPadicEquiv (p : ℕ) [Fact p.Prime] :
    pPart p ≃ₜ+ ℤ_[p] := by
  let f : pPart p →+ ℤ_[p] := {
    toFun := fun a => pPartToPadicInt p a.1
    map_zero' := map_zero (pPartToPadicInt p)
    map_add' := fun a b => map_add (pPartToPadicInt p) a.1 b.1
  }
  let e : pPart p ≃+ ℤ_[p] := AddEquiv.ofBijective f
    ⟨pPartToPadicInt_injective p, pPartToPadicInt_surjective p⟩
  haveI : CompactSpace (pPart p) :=
    isCompact_iff_compactSpace.mp (pPart_isClosed p).isCompact
  have hc : Continuous e :=
    (pPartToPadicInt_continuous p).comp continuous_subtype_val
  let homeo := Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) hc
  exact { e with
    toHomeomorph := homeo }

private theorem pPart_image_pgroup (p : ℕ) [Fact p.Prime]
    (N : AddSubgroup ZHat) (hN : IsOpen (N : Set ZHat)) :
    IsAddPGroup p ((pPart p).map (QuotientAddGroup.mk' N)) := by
  let e := pPartPadicEquiv p
  have hU : {z : ℤ_[p] | (e.symm z : ZHat) ∈ N} ∈ 𝓝 (0 : ℤ_[p]) := by
    apply IsOpen.mem_nhds
    · exact hN.preimage (continuous_subtype_val.comp e.symm.continuous)
    · change (e.symm (0 : ℤ_[p]) : ZHat) ∈ N
      have hz : e.symm (0 : ℤ_[p]) = 0 := e.toAddEquiv.symm.map_zero
      rw [hz]
      exact N.zero_mem
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
  intro a
  obtain ⟨x, hx, heq⟩ := AddSubgroup.mem_map.mp a.2
  refine ⟨k, Subtype.ext ?_⟩
  change (p ^ k) • (a : ZHat ⧸ N) = 0
  rw [← heq]
  rw [← map_nsmul]
  change (((p ^ k) • x : ZHat) : ZHat ⧸ N) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  let y : pPart p := ⟨x, hx⟩
  have hker : PadicInt.toZModPow k ((p ^ k) • e y) = 0 := by
    rw [map_nsmul]
    have hzero : (p ^ k) • (PadicInt.toZModPow k (e y)) = 0 := by
      rw [nsmul_eq_mul]
      simp
    exact hzero
  have hnorm : ‖(p ^ k) • e y‖ ≤ (p : ℝ) ^ (-k : ℤ) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow,
      ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    exact hker
  have hmem : (e.symm ((p ^ k) • e y) : ZHat) ∈ N := hball (by
    change dist ((p ^ k) • e y) 0 < ε
    rw [dist_eq_norm, sub_zero]
    exact lt_of_le_of_lt hnorm hk)
  have he : e.symm ((p ^ k) • e y) = (p ^ k) • y := by
    change e.toAddEquiv.symm.toAddMonoidHom ((p ^ k) • e y) = (p ^ k) • y
    rw [map_nsmul]
    change (p ^ k) • e.symm (e y) = (p ^ k) • y
    rw [e.symm_apply_apply]
  rw [he] at hmem
  exact hmem

private theorem open_contains_coordinate_kernel
    (N : AddSubgroup ZHat) (hN : IsOpen (N : Set ZHat)) :
    ∃ n : ℕ+, ∀ a : ZHat, a.1 n = 0 → a ∈ N := by
  by_contra h
  push Not at h
  let K (n : ℕ+) : Set ZHat := {a | a.1 n = 0 ∧ a ∉ N}
  have hclosed (n : ℕ+) : IsClosed (K n) := by
    change IsClosed ({a : ZHat | a.1 n = 0} ∩ (N : Set ZHat)ᶜ)
    exact (isClosed_eq ((continuous_apply n).comp continuous_subtype_val)
      continuous_const).inter hN.isClosed_compl
  have hnonempty (n : ℕ+) : (K n).Nonempty := by
    obtain ⟨a, ha⟩ := h n
    exact ⟨a, ha⟩
  have hmono {n m : ℕ+} (hd : (n : ℕ) ∣ (m : ℕ)) : K m ⊆ K n := by
    intro a ha
    refine ⟨?_, ha.2⟩
    have hc := a.2 n m hd
    rw [ha.1, map_zero] at hc
    exact hc.symm
  have hdirected : Directed (· ⊇ ·) K := by
    intro n m
    let l : ℕ+ := ⟨n * m, mul_pos n.property m.property⟩
    exact ⟨l, hmono ⟨m, rfl⟩, hmono ⟨n, by dsimp [l]; ac_rfl⟩⟩
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hdirected hnonempty (fun n => (hclosed n).isCompact) hclosed
  have haz : a = 0 := by
    apply Subtype.ext
    funext n
    exact (Set.mem_iInter.mp ha n).1
  exact (Set.mem_iInter.mp ha 1).2 (haz ▸ N.zero_mem)

private theorem pPart_coordinate_surj (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Function.Surjective (fun a : pPart p => pPowerCoordinate p k a.1) := by
  intro z
  let x : ℤ_[p] := (z.val : ℤ_[p])
  obtain ⟨a, ha⟩ := pPartToPadicInt_surjective p x
  refine ⟨a, ?_⟩
  have hs := congrArg (fun f : ZHat →+* ZMod (p ^ k) => f a.1)
    (PadicInt.lift_spec (pPowerCoordinate_compat p) k)
  change PadicInt.toZModPow k (pPartToPadicInt p a.1) =
    pPowerCoordinate p k a.1 at hs
  change pPowerCoordinate p k a.1 = z
  rw [← hs]
  change PadicInt.toZModPow k ((fun a : pPart p => pPartToPadicInt p a.1) a) = z
  rw [ha]
  change PadicInt.toZModPow k (z.val : ℤ_[p]) = z
  simp only [map_natCast, ZMod.natCast_zmod_val]

private theorem pgroup_zmod_coprime (p : ℕ) [Fact p.Prime]
    (n : ℕ+) (hn : p.Coprime n) (z : ZMod n)
    (h : ∃ k, (p ^ k) • z = 0) : z = 0 := by
  obtain ⟨k, hk⟩ := h
  have hu : IsUnit ((p ^ k : ℕ) : ZMod n) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (hn.pow_left k)
  have hmul : ((p ^ k : ℕ) : ZMod n) * z = 0 := by
    simpa only [nsmul_eq_mul] using hk
  exact hu.mul_left_cancel (by simpa using hmul)

private theorem coordinate_zero_implies_away_kills (p : ℕ) [Fact p.Prime]
    (n : ℕ+) (a : ZHat)
    (hq : pPowerCoordinate p ((n : ℕ).factorization p) a = 0) :
    (ordCompl[p] (n : ℕ)) • (a.1 n) = 0 := by
  let k := (n : ℕ).factorization p
  let q := p ^ k
  let r := ordCompl[p] (n : ℕ)
  have hqdiv : q ∣ (a.1 n).val := by
    have hc := a.2
      ⟨q, pow_pos (Fact.out : p.Prime).pos _⟩ n
      (Nat.ordProj_dvd (n : ℕ) p)
    have hq' : a.1 ⟨q, pow_pos (Fact.out : p.Prime).pos _⟩ = 0 := hq
    rw [hq'] at hc
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [q, k, pPowerCoordinate, ZMod.natCast_zmod_val] using hc
  have hndiv : (n : ℕ) ∣ r * (a.1 n).val := by
    have := mul_dvd_mul_left r hqdiv
    have hqr : q * r = (n : ℕ) := by
      simpa only [q, r, k] using
        (Nat.ordProj_mul_ordCompl_eq_self (n : ℕ) p)
    simpa only [Nat.mul_comm r q, hqr] using this
  change r • (a.1 n) = 0
  rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val (a.1 n), ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff]
  exact hndiv

private theorem pPart_covers_p_torsion_quotient (p : ℕ) [Fact p.Prime]
    (N : AddSubgroup ZHat) (hN : IsOpen (N : Set ZHat))
    (z : ZHat ⧸ N) (hz : ∃ k, (p ^ k) • z = 0) :
    z ∈ (pPart p).map (QuotientAddGroup.mk' N) := by
  obtain ⟨k, hk⟩ := hz
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  change (p ^ k) • (QuotientAddGroup.mk' N) x = 0 at hk
  obtain ⟨n, hn⟩ := open_contains_coordinate_kernel N hN
  let j := (n : ℕ).factorization p
  obtain ⟨b, hb⟩ := pPart_coordinate_surj p j (pPowerCoordinate p j x)
  have hq : pPowerCoordinate p j (x - b.1) = 0 := by
    rw [map_sub]
    change pPowerCoordinate p j x -
      (fun a : pPart p => pPowerCoordinate p j a.1) b = 0
    rw [hb, sub_self]
  have hrcoord : (ordCompl[p] (n : ℕ)) • (x - b.1).1 n = 0 :=
    coordinate_zero_implies_away_kills p n (x - b.1) hq
  have hr : (ordCompl[p] (n : ℕ)) •
      ((QuotientAddGroup.mk' N) x - (QuotientAddGroup.mk' N) b.1) = 0 := by
    rw [← map_sub, ← map_nsmul]
    change (((ordCompl[p] (n : ℕ)) • (x - b.1) : ZHat) : ZHat ⧸ N) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact hn _ hrcoord
  obtain ⟨l, hl⟩ := pPart_image_pgroup p N hN
    ⟨(QuotientAddGroup.mk' N) b.1, ⟨b.1, b.2, rfl⟩⟩
  have hbl : (p ^ l) • (QuotientAddGroup.mk' N) b.1 = 0 :=
    congrArg Subtype.val hl
  have hpow : (p ^ (k + l)) •
      ((QuotientAddGroup.mk' N) x - (QuotientAddGroup.mk' N) b.1) = 0 := by
    have hxkill : (p ^ (k + l)) • (QuotientAddGroup.mk' N) x = 0 := by
      rw [Nat.add_comm k l, pow_add, mul_smul, hk, smul_zero]
    have hbkill : (p ^ (k + l)) • (QuotientAddGroup.mk' N) b.1 = 0 := by
      rw [pow_add, mul_smul, hbl, smul_zero]
    rw [nsmul_sub, hxkill, hbkill, sub_self]
  have hcop : (p ^ (k + l)).Coprime (ordCompl[p] (n : ℕ)) :=
    (Nat.coprime_ordCompl (Fact.out : p.Prime) n.property.ne').pow_left _
  let d : ZHat ⧸ N := (QuotientAddGroup.mk' N) x - (QuotientAddGroup.mk' N) b.1
  have hdvd1 : addOrderOf d ∣ p ^ (k + l) :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpow
  have hdvd2 : addOrderOf d ∣ ordCompl[p] (n : ℕ) :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr hr
  have hdvd : addOrderOf d ∣ 1 := by
    have := Nat.dvd_gcd hdvd1 hdvd2
    rwa [hcop.gcd_eq_one] at this
  have hd : d = 0 := AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd)
  have heq : (QuotientAddGroup.mk' N) x = (QuotientAddGroup.mk' N) b.1 :=
    sub_eq_zero.mp hd
  exact ⟨b.1, b.2, heq.symm⟩

private theorem closed_addsubgroup_mem_of_coordinate_images
    (H : AddSubgroup ZHat) (hH : IsClosed (H : Set ZHat)) (x : ZHat)
    (hx : ∀ n : ℕ+, ∃ y : ZHat, y ∈ H ∧ y.1 n = x.1 n) : x ∈ H := by
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let D (n : ℕ+) : Set H := {y | y.1.1 n = x.1 n}
  have hclosed (n : ℕ+) : IsClosed (D n) := by
    exact isClosed_eq ((continuous_apply n).comp
      (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
  have hnonempty (n : ℕ+) : (D n).Nonempty := by
    obtain ⟨y, hy, heq⟩ := hx n
    exact ⟨⟨y, hy⟩, heq⟩
  have hmono {n m : ℕ+} (hd : (n : ℕ) ∣ (m : ℕ)) : D m ⊆ D n := by
    intro y hy
    have hc := y.1.2 n m hd
    have hxcomp := x.2 n m hd
    rw [hy] at hc
    exact hc.symm.trans hxcomp
  have hdirected : Directed (· ⊇ ·) D := by
    intro n m
    let l : ℕ+ := ⟨n * m, mul_pos n.property m.property⟩
    exact ⟨l, hmono ⟨m, rfl⟩, hmono ⟨n, by dsimp [l]; ac_rfl⟩⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    D hdirected hnonempty (fun n => (hclosed n).isCompact) hclosed
  have heq : y.1 = x := by
    apply Subtype.ext
    funext n
    exact Set.mem_iInter.mp hy n
  exact heq ▸ y.2

private def coordinate (n : ℕ+) : ZHat →+ ZMod n where
  toFun a := a.1 n
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem coordinateKernel_open (n : ℕ+) :
    IsOpen ((coordinate n).ker : Set ZHat) := by
  change IsOpen {a : ZHat | a.1 n = 0}
  have hc : Continuous (fun a : ZHat => a.1 n) :=
    (continuous_apply n).comp continuous_subtype_val
  have ho : IsOpen ({0} : Set (ZMod n)) := isOpen_discrete _
  exact ho.preimage hc

private theorem sylow_le_pPart (p : ℕ) [Fact p.Prime]
    (H : AddSubgroup ZHat) (hH : IsPSylowAddSubgroup p H) : H ≤ pPart p := by
  intro x hx n hn
  let N := (coordinate n).ker
  have hN : IsOpen (N : Set ZHat) := coordinateKernel_open n
  obtain ⟨k, hk⟩ := (hH.2 N hN).1
    ⟨(QuotientAddGroup.mk' N) x, ⟨x, hx, rfl⟩⟩
  have hzero : (p ^ k) • (x.1 n) = 0 := by
    have hq : (p ^ k) • (QuotientAddGroup.mk' N) x = 0 :=
      congrArg Subtype.val hk
    rw [← map_nsmul] at hq
    have hmem : (p ^ k) • x ∈ N := by
      change (((p ^ k) • x : ZHat) : ZHat ⧸ N) = 0 at hq
      rw [QuotientAddGroup.eq_zero_iff] at hq
      exact hq
    exact hmem
  exact pgroup_zmod_coprime p n hn (x.1 n) ⟨k, hzero⟩

/-- **Neukirch IV.§2, Exercise 5** (first group). "What is the `p`-Sylow subgroup of `Ẑ`?"

Answer: the `p`-part `pPart p` (the elements whose components away from `p` vanish); it is
the unique `p`-Sylow subgroup of `Ẑ` (in the sense of Exercise 4, additively written), and
it is topologically isomorphic to the additive group of `ℤ_p`. -/
theorem statement_a (p : ℕ) [Fact p.Prime] :
    IsPSylowAddSubgroup p (pPart p) ∧
    (∀ H : AddSubgroup ZHat, IsPSylowAddSubgroup p H → H = pPart p) ∧
    Nonempty (pPart p ≃ₜ+ ℤ_[p]) := by
  have hpart : IsPSylowAddSubgroup p (pPart p) := by
    refine ⟨pPart_isClosed p, ?_⟩
    intro N hN
    refine ⟨pPart_image_pgroup p N hN, ?_⟩
    intro L hL hle
    apply le_antisymm
    · exact hle
    · intro z hz
      obtain ⟨k, hk⟩ := hL ⟨z, hz⟩
      exact pPart_covers_p_torsion_quotient p N hN z
        ⟨k, congrArg Subtype.val hk⟩
  refine ⟨hpart, ?_, ⟨pPartPadicEquiv p⟩⟩
  intro H hH
  have hle : H ≤ pPart p := sylow_le_pPart p H hH
  apply le_antisymm
  · exact hle
  · intro x hx
    apply closed_addsubgroup_mem_of_coordinate_images H hH.1 x
    intro n
    let N := (coordinate n).ker
    have hN : IsOpen (N : Set ZHat) := coordinateKernel_open n
    have heq : H.map (QuotientAddGroup.mk' N) =
        (pPart p).map (QuotientAddGroup.mk' N) :=
      (hH.2 N hN).2 _ (pPart_image_pgroup p N hN) (AddSubgroup.map_mono hle)
    have hxq : (QuotientAddGroup.mk' N) x ∈
        H.map (QuotientAddGroup.mk' N) := by
      rw [heq]
      exact ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := AddSubgroup.mem_map.mp hxq
    refine ⟨y, hy, ?_⟩
    have hd : x - y ∈ N := by
      have hz : (QuotientAddGroup.mk' N) (x - y) = 0 := by
        rw [map_sub, hxy, sub_self]
      change ((x - y : ZHat) : ZHat ⧸ N) = 0 at hz
      rw [QuotientAddGroup.eq_zero_iff] at hz
      exact hz
    change (x - y).1 n = 0 at hd
    change x.1 n - y.1 n = 0 at hd
    exact (sub_eq_zero.mp hd).symm

/-- Multiplicative `p`-Sylow-subgroup predicate (Exercise 4) for the profinite group
`ℤ_p^* = ℤ_[p]ˣ` (abelian, so all subgroups are normal). -/
def IsPSylowSubgroupOfUnits (p : ℕ) [Fact p.Prime] (H : Subgroup ℤ_[p]ˣ) : Prop :=
  IsClosed (H : Set ℤ_[p]ˣ) ∧
    ∀ N : Subgroup ℤ_[p]ˣ,
      IsOpen (N : Set ℤ_[p]ˣ) → IV_2_ex4.IsSylowOf p (H.map (QuotientGroup.mk' N))

/-- The group of principal units `1 + pℤ_p ⊆ ℤ_p^*`: the kernel of the reduction map
`ℤ_[p]ˣ → (ℤ/pℤ)ˣ`. (For `p = 2` this is all of `ℤ_2^*`.) -/
noncomputable def principalUnits (p : ℕ) [Fact p.Prime] : Subgroup ℤ_[p]ˣ :=
  (Units.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p).toMonoidHom).ker

private instance padicUnitsCompact (p : ℕ) [Fact p.Prime] : CompactSpace ℤ_[p]ˣ := by
  let f := Units.embedProduct ℤ_[p]
  have hrange : Set.range f =
      {v : ℤ_[p] × ℤ_[p]ᵐᵒᵖ | v.1 * MulOpposite.unop v.2 = 1 ∧
        MulOpposite.unop v.2 * v.1 = 1} := by
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      simp [f, Units.embedProduct]
    · intro hv
      let u : ℤ_[p]ˣ := ⟨v.1, MulOpposite.unop v.2, hv.1, hv.2⟩
      refine ⟨u, ?_⟩
      cases v
      rfl
  have hc : IsClosed (Set.range f) := by
    rw [hrange]
    apply IsClosed.inter
    · exact isClosed_eq (continuous_fst.mul
        (MulOpposite.continuous_unop.comp continuous_snd)) continuous_const
    · exact isClosed_eq ((MulOpposite.continuous_unop.comp continuous_snd).mul
        continuous_fst) continuous_const
  exact (show IsClosedEmbedding f from ⟨Units.isEmbedding_embedProduct, hc⟩).compactSpace

private theorem finitePrincipalUnits_pgroup (p : ℕ) [Fact p.Prime] (k : ℕ) :
    IsPGroup p (ZMod.unitsMap (show p ∣ p ^ (k + 1) from by
      simpa only [pow_one] using pow_dvd_pow p (by omega : 1 ≤ k + 1))).ker := by
  letI : NeZero (p ^ (k + 1)) := ⟨(pow_pos (Fact.out : p.Prime).pos _).ne'⟩
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let f := ZMod.unitsMap (show p ∣ p ^ (k + 1) from by
    simpa only [pow_one] using pow_dvd_pow p (by omega : 1 ≤ k + 1))
  have hsurj : Function.Surjective f := ZMod.unitsMap_surjective _
  have hcardD : Nat.card (ZMod (p ^ (k + 1)))ˣ = p ^ k * (p - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    exact Nat.totient_prime_pow_succ (Fact.out : p.Prime) k
  have hcardR : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    exact Nat.totient_prime (Fact.out : p.Prime)
  have hmul : Nat.card f.ker * Nat.card (ZMod p)ˣ =
      Nat.card (ZMod (p ^ (k + 1)))ˣ := by
    rw [← f.ker.card_mul_index, Subgroup.index_ker]
    have htop : Nat.card (⊤ : Subgroup (ZMod p)ˣ) = Nat.card (ZMod p)ˣ :=
      Nat.card_congr (show (⊤ : Subgroup (ZMod p)ˣ) ≃ (ZMod p)ˣ from
        (Subgroup.topEquiv : (⊤ : Subgroup (ZMod p)ˣ) ≃* (ZMod p)ˣ).toEquiv)
    rw [MonoidHom.range_eq_top.mpr hsurj, htop]
  have hcard : Nat.card f.ker = p ^ k := by
    rw [hcardD, hcardR] at hmul
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p - 1) hmul
  exact IsPGroup.of_card hcard

private theorem toZModPow_continuous (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Continuous (PadicInt.toZModPow k : ℤ_[p] → ZMod (p ^ k)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  rw [ContinuousAt, nhds_discrete (ZMod (p ^ k)), tendsto_pure]
  apply Metric.mem_nhds_iff.mpr
  refine ⟨(p : ℝ) ^ (-k : ℤ), zpow_pos (by exact_mod_cast
    (Fact.out : p.Prime).pos) _, ?_⟩
  intro z hz
  have hnorm : ‖z - a‖ ≤ (p : ℝ) ^ (-k : ℤ) := by
    exact le_of_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hz)
  have hker : PadicInt.toZModPow k (z - a) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
    exact (PadicInt.norm_le_pow_iff_mem_span_pow _ k).mp hnorm
  rwa [map_sub, sub_eq_zero] at hker

private noncomputable def unitCoordinate (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ℤ_[p]ˣ →* (ZMod (p ^ k))ˣ :=
  Units.map (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k)).toMonoidHom

private theorem unitCoordinate_continuous (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Continuous (unitCoordinate p k) :=
  Continuous.units_map _ (toZModPow_continuous p k)

private theorem open_contains_unit_coordinate_kernel (p : ℕ) [Fact p.Prime]
    (N : Subgroup ℤ_[p]ˣ) (hN : IsOpen (N : Set ℤ_[p]ˣ)) :
    ∃ k : ℕ, (unitCoordinate p (k + 1)).ker ≤ N := by
  by_contra h
  push Not at h
  let K (k : ℕ) : Set ℤ_[p]ˣ :=
    {u | unitCoordinate p (k + 1) u = 1 ∧ u ∉ N}
  have hclosed (k : ℕ) : IsClosed (K k) := by
    change IsClosed ({u : ℤ_[p]ˣ | unitCoordinate p (k + 1) u = 1} ∩
      (N : Set ℤ_[p]ˣ)ᶜ)
    exact (isClosed_eq (unitCoordinate_continuous p (k + 1))
      continuous_const).inter hN.isClosed_compl
  have hnonempty (k : ℕ) : (K k).Nonempty := by
    obtain ⟨u, hu, hnot⟩ := Set.not_subset.mp (h k)
    exact ⟨u, hu, hnot⟩
  have hmono {k l : ℕ} (hkl : k ≤ l) : K l ⊆ K k := by
    intro u hu
    refine ⟨?_, hu.2⟩
    apply Units.ext
    have hval : PadicInt.toZModPow (l + 1) (u : ℤ_[p]) = 1 :=
      congrArg Units.val hu.1
    have hcast := PadicInt.cast_toZModPow (p := p) (k + 1) (l + 1)
      (Nat.add_le_add_right hkl 1) (u : ℤ_[p])
    rw [hval] at hcast
    rw [ZMod.cast_one (pow_dvd_pow p (Nat.add_le_add_right hkl 1))] at hcast
    simpa [unitCoordinate] using hcast.symm
  have hdirected : Directed (· ⊇ ·) K := by
    intro k l
    exact ⟨max k l, hmono (le_max_left _ _), hmono (le_max_right _ _)⟩
  obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hdirected hnonempty (fun k => (hclosed k).isCompact) hclosed
  have huone : (u : ℤ_[p]) = 1 := by
    apply PadicInt.ext_of_toZModPow.mp
    intro k
    cases k with
    | zero =>
      haveI : Subsingleton (ZMod (p ^ 0)) := by
        simpa only [pow_zero] using (inferInstance : Subsingleton (ZMod 1))
      exact Subsingleton.elim _ _
    | succ k =>
      have hv : unitCoordinate p (k + 1) u = 1 := (Set.mem_iInter.mp hu k).1
      have hv' := congrArg Units.val hv
      change PadicInt.toZModPow (k + 1) (u : ℤ_[p]) = 1 at hv'
      simpa using hv'
  have hunit : u = 1 := Units.ext huone
  exact (Set.mem_iInter.mp hu 0).2 (hunit ▸ N.one_mem)

private theorem principalUnits_covers_p_torsion_quotient (p : ℕ) [Fact p.Prime]
    (N : Subgroup ℤ_[p]ˣ) (z : ℤ_[p]ˣ ⧸ N)
    (hz : ∃ k, z ^ (p ^ k) = 1) :
    z ∈ (principalUnits p).map (QuotientGroup.mk' N) := by
  obtain ⟨k, hk⟩ := hz
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
  let f : ℤ_[p]ˣ →* (ZMod p)ˣ :=
    Units.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p).toMonoidHom
  have hxn : x ^ (p ^ k) ∈ N := by
    change (QuotientGroup.mk' N) x ^ (p ^ k) = 1 at hk
    rw [← map_pow] at hk
    change ((x ^ (p ^ k) : ℤ_[p]ˣ) : ℤ_[p]ˣ ⧸ N) = 1 at hk
    rwa [QuotientGroup.eq_one_iff] at hk
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient]
    exact Nat.totient_prime (Fact.out : p.Prime)
  have hdiv : orderOf (f x) ∣ p - 1 := by
    simpa only [hcard] using (orderOf_dvd_card (x := f x))
  have hcop : (p ^ k).Coprime (orderOf (f x)) := by
    have hp : p.Coprime (p - 1) :=
      (Nat.coprime_self_sub_right (Nat.le_of_lt (Fact.out : p.Prime).one_lt)).mpr
        (Nat.coprime_one_right p)
    exact (hp.of_dvd_right hdiv).pow_left k
  obtain ⟨t, ht⟩ := exists_pow_eq_self_of_coprime (x := f x) hcop
  let y := x / (x ^ (p ^ k)) ^ t
  have hy : y ∈ principalUnits p := by
    change f y = 1
    dsimp [y]
    rw [map_div, map_pow, map_pow, ht]
    exact div_self' (f x)
  have hq : (QuotientGroup.mk' N) y = (QuotientGroup.mk' N) x := by
    dsimp [y]
    change (QuotientGroup.mk' N) (x / (x ^ (p ^ k)) ^ t) =
      (QuotientGroup.mk' N) x
    rw [map_div, map_pow]
    have hq1 : (QuotientGroup.mk' N) (x ^ (p ^ k)) = 1 := by
      change ((x ^ (p ^ k) : ℤ_[p]ˣ) : ℤ_[p]ˣ ⧸ N) = 1
      rwa [QuotientGroup.eq_one_iff]
    rw [hq1, one_pow, div_one]
  exact ⟨y, hy, hq⟩

private theorem principalUnit_mem_finiteKernel (p : ℕ) [Fact p.Prime]
    (k : ℕ) (u : principalUnits p) :
    unitCoordinate p (k + 1) u.1 ∈
      (ZMod.unitsMap (show p ∣ p ^ (k + 1) from by
        simpa only [pow_one] using pow_dvd_pow p (by omega : 1 ≤ k + 1))).ker := by
  have hu : (PadicInt.toZMod : ℤ_[p] →+* ZMod p) u.1.1 = 1 :=
    congrArg Units.val u.2
  have hmem : u.1.1 - 1 ∈ (RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p)) := by
    rw [RingHom.mem_ker, map_sub, hu, map_one, sub_self]
  have hmem' : u.1.1 - 1 ∈
      RingHom.ker (PadicInt.toZModPow 1 : ℤ_[p] →+* ZMod (p ^ 1)) := by
    rw [PadicInt.ker_toZModPow]
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p] at hmem
    simpa only [pow_one] using hmem
  have hu1 : PadicInt.toZModPow 1 u.1.1 = 1 := by
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hmem'
    exact hmem'
  have hcast := PadicInt.cast_toZModPow 1 (k + 1) (by omega)
    (u.1.1 : ℤ_[p])
  rw [hu1] at hcast
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  change ZMod.cast (PadicInt.toZModPow (k + 1) (u.1.1 : ℤ_[p])) = 1
  have hc := congrArg (ZMod.castHom (show p ∣ p ^ 1 by simp) (ZMod p)) hcast
  have hcomp := congrArg (fun g : ZMod (p ^ (k + 1)) →+* ZMod p =>
      g (PadicInt.toZModPow (k + 1) (u.1.1 : ℤ_[p])))
    (ZMod.castHom_comp (show p ∣ p ^ 1 by simp)
      (pow_dvd_pow p (by omega : 1 ≤ k + 1)))
  change ZMod.cast (ZMod.cast (PadicInt.toZModPow (k + 1) (u.1.1 : ℤ_[p])) :
      ZMod (p ^ 1)) =
    (ZMod.cast (PadicInt.toZModPow (k + 1) (u.1.1 : ℤ_[p])) : ZMod p) at hcomp
  rw [← hcomp]
  simpa only [ZMod.castHom_apply, map_one] using hc

private theorem principalUnits_image_pgroup (p : ℕ) [Fact p.Prime]
    (N : Subgroup ℤ_[p]ˣ) (hN : IsOpen (N : Set ℤ_[p]ˣ)) :
    IsPGroup p ((principalUnits p).map (QuotientGroup.mk' N)) := by
  obtain ⟨k, hker⟩ := open_contains_unit_coordinate_kernel p N hN
  intro a
  obtain ⟨u, hu, heq⟩ := Subgroup.mem_map.mp a.2
  let v : principalUnits p := ⟨u, hu⟩
  let w : (ZMod.unitsMap (show p ∣ p ^ (k + 1) from by
      simpa only [pow_one] using pow_dvd_pow p (by omega : 1 ≤ k + 1))).ker :=
    ⟨unitCoordinate p (k + 1) u, principalUnit_mem_finiteKernel p k v⟩
  obtain ⟨l, hl⟩ := finitePrincipalUnits_pgroup p k w
  refine ⟨l, Subtype.ext ?_⟩
  change (a : ℤ_[p]ˣ ⧸ N) ^ (p ^ l) = 1
  rw [← heq, ← map_pow]
  change ((u ^ (p ^ l) : ℤ_[p]ˣ) : ℤ_[p]ˣ ⧸ N) = 1
  rw [QuotientGroup.eq_one_iff]
  apply hker
  have hval := congrArg Subtype.val hl
  change (unitCoordinate p (k + 1)) u ^ (p ^ l) = 1 at hval
  rw [← map_pow] at hval
  exact MonoidHom.mem_ker.mpr hval

private theorem principalUnits_eq_unitCoordinate_ker (p : ℕ) [Fact p.Prime] :
    principalUnits p = (unitCoordinate p 1).ker := by
  ext u
  change (Units.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p).toMonoidHom) u = 1 ↔
    (unitCoordinate p 1) u = 1
  have hker : (RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p)) =
      RingHom.ker (PadicInt.toZModPow 1 : ℤ_[p] →+* ZMod (p ^ 1)) := by
    rw [PadicInt.ker_toZMod, PadicInt.ker_toZModPow,
      PadicInt.maximalIdeal_eq_span_p]
    simp only [pow_one]
  constructor <;> intro h
  · have hm : u.1 - 1 ∈ RingHom.ker
        (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
      have hv : (PadicInt.toZMod : ℤ_[p] →+* ZMod p) u.1 = 1 :=
        congrArg Units.val h
      rw [RingHom.mem_ker, map_sub, hv, map_one, sub_self]
    rw [hker, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hm
    exact Units.ext hm
  · have hm : u.1 - 1 ∈ RingHom.ker
        (PadicInt.toZModPow 1 : ℤ_[p] →+* ZMod (p ^ 1)) := by
      have hv : (PadicInt.toZModPow 1 : ℤ_[p] →+* ZMod (p ^ 1)) u.1 = 1 :=
        congrArg Units.val h
      rw [RingHom.mem_ker, map_sub, hv, map_one, sub_self]
    rw [← hker, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hm
    exact Units.ext hm

private theorem principalUnits_isOpen (p : ℕ) [Fact p.Prime] :
    IsOpen (principalUnits p : Set ℤ_[p]ˣ) := by
  rw [principalUnits_eq_unitCoordinate_ker]
  change IsOpen {u : ℤ_[p]ˣ | unitCoordinate p 1 u = 1}
  exact (isOpen_discrete ({1} : Set (ZMod (p ^ 1))ˣ)).preimage
    (unitCoordinate_continuous p 1)

private theorem closed_units_subgroup_mem_of_coordinate_images (p : ℕ) [Fact p.Prime]
    (H : Subgroup ℤ_[p]ˣ) (hH : IsClosed (H : Set ℤ_[p]ˣ)) (x : ℤ_[p]ˣ)
    (hx : ∀ k : ℕ, ∃ y : ℤ_[p]ˣ, y ∈ H ∧
      unitCoordinate p (k + 1) y = unitCoordinate p (k + 1) x) : x ∈ H := by
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let D (k : ℕ) : Set H :=
    {y | unitCoordinate p (k + 1) y.1 = unitCoordinate p (k + 1) x}
  have hclosed (k : ℕ) : IsClosed (D k) := by
    exact isClosed_eq ((unitCoordinate_continuous p (k + 1)).comp
      continuous_subtype_val) continuous_const
  have hnonempty (k : ℕ) : (D k).Nonempty := by
    obtain ⟨y, hy, heq⟩ := hx k
    exact ⟨⟨y, hy⟩, heq⟩
  have hmono {k l : ℕ} (hkl : k ≤ l) : D l ⊆ D k := by
    intro y hy
    apply Units.ext
    have hv := congrArg Units.val hy
    change PadicInt.toZModPow (l + 1) (y.1.1 : ℤ_[p]) =
      PadicInt.toZModPow (l + 1) (x.1 : ℤ_[p]) at hv
    have hcast := PadicInt.cast_toZModPow (p := p) (k + 1) (l + 1)
      (Nat.add_le_add_right hkl 1)
    have hy' := hcast (y.1.1 : ℤ_[p])
    have hx' := hcast (x.1 : ℤ_[p])
    rw [hv] at hy'
    exact hy'.symm.trans hx'
  have hdirected : Directed (· ⊇ ·) D := by
    intro k l
    exact ⟨max k l, hmono (le_max_left _ _), hmono (le_max_right _ _)⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    D hdirected hnonempty (fun k => (hclosed k).isCompact) hclosed
  have hval : (y.1.1 : ℤ_[p]) = x.1 := by
    apply PadicInt.ext_of_toZModPow.mp
    intro k
    cases k with
    | zero =>
      haveI : Subsingleton (ZMod (p ^ 0)) := by
        simpa only [pow_zero] using (inferInstance : Subsingleton (ZMod 1))
      exact Subsingleton.elim _ _
    | succ k =>
      have heq := congrArg Units.val (Set.mem_iInter.mp hy k)
      exact heq
  have heq : y.1 = x := Units.ext hval
  exact heq ▸ y.2

/-- **Neukirch IV.§2, Exercise 5** (second group). "What is the `p`-Sylow subgroup of
`ℤ_p^*`?"

Answer: the group of principal units `1 + pℤ_p` (the kernel of reduction mod `p`); it is
the unique `p`-Sylow subgroup of `ℤ_p^*`. (For `p = 2` the kernel is all of `ℤ_2^*`, which
is indeed its own `2`-Sylow subgroup, `ℤ_2^*` being a pro-`2`-group.) -/
theorem statement_b (p : ℕ) [Fact p.Prime] :
    IsPSylowSubgroupOfUnits p (principalUnits p) ∧
    (∀ H : Subgroup ℤ_[p]ˣ, IsPSylowSubgroupOfUnits p H → H = principalUnits p) := by
  have hclosed : IsClosed (principalUnits p : Set ℤ_[p]ˣ) := by
    rw [principalUnits_eq_unitCoordinate_ker]
    change IsClosed {u : ℤ_[p]ˣ | unitCoordinate p 1 u = 1}
    exact (isClosed_discrete ({1} : Set (ZMod (p ^ 1))ˣ)).preimage
      (unitCoordinate_continuous p 1)
  have hprincipal : IsPSylowSubgroupOfUnits p (principalUnits p) := by
    refine ⟨hclosed, ?_⟩
    intro N hN
    refine ⟨principalUnits_image_pgroup p N hN, ?_⟩
    intro L hL hle
    apply le_antisymm
    · exact hle
    · intro z hz
      obtain ⟨k, hk⟩ := hL ⟨z, hz⟩
      exact principalUnits_covers_p_torsion_quotient p N z
        ⟨k, congrArg Subtype.val hk⟩
  refine ⟨hprincipal, ?_⟩
  intro H hH
  have hle : H ≤ principalUnits p := by
    intro x hx
    let N := principalUnits p
    have hN : IsOpen (N : Set ℤ_[p]ˣ) := principalUnits_isOpen p
    obtain ⟨k, hk⟩ := (hH.2 N hN).1
      ⟨(QuotientGroup.mk' N) x, ⟨x, hx, rfl⟩⟩
    have hp : ∃ k, ((QuotientGroup.mk' N) x) ^ (p ^ k) = 1 :=
      ⟨k, congrArg Subtype.val hk⟩
    obtain ⟨y, hy, heq⟩ := Subgroup.mem_map.mp
      (principalUnits_covers_p_torsion_quotient p N _ hp)
    have hyq : (QuotientGroup.mk' N) y = 1 := by
      change (y : ℤ_[p]ˣ ⧸ N) = 1
      rwa [QuotientGroup.eq_one_iff]
    rw [hyq] at heq
    have hxq : ((x : ℤ_[p]ˣ) : ℤ_[p]ˣ ⧸ N) = 1 := heq.symm
    rwa [QuotientGroup.eq_one_iff] at hxq
  apply le_antisymm
  · exact hle
  · intro x hx
    apply closed_units_subgroup_mem_of_coordinate_images p H hH.1 x
    intro k
    let N := (unitCoordinate p (k + 1)).ker
    have hN : IsOpen (N : Set ℤ_[p]ˣ) := by
      change IsOpen {u : ℤ_[p]ˣ | unitCoordinate p (k + 1) u = 1}
      exact (isOpen_discrete ({1} : Set (ZMod (p ^ (k + 1)))ˣ)).preimage
        (unitCoordinate_continuous p (k + 1))
    have hq : H.map (QuotientGroup.mk' N) =
        (principalUnits p).map (QuotientGroup.mk' N) :=
      (hH.2 N hN).2 _ (principalUnits_image_pgroup p N hN)
        (Subgroup.map_mono hle)
    have hxq : (QuotientGroup.mk' N) x ∈ H.map (QuotientGroup.mk' N) := by
      rw [hq]
      exact ⟨x, hx, rfl⟩
    obtain ⟨y, hy, heq⟩ := Subgroup.mem_map.mp hxq
    refine ⟨y, hy, ?_⟩
    have hmem : y / x ∈ N := by
      have hz : (QuotientGroup.mk' N) (y / x) = 1 := by
        rw [map_div, heq, div_self']
      change ((y / x : ℤ_[p]ˣ) : ℤ_[p]ˣ ⧸ N) = 1 at hz
      rwa [QuotientGroup.eq_one_iff] at hz
    change unitCoordinate p (k + 1) (y / x) = 1 at hmem
    rw [map_div, div_eq_one] at hmem
    exact hmem

/-- **Neukirch IV.§2, Exercise 5** (both groups). "What is the `p`-Sylow subgroup of `Ẑ`
and of `ℤ_p^*`?" — combined answer: the `p`-part of `Ẑ` (a copy of `ℤ_p`), resp. the
principal units `1 + pℤ_p`. -/
theorem statement (p : ℕ) [Fact p.Prime] :
    (IsPSylowAddSubgroup p (pPart p) ∧
      (∀ H : AddSubgroup ZHat, IsPSylowAddSubgroup p H → H = pPart p) ∧
      Nonempty (pPart p ≃ₜ+ ℤ_[p])) ∧
    (IsPSylowSubgroupOfUnits p (principalUnits p) ∧
      (∀ H : Subgroup ℤ_[p]ˣ, IsPSylowSubgroupOfUnits p H → H = principalUnits p)) := by
  exact ⟨statement_a p, statement_b p⟩

end IV_2_ex5

end Sec2

end Neukirch_ANT_IV_2_Ex5
