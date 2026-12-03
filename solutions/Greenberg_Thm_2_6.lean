import Mathlib

namespace GreenbergLocalTorsion
open scoped Classical

variable (p : ℕ) [Fact p.Prime]

abbrev Q := ℚ_[p] ⧸ (algebraMap ℤ_[p] ℚ_[p]).range.toAddSubgroup

private theorem range_eq_subring :
    (algebraMap ℤ_[p] ℚ_[p]).range.toAddSubgroup =
      (PadicInt.subring p).toAddSubgroup := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact z.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

private noncomputable def j (n : ℕ) : ℤ_[p] →+ Q p where
  toFun z := QuotientAddGroup.mk (((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p]))
  map_zero' := by simp
  map_add' a b := by
    simp only [PadicInt.coe_add, mul_add]
    rfl

private theorem j_torsion (n : ℕ) (z : ℤ_[p]) :
    (p ^ n) • j p n z = 0 := by
  letI : (algebraMap ℤ_[p] ℚ_[p]).range.toAddSubgroup.Normal :=
    AddSubgroup.normal_of_comm _
  change (p ^ n) • (QuotientAddGroup.mk _ : Q p) = 0
  rw [← QuotientAddGroup.mk_nsmul]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  rw [range_eq_subring p]
  change ((p ^ n : ℕ) • (((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p]))) ∈
    (PadicInt.subring p).toAddSubgroup
  have hp : ((p ^ n : ℕ) : ℚ_[p]) ≠ 0 := by
    exact_mod_cast pow_ne_zero n (Nat.ne_of_gt (Fact.out : p.Prime).pos)
  have heq : (p ^ n : ℕ) • (((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p])) = z := by
    rw [nsmul_eq_mul]
    field_simp [hp]
  rw [heq]
  exact z.property

private theorem j_eq_zero_iff (n : ℕ) (z : ℤ_[p]) :
    j p n z = 0 ↔ PadicInt.toZModPow n z = 0 := by
  letI : (algebraMap ℤ_[p] ℚ_[p]).range.toAddSubgroup.Normal :=
    AddSubgroup.normal_of_comm _
  change (QuotientAddGroup.mk _ : Q p) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  rw [range_eq_subring p]
  change ‖(((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p]))‖ ≤ 1 ↔ _
  have hp : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) := by
    exact zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hnorm : ‖(((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p]))‖ =
      ‖z‖ / ((p : ℝ) ^ (-(n : ℤ))) := by
    rw [norm_mul, norm_inv, Nat.cast_pow, Padic.norm_p_pow]
    simp only [PadicInt.norm_def, div_eq_mul_inv]
    ring
  rw [hnorm, div_le_iff₀ hp, one_mul, PadicInt.norm_le_pow_iff_mem_span_pow,
    ← PadicInt.ker_toZModPow, RingHom.mem_ker]

private noncomputable def T (n : ℕ) : AddSubgroup (Q p) :=
  (nsmulAddMonoidHom (p ^ n)).ker

private theorem j_surj_T (n : ℕ) (q : Q p) (hq : q ∈ T p n) :
    ∃ z : ℤ_[p], j p n z = q := by
  letI : (algebraMap ℤ_[p] ℚ_[p]).range.toAddSubgroup.Normal :=
    AddSubgroup.normal_of_comm _
  induction q using QuotientAddGroup.induction_on with
  | _ x =>
    have hq' : (p ^ n) • (QuotientAddGroup.mk x : Q p) = 0 := hq
    rw [← QuotientAddGroup.mk_nsmul] at hq'
    have hz : (p ^ n) • x ∈ (algebraMap ℤ_[p] ℚ_[p]).range.toAddSubgroup :=
      (QuotientAddGroup.eq_zero_iff _).mp hq'
    have hz' : (p ^ n) • x ∈ (PadicInt.subring p).toAddSubgroup := by
      rw [← range_eq_subring p]
      exact hz
    let z : ℤ_[p] := ⟨(p ^ n) • x, hz'⟩
    refine ⟨z, ?_⟩
    change (QuotientAddGroup.mk (((p ^ n : ℕ) : ℚ_[p])⁻¹ * ((p ^ n) • x)) : Q p) =
      QuotientAddGroup.mk x
    have hp : ((p ^ n : ℕ) : ℚ_[p]) ≠ 0 := by
      exact_mod_cast pow_ne_zero n (Nat.ne_of_gt (Fact.out : p.Prime).pos)
    congr 1
    rw [nsmul_eq_mul]
    field_simp [hp]

private noncomputable def jT (n : ℕ) : ℤ_[p] →+ ↥(T p n) :=
  (j p n).codRestrict _ (fun z => j_torsion p n z)

private theorem jT_ker (n : ℕ) :
    (jT p n).ker = (PadicInt.toZModPow n).toAddMonoidHom.ker := by
  ext z
  simp only [AddMonoidHom.mem_ker]
  constructor
  · intro h
    exact (j_eq_zero_iff p n z).mp (congrArg Subtype.val h)
  · intro h
    apply Subtype.ext
    exact (j_eq_zero_iff p n z).mpr h

private theorem zmod_surj (n : ℕ) :
    Function.Surjective (PadicInt.toZModPow n : ℤ_[p] → ZMod (p ^ n)) := by
  intro a
  refine ⟨(a.val : ℤ_[p]), ?_⟩
  simp only [map_natCast, ZMod.natCast_zmod_val]

private theorem T_card (n : ℕ) : Nat.card (T p n) = p ^ n := by
  let f : ℤ_[p] →+ ZMod (p ^ n) := (PadicInt.toZModPow n).toAddMonoidHom
  have hj : Function.Surjective (jT p n) := by
    intro q
    obtain ⟨z, hz⟩ := j_surj_T p n q.val q.property
    exact ⟨z, Subtype.ext hz⟩
  have hf : Function.Surjective f := zmod_surj p n
  calc
    Nat.card (T p n) = Nat.card (ℤ_[p] ⧸ (jT p n).ker) :=
      (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective (jT p n) hj)).symm
    _ = Nat.card (ℤ_[p] ⧸ f.ker) := by rw [jT_ker p n]
    _ = Nat.card (ZMod (p ^ n)) :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf)
    _ = p ^ n := by simp


private theorem q_primary (a : Q p) : ∃ n : ℕ, p ^ n • a = 0 := by
  letI : (algebraMap ℤ_[p] ℚ_[p]).range.toAddSubgroup.Normal := AddSubgroup.normal_of_comm _
  induction a using QuotientAddGroup.induction_on with
  | _ x =>
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p (show 0 < (‖x‖ + 1)⁻¹ by positivity)
    refine ⟨n, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, range_eq_subring]
    change ‖(p ^ n : ℕ) • x‖ ≤ 1
    rw [nsmul_eq_mul, norm_mul, Nat.cast_pow, Padic.norm_p_pow]
    have hlt : (p : ℝ) ^ (-(n : ℤ)) * (‖x‖ + 1) < 1 := by
      rw [inv_eq_one_div] at hn
      exact (lt_div_iff₀ (by positivity)).mp hn
    nlinarith [norm_nonneg x, zpow_nonneg (show (0 : ℝ) ≤ p by positivity) (-(n : ℤ))]

private theorem q_divisible (n : ℕ) (hn : 0 < n) (a : Q p) :
    ∃ b : Q p, n • b = a := by
  induction a using QuotientAddGroup.induction_on with
  | _ x =>
    refine ⟨QuotientAddGroup.mk (x / n), ?_⟩
    rw [← QuotientAddGroup.mk_nsmul]
    congr 1
    rw [nsmul_eq_mul]
    have hn0 : (n : ℚ_[p]) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp

private theorem vec_primary (r : ℕ) (a : Fin r → Q p) :
    ∃ n : ℕ, p ^ n • a = 0 := by
  choose n hn using fun i => q_primary p (a i)
  let N := Finset.univ.sup n
  refine ⟨N, funext fun i => ?_⟩
  have hi : n i ≤ N := Finset.le_sup (f := n) (Finset.mem_univ i)
  change p ^ N • a i = 0
  obtain ⟨c, hc⟩ := Nat.pow_dvd_pow p hi
  rw [hc, mul_nsmul, hn i, smul_zero]

private theorem vec_cohopf (r : ℕ) (f : (Fin r → Q p) →+ (Fin r → Q p))
    (hf : Function.Injective f) : Function.Surjective f := by
  intro a
  obtain ⟨n, hn⟩ := vec_primary p r a
  have hcard : Nat.card (T p n) ≠ 0 := by
    rw [T_card]
    exact pow_ne_zero n (Fact.out : p.Prime).ne_zero
  letI : Finite (T p n) := Nat.finite_of_card_ne_zero hcard
  let g : (Fin r → T p n) → (Fin r → T p n) := fun b i =>
    ⟨f (fun j => (b j).1) i, by
      change p ^ n • f (fun j => (b j).1) i = 0
      have hb : p ^ n • (fun j => (b j).1) = 0 := funext fun j => (b j).2
      have hh := congrArg (fun z => z i) (f.map_nsmul (fun j => (b j).1) (p ^ n))
      simpa only [hb, map_zero, Pi.zero_apply, Pi.smul_apply] using hh.symm⟩
  have hg : Function.Injective g := by
    intro b c hbc
    have hval : (fun j => (b j).1) = (fun j => (c j).1) :=
      hf (funext fun i => congrArg Subtype.val (congrFun hbc i))
    exact funext fun i => Subtype.ext (congrFun hval i)
  have ha : ∀ i, p ^ n • a i = 0 := fun i => congrFun hn i
  obtain ⟨b, hb⟩ := (Finite.surjective_of_injective hg) (fun i => ⟨a i, ha i⟩)
  exact ⟨fun i => (b i).1, funext fun i => congrArg Subtype.val (congrFun hb i)⟩


end GreenbergLocalTorsion

/- @problem
id:          NT-0221
book:        Greenberg
source:      Greenberg, Iwasawa Theory for Elliptic Curves, Thm.2.6
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Greenberg_Thm_2_6.lean
status:      in-review
targets:     thm_2_6
interface:   conditional
issue:       https://github.com/EonMath/LeanNTBench/issues/231
upstream:
reviewed_by:
defects:
-/

namespace Greenberg_Thm_2_6


set_option autoImplicit false

namespace Greenberg.IwasawaBenchmark

open scoped Classical TensorProduct WeierstrassCurve.Affine

/-- **Notation.** `ℚ_p / ℤ_p`, the `p`-primary subgroup of `ℚ/ℤ` ("the `p`-primary
subgroup of `ℚ/ℤ` is isomorphic to `ℚ_p/ℤ_p`").  Defined as the cokernel of the
inclusion `ℤ_[p] → ℚ_[p]`. -/
noncomputable abbrev QpZp (p : ℕ) [Fact p.Prime] : Type :=
  ℚ_[p] ⧸ (algebraMap ℤ_[p] ℚ_[p]).range.toAddSubgroup

/-- The maximal divisible subgroup `A_div` of an abelian group `A`.

A REAL definition: the join (`sSup`) of all *divisible* subgroups `B ≤ A`, where
`B` is divisible iff every `b ∈ B` is divisible (inside `B`) by every positive
integer `n` (i.e. `∀ n > 0, ∀ b ∈ B, ∃ b' ∈ B, n • b' = b`).  The supremum of a
family of divisible subgroups is again divisible, so this is genuinely the unique
maximal divisible subgroup of `A`.  Used wherever the chapter writes `(·)_div`,
e.g. in Theorem 2.6's `im(ε_v)_div`. -/
def divSubgroup (A : Type*) [AddCommGroup A] : AddSubgroup A :=
  sSup {B : AddSubgroup A | ∀ (n : ℕ), 0 < n → ∀ b ∈ B, ∃ b' ∈ B, n • b' = b}

/-- The maximal divisible subgroup `B_div` of an `AddSubgroup B ≤ A`, viewed back
as an `AddSubgroup` of `A`.  This is the faithful meaning of `im(ε_v)_div` in
Theorem 2.6 / Exercise 2.14: the maximal divisible subgroup *of `im(ε_v)`
itself*, not the intersection of `im(ε_v)` with the maximal divisible subgroup of
the ambient group. -/
noncomputable def divSubgroupOf {A : Type} [AddCommGroup A] (B : AddSubgroup A) :
    AddSubgroup A :=
  (divSubgroup B).map B.subtype

/-- Interface for the good-ordinary local Kummer data of Theorem 2.6, over a
finite extension `K_v/ℚ_p` of degree `d` with `E/K_v` of good, ordinary
reduction.  `EKvQZp`, `H1E`, `H1F`, `H1T` model `E(K_v) ⊗ (ℚ_p/ℤ_p)`,
`H¹(K_v, E[p^∞])`, `H¹(K_v, 𝓕[p^∞])`, `H¹(K_v, Ẽ[p^∞])`; `kappaLoc = κ_v` is
the local Kummer map, `eps = ε_v` is induced by `𝓕[p^∞] ⊆ E[p^∞]`, and
`pi = π_v` is induced by the reduction `E[p^∞] ↠ Ẽ[p^∞]`.  The fields
axiomatize the standard facts used in the book's proof (the underlying objects —
local fields, `E[p^∞]`, the formal group, continuous Galois cohomology — are
absent from Mathlib v4.29.1):

* `exact_eps_pi` — `im(ε_v) = ker(π_v)`: exactness of the long cohomology
  sequence of `0 → 𝓕[p^∞] → E[p^∞] → Ẽ[p^∞] → 0`;
* `pi_kappa` — `π_v ∘ κ_v = 0`: the reduction of a Kummer cocycle
  `g ↦ g(Q) - Q` is a coboundary for `Ẽ[p^∞]` (the first step of the book's
  proof of Theorem 2.6);
* `eps_div_structure` — `im(ε_v)_div ≅ (ℚ_p/ℤ_p)^{[K_v:ℚ_p]}`: `im(ε_v)` is
  cofinitely generated of `ℤ_p`-corank `[K_v:ℚ_p]`, because `ker(ε_v)` is
  finite (bounded by `H⁰(K_v, Ẽ[p^∞]) = Ẽ(k_v)_p`) and the Corank Lemma
  (Tate's theorems) applied to `A = 𝓕[p^∞]` — where `r = 1`,
  `H⁰(K_v, 𝓕[p^∞])` is finite, and `H⁰(K_v, Â(1)) = 0` since the twist is by
  the nontrivial character `ψ` — gives
  `corank H¹(K_v, 𝓕[p^∞]) = [K_v:ℚ_p]`; the divisible part of a cofinitely
  generated module of corank `d` is `(ℚ_p/ℤ_p)^d`.

The conclusion `im(κ_v) = im(ε_v)_div` of Theorem 2.6 is derivable from these
fields together with the hypothesis `hkappa_iso` — `im(κ_v) ⊆ im(ε_v)` from
`pi_kappa` and `exact_eps_pi`; `im(κ_v)` is divisible (being `≅ (ℚ_p/ℤ_p)^d`),
hence contained in the maximal divisible subgroup `im(ε_v)_div`; and a divisible
subgroup `≅ (ℚ_p/ℤ_p)^d` of a group `≅ (ℚ_p/ℤ_p)^d` is the whole group (compare
`p^n`-torsion and induct using divisibility) — but is not itself a field. -/
structure GoodOrdinaryLocalData (p : ℕ) [Fact p.Prime]
    {EKvQZp H1E H1F H1T : Type} [AddCommGroup EKvQZp] [AddCommGroup H1E]
    [AddCommGroup H1F] [AddCommGroup H1T]
    (kappaLoc : EKvQZp →+ H1E) (eps : H1F →+ H1E) (pi : H1E →+ H1T)
    (d : ℕ) : Prop where
  exact_eps_pi : ∀ y : H1E, y ∈ eps.range ↔ pi y = 0
  pi_kappa : ∀ x : EKvQZp, pi (kappaLoc x) = 0
  eps_div_structure : Nonempty (↥(divSubgroupOf eps.range) ≃+ (Fin d → QpZp p))

section Greenberg_2_6

/-- **Theorem 2.6.** Assume `K_v` is a finite extension of `ℚ_p` and `E` has
good, ordinary reduction at `v`.  Then `im(κ_v) = im(ε_v)_div`, where
`ε_v : H¹(K_v, 𝓕[p^∞]) → H¹(K_v, E[p^∞])` is induced by `𝓕[p^∞] ⊆ E[p^∞]`.

Conditional formalization.  `im(ε_v)_div` is the genuine maximal divisible
subgroup (`divSubgroupOf`); the good-ordinary local setup — the reduction
sequence, the vanishing of `π_v ∘ κ_v`, and the corank computation
`im(ε_v)_div ≅ (ℚ_p/ℤ_p)^d` from the Corank Lemma — is supplied by the
interface `GoodOrdinaryLocalData` (see its docstring for the standard facts
each field encodes).  The hypothesis `hkappa_iso` records Lutz's theorem (2.5):
`im(κ_v) ≅ E(K_v) ⊗ (ℚ_p/ℤ_p) ≅ (ℚ_p/ℤ_p)^{[K_v:ℚ_p]}`. -/
theorem thm_2_6 {p : ℕ} [Fact p.Prime] {EKvQZp H1E H1F H1T : Type}
    [AddCommGroup EKvQZp] [AddCommGroup H1E] [AddCommGroup H1F] [AddCommGroup H1T]
    (kappaLoc : EKvQZp →+ H1E) (eps : H1F →+ H1E) (pi : H1E →+ H1T)
    (d : ℕ) (hd : 0 < d)  -- `d = [K_v : ℚ_p]`, a finite extension of ℚ_p
    -- the good-ordinary local data (reduction sequence, `π_v ∘ κ_v = 0`, corank of `im ε_v`):
    (hdata : GoodOrdinaryLocalData p kappaLoc eps pi d)
    -- Lutz's theorem (2.5): `im(κ_v) ≅ (ℚ_p/ℤ_p)^{[K_v:ℚ_p]}`:
    (hkappa_iso : Nonempty (kappaLoc.range ≃+ (Fin d → QpZp p))) :
    -- `im(κ_v) = im(ε_v)_div`:
    (kappaLoc.range : AddSubgroup H1E) = divSubgroupOf eps.range := by
  classical
  obtain ⟨eK⟩ := hkappa_iso
  obtain ⟨eD⟩ := hdata.eps_div_structure
  have hKE : kappaLoc.range ≤ eps.range := by
    rintro y ⟨x, rfl⟩
    exact (hdata.exact_eps_pi _).2 (hdata.pi_kappa x)
  have hdiv : ∀ (n : ℕ), 0 < n → ∀ a : kappaLoc.range,
      ∃ b : kappaLoc.range, n • b = a := by
    intro n hn a
    choose b hb using fun i => GreenbergLocalTorsion.q_divisible p n hn (eK a i)
    refine ⟨eK.symm b, eK.injective ?_⟩
    simpa only [map_nsmul, eK.apply_symm_apply] using funext hb
  have hKD : kappaLoc.range ≤ divSubgroupOf eps.range := by
    intro a ha
    let S : AddSubgroup eps.range := kappaLoc.range.comap eps.range.subtype
    have hS : S ≤ divSubgroup eps.range := by
      apply le_sSup
      intro n hn b hb
      obtain ⟨c, hc⟩ := hdiv n hn ⟨b.1, hb⟩
      refine ⟨⟨c.1, hKE c.2⟩, c.2, ?_⟩
      apply Subtype.ext
      exact congrArg (fun z : kappaLoc.range => (z : H1E)) hc
    exact ⟨⟨a, hKE ha⟩, hS ha, rfl⟩
  let incl := AddSubgroup.inclusion hKD
  let f : (Fin d → QpZp p) →+ (Fin d → QpZp p) :=
    eD.toAddMonoidHom.comp (incl.comp eK.symm.toAddMonoidHom)
  have hf : Function.Injective f :=
    eD.injective.comp ((AddSubgroup.inclusion_injective hKD).comp eK.symm.injective)
  have hsurj := GreenbergLocalTorsion.vec_cohopf p d f hf
  apply le_antisymm hKD
  intro a ha
  obtain ⟨b, hb⟩ := hsurj (eD ⟨a, ha⟩)
  have heq : incl (eK.symm b) = ⟨a, ha⟩ := eD.injective hb
  have hv := congrArg Subtype.val heq
  change (eK.symm b).val = a at hv
  rw [← hv]
  exact (eK.symm b).2

end Greenberg_2_6

end Greenberg.IwasawaBenchmark

end Greenberg_Thm_2_6
