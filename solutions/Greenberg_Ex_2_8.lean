import Mathlib

namespace GreenbergTorsion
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

private noncomputable def vecIncl (r n : ℕ) :
    (Fin r → T p n) →+ (Fin r → Q p) where
  toFun v i := (v i).val
  map_zero' := by funext i; rfl
  map_add' v w := by funext i; rfl

private theorem vecIncl_injective (r n : ℕ) :
    Function.Injective (vecIncl p r n) := by
  intro v w h
  funext i
  apply Subtype.ext
  exact congrFun h i

private noncomputable def restricted (r n : ℕ)
    (f : (Fin r → Q p) →+ Q p) :
    (Fin r → T p n) →+ T p n :=
  (f.comp (vecIncl p r n)).codRestrict _ (by
    intro v
    change (p ^ n) • f (vecIncl p r n v) = 0
    rw [← f.map_nsmul]
    have hv : (p ^ n) • vecIncl p r n v = 0 := by
      funext i
      exact (v i).property
    simp [hv])

private theorem infinite_kernel_two (f : (Fin 2 → Q p) →+ Q p) :
    Infinite f.ker := by
  classical
  by_contra h
  haveI : Finite f.ker := Finite.of_not_infinite h
  let m := Nat.card f.ker
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt m (Fact.out : p.Prime).one_lt
  have hTpos : 0 < Nat.card (T p n) := by
    rw [T_card]
    exact pow_pos (Fact.out : p.Prime).pos _
  haveI : Finite (T p n) := (Nat.card_pos_iff.mp hTpos).2
  let fn := restricted p 2 n f
  have hker : Nat.card fn.ker ≤ m := by
    let emb : fn.ker → f.ker := fun v =>
      ⟨vecIncl p 2 n v.val, congrArg Subtype.val v.property⟩
    exact Nat.card_le_card_of_injective emb (by
      intro v w hv
      apply Subtype.ext
      exact vecIncl_injective p 2 n (congrArg Subtype.val hv))
  have hrange : Nat.card fn.range ≤ p ^ n := by
    simpa [T_card] using
      (Nat.card_le_card_of_injective (fun v : fn.range => (v : T p n))
        (fun _ _ h => Subtype.ext h))
  have hdom : Nat.card (Fin 2 → T p n) = (p ^ n) ^ 2 := by
    rw [Nat.card_fun, T_card]
    simp
  have hcard : (p ^ n) ^ 2 = Nat.card fn.ker * Nat.card fn.range := by
    rw [← hdom, ← AddSubgroup.index_ker fn]
    exact fn.ker.card_mul_index.symm
  have hbound : (p ^ n) ^ 2 ≤ m * (p ^ n) := by
    rw [hcard]
    exact Nat.mul_le_mul hker hrange
  have hpos : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos _
  nlinarith

private noncomputable def twoInsert (r : ℕ) :
    (Fin 2 → Q p) →+ (Fin r → Q p) where
  toFun v i := if hi : i.val < 2 then v ⟨i.val, hi⟩ else 0
  map_zero' := by funext i; dsimp; split_ifs <;> simp
  map_add' v w := by funext i; dsimp; split_ifs <;> simp_all

private theorem twoInsert_injective (r : ℕ) (hr : 2 ≤ r) :
    Function.Injective (twoInsert p r) := by
  intro v w h
  funext i
  have hi := congrFun h (Fin.castLE hr i)
  have hh : (i : ℕ) ≤ 1 := Nat.lt_succ_iff.mp i.isLt
  simpa [twoInsert, Fin.val_castLE, hh] using hi

private theorem infinite_kernel (r : ℕ) (hr : 2 ≤ r)
    (f : (Fin r → Q p) →+ Q p) : Infinite f.ker := by
  let f₂ := f.comp (twoInsert p r)
  let emb : f₂.ker → f.ker := fun v =>
    ⟨twoInsert p r v.val, v.property⟩
  have hemb : Function.Injective emb := by
    intro v w h
    apply Subtype.ext
    exact twoInsert_injective p r hr (congrArg Subtype.val h)
  haveI : Infinite f₂.ker := infinite_kernel_two p f₂
  exact Infinite.of_injective emb hemb

private theorem setup_kernel_infinite
    (r : ℕ) (hr : 2 ≤ r)
    (M H D : Type*) [AddCommGroup M] [AddCommGroup H] [AddCommGroup D]
    (eM : M ≃+ (Fin r → Q p))
    (eD : D ≃+ Q p)
    (κ : M →+ H)
    (g : H →+ D) : Infinite (g.comp κ).ker := by
  let f : (Fin r → Q p) →+ Q p :=
    eD.toAddMonoidHom.comp (g.comp (κ.comp eM.symm.toAddMonoidHom))
  haveI : Infinite f.ker := infinite_kernel p r hr f
  let emb : f.ker → (g.comp κ).ker := fun v =>
    ⟨eM.symm v.val, by
      change g (κ (eM.symm v.val)) = 0
      have hv := v.property
      change eD (g (κ (eM.symm v.val))) = 0 at hv
      exact eD.injective (by simpa using hv)⟩
  have hemb : Function.Injective emb := by
    intro v w h
    apply Subtype.ext
    exact eM.symm.injective (congrArg Subtype.val h)
  exact Infinite.of_injective emb hemb

private theorem global_kernel_infinite
    {ι : Type*} (r : ℕ) (hr : 3 ≤ r)
    (H : Type*) [AddCommGroup H] (L : ι → Type*) [∀ i, AddCommGroup (L i)]
    (res : ∀ i, H →+ L i) (M : Type*) [AddCommGroup M]
    (κ : M →+ H) (hκ : Function.Injective κ) (v₀ : ι)
    (eM : M ≃+ (Fin r → Q p))
    (D : AddSubgroup (L v₀)) (eD : D ≃+ Q p)
    (hD : ∀ x : M, res v₀ (κ x) ∈ D)
    (hvanish : ∀ i : ι, i ≠ v₀ → ∀ x : M, res i (κ x) = 0) :
    Infinite (Pi.addMonoidHom res).ker := by
  let g : M →+ D :=
    (res v₀).comp κ |>.codRestrict D hD
  haveI : Infinite g.ker := by
    have h := setup_kernel_infinite p r (by omega) M M D eM eD
      (AddMonoidHom.id M) g
    simpa using h
  let emb : g.ker → (Pi.addMonoidHom res).ker := fun x =>
    ⟨κ x.val, by
      change (Pi.addMonoidHom res) (κ x.val) = 0
      funext i
      by_cases hi : i = v₀
      · subst i
        exact congrArg Subtype.val x.property
      · exact hvanish i hi x.val⟩
  have hemb : Function.Injective emb := by
    intro x y h
    apply Subtype.ext
    exact hκ (congrArg Subtype.val h)
  exact Infinite.of_injective emb hemb

private theorem target
    (r : ℕ) (hr : 3 ≤ r)
    {ι : Type} (H : Type) [AddCommGroup H] (L : ι → Type)
    [∀ i, AddCommGroup (L i)] (res : ∀ i, H →+ L i)
    (M : Type) [AddCommGroup M] (κ : M →+ H) (v₀ : ι)
    (eM : Nonempty (M ≃+ (Fin r → Q p)))
    (hκ : Function.Injective κ)
    (hvanish : ∀ i : ι, i ≠ v₀ → ∀ x : M, res i (κ x) = 0)
    (hbounded : ∃ D : AddSubgroup (L v₀),
      Nonempty (D ≃+ Q p) ∧ ∀ x : M, res v₀ (κ x) ∈ D) :
    Infinite (Pi.addMonoidHom res).ker := by
  obtain ⟨eM⟩ := eM
  obtain ⟨D, ⟨eD⟩, hD⟩ := hbounded
  exact global_kernel_infinite p r hr H L res M κ hκ v₀ eM D eD hD hvanish

end GreenbergTorsion

/- @problem
id:          NT-0218
book:        Greenberg
source:      Greenberg, Iwasawa Theory for Elliptic Curves, Exercise 2.8
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Greenberg_Ex_2_8.lean
status:      in-review
targets:     ex_2_8
interface:   conditional
issue:       https://github.com/EonMath/LeanNTBench/issues/228
upstream:
reviewed_by:
defects:
-/
namespace Greenberg_Ex_2_8


set_option autoImplicit false

namespace Greenberg.IwasawaBenchmark

open scoped Classical TensorProduct WeierstrassCurve.Affine

/-- **Notation.** `ℚ_p / ℤ_p`, the `p`-primary subgroup of `ℚ/ℤ` ("the `p`-primary
subgroup of `ℚ/ℤ` is isomorphic to `ℚ_p/ℤ_p`").  Defined as the cokernel of the
inclusion `ℤ_[p] → ℚ_[p]`. -/
noncomputable abbrev QpZp (p : ℕ) [Fact p.Prime] : Type :=
  ℚ_[p] ⧸ (algebraMap ℤ_[p] ℚ_[p]).range.toAddSubgroup

/-- Interface for the global-to-local Kummer setup of Exercise 2.8, for `E/ℚ`
with `EQrank = rank_ℤ E(ℚ)`.  `H1Q` models `H¹(ℚ, E[p^∞])`, `H1loc v` models
`H¹(ℚ_l, E[p^∞])` for the primes `l` indexed by `ι`, and `res v` the restriction
maps; `MWQp` models `E(ℚ) ⊗ (ℚ_p/ℤ_p)`, `kappa` the global Kummer map, and `v0`
the index of the prime `p` itself.  The fields axiomatize the standard facts the
book's hint invokes (continuous Galois cohomology and Kummer theory for `E` are
absent from Mathlib v4.29.1):

* `mw_iso` — `E(ℚ) ⊗ (ℚ_p/ℤ_p) ≅ (ℚ_p/ℤ_p)^{rank_ℤ E(ℚ)}` (Mordell–Weil
  theorem plus right-exactness of `⊗`: torsion dies in the tensor product);
* `kappa_inj` — the global Kummer map
  `κ : E(ℚ) ⊗ (ℚ_p/ℤ_p) → H¹(ℚ, E[p^∞])` is injective (exactness of the
  Kummer sequence (2.2));
* `res_vanish` — for every prime `l ≠ p`, the composite `res_l ∘ κ` vanishes:
  it factors through the local Kummer image `im(κ_l)`, which is `0` by
  Theorem 2.4;
* `res_p_bounded` — at `v0 = p`, the composite `res_p ∘ κ` lands in a subgroup
  `D ≅ ℚ_p/ℤ_p` of `H¹(ℚ_p, E[p^∞])`: it factors through
  `im(κ_p) ≅ E(ℚ_p) ⊗ (ℚ_p/ℤ_p) ≅ (ℚ_p/ℤ_p)^{[ℚ_p:ℚ_p]} = ℚ_p/ℤ_p`
  (Lutz's theorem, (2.5)).

The conclusion of the exercise is derivable from these fields: composing `κ`
with `res_{v0}` gives, through `D ≅ ℚ_p/ℤ_p`, a homomorphism
`(ℚ_p/ℤ_p)^{EQrank} → ℚ_p/ℤ_p` with `EQrank ≥ 3`, whose kernel is infinite
(corank ≥ 2); `κ` embeds that kernel into
`ker(H¹(ℚ, E[p^∞]) → ∏_l H¹(ℚ_l, E[p^∞]))` by `res_vanish`.  It is not itself
a field. -/
structure GlobalLocalKummerData (p : ℕ) [Fact p.Prime] (EQrank : ℕ) {ι : Type}
    (H1Q : Type) [AddCommGroup H1Q] (H1loc : ι → Type)
    [∀ l, AddCommGroup (H1loc l)] (res : ∀ l, H1Q →+ H1loc l)
    (MWQp : Type) [AddCommGroup MWQp] (kappa : MWQp →+ H1Q) (v0 : ι) : Prop where
  mw_iso : Nonempty (MWQp ≃+ (Fin EQrank → QpZp p))
  kappa_inj : Function.Injective kappa
  res_vanish : ∀ v : ι, v ≠ v0 → ∀ x : MWQp, res v (kappa x) = 0
  res_p_bounded : ∃ D : AddSubgroup (H1loc v0),
    Nonempty (D ≃+ QpZp p) ∧ ∀ x : MWQp, res v0 (kappa x) ∈ D

section Greenberg_2_8

/-- **Exercise 2.8 (infinite kernel when rank ≥ 3).** If `E/ℚ` has
`rank_ℤ E(ℚ) ≥ 3`, then for every prime `p`,
`ker( H¹(ℚ, E[p^∞]) → ∏_l H¹(ℚ_l, E[p^∞]) )` is infinite.

Conditional formalization.  `H1Q`, `H1loc l`, `res l` model the global group,
local groups and restriction maps; `EQrank` is `rank_ℤ E(ℚ)`; `MWQp`, `kappa`,
`v0` model `E(ℚ) ⊗ (ℚ_p/ℤ_p)`, the global Kummer map, and the index of the
prime `p`.  The setup — Mordell–Weil structure, injectivity of the Kummer map,
vanishing of the local images at `l ≠ p` (Theorem 2.4), and the corank-1 bound
at `p` (Lutz) — is supplied by the interface `GlobalLocalKummerData` (see its
docstring for the standard facts each field encodes). -/
theorem ex_2_8 {p : ℕ} [Fact p.Prime] (EQrank : ℕ) (hrank : 3 ≤ EQrank)
    {ι : Type} (H1Q : Type) [AddCommGroup H1Q] (H1loc : ι → Type)
    [∀ l, AddCommGroup (H1loc l)] (res : ∀ l, H1Q →+ H1loc l)
    (MWQp : Type) [AddCommGroup MWQp] (kappa : MWQp →+ H1Q) (v0 : ι)
    (hsetup : GlobalLocalKummerData p EQrank H1Q H1loc res MWQp kappa v0) :
    Infinite (Pi.addMonoidHom res).ker := by
  exact GreenbergTorsion.target p EQrank hrank H1Q H1loc res MWQp kappa v0
    hsetup.mw_iso hsetup.kappa_inj hsetup.res_vanish hsetup.res_p_bounded

end Greenberg_2_8

end Greenberg.IwasawaBenchmark

end Greenberg_Ex_2_8
