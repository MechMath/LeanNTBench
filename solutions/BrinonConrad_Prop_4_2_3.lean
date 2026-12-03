/- @problem
id:          NT-0129
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Prop.4.2.3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Prop_4_2_3.lean
status:      in-review
targets:     prop_4_2_3, prop_4_2_3'
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/139
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace BrinonConrad_Prop_4_2_3


namespace PAdicHodge.Section04

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped BigOperators Pointwise

/-! ## §4.2 Witt vectors and universal Witt constructions -/

/-- [def:4.2.1] A *`p`-ring* is a ring `B` separated and complete for the topology
given by a decreasing family of ideals `𝔟₁ ⊇ 𝔟₂ ⊇ …` with `𝔟ₙ 𝔟ₘ ⊆ 𝔟_{n+m}` and
`B/𝔟₁` a perfect `F_p`-algebra (so `p ∈ 𝔟₁`). -/
structure PRing (p : ℕ) [Fact p.Prime] (B : Type*) [CommRing B] where
  b : ℕ → Ideal B
  antitone : ∀ n : ℕ, b (n + 1) ≤ b n
  mul_mem : ∀ n m : ℕ, ∀ x ∈ b n, ∀ y ∈ b m, x * y ∈ b (n + m)
  /-- `B/𝔟₁` has characteristic `p`. -/
  charP_quot : CharP (B ⧸ b 1) p
  /-- `B/𝔟₁` is perfect: the `p`-power Frobenius is bijective. -/
  perfect : Function.Bijective (fun x : B ⧸ b 1 => x ^ p)
  /-- `B` is separated and complete for the `𝔟`-adic topology. -/
  separated : (⨅ n : ℕ, (b n : Submodule B B)) = ⊥
  complete : ∀ f : ℕ → B, (∀ n, f (n + 1) - f n ∈ b n) → ∃ L : B, ∀ n, L - f n ∈ b n

/-- [def:4.2.1] A *strict `p`-ring* is a `p`-ring with `𝔟ᵢ = pⁱ B` for all `i ≥ 1`
(equivalently `B` is `p`-adically separated and complete with `B/pB` a perfect
`F_p`-algebra) and `p : B → B` injective. -/
structure StrictPRing (p : ℕ) [Fact p.Prime] (B : Type*) [CommRing B]
    extends PRing p B where
  b_eq_pow : ∀ i : ℕ, 1 ≤ i → b i = Ideal.span {(p : B)} ^ i
  p_injective : Function.Injective (fun x : B => (p : B) * x)

section BrinonConrad_4_2_3

private theorem eq_zero_of_mem_all {p : ℕ} [Fact p.Prime]
    {B : Type*} [CommRing B] (P : PRing p B) {x : B}
    (hx : ∀ n, x ∈ P.b n) : x = 0 := by
  have hx' : x ∈ (⨅ n : ℕ, (P.b n : Submodule B B)) := by
    simp only [Submodule.mem_iInf]
    exact hx
  rw [P.separated] at hx'
  exact hx'

/-- Approximate ring maps into a complete separated filtered ring have a ring-map limit.
The approximations need only satisfy the ring laws modulo the corresponding filtration ideal. -/
noncomputable def constructStrictLift {p : ℕ} [Fact p.Prime]
    {R B : Type*} [CommRing R] [CommRing B] (P : PRing p B)
    (f : ℕ → R → B) (hcauchy : ∀ n x, f (n + 1) x - f n x ∈ P.b n)
    (f_zero : ∀ n, f n 0 ∈ P.b n)
    (f_one : ∀ n, f n 1 - 1 ∈ P.b n)
    (f_add : ∀ n x y, f n (x + y) - (f n x + f n y) ∈ P.b n)
    (f_mul : ∀ n x y, f n (x * y) - f n x * f n y ∈ P.b n) : R →+* B := by
  let L : R → B := fun x => Classical.choose (P.complete (fun n => f n x) (fun n => hcauchy n x))
  have hL : ∀ x n, L x - f n x ∈ P.b n := fun x n =>
    Classical.choose_spec (P.complete (fun n => f n x) (fun n => hcauchy n x)) n
  refine
    { toFun := L
      map_one' := ?_
      map_mul' := ?_
      map_zero' := ?_
      map_add' := ?_ }
  · apply sub_eq_zero.mp
    apply eq_zero_of_mem_all P
    intro n
    convert (P.b n).add_mem (hL 1 n) (f_one n) using 1 <;> ring
  · intro x y
    apply sub_eq_zero.mp
    apply eq_zero_of_mem_all P
    intro n
    have hx := hL x n
    have hy := hL y n
    have hxy := hL (x * y) n
    have h₁ : (L x - f n x) * L y ∈ P.b n := (P.b n).mul_mem_right _ hx
    have h₂ : f n x * (L y - f n y) ∈ P.b n := (P.b n).mul_mem_left _ hy
    have h₃ : -(L (x * y) - f n (x * y)) ∈ P.b n := (P.b n).neg_mem hxy
    have h := (P.b n).add_mem
      ((P.b n).add_mem ((P.b n).add_mem hxy ((P.b n).neg_mem h₁))
        ((P.b n).neg_mem h₂)) (f_mul n x y)
    convert h using 1 <;> ring
  · apply eq_zero_of_mem_all P
    intro n
    convert (P.b n).add_mem (hL 0 n) (f_zero n) using 1 <;> ring
  · intro x y
    apply sub_eq_zero.mp
    apply eq_zero_of_mem_all P
    intro n
    have hx := hL x n
    have hy := hL y n
    have hxy := hL (x + y) n
    have h := (P.b n).add_mem
      ((P.b n).add_mem ((P.b n).add_mem hxy ((P.b n).neg_mem hx))
        ((P.b n).neg_mem hy)) (f_add n x y)
    convert h using 1 <;> ring

@[simp] theorem constructStrictLift_spec {p : ℕ} [Fact p.Prime]
    {R B : Type*} [CommRing R] [CommRing B] (P : PRing p B)
    (f : ℕ → R → B) (hcauchy : ∀ n x, f (n + 1) x - f n x ∈ P.b n)
    (f_zero : ∀ n, f n 0 ∈ P.b n)
    (f_one : ∀ n, f n 1 - 1 ∈ P.b n)
    (f_add : ∀ n x y, f n (x + y) - (f n x + f n y) ∈ P.b n)
    (f_mul : ∀ n x y, f n (x * y) - f n x * f n y ∈ P.b n)
    (x : R) (n : ℕ) :
    constructStrictLift P f hcauchy f_zero f_one f_add f_mul x - f n x ∈ P.b n := by
  exact Classical.choose_spec
    (P.complete (fun n => f n x) (fun n => hcauchy n x)) n

/-- Exact ring-map approximations are a special case of `constructStrictLift`. -/
noncomputable def constructStrictLiftOfRingHom {p : ℕ} [Fact p.Prime]
    {R B : Type*} [CommRing R] [CommRing B] (P : PRing p B)
    (f : ℕ → R →+* B) (hf : ∀ n x, f (n + 1) x - f n x ∈ P.b n) : R →+* B :=
  constructStrictLift P (fun n x => f n x) hf
    (fun n => by simp) (fun n => by simp) (fun n x y => by simp) (fun n x y => by simp)

end BrinonConrad_4_2_3

end PAdicHodge.Section04

end BrinonConrad_Prop_4_2_3

namespace BrinonConrad_Prop_4_2_3.PAdicHodge.Section04
open scoped BigOperators Pointwise
open Ideal Quotient

section BrinonConrad_4_2_3

private lemma PRing.antitone_le {p : ℕ} [Fact p.Prime]
    {B : Type*} [CommRing B] (P : PRing p B) {m n : ℕ} (h : m ≤ n) : P.b n ≤ P.b m := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih => exact (P.antitone n).trans ih

private lemma PRing.natCast_p_mem {p : ℕ} [Fact p.Prime]
    {B : Type*} [CommRing B] (P : PRing p B) : (p : B) ∈ P.b 1 := by
  letI : CharP (B ⧸ P.b 1) p := P.charP_quot
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact CharP.cast_eq_zero (B ⧸ P.b 1) p

private lemma PRing.mul_le {p : ℕ} [Fact p.Prime]
    {B : Type*} [CommRing B] (P : PRing p B) (n m : ℕ) : P.b n * P.b m ≤ P.b (n + m) := by
  exact Ideal.mul_le.mpr fun s hs t ht => P.mul_mem n m s hs t ht

private lemma PRing.pow_b_one_le {p : ℕ} [Fact p.Prime]
    {B : Type*} [CommRing B] (P : PRing p B) {n : ℕ} (hn : 1 ≤ n) :
    P.b 1 ^ n ≤ P.b n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [pow_succ]
    exact (Ideal.mul_mono ih le_rfl).trans (by simpa [Nat.add_comm] using P.mul_le n 1)

private lemma PRing.natCast_pow_mem {p : ℕ} [Fact p.Prime]
    {B : Type*} [CommRing B] (P : PRing p B) {n : ℕ} (hn : 1 ≤ n) :
    (p : B) ^ n ∈ P.b n := by
  apply P.pow_b_one_le hn
  exact Ideal.pow_mem_pow P.natCast_p_mem _

private lemma PRing.pow_mem_of_mem_one {p : ℕ} [Fact p.Prime]
    {B : Type*} [CommRing B] (P : PRing p B) {x : B} (hx : x ∈ P.b 1) (k : ℕ) :
    x ^ p ^ k ∈ P.b (k + 1) := by
  apply P.pow_b_one_le (Nat.succ_pos _)
  exact Ideal.pow_le_pow_right (by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have hp : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
      have hpk : k + 1 ≤ p ^ k := by simpa using ih
      nlinarith [Nat.zero_le (p ^ k)]) (Ideal.pow_mem_pow hx (p ^ k))

private lemma ker_wittMap_le_ker_ghostQuot {p : ℕ} [Fact p.Prime]
    {B : Type*} [CommRing B] (P : PRing p B) (n : ℕ) :
    RingHom.ker (WittVector.map (Ideal.Quotient.mk (P.b 1))) ≤
      RingHom.ker ((Ideal.Quotient.mk (P.b (n + 1))).comp
        (WittVector.ghostComponent (p := p) n)) := by
  intro x
  simp only [RingHom.mem_ker, WittVector.map_eq_zero_iff, RingHom.comp_apply]
  intro hx
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [WittVector.ghostComponent_apply, wittPolynomial,
    MvPolynomial.aeval_sum]
  apply Submodule.sum_mem
  intro i hi
  simp only [Finset.mem_range] at hi
  have hxi : x.coeff i ∈ P.b 1 := Ideal.Quotient.eq_zero_iff_mem.mp (hx i)
  have hpow : x.coeff i ^ p ^ (n - i) ∈ P.b (n - i + 1) := P.pow_mem_of_mem_one hxi _
  obtain rfl | hi0 := i
  · simpa [MvPolynomial.aeval_monomial, map_pow] using hpow
  · have hp : (p : B) ^ (hi0 + 1) ∈ P.b (hi0 + 1) :=
      P.natCast_pow_mem (Nat.succ_pos _)
    have hmul := P.mul_mem (hi0 + 1) (n - (hi0 + 1) + 1) _ hp _ hpow
    have heq : hi0 + 1 + (n - (hi0 + 1) + 1) = n + 1 := by omega
    simpa [MvPolynomial.aeval_monomial, map_pow, heq] using hmul

private noncomputable def ghostComponentModFiltration {p : ℕ} [Fact p.Prime]
    {B : Type*} [CommRing B] (P : PRing p B) (n : ℕ) :
    WittVector p (B ⧸ P.b 1) →+* B ⧸ P.b (n + 1) :=
  RingHom.liftOfSurjective (WittVector.map (Ideal.Quotient.mk (P.b 1)))
    (WittVector.map_surjective _ Ideal.Quotient.mk_surjective)
    ⟨(Ideal.Quotient.mk (P.b (n + 1))).comp (WittVector.ghostComponent n),
      ker_wittMap_le_ker_ghostQuot P n⟩

@[simp] private lemma ghostComponentModFiltration_map_mk {p : ℕ} [Fact p.Prime]
    {B : Type*} [CommRing B] (P : PRing p B) (n : ℕ) (x : WittVector p B) :
    ghostComponentModFiltration P n (WittVector.map (Ideal.Quotient.mk (P.b 1)) x) =
      Ideal.Quotient.mk (P.b (n + 1)) (WittVector.ghostComponent n x) := by
  exact RingHom.liftOfSurjective_comp_apply ..

private lemma ghostComponentModFiltration_zero {p : ℕ} [Fact p.Prime]
    {B : Type*} [CommRing B] (P : PRing p B)
    (x : WittVector p (B ⧸ P.b 1)) :
    ghostComponentModFiltration P 0 x = x.coeff 0 := by
  obtain ⟨y, rfl⟩ := WittVector.map_surjective _ Ideal.Quotient.mk_surjective x
  rw [ghostComponentModFiltration_map_mk]
  simp [WittVector.ghostComponent_apply, wittPolynomial]

end BrinonConrad_4_2_3
end BrinonConrad_Prop_4_2_3.PAdicHodge.Section04

namespace BrinonConrad_Prop_4_2_3.PAdicHodge.Section04
open scoped BigOperators Pointwise
open Ideal Quotient

section BrinonConrad_4_2_3

private noncomputable def finiteWittLift {p : ℕ} [Fact p.Prime]
    (A : Type*) [CommRing A] [CharP A p] [PerfectRing A p]
    {B : Type*} [CommRing B] (P : PRing p B) (ψ : A →+* B ⧸ P.b 1) (n : ℕ) :
    WittVector p A →+* B ⧸ P.b (n + 1) :=
  (ghostComponentModFiltration P n).comp
    ((WittVector.map ψ).comp
      (WittVector.map ((_root_.frobeniusEquiv A p).symm ^ n : A →+* A)))

private lemma finiteWittLift_zero {p : ℕ} [Fact p.Prime]
    (A : Type*) [CommRing A] [CharP A p] [PerfectRing A p]
    {B : Type*} [CommRing B] (P : PRing p B) (ψ : A →+* B ⧸ P.b 1) :
    finiteWittLift A P ψ 0 = ψ.comp WittVector.constantCoeff := by
  ext x
  simp only [finiteWittLift, RingHom.comp_apply, pow_zero, RingHom.coe_one,
    WittVector.map_id, id_eq]
  rw [ghostComponentModFiltration_zero]
  simp

private lemma ghostComponentModFiltration_teichmuller {p : ℕ} [Fact p.Prime]
    {B : Type*} [CommRing B] (P : PRing p B) (n : ℕ) (a : B ⧸ P.b 1) (y : B)
    (hy : Ideal.Quotient.mk (P.b 1) y = a) :
    ghostComponentModFiltration P n (WittVector.teichmuller p a) =
      Ideal.Quotient.mk (P.b (n + 1)) (y ^ p ^ n) := by
  rw [← hy, ← WittVector.map_teichmuller, ghostComponentModFiltration_map_mk]
  simp [WittVector.ghostComponent_teichmuller]

private lemma finiteWittLift_teichmuller {p : ℕ} [Fact p.Prime]
    (A : Type*) [CommRing A] [CharP A p] [PerfectRing A p]
    {B : Type*} [CommRing B] (P : PRing p B) (ψ : A →+* B ⧸ P.b 1)
    (n : ℕ) (a : A) (y : B)
    (hy : Ideal.Quotient.mk (P.b 1) y =
      ψ (((_root_.frobeniusEquiv A p).symm ^ n : A →+* A) a)) :
    finiteWittLift A P ψ n (WittVector.teichmuller p a) =
      Ideal.Quotient.mk (P.b (n + 1)) (y ^ p ^ n) := by
  simp only [finiteWittLift, RingHom.comp_apply, WittVector.map_teichmuller]
  exact ghostComponentModFiltration_teichmuller P n _ y hy

private lemma PRing.pow_pow_sModEq {p : ℕ} [Fact p.Prime]
    {B : Type*} [CommRing B] (P : PRing p B) {x y : B}
    (h : x - y ∈ P.b 1) (n : ℕ) : x ^ p ^ n - y ^ p ^ n ∈ P.b (n + 1) := by
  have hs : x ≡ y [SMOD P.b 1] := by simpa [SModEq.sub_mem]
  have ht := SModEq.pow_pow_add_one P.natCast_p_mem hs n
  exact P.pow_b_one_le (Nat.succ_pos _) (by simpa [SModEq.sub_mem] using ht)

private lemma finiteWittLift_compatible {p : ℕ} [Fact p.Prime]
    (A : Type*) [CommRing A] [CharP A p] [PerfectRing A p]
    {B : Type*} [CommRing B] (P : PRing p B) (ψ : A →+* B ⧸ P.b 1) (n : ℕ) :
    (Ideal.Quotient.factor (P.antitone (n + 1))).comp (finiteWittLift A P ψ (n + 1)) =
      finiteWittLift A P ψ n := by
  apply WittVector.eq_of_apply_teichmuller_eq
  · use n + 1
    change Ideal.Quotient.mk (P.b (n + 1)) ((p : B) ^ (n + 1)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact P.natCast_pow_mem (Nat.succ_pos _)
  · intro a
    let u : A := ((_root_.frobeniusEquiv A p).symm ^ (n + 1) : A →+* A) a
    let v : A := ((_root_.frobeniusEquiv A p).symm ^ n : A →+* A) a
    let yu : B := (ψ u).out
    let yv : B := (ψ v).out
    have hu : Ideal.Quotient.mk (P.b 1) yu = ψ u := Ideal.Quotient.mk_out _
    have hv : Ideal.Quotient.mk (P.b 1) yv = ψ v := Ideal.Quotient.mk_out _
    rw [RingHom.comp_apply, finiteWittLift_teichmuller A P ψ (n + 1) a yu hu,
      finiteWittLift_teichmuller A P ψ n a yv hv, Ideal.Quotient.factor_mk]
    apply sub_eq_zero.mp
    rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    rw [pow_succ, pow_mul]
    convert PRing.pow_pow_sModEq P (x := yu ^ p) (y := yv) ?_ n using 1 <;> ring_nf
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, map_pow, hu, hv]
    rw [← map_pow]
    rw [show u ^ p = v by
      dsimp [u, v]
      change (((_root_.frobeniusEquiv A p).symm ^ n : A →+* A)
        ((_root_.frobeniusEquiv A p).symm a)) ^ p =
        ((_root_.frobeniusEquiv A p).symm ^ n : A →+* A) a
      rw [← map_pow, _root_.frobeniusEquiv_symm_pow_p]
      , sub_self]

end BrinonConrad_4_2_3
end BrinonConrad_Prop_4_2_3.PAdicHodge.Section04

namespace BrinonConrad_Prop_4_2_3.PAdicHodge.Section04
open scoped BigOperators Pointwise
open Ideal Quotient

section BrinonConrad_4_2_3

private noncomputable def finiteWittApprox {p : ℕ} [Fact p.Prime]
    (A : Type*) [CommRing A] [CharP A p] [PerfectRing A p]
    {B : Type*} [CommRing B] (P : PRing p B) (ψ : A →+* B ⧸ P.b 1)
    (n : ℕ) (x : WittVector p A) : B := (finiteWittLift A P ψ n x).out

private lemma finiteWittApprox_cauchy {p : ℕ} [Fact p.Prime]
    (A : Type*) [CommRing A] [CharP A p] [PerfectRing A p]
    {B : Type*} [CommRing B] (P : PRing p B) (ψ : A →+* B ⧸ P.b 1)
    (n : ℕ) (x : WittVector p A) :
    finiteWittApprox A P ψ (n + 1) x - finiteWittApprox A P ψ n x ∈ P.b n := by
  apply P.antitone n
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub]
  have h := DFunLike.congr_fun (finiteWittLift_compatible A P ψ n) x
  rw [sub_eq_zero]
  change Ideal.Quotient.mk (P.b (n + 1)) ((finiteWittLift A P ψ (n + 1) x).out) =
    Ideal.Quotient.mk (P.b (n + 1)) ((finiteWittLift A P ψ n x).out)
  rw [Ideal.Quotient.mk_out]
  rw [← h]
  exact (Ideal.Quotient.factor_mk (P.antitone (n + 1))
    ((finiteWittLift A P ψ (n + 1) x).out)).symm.trans (by simp)

private lemma finiteWittApprox_zero {p : ℕ} [Fact p.Prime]
    (A : Type*) [CommRing A] [CharP A p] [PerfectRing A p]
    {B : Type*} [CommRing B] (P : PRing p B) (ψ : A →+* B ⧸ P.b 1) (n : ℕ) :
    finiteWittApprox A P ψ n 0 ∈ P.b n := by
  apply P.antitone n
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simp [finiteWittApprox]

private lemma finiteWittApprox_one {p : ℕ} [Fact p.Prime]
    (A : Type*) [CommRing A] [CharP A p] [PerfectRing A p]
    {B : Type*} [CommRing B] (P : PRing p B) (ψ : A →+* B ⧸ P.b 1) (n : ℕ) :
    finiteWittApprox A P ψ n 1 - 1 ∈ P.b n := by
  apply P.antitone n
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simp [finiteWittApprox]

private lemma finiteWittApprox_add {p : ℕ} [Fact p.Prime]
    (A : Type*) [CommRing A] [CharP A p] [PerfectRing A p]
    {B : Type*} [CommRing B] (P : PRing p B) (ψ : A →+* B ⧸ P.b 1)
    (n : ℕ) (x y : WittVector p A) :
    finiteWittApprox A P ψ n (x + y) -
      (finiteWittApprox A P ψ n x + finiteWittApprox A P ψ n y) ∈ P.b n := by
  apply P.antitone n
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simp [finiteWittApprox]

private lemma finiteWittApprox_mul {p : ℕ} [Fact p.Prime]
    (A : Type*) [CommRing A] [CharP A p] [PerfectRing A p]
    {B : Type*} [CommRing B] (P : PRing p B) (ψ : A →+* B ⧸ P.b 1)
    (n : ℕ) (x y : WittVector p A) :
    finiteWittApprox A P ψ n (x * y) -
      finiteWittApprox A P ψ n x * finiteWittApprox A P ψ n y ∈ P.b n := by
  apply P.antitone n
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simp [finiteWittApprox]

private noncomputable def wittLift {p : ℕ} [Fact p.Prime]
    (A : Type*) [CommRing A] [CharP A p] [PerfectRing A p]
    {B : Type*} [CommRing B] (P : PRing p B) (ψ : A →+* B ⧸ P.b 1) :
    WittVector p A →+* B :=
  constructStrictLift P (finiteWittApprox A P ψ)
    (finiteWittApprox_cauchy A P ψ) (finiteWittApprox_zero A P ψ)
    (finiteWittApprox_one A P ψ) (finiteWittApprox_add A P ψ)
    (finiteWittApprox_mul A P ψ)

private lemma wittLift_mod {p : ℕ} [Fact p.Prime]
    (A : Type*) [CommRing A] [CharP A p] [PerfectRing A p]
    {B : Type*} [CommRing B] (P : PRing p B) (ψ : A →+* B ⧸ P.b 1) :
    (Ideal.Quotient.mk (P.b 1)).comp (wittLift A P ψ) =
      ψ.comp WittVector.constantCoeff := by
  ext x
  have h := constructStrictLift_spec P (finiteWittApprox A P ψ)
    (finiteWittApprox_cauchy A P ψ) (finiteWittApprox_zero A P ψ)
    (finiteWittApprox_one A P ψ) (finiteWittApprox_add A P ψ)
    (finiteWittApprox_mul A P ψ) x 1
  change Ideal.Quotient.mk (P.b 1) (wittLift A P ψ x) = ψ (x.coeff 0)
  rw [← sub_eq_zero]
  have hzero : Ideal.Quotient.mk (P.b 1)
      (wittLift A P ψ x - finiteWittApprox A P ψ 1 x) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr h
  rw [map_sub] at hzero
  rw [sub_eq_zero] at hzero
  rw [hzero]
  change Ideal.Quotient.mk (P.b 1) (finiteWittApprox A P ψ 1 x) - ψ (x.coeff 0) = 0
  have hc := DFunLike.congr_fun (finiteWittLift_compatible A P ψ 0) x
  have hout : Ideal.Quotient.mk (P.b 1) (finiteWittApprox A P ψ 1 x) =
      finiteWittLift A P ψ 0 x := by
    change Ideal.Quotient.mk (P.b 1) ((finiteWittLift A P ψ 1 x).out) = _
    rw [← hc]
    change Ideal.Quotient.mk (P.b 1) ((finiteWittLift A P ψ 1 x).out) =
      Ideal.Quotient.factor (P.antitone 1) (finiteWittLift A P ψ 1 x)
    exact (Ideal.Quotient.factor_mk (P.antitone 1)
      ((finiteWittLift A P ψ 1 x).out)).symm.trans
        (congrArg (Ideal.Quotient.factor (P.antitone 1))
          (Ideal.Quotient.mk_out (finiteWittLift A P ψ 1 x)))
  rw [hout, DFunLike.congr_fun (finiteWittLift_zero A P ψ) x]
  simp

private lemma wittMap_ext_of_mod {p : ℕ} [Fact p.Prime]
    (A : Type*) [CommRing A] [CharP A p] [PerfectRing A p]
    {B : Type*} [CommRing B] (P : PRing p B)
    (f g : WittVector p A →+* B)
    (h : (Ideal.Quotient.mk (P.b 1)).comp f =
      (Ideal.Quotient.mk (P.b 1)).comp g) : f = g := by
  ext x
  apply sub_eq_zero.mp
  apply eq_zero_of_mem_all P
  intro n
  obtain rfl | n := n
  · apply P.antitone 0
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [map_sub, sub_eq_zero]
      exact DFunLike.congr_fun h x)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub, sub_eq_zero]
  change ((Ideal.Quotient.mk (P.b (n + 1))).comp f) x =
    ((Ideal.Quotient.mk (P.b (n + 1))).comp g) x
  apply DFunLike.congr_fun
  apply WittVector.eq_of_apply_teichmuller_eq
  · use n + 1
    change Ideal.Quotient.mk (P.b (n + 1)) ((p : B) ^ (n + 1)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact P.natCast_pow_mem (Nat.succ_pos _)
  · intro a
    let r : A := ((_root_.frobeniusEquiv A p).symm ^ n : A →+* A) a
    have hra : r ^ p ^ n = a := by
      exact _root_.iterate_frobeniusEquiv_symm_pow_p_pow A p a n
    have ht : WittVector.teichmuller p a =
        WittVector.teichmuller p r ^ p ^ n := by
      rw [← map_pow, hra]
    have hr : f (WittVector.teichmuller p r) -
        g (WittVector.teichmuller p r) ∈ P.b 1 :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by
        rw [map_sub, sub_eq_zero]
        exact DFunLike.congr_fun h (WittVector.teichmuller p r))
    simp only [RingHom.comp_apply]
    rw [ht]
    simp only [map_pow]
    exact sub_eq_zero.mp (Ideal.Quotient.eq_zero_iff_mem.mpr
      (P.pow_pow_sModEq hr n))

end BrinonConrad_4_2_3
end BrinonConrad_Prop_4_2_3.PAdicHodge.Section04

namespace BrinonConrad_Prop_4_2_3.PAdicHodge.Section04
open scoped BigOperators Pointwise
open Ideal Quotient
section BrinonConrad_4_2_3

private noncomputable def factorConstantCoeff {p : ℕ} [Fact p.Prime]
    (A : Type*) [CommRing A] [CharP A p] [PerfectRing A p]
    {C : Type*} [CommRing C] [CharP C p] (χ : WittVector p A →+* C) : A →+* C :=
  RingHom.liftOfSurjective WittVector.constantCoeff
    (WittVector.constantCoeff_surjective p)
    ⟨χ, by
      rw [WittVector.ker_constantCoeff, Ideal.span_le]
      intro z hz
      simp only [Set.mem_singleton_iff] at hz
      subst z
      simp [RingHom.mem_ker, CharP.cast_eq_zero C p]⟩

private lemma factorConstantCoeff_comp {p : ℕ} [Fact p.Prime]
    (A : Type*) [CommRing A] [CharP A p] [PerfectRing A p]
    {C : Type*} [CommRing C] [CharP C p] (χ : WittVector p A →+* C) :
    (factorConstantCoeff A χ).comp WittVector.constantCoeff = χ := by
  exact RingHom.liftOfSurjective_comp _ _ _

/-- [prop:4.2.3] For a perfect `F_p`-algebra `A` and a `p`-ring `B`, the natural
reduction map `Hom(W(A), B) → Hom(A, B/𝔟₁)` is bijective. -/
theorem prop_4_2_3 (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [CharP A p]
    (hA : Function.Bijective (fun x : A => x ^ p))
    (B : Type*) [CommRing B] (P : PRing p B) :
    Function.Bijective
      (fun φ : WittVector p A →+* B =>
        (Ideal.Quotient.mk (P.b 1)).comp φ) := by
  letI : PerfectRing A p := ⟨hA⟩
  constructor
  · intro f g h
    exact wittMap_ext_of_mod A P f g h
  · intro χ
    letI : CharP (B ⧸ P.b 1) p := P.charP_quot
    let ψ : A →+* B ⧸ P.b 1 := factorConstantCoeff A χ
    refine ⟨wittLift A P ψ, ?_⟩
    change (Ideal.Quotient.mk (P.b 1)).comp (wittLift A P ψ) = χ
    rw [wittLift_mod, factorConstantCoeff_comp]

end BrinonConrad_4_2_3
end BrinonConrad_Prop_4_2_3.PAdicHodge.Section04

namespace BrinonConrad_Prop_4_2_3.PAdicHodge.Section04
open scoped BigOperators Pointwise
open Ideal Quotient
section BrinonConrad_4_2_3

private noncomputable def strictWittLift {p : ℕ} [Fact p.Prime]
    (Bb : Type*) [CommRing Bb] (SP : StrictPRing p Bb) :
    WittVector p (Bb ⧸ SP.b 1) →+* Bb := by
  letI : CharP (Bb ⧸ SP.b 1) p := SP.charP_quot
  letI : PerfectRing (Bb ⧸ SP.b 1) p := ⟨SP.perfect⟩
  exact wittLift (Bb ⧸ SP.b 1) SP.toPRing (RingHom.id _)

private lemma strictWittLift_mod {p : ℕ} [Fact p.Prime]
    (Bb : Type*) [CommRing Bb] (SP : StrictPRing p Bb) :
    (Ideal.Quotient.mk (SP.b 1)).comp (strictWittLift Bb SP) =
      WittVector.constantCoeff := by
  letI : CharP (Bb ⧸ SP.b 1) p := SP.charP_quot
  letI : PerfectRing (Bb ⧸ SP.b 1) p := ⟨SP.perfect⟩
  simpa [strictWittLift] using
    wittLift_mod (Bb ⧸ SP.b 1) SP.toPRing (RingHom.id _)

private lemma mul_p_pow_injective {p : ℕ} [Fact p.Prime]
    (Bb : Type*) [CommRing Bb] (SP : StrictPRing p Bb) (n : ℕ) :
    Function.Injective (fun x : Bb => (p : Bb) ^ n * x) := by
  induction n with
  | zero => intro x y h; simpa using h
  | succ n ih =>
      intro x y h
      apply SP.p_injective
      apply ih
      simpa [pow_succ, mul_assoc] using h

private lemma strictWittLift_injective {p : ℕ} [Fact p.Prime]
    (Bb : Type*) [CommRing Bb] (SP : StrictPRing p Bb) :
    Function.Injective (strictWittLift Bb SP) := by
  letI : CharP (Bb ⧸ SP.b 1) p := SP.charP_quot
  letI : PerfectRing (Bb ⧸ SP.b 1) p := ⟨SP.perfect⟩
  intro x y hxy
  rw [← sub_eq_zero]
  apply WittVector.isAdicCompleteIdealSpanP.haus
  intro n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    WittVector.mem_span_p_pow_iff_le_coeff_eq_zero]
  intro m hm
  have hmap : strictWittLift Bb SP (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hdiv : ∀ k : ℕ,
      x - y ∈ Ideal.span {(p : WittVector p (Bb ⧸ SP.b 1)) ^ k} := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Ideal.mem_span_singleton] at ih ⊢
        obtain ⟨z, hz⟩ := ih
        rw [hz] at hmap ⊢
        simp only [map_mul, map_pow, map_natCast] at hmap
        have hz0 : strictWittLift Bb SP z = 0 := by
          apply mul_p_pow_injective Bb SP k
          simpa [mul_zero] using hmap
        have hc := DFunLike.congr_fun (strictWittLift_mod Bb SP) z
        rw [RingHom.comp_apply, hz0, map_zero] at hc
        have hzcoeff : z.coeff 0 = 0 := hc.symm
        have hzspan : z ∈ Ideal.span {(p : WittVector p (Bb ⧸ SP.b 1))} :=
          (WittVector.mem_span_p_iff_coeff_zero_eq_zero z).mpr hzcoeff
        obtain ⟨u, hu⟩ := (Ideal.mem_span_singleton.mp hzspan)
        use u
        rw [hu]
        ring
  have hmem := hdiv n
  rw [WittVector.mem_span_p_pow_iff_le_coeff_eq_zero] at hmem
  exact hmem m hm

private lemma strict_b_one {p : ℕ} [Fact p.Prime]
    (Bb : Type*) [CommRing Bb] (SP : StrictPRing p Bb) :
    SP.b 1 = Ideal.span {(p : Bb)} := by simpa using SP.b_eq_pow 1 (by omega)

private lemma strict_digit_error {p : ℕ} [Fact p.Prime]
    (Bb : Type*) [CommRing Bb] (SP : StrictPRing p Bb) (b : Bb) :
    b - strictWittLift Bb SP
      (WittVector.teichmuller p (Ideal.Quotient.mk (SP.b 1) b)) ∈
        Ideal.span {(p : Bb)} := by
  rw [← strict_b_one Bb SP, ← Ideal.Quotient.eq_zero_iff_mem, map_sub]
  have hc := DFunLike.congr_fun (strictWittLift_mod Bb SP)
    (WittVector.teichmuller p (Ideal.Quotient.mk (SP.b 1) b))
  rw [RingHom.comp_apply] at hc
  rw [hc]
  simp

private noncomputable def strictDigitQuotient {p : ℕ} [Fact p.Prime]
    (Bb : Type*) [CommRing Bb] (SP : StrictPRing p Bb) (b : Bb) : Bb :=
  Classical.choose (Ideal.mem_span_singleton.mp (strict_digit_error Bb SP b))

private lemma strictDigitQuotient_spec {p : ℕ} [Fact p.Prime]
    (Bb : Type*) [CommRing Bb] (SP : StrictPRing p Bb) (b : Bb) :
    b - strictWittLift Bb SP
      (WittVector.teichmuller p (Ideal.Quotient.mk (SP.b 1) b)) =
      (p : Bb) * strictDigitQuotient Bb SP b := by
  exact Classical.choose_spec
    (Ideal.mem_span_singleton.mp (strict_digit_error Bb SP b))

private noncomputable def strictApproxPair {p : ℕ} [Fact p.Prime]
    (Bb : Type*) [CommRing Bb] (SP : StrictPRing p Bb) (y : Bb) :
    ℕ → WittVector p (Bb ⧸ SP.b 1) × Bb
  | 0 => (0, y)
  | n + 1 =>
      let q := strictApproxPair Bb SP y n
      (q.1 + (p : WittVector p (Bb ⧸ SP.b 1)) ^ n *
          WittVector.teichmuller p (Ideal.Quotient.mk (SP.b 1) q.2),
        strictDigitQuotient Bb SP q.2)

private lemma strictApproxPair_spec {p : ℕ} [Fact p.Prime]
    (Bb : Type*) [CommRing Bb] (SP : StrictPRing p Bb) (y : Bb) (n : ℕ) :
    y - strictWittLift Bb SP (strictApproxPair Bb SP y n).1 =
      (p : Bb) ^ n * (strictApproxPair Bb SP y n).2 := by
  induction n with
  | zero => simp [strictApproxPair]
  | succ n ih =>
      rw [strictApproxPair, map_add, map_mul, map_pow, map_natCast, sub_add_eq_sub_sub,
        ih, ← mul_sub]
      rw [strictDigitQuotient_spec]
      ring

private lemma strictApproxPair_cauchy {p : ℕ} [Fact p.Prime]
    (Bb : Type*) [CommRing Bb] (SP : StrictPRing p Bb) (y : Bb) (n : ℕ) :
    (strictApproxPair Bb SP y n).1 ≡ (strictApproxPair Bb SP y (n + 1)).1
      [SMOD (Ideal.span {(p : WittVector p (Bb ⧸ SP.b 1))} ^ n •
        (⊤ : Submodule (WittVector p (Bb ⧸ SP.b 1))
          (WittVector p (Bb ⧸ SP.b 1))))] := by
  rw [SModEq.sub_mem, strictApproxPair, Ideal.span_singleton_pow, smul_eq_mul,
    Ideal.mul_top, Ideal.mem_span_singleton]
  use -WittVector.teichmuller p
    (Ideal.Quotient.mk (SP.b 1) (strictApproxPair Bb SP y n).2)
  ring


private noncomputable def strictWittPreimage {p : ℕ} [Fact p.Prime]
    (Bb : Type*) [CommRing Bb] (SP : StrictPRing p Bb) (y : Bb) :
    WittVector p (Bb ⧸ SP.b 1) := by
  letI : CharP (Bb ⧸ SP.b 1) p := SP.charP_quot
  letI : PerfectRing (Bb ⧸ SP.b 1) p := ⟨SP.perfect⟩
  exact Classical.choose (WittVector.isAdicCompleteIdealSpanP.prec
    (f := fun n => (strictApproxPair Bb SP y n).1)
    (fun {m n} h => by
      induction n, h using Nat.le_induction with
      | base => rfl
      | succ n hmn ih =>
          exact ih.trans (SModEq.mono
            (by
              rw [smul_eq_mul, smul_eq_mul, Ideal.mul_top, Ideal.mul_top]
              exact Ideal.pow_le_pow_right hmn)
            (strictApproxPair_cauchy Bb SP y n))))

private lemma strictWittPreimage_spec {p : ℕ} [Fact p.Prime]
    (Bb : Type*) [CommRing Bb] (SP : StrictPRing p Bb) (y : Bb) (n : ℕ) :
    (strictApproxPair Bb SP y n).1 ≡ strictWittPreimage Bb SP y
      [SMOD (Ideal.span {(p : WittVector p (Bb ⧸ SP.b 1))} ^ n •
        (⊤ : Submodule (WittVector p (Bb ⧸ SP.b 1))
          (WittVector p (Bb ⧸ SP.b 1))))] := by
  letI : CharP (Bb ⧸ SP.b 1) p := SP.charP_quot
  letI : PerfectRing (Bb ⧸ SP.b 1) p := ⟨SP.perfect⟩
  exact Classical.choose_spec (WittVector.isAdicCompleteIdealSpanP.prec
    (f := fun n => (strictApproxPair Bb SP y n).1)
    (fun {m n} h => by
      induction n, h using Nat.le_induction with
      | base => rfl
      | succ n hmn ih =>
          exact ih.trans (SModEq.mono
            (by
              rw [smul_eq_mul, smul_eq_mul, Ideal.mul_top, Ideal.mul_top]
              exact Ideal.pow_le_pow_right hmn)
            (strictApproxPair_cauchy Bb SP y n)))) n

private lemma strictWittLift_surjective {p : ℕ} [Fact p.Prime]
    (Bb : Type*) [CommRing Bb] (SP : StrictPRing p Bb) :
    Function.Surjective (strictWittLift Bb SP) := by
  intro y
  letI : CharP (Bb ⧸ SP.b 1) p := SP.charP_quot
  letI : PerfectRing (Bb ⧸ SP.b 1) p := ⟨SP.perfect⟩
  refine ⟨strictWittPreimage Bb SP y, ?_⟩
  rw [← sub_eq_zero]
  apply eq_zero_of_mem_all SP.toPRing
  intro n
  obtain rfl | n := n
  · apply SP.antitone 0
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
    have hc := DFunLike.congr_fun (strictWittLift_mod Bb SP)
      (strictWittPreimage Bb SP y)
    rw [RingHom.comp_apply] at hc
    rw [hc]
    have hs := strictWittPreimage_spec Bb SP y 1
    rw [SModEq.sub_mem, pow_one, smul_eq_mul, Ideal.mul_top,
      WittVector.mem_span_p_iff_coeff_zero_eq_zero] at hs
    have heq : (strictApproxPair Bb SP y 1).1.coeff 0 =
        (strictWittPreimage Bb SP y).coeff 0 := by
      exact (WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero.mpr
        (fun i hi => by
          interval_cases i
          exact hs)) 0 (Nat.zero_lt_one)
    change (strictWittPreimage Bb SP y).coeff 0 -
      Ideal.Quotient.mk (SP.b 1) y = 0
    rw [← heq]
    simp [strictApproxPair]
  rw [SP.b_eq_pow (n + 1) (Nat.succ_pos _), Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  have hs := strictWittPreimage_spec Bb SP y (n + 1)
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hs
  obtain ⟨d, hd⟩ := hs
  have he := strictApproxPair_spec Bb SP y (n + 1)
  use -(strictWittLift Bb SP d + (strictApproxPair Bb SP y (n + 1)).2)
  have hdmap := congrArg (strictWittLift Bb SP) hd
  simp only [map_sub, map_mul, map_pow, map_natCast] at hdmap
  linear_combination -(he + hdmap)

end BrinonConrad_4_2_3
end BrinonConrad_Prop_4_2_3.PAdicHodge.Section04

namespace BrinonConrad_Prop_4_2_3.PAdicHodge.Section04
open scoped BigOperators Pointwise
open Ideal Quotient
section BrinonConrad_4_2_3

private noncomputable def strictWittEquiv {p : ℕ} [Fact p.Prime]
    (Bb : Type*) [CommRing Bb] (SP : StrictPRing p Bb) :
    WittVector p (Bb ⧸ SP.b 1) ≃+* Bb :=
  RingEquiv.ofBijective (strictWittLift Bb SP)
    ⟨strictWittLift_injective Bb SP, strictWittLift_surjective Bb SP⟩

private noncomputable def pullbackStrictHom {p : ℕ} [Fact p.Prime]
    (Bb : Type*) [CommRing Bb] (SP : StrictPRing p Bb)
    {C : Type*} [CommRing C] : (Bb →+* C) → (WittVector p (Bb ⧸ SP.b 1) →+* C) :=
  fun f => f.comp (strictWittEquiv Bb SP).toRingHom

private lemma pullbackStrictHom_bijective {p : ℕ} [Fact p.Prime]
    (Bb : Type*) [CommRing Bb] (SP : StrictPRing p Bb)
    {C : Type*} [CommRing C] : Function.Bijective (pullbackStrictHom Bb SP (C := C)) := by
  let e := strictWittEquiv Bb SP
  refine ⟨?_, ?_⟩
  · intro f g h
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    exact DFunLike.congr_fun h y
  · intro f
    refine ⟨f.comp e.symm.toRingHom, ?_⟩
    ext x
    simp [pullbackStrictHom, e]

/-- [prop:4.2.3'] General strict `p`-ring form. -/
theorem prop_4_2_3' (p : ℕ) [Fact p.Prime]
    (Bb : Type*) [CommRing Bb] (SP : StrictPRing p Bb)
    (B : Type*) [CommRing B] (P : PRing p B) :
    Function.Bijective
      (fun φ : Bb →+* B => (Ideal.Quotient.mk (P.b 1)).comp φ) := by
  letI : CharP (Bb ⧸ SP.b 1) p := SP.charP_quot
  letI : PerfectRing (Bb ⧸ SP.b 1) p := ⟨SP.perfect⟩
  let preB := pullbackStrictHom Bb SP (C := B)
  let preQ := pullbackStrictHom Bb SP (C := B ⧸ P.b 1)
  have hpreB : Function.Bijective preB := pullbackStrictHom_bijective Bb SP
  have hpreQ : Function.Bijective preQ := pullbackStrictHom_bijective Bb SP
  have hw := prop_4_2_3 p (Bb ⧸ SP.b 1) SP.perfect B P
  have hcomm : preQ ∘ (fun φ : Bb →+* B => (Ideal.Quotient.mk (P.b 1)).comp φ) =
      (fun φ : WittVector p (Bb ⧸ SP.b 1) →+* B =>
        (Ideal.Quotient.mk (P.b 1)).comp φ) ∘ preB := by
    funext φ
    ext x
    rfl
  have hcomp : Function.Bijective
      (preQ ∘ (fun φ : Bb →+* B => (Ideal.Quotient.mk (P.b 1)).comp φ)) := by
    rw [hcomm]
    exact hw.comp hpreB
  constructor
  · intro f g h
    apply hcomp.injective
    exact congrArg preQ h
  · intro q
    obtain ⟨f, hf⟩ := hcomp.surjective (preQ q)
    refine ⟨f, ?_⟩
    apply hpreQ.injective
    exact hf

end BrinonConrad_4_2_3
end BrinonConrad_Prop_4_2_3.PAdicHodge.Section04
