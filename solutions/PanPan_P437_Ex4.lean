/-
NT-0372, Pan & Pan, Foundations of Analytic Number Theory, P437.Ex4.
Reference proof for PR 818 (head 82dd6708c643dad7a024a75f9cc0e6e72a7de085).
-/
import Mathlib

namespace PanPan_P437_Ex4

namespace PanPan.FoundationsAnalyticNT

open Filter
open scoped Topology

noncomputable def Acircle (x : ℝ) : ℝ :=
  (Nat.card {p : ℤ × ℤ // (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} : ℝ)

noncomputable def Rcircle (x : ℝ) : ℝ := Acircle x - Real.pi * x

private theorem square_iff_interval (x : ℝ) (hx : 0 ≤ x) (v : ℤ) :
    (v : ℝ) ^ 2 ≤ x ↔ v ∈ Finset.Icc (-⌊Real.sqrt x⌋) ⌊Real.sqrt x⌋ := by
  rw [Finset.mem_Icc]
  constructor
  · intro hv
    have habs : |(v : ℝ)| ≤ Real.sqrt x := by
      have h := (sq_le_sq (a := (v : ℝ)) (b := Real.sqrt x)).mp
        (by simpa only [Real.sq_sqrt hx] using hv)
      simpa [abs_of_nonneg (Real.sqrt_nonneg x)] using h
    refine ⟨?_, ?_⟩
    · have hneg : (-(v : ℝ)) ≤ Real.sqrt x := by
        calc
          -(v : ℝ) ≤ |(v : ℝ)| := neg_le_abs _
          _ ≤ Real.sqrt x := habs
      have hfloor : -v ≤ ⌊Real.sqrt x⌋ := Int.le_floor.mpr (by simpa using hneg)
      omega
    · exact Int.le_floor.mpr ((le_abs_self (v : ℝ)).trans habs)
  · rintro ⟨hl, hu⟩
    have hupper : (v : ℝ) ≤ Real.sqrt x := Int.le_floor.mp hu
    have hlower : (-(v : ℝ)) ≤ Real.sqrt x := by
      have : -v ≤ ⌊Real.sqrt x⌋ := by omega
      simpa using (Int.le_floor.mp this)
    have habs : |(v : ℝ)| ≤ Real.sqrt x := abs_le.mpr ⟨by linarith, hupper⟩
    rw [← Real.sq_sqrt hx, sq_le_sq]
    simpa [abs_of_nonneg (Real.sqrt_nonneg x)] using habs

private theorem card_vertical (x : ℝ) (hx : 0 ≤ x) :
    Nat.card {v : ℤ // (v : ℝ) ^ 2 ≤ x} = (2 * ⌊Real.sqrt x⌋ + 1).toNat := by
  let e : {v : ℤ // (v : ℝ) ^ 2 ≤ x} ≃
      {v : ℤ // v ∈ Finset.Icc (-⌊Real.sqrt x⌋) ⌊Real.sqrt x⌋} :=
    Equiv.subtypeEquivRight (square_iff_interval x hx)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_coe, Int.card_Icc]
  congr 2
  omega

private def circleSigma (x : ℝ) :
    {p : ℤ × ℤ // (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} ≃
      (u : {u : ℤ // (u : ℝ) ^ 2 ≤ x}) ×
        {v : ℤ // (v : ℝ) ^ 2 ≤ x - (u.1 : ℝ) ^ 2} where
  toFun p :=
    ⟨⟨p.1.1, by
      have h : (p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2 ≤ x := p.2
      nlinarith [sq_nonneg (p.1.2 : ℝ)]⟩,
      ⟨p.1.2, by nlinarith [p.2]⟩⟩
  invFun q := ⟨(q.1.1, q.2.1), by nlinarith [q.2.2]⟩
  left_inv p := by cases p with | mk p hp => cases p; rfl
  right_inv q := by cases q with | mk u v => cases u; cases v; rfl

private theorem card_circle_sigma (x : ℝ) (hx : 0 ≤ x) :
    Nat.card {p : ℤ × ℤ // (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} =
      ∑ u ∈ Finset.Icc (-⌊Real.sqrt x⌋) ⌊Real.sqrt x⌋,
        (2 * ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋ + 1).toNat := by
  let e : {u : ℤ // (u : ℝ) ^ 2 ≤ x} ≃
      {u : ℤ // u ∈ Finset.Icc (-⌊Real.sqrt x⌋) ⌊Real.sqrt x⌋} :=
    Equiv.subtypeEquivRight (square_iff_interval x hx)
  letI : Finite {u : ℤ // (u : ℝ) ^ 2 ≤ x} :=
    Finite.of_equiv _ e.symm
  letI : Fintype {u : ℤ // (u : ℝ) ^ 2 ≤ x} := Fintype.ofFinite _
  letI (u : {u : ℤ // (u : ℝ) ^ 2 ≤ x}) :
      Finite {v : ℤ // (v : ℝ) ^ 2 ≤ x - (u.1 : ℝ) ^ 2} :=
    Finite.of_equiv _
      (Equiv.subtypeEquivRight
        (square_iff_interval (x - (u.1 : ℝ) ^ 2) (sub_nonneg.mpr u.2))).symm
  calc
    _ = ∑ u : {u : ℤ // (u : ℝ) ^ 2 ≤ x},
          Nat.card {v : ℤ // (v : ℝ) ^ 2 ≤ x - (u.1 : ℝ) ^ 2} := by
      rw [Nat.card_congr (circleSigma x), Nat.card_sigma]
    _ = ∑ u : {u : ℤ // (u : ℝ) ^ 2 ≤ x},
          (2 * ⌊Real.sqrt (x - (u.1 : ℝ) ^ 2)⌋ + 1).toNat := by
      apply Finset.sum_congr rfl
      intro u _
      exact card_vertical _ (sub_nonneg.mpr u.2)
    _ = ∑ u ∈ Finset.Icc (-⌊Real.sqrt x⌋) ⌊Real.sqrt x⌋,
          (2 * ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋ + 1).toNat := by
      have h := Equiv.sum_comp e
        (fun u : {u : ℤ // u ∈ Finset.Icc (-⌊Real.sqrt x⌋) ⌊Real.sqrt x⌋} =>
          (2 * ⌊Real.sqrt (x - (u.1 : ℝ) ^ 2)⌋ + 1).toNat)
      calc
        _ = ∑ u : {u : ℤ // u ∈ Finset.Icc (-⌊Real.sqrt x⌋) ⌊Real.sqrt x⌋},
              (2 * ⌊Real.sqrt (x - (u.1 : ℝ) ^ 2)⌋ + 1).toNat := by
          simpa only [show ∀ u, (e u).1 = u.1 from fun _ => rfl] using h
        _ = _ := Finset.sum_coe_sort
          (Finset.Icc (-⌊Real.sqrt x⌋) ⌊Real.sqrt x⌋)
          (fun u : ℤ => (2 * ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋ + 1).toNat)

private theorem even_sum_Icc {M : Type*} [AddCommMonoid M] (r : ℤ) (hr : 0 ≤ r)
    (f : ℤ → M) (hf : ∀ u, f (-u) = f u) :
    ∑ u ∈ Finset.Icc (-r) r, f u = f 0 + 2 • ∑ u ∈ Finset.Icc 1 r, f u := by
  classical
  let t := Finset.Icc 1 r
  let tneg := t.image (fun u : ℤ => -u)
  have hs : Finset.Icc (-r) r = insert 0 (t ∪ tneg) := by
    ext u
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, t, tneg]
    constructor
    · rintro ⟨hl, hu⟩
      rcases lt_trichotomy u 0 with h | h | h
      · right; right; refine ⟨-u, ?_, by omega⟩; omega
      · left; exact h
      · right; left; omega
    · rintro (rfl | h | h)
      · omega
      · omega
      · obtain ⟨v, hv, rfl⟩ := h
        omega
  have h0 : 0 ∉ t ∪ tneg := by
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image,
      not_or, t, tneg]
    constructor <;> omega
  have hdis : Disjoint t tneg := by
    apply Finset.disjoint_left.mpr
    intro u hu huv
    simp only [Finset.mem_Icc, t] at hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp huv
    simp only [Finset.mem_Icc, t] at hv
    omega
  rw [hs, Finset.sum_insert h0, Finset.sum_union hdis]
  have hnegsum : ∑ u ∈ tneg, f u = ∑ u ∈ t, f u := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro u _
      exact hf u
    · intro u hu v hv h
      exact neg_injective h
  rw [hnegsum]
  simp only [t, two_smul]

private theorem card_circle_even (x : ℝ) (hx : 0 ≤ x) :
    Nat.card {p : ℤ × ℤ // (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} =
      (2 * ⌊Real.sqrt x⌋ + 1).toNat +
        2 * ∑ u ∈ Finset.Icc 1 ⌊Real.sqrt x⌋,
          (2 * ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋ + 1).toNat := by
  rw [card_circle_sigma x hx,
    even_sum_Icc ⌊Real.sqrt x⌋
      (Int.floor_nonneg.mpr (Real.sqrt_nonneg x))
      (fun u : ℤ => (2 * ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋ + 1).toNat)
      (by intro u; simp only [Int.cast_neg, Even.neg_pow, even_two])]
  simp only [Int.cast_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero]
  simp only [two_smul, two_mul]

private theorem card_circle_full (x : ℝ) (hx : 0 ≤ x) :
    let r := ⌊Real.sqrt x⌋₊
    Nat.card {p : ℤ × ℤ // (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} =
      1 + 4 * r + 4 * ∑ u ∈ Finset.Icc 1 r,
        ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋₊ := by
  dsimp only
  let r := ⌊Real.sqrt x⌋₊
  have hr : (r : ℤ) = ⌊Real.sqrt x⌋ := by
    simpa [r, ← Int.floor_toNat] using
      (Int.toNat_of_nonneg (Int.floor_nonneg.mpr (Real.sqrt_nonneg x))).symm
  rw [card_circle_even x hx, ← hr]
  have hzero : (2 * (r : ℤ) + 1).toNat = 2 * r + 1 := by omega
  rw [hzero]
  have hsum : (∑ u ∈ Finset.Icc 1 (r : ℤ),
        (2 * ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋ + 1).toNat) =
      ∑ u ∈ Finset.Icc 1 r,
        (2 * ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋₊ + 1) := by
    apply Finset.sum_bij (fun u _ => u.toNat)
    · intro u hu
      simp only [Finset.mem_Icc] at hu ⊢
      constructor <;> omega
    · intro u hu v hv huv
      have hu0 : 0 ≤ u := by exact (Finset.mem_Icc.mp hu).1.trans' (by norm_num)
      have hv0 : 0 ≤ v := by exact (Finset.mem_Icc.mp hv).1.trans' (by norm_num)
      omega
    · intro v hv
      refine ⟨(v : ℤ), ?_, ?_⟩
      · exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (Finset.mem_Icc.mp hv).1,
          by exact_mod_cast (Finset.mem_Icc.mp hv).2⟩
      · simp
    · intro u hu
      have hu0 : 0 ≤ u := by have := (Finset.mem_Icc.mp hu).1; omega
      have hsq : (u : ℝ) ^ 2 ≤ x := by
        have hur : (u : ℝ) ≤ Real.sqrt x := by
          exact (Int.le_floor.mp (by have := (Finset.mem_Icc.mp hu).2; omega))
        have hsq' := (sq_le_sq₀ (by exact_mod_cast hu0) (Real.sqrt_nonneg x)).2 hur
        rwa [Real.sq_sqrt hx] at hsq'
      have hnonneg : 0 ≤ ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋ :=
        Int.floor_nonneg.mpr (Real.sqrt_nonneg _)
      have hcast : (u.toNat : ℝ) = u := by exact_mod_cast Int.toNat_of_nonneg hu0
      rw [hcast, ← Int.floor_toNat]
      omega
  rw [hsum]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Nat.card_Icc, Nat.add_sub_cancel_right, smul_eq_mul, mul_one]
  change _ = 1 + 4 * r + 4 * ∑ u ∈ Finset.Icc 1 r,
    ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋₊
  omega

private theorem card_filter_product_rows {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (P : α → β → Prop) [DecidableRel P] :
    ((s ×ˢ t).filter (fun p => P p.1 p.2)).card =
      ∑ u ∈ s, (t.filter (P u)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

private theorem positive_row_card (x : ℝ) (hx : 0 ≤ x) (u : ℕ)
    (hu : u ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊) :
    ((Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter
      (fun v : ℕ => (u : ℝ) ^ 2 + (v : ℝ) ^ 2 ≤ x)).card =
      ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋₊ := by
  have hu' : (u : ℝ) ≤ Real.sqrt x :=
    (Nat.le_floor_iff (Real.sqrt_nonneg x)).1 (Finset.mem_Icc.mp hu).2
  have hu2 : (u : ℝ) ^ 2 ≤ x := by
    have := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ u) (Real.sqrt_nonneg x)).2 hu'
    rwa [Real.sq_sqrt hx] at this
  have hfilter : (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter
      (fun v : ℕ => (u : ℝ) ^ 2 + (v : ℝ) ^ 2 ≤ x) =
      Finset.Icc 1 ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋₊ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, hv⟩
      refine ⟨h1, Nat.le_floor ?_⟩
      have hv2 : (v : ℝ) ^ 2 ≤ x - (u : ℝ) ^ 2 := by linarith
      exact (Real.le_sqrt (by positivity) (by linarith)).2 hv2
    · rintro ⟨h1, hv⟩
      have hv' : (v : ℝ) ≤ Real.sqrt (x - (u : ℝ) ^ 2) :=
        (Nat.le_floor_iff (Real.sqrt_nonneg _)).1 hv
      have hv2 : (v : ℝ) ^ 2 ≤ x - (u : ℝ) ^ 2 := by
        have := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ v) (Real.sqrt_nonneg _)).2 hv'
        rwa [Real.sq_sqrt (by linarith : 0 ≤ x - (u : ℝ) ^ 2)] at this
      refine ⟨⟨h1, ?_⟩, by linarith⟩
      apply Nat.le_floor
      have : (v : ℝ) ^ 2 ≤ x := by linarith [sq_nonneg (u : ℝ)]
      exact (Real.le_sqrt (by positivity) hx).2 this
  rw [hfilter, Nat.card_Icc]
  omega

private theorem diagonal_floor_sum (x : ℝ) (hx : 0 ≤ x) :
    let r := ⌊Real.sqrt x⌋₊
    let n := ⌊Real.sqrt (x / 2)⌋₊
    (∑ u ∈ Finset.Icc 1 r,
      ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋₊) + n ^ 2 =
      2 * ∑ u ∈ Finset.Icc 1 n,
        ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋₊ := by
  dsimp only
  let r := ⌊Real.sqrt x⌋₊
  let n := ⌊Real.sqrt (x / 2)⌋₊
  let S := Finset.Icc 1 r
  let T := Finset.Icc 1 n
  let P : ℕ × ℕ → Prop := fun p => (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x
  let Q := (S ×ˢ S).filter P
  let L := (T ×ˢ S).filter P
  let U := (S ×ˢ T).filter P
  have hnr : n ≤ r := Nat.floor_mono (Real.sqrt_le_sqrt (by linarith : x / 2 ≤ x))
  have hTS : T ⊆ S := by
    intro u hu
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1,
      (Finset.mem_Icc.mp hu).2.trans hnr⟩
  have hnreal : (n : ℝ) ≤ Real.sqrt (x / 2) := Nat.floor_le (Real.sqrt_nonneg _)
  have hnplus : Real.sqrt (x / 2) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsmall (u v : ℕ) (hu : u ∈ T) (hv : v ∈ T) : P (u,v) := by
    have hu' : (u : ℝ) ≤ Real.sqrt (x / 2) :=
      (by exact_mod_cast (Finset.mem_Icc.mp hu).2 : (u : ℝ) ≤ n).trans hnreal
    have hv' : (v : ℝ) ≤ Real.sqrt (x / 2) :=
      (by exact_mod_cast (Finset.mem_Icc.mp hv).2 : (v : ℝ) ≤ n).trans hnreal
    have hu2 := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ u) (Real.sqrt_nonneg _)).2 hu'
    have hv2 := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ v) (Real.sqrt_nonneg _)).2 hv'
    rw [Real.sq_sqrt (by linarith : 0 ≤ x / 2)] at hu2 hv2
    dsimp [P]
    linarith
  have hcover : Q = L ∪ U := by
    ext p
    simp only [Q, L, U, Finset.mem_filter, Finset.mem_product, Finset.mem_union]
    constructor
    · rintro ⟨⟨huS, hvS⟩, hp⟩
      by_cases huT : p.1 ∈ T
      · exact Or.inl ⟨⟨huT, hvS⟩, hp⟩
      · have hvT : p.2 ∈ T := by
          by_contra hvT
          have hu : n + 1 ≤ p.1 := by
            have := (Finset.mem_Icc.mp huS).1
            have := (Finset.mem_Icc.mp huS).2
            simp only [T, Finset.mem_Icc, not_and] at huT
            omega
          have hv : n + 1 ≤ p.2 := by
            have := (Finset.mem_Icc.mp hvS).1
            simp only [T, Finset.mem_Icc, not_and] at hvT
            omega
          have hu' : Real.sqrt (x / 2) < (p.1 : ℝ) :=
            hnplus.trans_le (by exact_mod_cast hu)
          have hv' : Real.sqrt (x / 2) < (p.2 : ℝ) :=
            hnplus.trans_le (by exact_mod_cast hv)
          have hs : Real.sqrt (x / 2) ^ 2 = x / 2 := Real.sq_sqrt (by linarith)
          dsimp [P] at hp
          nlinarith [sq_nonneg ((p.1 : ℝ) - Real.sqrt (x / 2)),
            sq_nonneg ((p.2 : ℝ) - Real.sqrt (x / 2))]
        exact Or.inr ⟨⟨huS, hvT⟩, hp⟩
    · rintro (⟨⟨huT, hvS⟩, hp⟩ | ⟨⟨huS, hvT⟩, hp⟩)
      · exact ⟨⟨hTS huT, hvS⟩, hp⟩
      · exact ⟨⟨huS, hTS hvT⟩, hp⟩
  have hinter : L ∩ U = T ×ˢ T := by
    ext p
    simp only [L, U, Finset.mem_inter, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨huT, _⟩, _⟩, ⟨⟨_, hvT⟩, _⟩⟩
      exact ⟨huT, hvT⟩
    · rintro ⟨huT, hvT⟩
      exact ⟨⟨⟨huT, hTS hvT⟩, hsmall _ _ huT hvT⟩,
        ⟨⟨hTS huT, hvT⟩, hsmall _ _ huT hvT⟩⟩
  have hswap : L.card = U.card := by
    apply Finset.card_bij (fun p _ => (p.2,p.1))
    · intro p hp
      simp only [L, U, Finset.mem_filter, Finset.mem_product, P] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, by simpa only [add_comm] using hp.2⟩
    · intro p hp q hq he
      cases p; cases q; cases he; rfl
    · intro p hp
      refine ⟨(p.2,p.1), ?_, by cases p; rfl⟩
      simp only [L, U, Finset.mem_filter, Finset.mem_product, P] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, by simpa only [add_comm] using hp.2⟩
  have hQ : Q.card + n ^ 2 = 2 * L.card := by
    have h := Finset.card_union_add_card_inter L U
    rw [← hcover, hinter, Finset.card_product, Nat.card_Icc] at h
    simp only [Nat.add_sub_cancel_right] at h
    rw [← hswap] at h
    simp only [pow_two]
    omega
  have hrow (A : Finset ℕ) (hA : A ⊆ S) :
      (((A ×ˢ S).filter P).card) =
        ∑ u ∈ A, ⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋₊ := by
    change ((A ×ˢ S).filter
      (fun p => (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x)).card = _
    have hrows := card_filter_product_rows A S
      (fun u v : ℕ => (u : ℝ) ^ 2 + (v : ℝ) ^ 2 ≤ x)
    rw [hrows]
    apply Finset.sum_congr rfl
    intro u hu
    exact positive_row_card x hx u (hA hu)
  rw [hrow S (Finset.Subset.refl _)] at hQ
  rw [hrow T hTS] at hQ
  exact hQ

private theorem circle_diagonal_formula (x : ℝ) (hx : 0 ≤ x) :
    let r := ⌊Real.sqrt x⌋₊
    let n := ⌊Real.sqrt (x / 2)⌋₊
    (Nat.card {p : ℤ × ℤ // (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} : ℝ) =
      1 + 4 * r - 4 * n ^ 2 +
        8 * ∑ u ∈ Finset.Icc 1 n,
          Real.sqrt (x - (u : ℝ) ^ 2) -
        8 * ∑ u ∈ Finset.Icc 1 n,
          Int.fract (Real.sqrt (x - (u : ℝ) ^ 2)) := by
  dsimp only
  have hc := card_circle_full x hx
  have hd := diagonal_floor_sum x hx
  dsimp only at hc hd
  rw [hc]
  have hfloor : (∑ u ∈ Finset.Icc 1 ⌊Real.sqrt (x / 2)⌋₊,
        (⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋₊ : ℝ)) =
      ∑ u ∈ Finset.Icc 1 ⌊Real.sqrt (x / 2)⌋₊,
        (Real.sqrt (x - (u : ℝ) ^ 2) -
          Int.fract (Real.sqrt (x - (u : ℝ) ^ 2))) := by
    apply Finset.sum_congr rfl
    intro u hu
    have huN := (Finset.mem_Icc.mp hu).2
    have hN : (⌊Real.sqrt (x / 2)⌋₊ : ℝ) ≤ Real.sqrt (x / 2) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have huCast : (u : ℝ) ≤ (⌊Real.sqrt (x / 2)⌋₊ : ℝ) := by exact_mod_cast huN
    have hu' : (u : ℝ) ≤ Real.sqrt (x / 2) := huCast.trans hN
    have hu2 := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ u) (Real.sqrt_nonneg _)).2 hu'
    rw [Real.sq_sqrt (by linarith : 0 ≤ x / 2)] at hu2
    calc
      (⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋₊ : ℝ) =
          ((⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋.toNat : ℤ) : ℝ) := by
        rw [Int.floor_toNat]
        norm_cast
      _ = (⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋ : ℝ) := by
        rw [Int.toNat_of_nonneg (Int.floor_nonneg.mpr (Real.sqrt_nonneg _))]
      _ = _ := by rw [Int.fract]; ring
  have hdR := congrArg (fun k : ℕ => (k : ℝ)) hd
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_sum] at hdR
  have hsumReal :
      (∑ u ∈ Finset.Icc 1 ⌊Real.sqrt (x / 2)⌋₊,
        Real.sqrt (x - (u : ℝ) ^ 2)) -
      (∑ u ∈ Finset.Icc 1 ⌊Real.sqrt (x / 2)⌋₊,
        Int.fract (Real.sqrt (x - (u : ℝ) ^ 2))) =
      ∑ u ∈ Finset.Icc 1 ⌊Real.sqrt (x / 2)⌋₊,
        (⌊Real.sqrt (x - (u : ℝ) ^ 2)⌋₊ : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    exact hfloor.symm
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sum]
  linarith [hsumReal]

private theorem arc_contDiffOn (x : ℝ) (hx : 0 < x) :
    ContDiffOn ℝ 2 (fun t : ℝ => Real.sqrt (x - t ^ 2))
      (Set.Icc 0 (Real.sqrt (x / 2))) := by
  apply ContDiffOn.sqrt (by fun_prop)
  intro t ht
  have hsq : t ^ 2 ≤ (Real.sqrt (x / 2)) ^ 2 := by
    exact (sq_le_sq₀ ht.1 (Real.sqrt_nonneg _)).2 ht.2
  rw [Real.sq_sqrt (by linarith : 0 ≤ x / 2)] at hsq
  have : 0 < x - t ^ 2 := by linarith
  exact ne_of_gt this

private theorem arc_deriv (x t : ℝ) (h : 0 < x - t ^ 2) :
    deriv (fun s : ℝ => Real.sqrt (x - s ^ 2)) t =
      -t / Real.sqrt (x - t ^ 2) := by
  have hpoly : HasDerivAt (fun s : ℝ => x - s ^ 2) (-2 * t) t := by
    convert (hasDerivAt_const t x).sub ((hasDerivAt_id t).pow 2) using 1; simp
  have hroot := hpoly.sqrt (ne_of_gt h)
  rw [hroot.deriv]
  ring

private theorem arc_second_deriv (x t : ℝ) (h : 0 < x - t ^ 2) :
    iteratedDeriv 2 (fun s : ℝ => Real.sqrt (x - s ^ 2)) t =
      -x / Real.sqrt (x - t ^ 2) ^ 3 := by
  have hpoly : HasDerivAt (fun s : ℝ => x - s ^ 2) (-2 * t) t := by
    convert (hasDerivAt_const t x).sub ((hasDerivAt_id t).pow 2) using 1; simp
  have hroot := hpoly.sqrt (ne_of_gt h)
  have hrootpos : 0 < Real.sqrt (x - t ^ 2) := Real.sqrt_pos.2 h
  have hquot := (hasDerivAt_id t).neg.div hroot (ne_of_gt hrootpos)
  have hevent : (deriv (fun s : ℝ => Real.sqrt (x - s ^ 2))) =ᶠ[𝓝 t]
      (fun s : ℝ => -s / Real.sqrt (x - s ^ 2)) := by
    filter_upwards [IsOpen.eventually_mem (isOpen_lt continuous_const
      (continuous_const.sub (continuous_pow 2))) h] with s hs
    exact arc_deriv x s hs
  conv_lhs => rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ', iteratedDeriv_one]
  rw [hevent.deriv_eq]
  convert hquot.deriv using 1; simp
  have hsqr : Real.sqrt (x - t ^ 2) ^ 2 = x - t ^ 2 := Real.sq_sqrt h.le
  field_simp
  nlinarith [hsqr]

private theorem arc_second_bound (x t b : ℝ) (hx : 0 < x)
    (hb : 0 < b ∧ b ≤ Real.sqrt (x / 2))
    (ht : t ∈ Set.Icc 0 b) :
    |iteratedDerivWithin 2 (fun s : ℝ => Real.sqrt (x - s ^ 2))
      (Set.Icc 0 b) t| ≤ 8 / Real.sqrt x := by
  let a := Real.sqrt (x / 2)
  have ha : 0 < a := Real.sqrt_pos.2 (by linarith)
  have hsq : t ^ 2 ≤ x / 2 := by
    have ht' : t ≤ a := ht.2.trans hb.2
    have := (sq_le_sq₀ ht.1 ha.le).2 ht'
    change t ^ 2 ≤ a ^ 2 at this
    rw [show a ^ 2 = x / 2 by
      dsimp [a]; exact Real.sq_sqrt (by linarith : 0 ≤ x / 2)] at this
    exact this
  have hsub : 0 < x - t ^ 2 := by linarith
  have hcd : ContDiffAt ℝ 2 (fun s : ℝ => Real.sqrt (x - s ^ 2)) t := by
    apply ContDiffAt.sqrt (by fun_prop)
    exact ne_of_gt hsub
  rw [iteratedDerivWithin_eq_iteratedDeriv
    (uniqueDiffOn_Icc hb.1) hcd ht,
    arc_second_deriv x t hsub]
  let s := Real.sqrt (x - t ^ 2)
  let r := Real.sqrt x
  have hs : 0 < s := Real.sqrt_pos.2 hsub
  have hr : 0 < r := Real.sqrt_pos.2 hx
  have hss : s ^ 2 = x - t ^ 2 := Real.sq_sqrt hsub.le
  have hrr : r ^ 2 = x := Real.sq_sqrt hx.le
  have hhalf : r / 2 ≤ s := by
    apply (sq_le_sq₀ (by positivity) hs.le).1
    nlinarith [hss, hrr]
  have hcub : (r / 2) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (by positivity) hhalf _
  have hmain : x * r ≤ 8 * s ^ 3 := by nlinarith [hrr, hcub]
  rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.le)
    (by positivity : 0 ≤ s ^ 3)), neg_div, neg_neg]
  apply (div_le_div_iff₀ (by positivity : 0 < s ^ 3) hr).2
  nlinarith [hmain]

private theorem arc_trapezoid_error (x : ℝ) (hx : 2 < x) :
    let N := ⌊Real.sqrt (x / 2)⌋₊
    |trapezoidal_error (fun t : ℝ => Real.sqrt (x - t ^ 2)) N 0 N| ≤ 2 := by
  dsimp only
  let N := ⌊Real.sqrt (x / 2)⌋₊
  have hN : 0 < N := Nat.floor_pos.mpr (by
    have : 1 < x / 2 := by linarith
    exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith))
  have hNr : (N : ℝ) ≤ Real.sqrt (x / 2) := Nat.floor_le (Real.sqrt_nonneg _)
  have hC : ContDiffOn ℝ 2 (fun t : ℝ => Real.sqrt (x - t ^ 2))
      (Set.uIcc 0 (N : ℝ)) := by
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ N)]
    apply ContDiffOn.sqrt (by fun_prop)
    intro t ht
    have hsq : t ^ 2 ≤ x / 2 := by
      have := (sq_le_sq₀ ht.1 (Real.sqrt_nonneg _)).2 (ht.2.trans hNr)
      rwa [Real.sq_sqrt (by linarith : 0 ≤ x / 2)] at this
    exact ne_of_gt (by linarith)
  have hbound : ∀ t : ℝ,
      |iteratedDerivWithin 2 (fun s : ℝ => Real.sqrt (x - s ^ 2))
        (Set.uIcc 0 (N : ℝ)) t| ≤ 8 / Real.sqrt x := by
    intro t
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ N)]
    by_cases ht : t ∈ Set.Icc (0 : ℝ) N
    · exact arc_second_bound x t N (by linarith)
        ⟨by exact_mod_cast hN, hNr⟩ ht
    · have hnot : ¬ UniqueDiffWithinAt ℝ (Set.Icc 0 (N : ℝ)) t := by
        intro h
        have hm := h.mem_closure
        rw [isClosed_Icc.closure_eq] at hm
        exact ht hm
      have hzero : iteratedDerivWithin 2
          (fun s : ℝ => Real.sqrt (x - s ^ 2)) (Set.Icc 0 (N : ℝ)) t = 0 := by
        conv_lhs => rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDerivWithin_succ]
        exact derivWithin_zero_of_not_uniqueDiffWithinAt hnot
      rw [hzero, abs_zero]
      positivity
  have he := trapezoidal_error_le_of_c2 hC hbound hN
  simp only [sub_zero, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ))] at he
  have hNx : (N : ℝ) ≤ Real.sqrt x :=
    hNr.trans (Real.sqrt_le_sqrt (by linarith : x / 2 ≤ x))
  have hrx : 0 < Real.sqrt x := Real.sqrt_pos.2 (by linarith)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hxroot : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
  calc
    |trapezoidal_error (fun t : ℝ => Real.sqrt (x - t ^ 2)) N 0 N| ≤
        (N : ℝ) ^ 3 * (8 / Real.sqrt x) / (12 * (N : ℝ) ^ 2) := he
    _ = 2 * (N : ℝ) / (3 * Real.sqrt x) := by field_simp; ring
    _ ≤ 2 := by
      apply (div_le_iff₀ (by positivity : 0 < 3 * Real.sqrt x)).2
      nlinarith

private theorem arc_integral_diag (x : ℝ) (hx : 0 < x) :
    (∫ t in (0 : ℝ)..Real.sqrt (x / 2), Real.sqrt (x - t ^ 2)) =
      Real.pi * x / 8 + x / 4 := by
  let r := Real.sqrt x
  have hr : 0 < r := Real.sqrt_pos.2 hx
  have hr2 : r ^ 2 = x := Real.sq_sqrt hx.le
  have hdiag : r * Real.sin (Real.pi / 4) = Real.sqrt (x / 2) := by
    rw [Real.sin_pi_div_four]
    rw [Real.sqrt_div hx.le]
    have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := Real.pi / 4)
    (f := fun θ : ℝ => r * Real.sin θ)
    (f' := fun θ : ℝ => r * Real.cos θ)
    (g := fun t : ℝ => Real.sqrt (x - t ^ 2))
    (by intro θ hθ; convert (Real.hasDerivAt_sin θ).const_mul r using 1)
    (by fun_prop) (by fun_prop)
  simp only [Real.sin_zero, mul_zero, hdiag] at hsub
  have hcos : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 4),
      Real.sqrt (x - (r * Real.sin θ) ^ 2) = r * Real.cos θ := by
    intro θ hθ
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 4)] at hθ
    rcases hθ with ⟨hθ0, hθ1⟩
    have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
      (by constructor <;> linarith [Real.pi_pos])
    apply (Real.sqrt_eq_iff_eq_sq (by
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)])
      (mul_nonneg hr.le hc)).2
    nlinarith [Real.sin_sq_add_cos_sq θ, hr2]
  have hint : (∫ θ in (0 : ℝ)..Real.pi / 4,
        Real.sqrt (x - (r * Real.sin θ) ^ 2) * (r * Real.cos θ)) =
      ∫ θ in (0 : ℝ)..Real.pi / 4, x * Real.cos θ ^ 2 := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    dsimp
    rw [hcos θ hθ]
    nlinarith [hr2]
  rw [← hsub]
  change (∫ θ in (0 : ℝ)..Real.pi / 4,
        Real.sqrt (x - (r * Real.sin θ) ^ 2) * (r * Real.cos θ)) = _
  rw [hint]
  rw [intervalIntegral.integral_const_mul, integral_cos_sq]
  simp only [Real.cos_pi_div_four, Real.sin_pi_div_four,
    Real.cos_zero, Real.sin_zero, mul_zero, sub_zero]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem trapezoid_sum_identity (f : ℝ → ℝ) (N : ℕ) (hN : 0 < N) :
    (∑ u ∈ Finset.Icc 1 N, f u) =
      (∫ t in (0 : ℝ)..N, f t) +
        (f N - f 0) / 2 + trapezoidal_error f N 0 N := by
  have hshift : (∑ k ∈ Finset.range (N - 1), f (k + 1)) =
      ∑ k ∈ Finset.Ico 1 N, f k := by
    rw [← Nat.Ico_zero_eq_range]
    convert Finset.sum_Ico_add' (fun k : ℕ => f k) 0 (N - 1) 1 using 1
    · apply Finset.sum_congr rfl
      intro k hk
      norm_cast
  have hIcc : (∑ k ∈ Finset.Icc 1 N, f k) =
      f N + ∑ k ∈ Finset.Ico 1 N, f k := by
    rw [← Finset.Ico_insert_right (Nat.one_le_iff_ne_zero.mpr hN.ne')]
    rw [Finset.sum_insert (Finset.right_notMem_Ico)]
  rw [hIcc, ← hshift]
  unfold trapezoidal_error trapezoidal_integral
  have hcast : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hsub : N - 1 + 1 = N := Nat.sub_add_cancel hN
  simp only [sub_zero, zero_add]
  have hquot : (N : ℝ) / N = 1 := div_self hcast
  simp only [hquot, one_mul]
  have hterm : ∀ k : ℕ, (k + 1 : ℝ) * (N : ℝ) / N = k + 1 := by
    intro k
    rw [mul_div_cancel_right₀ _ hcast]
  simp_rw [hterm]
  ring

private theorem arc_tail_bounds (x : ℝ) (hx : 2 < x) :
    let a := Real.sqrt (x / 2)
    let n := ⌊a⌋₊
    let d := a - (n : ℝ)
    let f := fun t : ℝ => Real.sqrt (x - t ^ 2)
    0 ≤ d ∧ d < 1 ∧
      a ≤ f n ∧ f n ≤ a + d ∧
      a * d ≤ (∫ t in (n : ℝ)..a, f t) ∧
      (∫ t in (n : ℝ)..a, f t) ≤ (a + d) * d := by
  dsimp only
  let a := Real.sqrt (x / 2)
  let n := ⌊a⌋₊
  let d := a - (n : ℝ)
  let f := fun t : ℝ => Real.sqrt (x - t ^ 2)
  have ha : 0 < a := Real.sqrt_pos.2 (by linarith)
  have ha2 : a ^ 2 = x / 2 := Real.sq_sqrt (by linarith)
  have hn : (n : ℝ) ≤ a := Nat.floor_le ha.le
  have hd0 : 0 ≤ d := by dsimp [d]; linarith
  have hd1 : d < 1 := by
    dsimp [d]
    linarith [Nat.lt_floor_add_one a]
  have hn2 : (n : ℝ) ^ 2 ≤ x / 2 := by nlinarith
  have hfn2 : f n ^ 2 = x - (n : ℝ) ^ 2 := Real.sq_sqrt (by linarith)
  have hfa : a ≤ f n := by
    apply (sq_le_sq₀ ha.le (Real.sqrt_nonneg _)).1
    dsimp [f] at hfn2 ⊢
    nlinarith
  have hfupper : f n ≤ a + d := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).1
    dsimp [f] at hfn2 ⊢
    nlinarith [sq_nonneg d]
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (n : ℝ) a) :
      a ≤ f t ∧ f t ≤ f n := by
    have ht0 : 0 ≤ t := (by positivity : (0 : ℝ) ≤ (n : ℝ)).trans ht.1
    have ht2 : t ^ 2 ≤ a ^ 2 := (sq_le_sq₀ ht0 ha.le).2 ht.2
    have hnt2 : (n : ℝ) ^ 2 ≤ t ^ 2 :=
      (sq_le_sq₀ (by positivity) ht0).2 ht.1
    have hft2 : f t ^ 2 = x - t ^ 2 := Real.sq_sqrt (by nlinarith)
    constructor
    · apply (sq_le_sq₀ ha.le (Real.sqrt_nonneg _)).1
      nlinarith
    · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).1
      nlinarith
  have hcont : IntervalIntegrable f MeasureTheory.volume (n : ℝ) a := by
    apply Continuous.intervalIntegrable
    dsimp [f]
    fun_prop
  have hlow := intervalIntegral.integral_mono_on (a := (n : ℝ)) (b := a)
    (f := fun _ => a) (g := f) hn
    (continuous_const.intervalIntegrable _ _) hcont (fun t ht => (hpoint t ht).1)
  have hupp := intervalIntegral.integral_mono_on (a := (n : ℝ)) (b := a)
    (f := f) (g := fun _ => f n) hn
    hcont (continuous_const.intervalIntegrable _ _) (fun t ht => (hpoint t ht).2)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hlow hupp
  change 0 ≤ d ∧ d < 1 ∧ a ≤ f n ∧ f n ≤ a + d ∧
    a * d ≤ (∫ t in (n : ℝ)..a, f t) ∧
    (∫ t in (n : ℝ)..a, f t) ≤ (a + d) * d
  refine ⟨hd0, hd1, hfa, hfupper, ?_, ?_⟩
  · dsimp [d]; nlinarith [hlow]
  · calc
      (∫ t in (n : ℝ)..a, f t) ≤ (a - n) * f n := hupp
      _ = f n * d := by dsimp [d]; ring
      _ ≤ (a + d) * d := mul_le_mul_of_nonneg_right hfupper hd0

set_option maxHeartbeats 1000000 in
private theorem circle_discrepancy_bound (x : ℝ) (hx : 2 < x) :
    let A := (Nat.card {p : ℤ × ℤ //
      (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} : ℝ)
    let n := ⌊Real.sqrt (x / 2)⌋₊
    |A - Real.pi * x -
      (2 * Real.sqrt 2 * Real.sqrt x -
        8 * ∑ u ∈ Finset.Icc 1 n,
          Int.fract (Real.sqrt (x - (u : ℝ) ^ 2)))| ≤ 40 := by
  dsimp only
  let a := Real.sqrt (x / 2)
  let n := ⌊a⌋₊
  let d := a - (n : ℝ)
  let r := Real.sqrt x
  let f := fun t : ℝ => Real.sqrt (x - t ^ 2)
  let E := trapezoidal_error f n 0 n
  let I := ∫ t in (n : ℝ)..a, f t
  have ha : 0 < a := Real.sqrt_pos.2 (by linarith)
  have ha2 : a ^ 2 = x / 2 := Real.sq_sqrt (by linarith)
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr2 : r ^ 2 = x := Real.sq_sqrt (by linarith)
  have hd := arc_tail_bounds x hx
  dsimp only at hd
  change 0 ≤ d ∧ d < 1 ∧ a ≤ f n ∧ f n ≤ a + d ∧
    a * d ≤ I ∧ I ≤ (a + d) * d at hd
  rcases hd with ⟨hd0, hd1, hfa, hfup, hIlow, hIup⟩
  have hN : 0 < n := Nat.floor_pos.mpr (by
    have : 1 < x / 2 := by linarith
    exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith))
  have hA := circle_diagonal_formula x (by linarith : 0 ≤ x)
  dsimp only at hA
  have htrap := trapezoid_sum_identity f n hN
  have hE : |E| ≤ 2 := arc_trapezoid_error x hx
  have hInt := arc_integral_diag x (by linarith : 0 < x)
  have hnle : (n : ℝ) ≤ a := Nat.floor_le ha.le
  have hcont : Continuous f := by dsimp [f]; fun_prop
  have hI0n : IntervalIntegrable f MeasureTheory.volume (0 : ℝ) n :=
    hcont.intervalIntegrable _ _
  have hIna : IntervalIntegrable f MeasureTheory.volume (n : ℝ) a :=
    hcont.intervalIntegrable _ _
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hI0n hIna
  have hroot : 2 * Real.sqrt 2 * r = 4 * a := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hroot' : a = r / Real.sqrt 2 := by
      dsimp [a, r]
      exact Real.sqrt_div (by linarith : 0 ≤ x) 2
    rw [hroot']
    have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    field_simp
    nlinarith
  have hk : -1 ≤ (⌊r⌋₊ : ℝ) - r ∧ (⌊r⌋₊ : ℝ) - r ≤ 0 := by
    constructor
    · linarith [Nat.lt_floor_add_one r]
    · linarith [Nat.floor_le hr.le]
  have hfa' : 0 ≤ f n - a ∧ f n - a ≤ d := by constructor <;> linarith
  have hI' : -d ^ 2 ≤ a * d - I ∧ a * d - I ≤ 0 := by
    constructor <;> nlinarith [hIlow, hIup]
  have hd2 : d ^ 2 ≤ 1 := by nlinarith [sq_nonneg d]
  have hE' : -2 ≤ E ∧ E ≤ 2 := (abs_le.mp hE)
  have hformula :
      (Nat.card {p : ℤ × ℤ //
        (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} : ℝ) - Real.pi * x -
      (2 * Real.sqrt 2 * r -
        8 * ∑ u ∈ Finset.Icc 1 n, Int.fract (f u)) =
      1 + 4 * ((⌊r⌋₊ : ℝ) - r) + 4 * (f n - a) - 4 * d ^ 2 +
        8 * (a * d - I) + 8 * E := by
    have hfr : f 0 = r := by simp [f, r]
    change (∫ t in (0 : ℝ)..a, f t) = _ at hInt
    change (∑ u ∈ Finset.Icc 1 n, f u) =
      (∫ t in (0 : ℝ)..n, f t) + (f n - f 0) / 2 + E at htrap
    change (∫ t in (0 : ℝ)..n, f t) + I =
      (∫ t in (0 : ℝ)..a, f t) at hsplit
    change (Nat.card {p : ℤ × ℤ //
        (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} : ℝ) =
      1 + 4 * ⌊r⌋₊ - 4 * n ^ 2 +
        8 * ∑ u ∈ Finset.Icc 1 n, f u -
        8 * ∑ u ∈ Finset.Icc 1 n, Int.fract (f u) at hA
    have hJ : (∫ t in (0 : ℝ)..n, f t) =
        Real.pi * x / 8 + x / 4 - I := by
      calc
        (∫ t in (0 : ℝ)..n, f t) = (∫ t in (0 : ℝ)..a, f t) - I :=
          eq_sub_of_add_eq hsplit
        _ = _ := by rw [hInt]
    rw [hA, hroot, htrap, hfr, hJ]
    have hx2 : x = 2 * a ^ 2 := by
      calc
        x = 2 * (x / 2) := by ring
        _ = 2 * a ^ 2 := by rw [ha2]
    rw [hx2]
    dsimp [d]
    ring
  rw [hformula]
  apply abs_le.mpr
  constructor <;> nlinarith [hk.1, hk.2, hfa'.1, hfa'.2,
    hI'.1, hI'.2, hd2, hE'.1, hE'.2]

private theorem circle_bigO :
    (fun x : ℝ => (Nat.card {p : ℤ × ℤ //
      (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} : ℝ) - Real.pi * x) =O[atTop]
      (fun x : ℝ => x ^ ((1 : ℝ) / 2)) := by
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨60, (eventually_ge_atTop (4 : ℝ)).mono ?_⟩
  intro x hx
  let n := ⌊Real.sqrt (x / 2)⌋₊
  let F := ∑ u ∈ Finset.Icc 1 n,
    Int.fract (Real.sqrt (x - (u : ℝ) ^ 2))
  have hx2 : 2 < x := by linarith
  have hbound := circle_discrepancy_bound x hx2
  dsimp only at hbound
  change |(Nat.card {p : ℤ × ℤ //
      (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} : ℝ) - Real.pi * x -
        (2 * Real.sqrt 2 * Real.sqrt x - 8 * F)| ≤ 40 at hbound
  have hF0 : 0 ≤ F := Finset.sum_nonneg (fun u _ => Int.fract_nonneg _)
  have hFn : F ≤ (n : ℝ) := by
    have h := Finset.sum_le_sum (s := Finset.Icc 1 n)
      (fun u _ => (Int.fract_lt_one (Real.sqrt (x - (u : ℝ) ^ 2))).le)
    simpa only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel_right,
      nsmul_eq_mul, mul_one] using h
  have hn : (n : ℝ) ≤ Real.sqrt x :=
    (Nat.floor_le (Real.sqrt_nonneg _)).trans
      (Real.sqrt_le_sqrt (by linarith : x / 2 ≤ x))
  have hr : 2 ≤ Real.sqrt x := by
    apply (Real.le_sqrt (by norm_num) (by linarith)).2
    nlinarith
  have hs2 : Real.sqrt 2 ≤ 2 := by
    apply (Real.sqrt_le_iff).2
    constructor <;> norm_num
  have hmain : |2 * Real.sqrt 2 * Real.sqrt x - 8 * F| ≤
      12 * Real.sqrt x := by
    apply abs_le.mpr
    constructor
    · have hp : 0 ≤ 2 * Real.sqrt 2 * Real.sqrt x := by positivity
      linarith
    · have hm : Real.sqrt 2 * Real.sqrt x ≤ 2 * Real.sqrt x :=
        mul_le_mul_of_nonneg_right hs2 (Real.sqrt_nonneg x)
      linarith
  have hR : |(Nat.card {p : ℤ × ℤ //
      (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} : ℝ) - Real.pi * x| ≤
      40 + 12 * Real.sqrt x := by
    calc
      _ = |((Nat.card {p : ℤ × ℤ //
            (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} : ℝ) - Real.pi * x -
          (2 * Real.sqrt 2 * Real.sqrt x - 8 * F)) +
          (2 * Real.sqrt 2 * Real.sqrt x - 8 * F)| := by ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hbound hmain)
  have hroot : x ^ ((1 : ℝ) / 2) = Real.sqrt x :=
    (Real.sqrt_eq_rpow x).symm
  simp only [Real.norm_eq_abs, hroot, abs_of_nonneg (Real.sqrt_nonneg x)]
  have : 40 + 12 * Real.sqrt x ≤ 60 * Real.sqrt x := by nlinarith
  exact hR.trans this

namespace P437_Ex4

theorem statement :
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 < x →
      |Rcircle x
          - (2 * Real.sqrt 2 * Real.sqrt x
              - 8 * ∑ u ∈ Finset.Icc 1 ⌊Real.sqrt (x / 2)⌋₊,
                  Int.fract (Real.sqrt (x - (u : ℝ) ^ 2)))| ≤ C) ∧
    ((fun x : ℝ => Rcircle x) =O[atTop] (fun x : ℝ => x ^ ((1 : ℝ) / 2))) := by
  constructor
  · refine ⟨40, by norm_num, ?_⟩
    intro x hx
    simpa only [Rcircle, Acircle] using circle_discrepancy_bound x hx
  · simpa only [Rcircle, Acircle] using circle_bigO

end P437_Ex4

end PanPan.FoundationsAnalyticNT

end PanPan_P437_Ex4
