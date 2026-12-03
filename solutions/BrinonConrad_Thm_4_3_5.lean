/- @problem
id:          NT-0138
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Thm.4.3.5
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/BrinonConrad_Thm_4_3_5.lean
status:      proved
targets:     thm_4_3_5
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/148
upstream:
reviewed_by:
defects:
-/

import Mathlib

namespace NT0138ActualAdjacentPolynomialRootCompatibility

open Polynomial

private theorem exists_dominating_factor
    (O : Type*) [CommRing O] [IsDomain O] [ValuationRing O]
    (l : List O) (hl : l ≠ []) :
    ∃ t ∈ l, (∀ x ∈ l, x ∣ t) := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases hnil : l = []
    · subst l
      exact ⟨a, by simp, by simp⟩
    · obtain ⟨t, ht, hdom⟩ := ih hnil
      rcases ValuationRing.dvd_total a t with hat | hta
      · refine ⟨t, by simp [ht], ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hat
        · exact hdom x hx
      · refine ⟨a, by simp, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact dvd_refl _
        · exact (hdom x hx).trans hta

private theorem prod_dvd_pow_of_dominating
    (O : Type*) [CommRing O]
    (l : List O) (t : O) (hdom : ∀ x ∈ l, x ∣ t) :
    l.prod ∣ t ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ]
    convert mul_dvd_mul (hdom a (by simp))
      (ih (by intro x hx; exact hdom x (by simp [hx]))) using 1
    ring

private theorem factor_power_of_dvd_prod
    (O : Type*) [CommRing O] [IsDomain O] [ValuationRing O]
    (q : O) (l : List O) (hl : l ≠ []) (h : q ∣ l.prod) :
    ∃ t ∈ l, q ∣ t ^ l.length := by
  obtain ⟨t, ht, hdom⟩ := exists_dominating_factor O l hl
  exact ⟨t, ht, h.trans (prod_dvd_pow_of_dominating O l t hdom)⟩

theorem near_root_of_monic_polynomial
    (O : Type*) [CommRing O] [IsDomain O] [ValuationRing O]
    (f : O[X]) (hf : f.Monic) (hs : f.Splits) (hd : f.natDegree ≠ 0)
    (q a : O) (hvalue : q ∣ f.eval a) :
    ∃ b : O, f.IsRoot b ∧ q ∣ (a - b) ^ f.natDegree := by
  classical
  let l := f.roots.toList
  have hlen : l.length = f.natDegree := by
    simpa [l] using hs.natDegree_eq_card_roots.symm
  have hnonempty : l ≠ [] := by
    intro h
    have : l.length = 0 := by simp [h]
    omega
  have heval : f.eval a = (l.map (a - ·)).prod := by
    rw [hs.eval_eq_prod_roots_of_monic hf]
    simp [l, ← Multiset.prod_toList]
  obtain ⟨t, ht, hdiv⟩ := factor_power_of_dvd_prod O q (l.map (a - ·))
    (by simpa using hnonempty) (by simpa [heval] using hvalue)
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
  refine ⟨b, ?_, ?_⟩
  · exact (Polynomial.mem_roots hf.ne_zero).mp (Multiset.mem_toList.mp hb)
  · simpa [hlen] using hdiv

#print axioms near_root_of_monic_polynomial

end NT0138ActualAdjacentPolynomialRootCompatibility



open Polynomial
namespace NT0138ActualAdjacentPolynomialRootCompatibility

theorem quotient_pow_eq_of_near_root
    (O : Type*) [CommRing O] [IsDomain O] [ValuationRing O]
    (p m : ℕ) [Fact p.Prime]
    (q : O) [CharP (O ⧸ Ideal.span {q}) p]
    (f : O[X]) (hf : f.Monic) (hs : f.Splits) (hd : f.natDegree ≠ 0)
    (a : O) (hvalue : q ∣ f.eval a) (hbound : f.natDegree ≤ p ^ m) :
    ∃ b : O, f.IsRoot b ∧
      (Ideal.Quotient.mk (Ideal.span {q}) a) ^ (p ^ m) =
        (Ideal.Quotient.mk (Ideal.span {q}) b) ^ (p ^ m) := by
  obtain ⟨b, hb, hclose⟩ := near_root_of_monic_polynomial O f hf hs hd q a hvalue
  refine ⟨b, hb, ?_⟩
  have hdiv : q ∣ (a - b) ^ (p ^ m) :=
    hclose.trans (pow_dvd_pow _ hbound)
  have hzero : (Ideal.Quotient.mk (Ideal.span {q}) (a - b)) ^ (p ^ m) = 0 := by
    rw [← map_pow]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr
      (Ideal.mem_span_singleton.mpr hdiv)
  have hsub :
      (Ideal.Quotient.mk (Ideal.span {q}) a -
        Ideal.Quotient.mk (Ideal.span {q}) b) ^ (p ^ m) = 0 := by
    simpa using hzero
  rw [sub_pow_char_pow] at hsub
  exact sub_eq_zero.mp hsub

#print axioms quotient_pow_eq_of_near_root

end NT0138ActualAdjacentPolynomialRootCompatibility

namespace NT0138BoundedShiftRootTransitionSets

open Polynomial

/-- An inverse sequence of nonempty finite root sets has a compatible choice,
without any surjectivity hypothesis on its transition maps. -/
theorem finite_inverse_sequence
    (S : ℕ → Type*) [∀ n, Finite (S n)] [∀ n, Nonempty (S n)]
    (step : ∀ n, S (n + 1) → S n) :
    ∃ x : ∀ n, S n, ∀ n, step n (x (n + 1)) = x n := by
  let proj : ∀ {i j : ℕ}, i ≤ j → S j → S i :=
    fun {i j} hij => Nat.leRec (motive := fun k _ => S k → S i)
      (id : S i → S i) (fun k _ f => f ∘ step k) hij
  have proj_refl : ∀ i (a : S i), proj (le_refl i) a = a := by
    intro i a
    simp [proj]
  have proj_succ : ∀ i (a : S (i + 1)), proj (Nat.le_succ i) a = step i a := by
    intro i a
    simp [proj, Nat.leRec_succ]
  have proj_trans : ∀ {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (a : S k),
      proj hij (proj hjk a) = proj (hij.trans hjk) a := by
    intro i j k hij hjk a
    induction k, hjk using Nat.le_induction with
    | base => simp [proj_refl]
    | succ k hk ih =>
      rw [show proj (Nat.le_succ_of_le hk) a = proj hk (step k a) by
        unfold proj
        rw [Nat.leRec_succ (h1 := hk)]
        rfl]
      rw [show proj (hij.trans (Nat.le_succ_of_le hk)) a =
          proj (hij.trans hk) (step k a) by
        unfold proj
        rw [Nat.leRec_succ (h1 := hij.trans hk)]
        rfl]
      exact ih (step k a)
  obtain ⟨x, hx⟩ := exists_seq_forall_proj_of_forall_finite
    (π := fun hij a => proj hij a)
    (π_refl := by intro i a; exact proj_refl i a)
    (π_trans := by intro i j k hij hjk a; exact proj_trans hij hjk a)
    (hfin := by intro i a; exact Set.toFinite _)
  exact ⟨x, fun i => by simpa [proj_succ] using hx (Nat.le_succ i)⟩

#print axioms finite_inverse_sequence



/-- Residues of exact roots at a shifted level, after a bounded Frobenius power. -/
def shiftedRootResidues
    (O : Type*) [CommRing O] (q : O) (p m : ℕ) (f : ℕ → O[X])
    (n : ℕ) : Set (O ⧸ Ideal.span {q}) :=
  (fun b : O => (Ideal.Quotient.mk (Ideal.span {q}) b) ^ (p ^ m)) ''
    {b : O | (f (n + m)).IsRoot b}

theorem shiftedRootResidues_finite
    (O : Type*) [CommRing O] [IsDomain O]
    (q : O) (p m : ℕ) (f : ℕ → O[X])
    (hm : ∀ n, (f n).Monic) (n : ℕ) :
    (shiftedRootResidues O q p m f n).Finite := by
  unfold shiftedRootResidues
  exact (Polynomial.finite_setOf_isRoot (hm (n + m)).ne_zero).image _

theorem shiftedRootResidues_nonempty
    (O : Type*) [CommRing O] (q : O) (p m : ℕ) (f : ℕ → O[X])
    (hroot : ∀ n, ∃ b : O, (f n).IsRoot b) (n : ℕ) :
    (shiftedRootResidues O q p m f n).Nonempty := by
  obtain ⟨b, hb⟩ := hroot (n + m)
  exact ⟨_, b, hb, rfl⟩

/-- A coefficient Frobenius congruence gives transitions on powered root residues,
even though it need not give transitions on the exact roots themselves. -/
theorem shiftedRootResidues_pow_mem
    (O : Type*) [CommRing O] [IsDomain O] [ValuationRing O]
    (q : O) (p m : ℕ) [Fact p.Prime]
    [CharP (O ⧸ Ideal.span {q}) p]
    (f : ℕ → O[X]) (hm : ∀ n, (f n).Monic)
    (hs : ∀ n, (f n).Splits) (hd : ∀ n, (f n).natDegree ≠ 0)
    (hbound : ∀ n, (f n).natDegree ≤ p ^ m)
    (hcompat : ∀ n (b : O), (f (n + 1)).IsRoot b →
      q ∣ (f n).eval (b ^ p))
    (n : ℕ) (r : O ⧸ Ideal.span {q})
    (hr : r ∈ shiftedRootResidues O q p m f (n + 1)) :
    r ^ p ∈ shiftedRootResidues O q p m f n := by
  rcases hr with ⟨b, hb, rfl⟩
  have hb' : (f (n + m + 1)).IsRoot b := by
    convert hb using 1
    congr 2
    omega
  obtain ⟨a, ha, heq⟩ :=
    NT0138ActualAdjacentPolynomialRootCompatibility.quotient_pow_eq_of_near_root
      O p m q (f (n + m)) (hm _) (hs _) (hd _) (b ^ p)
      (hcompat (n + m) b hb') (hbound _)
  refine ⟨a, ha, ?_⟩
  calc
    (Ideal.Quotient.mk (Ideal.span {q}) a) ^ (p ^ m) =
        (Ideal.Quotient.mk (Ideal.span {q}) (b ^ p)) ^ (p ^ m) := heq.symm
    _ = ((Ideal.Quotient.mk (Ideal.span {q}) b) ^ (p ^ m)) ^ p := by
      rw [map_pow, ← pow_mul, ← pow_mul, Nat.mul_comm p (p ^ m)]

/-- The shifted finite root residue sets admit a Frobenius compatible sequence. -/
theorem exists_compatible_shiftedRootResidues
    (O : Type*) [CommRing O] [IsDomain O] [ValuationRing O]
    (q : O) (p m : ℕ) [Fact p.Prime]
    [CharP (O ⧸ Ideal.span {q}) p]
    (f : ℕ → O[X]) (hm : ∀ n, (f n).Monic)
    (hs : ∀ n, (f n).Splits) (hd : ∀ n, (f n).natDegree ≠ 0)
    (hbound : ∀ n, (f n).natDegree ≤ p ^ m)
    (hcompat : ∀ n (b : O), (f (n + 1)).IsRoot b →
      q ∣ (f n).eval (b ^ p)) :
    ∃ r : ℕ → O ⧸ Ideal.span {q},
      (∀ n, r n ∈ shiftedRootResidues O q p m f n) ∧
      (∀ n, r n = (r (n + 1)) ^ p) := by
  classical
  let S (n : ℕ) := {r : O ⧸ Ideal.span {q} //
    r ∈ shiftedRootResidues O q p m f n}
  letI : ∀ n, Finite (S n) := fun n =>
    (shiftedRootResidues_finite O q p m f hm n).to_subtype
  letI : ∀ n, Nonempty (S n) := fun n => by
    obtain ⟨b, hb, _⟩ :=
      NT0138ActualAdjacentPolynomialRootCompatibility.near_root_of_monic_polynomial
        O (f (n + m)) (hm _) (hs _) (hd _) (1 : O) 0 (one_dvd _)
    exact ⟨⟨(Ideal.Quotient.mk (Ideal.span {q}) b) ^ (p ^ m),
      b, hb, rfl⟩⟩
  let step (n : ℕ) (r : S (n + 1)) : S n :=
    ⟨r.1 ^ p, shiftedRootResidues_pow_mem O q p m f hm hs hd hbound
      hcompat n r.1 r.2⟩
  obtain ⟨x, hx⟩ := finite_inverse_sequence S step
  exact ⟨fun n => (x n).1, fun n => (x n).2,
    fun n => (congrArg Subtype.val (hx n)).symm⟩

#print axioms exists_compatible_shiftedRootResidues

#print axioms shiftedRootResidues_pow_mem

end NT0138BoundedShiftRootTransitionSets

namespace NT0138CompatibleInverseFrobeniusRootTower

open Polynomial

private theorem exists_dominating_factor
    (O : Type*) [CommRing O] [IsDomain O] [ValuationRing O]
    (l : List O) (hl : l ≠ []) :
    ∃ t ∈ l, (∀ x ∈ l, x ∣ t) := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases hnil : l = []
    · subst l
      exact ⟨a, by simp, by simp⟩
    · obtain ⟨t, ht, hdom⟩ := ih hnil
      rcases ValuationRing.dvd_total a t with hat | hta
      · refine ⟨t, by simp [ht], ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hat
        · exact hdom x hx
      · refine ⟨a, by simp, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact dvd_refl _
        · exact (hdom x hx).trans hta

private theorem prod_dvd_pow_of_dominating
    (O : Type*) [CommRing O]
    (l : List O) (t : O) (hdom : ∀ x ∈ l, x ∣ t) :
    l.prod ∣ t ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ]
    convert mul_dvd_mul (hdom a (by simp))
      (ih (by intro x hx; exact hdom x (by simp [hx]))) using 1
    ring

/-- In a valuation ring, divisibility of a product by `q` concentrates in one
factor after raising it to the number of factors. -/
theorem factor_power_of_dvd_prod
    (O : Type*) [CommRing O] [IsDomain O] [ValuationRing O]
    (q : O) (l : List O) (hl : l ≠ []) (h : q ∣ l.prod) :
    ∃ t ∈ l, q ∣ t ^ l.length := by
  obtain ⟨t, ht, hdom⟩ := exists_dominating_factor O l hl
  exact ⟨t, ht, h.trans (prod_dvd_pow_of_dominating O l t hdom)⟩

#print axioms factor_power_of_dvd_prod

/-- A small polynomial value gives a root close enough after a bounded power,
provided its linear factors already lie in the valuation ring. -/
theorem near_root_of_split_polynomial
    (O : Type*) [CommRing O] [IsDomain O] [ValuationRing O]
    (q a : O) (roots : List O) (hroots : roots ≠ [])
    (hvalue : q ∣ ((roots.map fun b => Polynomial.X - Polynomial.C b).prod).eval a) :
    ∃ b ∈ roots, q ∣ (a - b) ^ roots.length := by
  have hprod : q ∣ (roots.map (a - ·)).prod := by
    simpa [Polynomial.eval_list_prod, Function.comp_def] using hvalue
  obtain ⟨t, ht, hdiv⟩ :=
    factor_power_of_dvd_prod O q (roots.map (a - ·)) (by simpa using hroots) hprod
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
  exact ⟨b, hb, by simpa using hdiv⟩

#print axioms near_root_of_split_polynomial

/-- The polynomial's splitting in an algebraically closed fraction field
descends to a valuation ring when the polynomial is monic. -/
theorem monic_splits_over_valuation_ring
    (O : Type*) [CommRing O] [IsDomain O] [ValuationRing O]
    (C : Type*) [Field C] [Algebra O C] [IsFractionRing O C] [IsAlgClosed C]
    (f : O[X]) (hf : f.Monic) : f.Splits := by
  classical
  apply Polynomial.Splits.of_splits_map_of_injective
    (IsFractionRing.injective O C)
    (IsAlgClosed.splits (f.map (algebraMap O C)))
  intro a ha
  have ha' : (f.map (algebraMap O C)).IsRoot a := by
    exact (Polynomial.mem_roots (hf.map (algebraMap O C)).ne_zero).mp ha
  have hai : IsIntegral O a := by
    refine ⟨f, hf, ?_⟩
    simpa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] using ha'
  obtain ⟨b, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hai
  exact ⟨b, rfl⟩

#print axioms monic_splits_over_valuation_ring

/-- Close elements become equal after a sufficiently high Frobenius power. -/
theorem quotient_pow_eq_of_close
    (O : Type*) [CommRing O] (q : O) (p m d : ℕ) [Fact p.Prime]
    [CharP (O ⧸ Ideal.span {q}) p]
    (a b : O) (h : q ∣ (a - b) ^ d) (hd : d ≤ p ^ m) :
    (Ideal.Quotient.mk (Ideal.span {q}) a) ^ (p ^ m) =
      (Ideal.Quotient.mk (Ideal.span {q}) b) ^ (p ^ m) := by
  have hpdiv : q ∣ (a - b) ^ (p ^ m) :=
    h.trans (pow_dvd_pow _ hd)
  have hzero : (Ideal.Quotient.mk (Ideal.span {q}) (a - b)) ^ (p ^ m) = 0 := by
    rw [← map_pow]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr
      (Ideal.mem_span_singleton.mpr hpdiv)
  have hsub :
      (Ideal.Quotient.mk (Ideal.span {q}) a -
        Ideal.Quotient.mk (Ideal.span {q}) b) ^ (p ^ m) = 0 := by
    simpa using hzero
  rw [sub_pow_char_pow] at hsub
  exact sub_eq_zero.mp hsub

#print axioms quotient_pow_eq_of_close

end NT0138CompatibleInverseFrobeniusRootTower

namespace NT0138CoefficientFrobeniusBridge

open Polynomial

theorem eval_coeff_frobenius
    (A : Type*) [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
    (g : (Perfection A p)[X]) (n : ℕ) (x : A) :
    (g.map (Perfection.coeff A p n)).eval (x ^ p) =
      ((g.map (Perfection.coeff A p (n + 1))).eval x) ^ p := by
  have hmap : g.map (Perfection.coeff A p n) =
      (g.map (Perfection.coeff A p (n + 1))).map (frobenius A p) := by
    ext j
    simp only [coeff_map, map_map]
    exact (Perfection.coeff_pow_p' (g.coeff j) n).symm
  rw [hmap]
  simpa only [Polynomial.eval_map, frobenius] using
    (Polynomial.eval₂_hom (p := g.map (Perfection.coeff A p (n + 1)))
      (f := frobenius A p) (x := x))

theorem lifted_coeff_root_compatibility
    (O : Type*) [CommRing O] (q : O) (p : ℕ) [Fact p.Prime]
    [CharP (O ⧸ Ideal.span {q}) p]
    (g : (Perfection (O ⧸ Ideal.span {q}) p)[X])
    (f : ℕ → O[X])
    (hlift : ∀ n, (f n).map (Ideal.Quotient.mk (Ideal.span {q})) =
      g.map (Perfection.coeff (O ⧸ Ideal.span {q}) p n))
    (n : ℕ) (b : O) (hb : (f (n + 1)).IsRoot b) :
    q ∣ (f n).eval (b ^ p) := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  have hroot : (g.map (Perfection.coeff (O ⧸ Ideal.span {q}) p (n + 1))).eval
      (Ideal.Quotient.mk (Ideal.span {q}) b) = 0 := by
    rw [← hlift]
    simpa [Polynomial.eval_map, Polynomial.IsRoot] using
      congrArg (Ideal.Quotient.mk (Ideal.span {q})) hb
  change (Ideal.Quotient.mk (Ideal.span {q})) ((f n).eval (b ^ p)) = 0
  rw [← Polynomial.eval₂_hom (p := f n) (f := Ideal.Quotient.mk (Ideal.span {q}))
    (x := b ^ p), ← Polynomial.eval_map, hlift, map_pow,
    eval_coeff_frobenius, hroot, zero_pow (Fact.out : p.Prime).ne_zero]

theorem eval_coeff_frobenius_iterate
    (A : Type*) [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
    (g : (Perfection A p)[X]) (n m : ℕ) (x : A) :
    (g.map (Perfection.coeff A p n)).eval (x ^ (p ^ m)) =
      ((g.map (Perfection.coeff A p (n + m))).eval x) ^ (p ^ m) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_mul, eval_coeff_frobenius, ih]
    simp only [← pow_mul, ← pow_succ, Nat.add_succ]
    simp only [add_zero, Nat.succ_add]

theorem shifted_root_residue_annihilates_coeff
    (O : Type*) [CommRing O] (q : O) (p m : ℕ) [Fact p.Prime]
    [CharP (O ⧸ Ideal.span {q}) p]
    (g : (Perfection (O ⧸ Ideal.span {q}) p)[X])
    (f : ℕ → O[X])
    (hlift : ∀ n, (f n).map (Ideal.Quotient.mk (Ideal.span {q})) =
      g.map (Perfection.coeff (O ⧸ Ideal.span {q}) p n))
    (n : ℕ) (b : O) (hb : (f (n + m)).IsRoot b) :
    (g.map (Perfection.coeff (O ⧸ Ideal.span {q}) p n)).eval
      ((Ideal.Quotient.mk (Ideal.span {q}) b) ^ (p ^ m)) = 0 := by
  rw [eval_coeff_frobenius_iterate]
  have hroot : (g.map (Perfection.coeff (O ⧸ Ideal.span {q}) p (n + m))).eval
      (Ideal.Quotient.mk (Ideal.span {q}) b) = 0 := by
    rw [← hlift]
    simpa [Polynomial.eval_map, Polynomial.IsRoot] using
      congrArg (Ideal.Quotient.mk (Ideal.span {q})) hb
  rw [hroot, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

theorem compatible_shifted_roots_give_tilt_root
    (O : Type*) [CommRing O] (q : O) (p m : ℕ) [Fact p.Prime]
    [CharP (O ⧸ Ideal.span {q}) p]
    (g : (Perfection (O ⧸ Ideal.span {q}) p)[X])
    (f : ℕ → O[X])
    (hlift : ∀ n, (f n).map (Ideal.Quotient.mk (Ideal.span {q})) =
      g.map (Perfection.coeff (O ⧸ Ideal.span {q}) p n))
    (r : ℕ → O ⧸ Ideal.span {q})
    (hr : ∀ n, ∃ b : O, (f (n + m)).IsRoot b ∧
      r n = (Ideal.Quotient.mk (Ideal.span {q}) b) ^ (p ^ m))
    (hcompat : ∀ n, r n = (r (n + 1)) ^ p) :
    ∃ y : Perfection (O ⧸ Ideal.span {q}) p, g.IsRoot y := by
  let y : Perfection (O ⧸ Ideal.span {q}) p := ⟨r, fun n => (hcompat n).symm⟩
  refine ⟨y, ?_⟩
  apply Perfection.ext
  intro n
  obtain ⟨b, hb, heq⟩ := hr n
  change (Perfection.coeff (O ⧸ Ideal.span {q}) p n) (g.eval y) = 0
  rw [← Polynomial.eval₂_hom (p := g)
    (f := Perfection.coeff (O ⧸ Ideal.span {q}) p n) (x := y),
    ← Polynomial.eval_map]
  change (g.map (Perfection.coeff (O ⧸ Ideal.span {q}) p n)).eval (r n) = 0
  rw [heq]
  exact shifted_root_residue_annihilates_coeff O q p m g f hlift n b hb

theorem exists_monic_coefficient_lifts
    (O : Type*) [CommRing O] (q : O) (p : ℕ) [Fact p.Prime]
    [CharP (O ⧸ Ideal.span {q}) p] [Nontrivial (O ⧸ Ideal.span {q})]
    (g : (Perfection (O ⧸ Ideal.span {q}) p)[X]) (hg : g.Monic) :
    ∃ f : ℕ → O[X], ∀ n,
      (f n).map (Ideal.Quotient.mk (Ideal.span {q})) =
        g.map (Perfection.coeff (O ⧸ Ideal.span {q}) p n) ∧
      (f n).Monic ∧ (f n).natDegree = g.natDegree := by
  classical
  have hlevel (n : ℕ) : ∃ h : O[X],
      h.map (Ideal.Quotient.mk (Ideal.span {q})) =
        g.map (Perfection.coeff (O ⧸ Ideal.span {q}) p n) ∧
      h.Monic ∧ h.natDegree = g.natDegree := by
    have hlifts : g.map (Perfection.coeff (O ⧸ Ideal.span {q}) p n) ∈
        Polynomial.lifts (Ideal.Quotient.mk (Ideal.span {q})) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro j
      exact Ideal.Quotient.mk_surjective _
    obtain ⟨h, hmap, hdeg, hmonic⟩ :=
      Polynomial.lifts_and_natDegree_eq_and_monic hlifts
        (hg.map (Perfection.coeff (O ⧸ Ideal.span {q}) p n))
    refine ⟨h, hmap, hmonic, ?_⟩
    rw [hdeg, hg.natDegree_map]
  exact ⟨fun n => (hlevel n).choose, fun n => (hlevel n).choose_spec⟩

theorem monic_tilt_polynomial_has_root
    (O : Type*) [CommRing O] [IsDomain O] [ValuationRing O]
    (q : O) (p : ℕ) [Fact p.Prime]
    [CharP (O ⧸ Ideal.span {q}) p] [Nontrivial (O ⧸ Ideal.span {q})]
    (C : Type*) [Field C] [Algebra O C] [IsFractionRing O C] [IsAlgClosed C]
    (g : (Perfection (O ⧸ Ideal.span {q}) p)[X])
    (hg : g.Monic) (hd : g.natDegree ≠ 0) :
    ∃ y : Perfection (O ⧸ Ideal.span {q}) p, g.IsRoot y := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt g.natDegree
    (Fact.out : p.Prime).one_lt
  obtain ⟨f, hf⟩ := exists_monic_coefficient_lifts O q p g hg
  have hmonic (n : ℕ) : (f n).Monic := (hf n).2.1
  have hdegree (n : ℕ) : (f n).natDegree ≠ 0 := by
    rw [(hf n).2.2]
    exact hd
  have hsplit (n : ℕ) : (f n).Splits :=
    NT0138CompatibleInverseFrobeniusRootTower.monic_splits_over_valuation_ring
      O C (f n) (hmonic n)
  have hbound (n : ℕ) : (f n).natDegree ≤ p ^ m := by
    rw [(hf n).2.2]
    exact hm.le
  have hcompat (n : ℕ) (b : O) (hb : (f (n + 1)).IsRoot b) :
      q ∣ (f n).eval (b ^ p) :=
    lifted_coeff_root_compatibility O q p g f (fun i => (hf i).1) n b hb
  obtain ⟨r, hr, hcomp⟩ :=
    NT0138BoundedShiftRootTransitionSets.exists_compatible_shiftedRootResidues
      O q p m f hmonic hsplit hdegree hbound hcompat
  apply compatible_shifted_roots_give_tilt_root O q p m g f (fun i => (hf i).1)
    r _ hcomp
  intro n
  rcases hr n with ⟨b, hb, heq⟩
  exact ⟨b, hb, heq.symm⟩

#print axioms eval_coeff_frobenius
#print axioms lifted_coeff_root_compatibility
#print axioms compatible_shifted_roots_give_tilt_root
#print axioms exists_monic_coefficient_lifts
#print axioms monic_tilt_polynomial_has_root

end NT0138CoefficientFrobeniusBridge

open Polynomial

theorem fraction_isAlgClosed_of_monic_roots
    (R : Type*) [CommRing R] [IsDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (hroot : ∀ G : R[X], G.Monic → G.natDegree ≠ 0 → ∃ x : R, G.IsRoot x) :
    IsAlgClosed K := by
  classical
  apply IsAlgClosed.of_exists_root K
  intro F hF hirr
  let H : R[X] := IsLocalization.integerNormalization (nonZeroDivisors R) F
  obtain ⟨b, hb, hmap⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors R) F
  have hb0 : b ≠ 0 := by
    exact mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hmapb : algebraMap R K b ≠ 0 :=
    by simpa using (IsFractionRing.injective R K).ne hb0
  have hH0 : H ≠ 0 := by
    intro h
    have heq : b • F = 0 := by
      rw [← hmap]
      simp [H, h]
    have heq' : (algebraMap R K b) • F = 0 := by
      simpa [Algebra.smul_def, algebraMap_eq] using heq
    exact hF.ne_zero ((smul_eq_zero.mp heq').resolve_left hmapb)
  have hdegF : F.natDegree ≠ 0 := by
    exact (Nat.pos_iff_ne_zero.mp (Polynomial.natDegree_pos_iff_degree_pos.mpr
      (Polynomial.degree_pos_of_irreducible hirr)))
  have hdegH : H.natDegree ≠ 0 := by
    have hnat : H.natDegree = F.natDegree := by
      calc
        H.natDegree = (H.map (algebraMap R K)).natDegree :=
          (natDegree_map_eq_of_injective (IsFractionRing.injective R K) H).symm
        _ = (b • F).natDegree := by rw [← hmap]
        _ = F.natDegree := by
          exact natDegree_smul_of_smul_regular F
            (IsRegular.of_ne_zero hb0).isSMulRegular
    rwa [hnat]
  obtain ⟨x, hx⟩ := hroot H.integralNormalization
    (monic_integralNormalization hH0)
    (by simpa using hdegH)
  let z : K := (algebraMap R K x) / (algebraMap R K H.leadingCoeff)
  have hlc : algebraMap R K H.leadingCoeff ≠ 0 := by
    simpa using (IsFractionRing.injective R K).ne (leadingCoeff_ne_zero.mpr hH0)
  have hz : algebraMap R K H.leadingCoeff * z = algebraMap R K x := by
    simp [z, mul_div_cancel₀, hlc]
  have hEvalH : H.eval₂ (algebraMap R K) z = 0 := by
    have h := integralNormalization_eval₂_leadingCoeff_mul
      (Nat.one_le_iff_ne_zero.mpr hdegH) (algebraMap R K) z
    rw [hz] at h
    have hxK : H.integralNormalization.eval₂ (algebraMap R K)
        (algebraMap R K x) = 0 := by
      simpa [Polynomial.IsRoot, Polynomial.eval₂_hom] using
        congrArg (algebraMap R K) hx
    rw [hxK] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hlc)
  have hEvalF : F.eval z = 0 := by
    have h := congrArg (fun P : K[X] => P.eval z) hmap
    have h' : H.eval₂ (algebraMap R K) z = (algebraMap R K b) * F.eval z := by
      simpa [H, eval_map, Algebra.smul_def, eval_mul, algebraMap_eq] using h
    rw [hEvalH] at h'
    exact (mul_eq_zero.mp h'.symm).resolve_left hmapb
  exact ⟨z, hEvalF⟩

#print axioms fraction_isAlgClosed_of_monic_roots

namespace BrinonConrad_Thm_4_3_5
namespace PAdicHodge.Section04

set_option linter.unusedVariables false

abbrev Tilt (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [CharP A p] : Type _ :=
  Perfection A p

variable (p : ℕ) [Fact p.Prime]

theorem thm_4_3_5
    (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [ValuationRing 𝒪]
    [IsAdicComplete (Ideal.span {(p : 𝒪)}) 𝒪]
    (hp0 : (p : 𝒪) ≠ 0) (hpu : ¬ IsUnit (p : 𝒪))
    (C : Type*) [Field C] [Algebra 𝒪 C] [IsFractionRing 𝒪 C] [IsAlgClosed C]
    [CharP (𝒪 ⧸ Ideal.span {(p : 𝒪)}) p]
    [IsDomain (Tilt p (𝒪 ⧸ Ideal.span {(p : 𝒪)}))]
    (FR : Type*) [Field FR] [Algebra (Tilt p (𝒪 ⧸ Ideal.span {(p : 𝒪)})) FR]
    [IsFractionRing (Tilt p (𝒪 ⧸ Ideal.span {(p : 𝒪)})) FR] :
    IsAlgClosed FR := by
  letI : Nontrivial (𝒪 ⧸ Ideal.span {(p : 𝒪)}) :=
    Ideal.Quotient.nontrivial_iff.mpr (Ideal.span_singleton_ne_top hpu)
  exact fraction_isAlgClosed_of_monic_roots
    (Tilt p (𝒪 ⧸ Ideal.span {(p : 𝒪)})) FR
    (fun G hG hd => NT0138CoefficientFrobeniusBridge.monic_tilt_polynomial_has_root
      𝒪 (p : 𝒪) p C G hG hd)

#print axioms thm_4_3_5

end PAdicHodge.Section04
end BrinonConrad_Thm_4_3_5
