/- @problem
id:          NT-0004
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex8
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch10_Ex8.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/13
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped Classical ArithmeticFunction.Moebius
open Polynomial

/-! ### Exercise 10.8 -/
namespace Apostol_Ch10_Ex8

/-- The exponent of `a` mod `m` (Apostol's `exp_m(a)`): for `(a, m) = 1`, the
order of the unit determined by `a` in `(ZMod m)ˣ`, i.e. the least positive `f`
with `a ^ f ≡ 1 (mod m)`. -/
noncomputable def expMod (m a : ℕ) (h : Nat.Coprime a m) : ℕ :=
  orderOf (ZMod.unitOfCoprime a h)

/-- `a` is a primitive root mod `m` (with `(a, m) = 1`) when `exp_m(a) = φ(m)`. -/
def IsPrimitiveRootMod (m a : ℕ) (h : Nat.Coprime a m) : Prop :=
  expMod m a h = Nat.totient m

private theorem nextCoeff_cyclotomic_int {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ)
    (hn : 0 < n) :
    (Polynomial.cyclotomic n R).nextCoeff = -(ArithmeticFunction.moebius n : R) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst n
      rw [Polynomial.cyclotomic_one]
      change Polynomial.nextCoeff (Polynomial.X - Polynomial.C (1 : R)) = -(ArithmeticFunction.moebius 1 : R)
      rw [Polynomial.nextCoeff_X_sub_C]
      simp
    · have hn2 : 1 < n := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨Nat.ne_of_gt hn, hn1⟩
      have hmobAll : (∑ i ∈ n.divisors, (ArithmeticFunction.moebius i : R)) = 0 := by
        have hm := congrArg (fun f : ArithmeticFunction R => f n)
          (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := R))
        change ((↑ArithmeticFunction.moebius * ↑ArithmeticFunction.zeta : ArithmeticFunction R) n) =
          (1 : ArithmeticFunction R) n at hm
        rw [ArithmeticFunction.coe_mul_zeta_apply] at hm
        simpa [ArithmeticFunction.one_apply, hn1] using hm
      have hcoeffAll : (∑ i ∈ n.divisors, (Polynomial.cyclotomic i R).nextCoeff) = 0 := by
        calc
          (∑ i ∈ n.divisors, (Polynomial.cyclotomic i R).nextCoeff) =
              (∏ i ∈ n.divisors, Polynomial.cyclotomic i R).nextCoeff := by
                symm
                exact Polynomial.Monic.nextCoeff_prod n.divisors (fun i => Polynomial.cyclotomic i R)
                  (by intro i hi; exact Polynomial.cyclotomic.monic i R)
          _ = Polynomial.nextCoeff (Polynomial.X ^ n - 1 : Polynomial R) := by
                rw [Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn R]
          _ = 0 := by
                change Polynomial.nextCoeff (Polynomial.X ^ n - Polynomial.C (1 : R)) = 0
                rw [Polynomial.nextCoeff, Polynomial.natDegree_X_pow_sub_C]
                simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
                have hne : n - 1 ≠ n := by omega
                have hidx : n - 1 ≠ 0 := by omega
                simp [hne, hidx]
      let s := n.divisors.erase n
      have hnmem : n ∈ n.divisors := Nat.mem_divisors_self n (Nat.ne_of_gt hn)
      have hmobErase : (∑ i ∈ s, (ArithmeticFunction.moebius i : R)) +
          (ArithmeticFunction.moebius n : R) = 0 := by
        calc
          _ = ∑ i ∈ n.divisors, (ArithmeticFunction.moebius i : R) :=
            Finset.sum_erase_add n.divisors (fun i => (ArithmeticFunction.moebius i : R)) hnmem
          _ = 0 := hmobAll
      have hcoeffErase : (∑ i ∈ s, (Polynomial.cyclotomic i R).nextCoeff) +
          (Polynomial.cyclotomic n R).nextCoeff = 0 := by
        calc
          _ = ∑ i ∈ n.divisors, (Polynomial.cyclotomic i R).nextCoeff :=
            Finset.sum_erase_add n.divisors (fun i => (Polynomial.cyclotomic i R).nextCoeff) hnmem
          _ = 0 := hcoeffAll
      have hsum : (∑ i ∈ s, (Polynomial.cyclotomic i R).nextCoeff) =
          -(∑ i ∈ s, (ArithmeticFunction.moebius i : R)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_erase.mp hi
        have hiD : i ∈ n.divisors := hi'.2
        have hiLt : i < n := by
          have hle : i ≤ n := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hiD)
          omega
        simpa using ih i hiLt (Nat.pos_of_mem_divisors hiD)
      calc
        (Polynomial.cyclotomic n R).nextCoeff =
            -(∑ i ∈ s, (Polynomial.cyclotomic i R).nextCoeff) :=
          eq_neg_of_add_eq_zero_right hcoeffErase
        _ = ∑ i ∈ s, (ArithmeticFunction.moebius i : R) := by rw [hsum]; simp
        _ = -(ArithmeticFunction.moebius n : R) := eq_neg_of_add_eq_zero_left hmobErase


/-- Exercise 8.  The sum of the primitive roots mod `p` is congruent to
`μ(p-1) (mod p)`.  We sum the residue representatives `1 ≤ a ≤ p - 1` that are
primitive roots, and `μ` is the Möbius function.

In LaTeX: `\sum_{\substack{1\le a\le p-1\\ a \text{ a primitive root}}} a
\equiv \mu(p-1) \pmod p`.

(Apostol Ch.10, Ex. 8) -/
theorem statement (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    (∑ a ∈ (Finset.filter
        (fun a : ℕ => ∃ hcop : Nat.Coprime a p, IsPrimitiveRootMod p a hcop)
        (Finset.Icc 1 (p - 1))), (a : ℤ)) ≡
      ArithmeticFunction.moebius (p - 1) [ZMOD p] := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hpne2 : p ≠ 2 := by
    intro h
    subst p
    norm_num [Odd] at hodd
  have hp3 : 2 < p := by
    have := hp.two_le
    omega
  let n := p - 1
  have hn : 0 < n := by dsimp [n]; omega
  haveI : Fintype (ZMod p)ˣ := inferInstance
  obtain ⟨u, hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (ZMod.isCyclic_units_prime hp)
  have huorder : orderOf (u : ZMod p) = n := by
    rw [orderOf_units, hu, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have huprim : IsPrimitiveRoot (u : ZMod p) n := by
    rw [IsPrimitiveRoot.iff_orderOf]
    simpa [n] using huorder
  have hrootsum : (∑ x ∈ primitiveRoots n (ZMod p), x) =
      (ArithmeticFunction.moebius n : ZMod p) := by
    have hc := nextCoeff_cyclotomic_int (R := ZMod p) n hn
    rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots huprim,
      Polynomial.prod_X_sub_C_nextCoeff] at hc
    exact neg_injective hc
  let S : Finset ℕ := Finset.filter
    (fun a : ℕ => ∃ hcop : Nat.Coprime a p, IsPrimitiveRootMod p a hcop)
    (Finset.Icc 1 (p - 1))
  have hsum : (∑ a ∈ S, (a : ZMod p)) = ∑ x ∈ primitiveRoots n (ZMod p), x := by
    refine Finset.sum_bij
      (i := fun a (_ : a ∈ S) => (a : ZMod p))
      (hi := ?_) (i_inj := ?_) (i_surj := ?_) (h := ?_)
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haIcc, ⟨hcop, hprim⟩⟩
      have hroot : IsPrimitiveRoot (a : ZMod p) n := by
        apply IsPrimitiveRoot.iff_orderOf.mpr
        have hh := hprim
        change orderOf (ZMod.unitOfCoprime a hcop) = Nat.totient p at hh
        rw [← orderOf_units, Nat.totient_prime hp] at hh
        simpa [n] using hh
      exact (mem_primitiveRoots hn).mpr hroot
    · intro a ha b hb hab
      rcases Finset.mem_filter.mp ha with ⟨haIcc, _⟩
      rcases Finset.mem_filter.mp hb with ⟨hbIcc, _⟩
      apply Nat.ModEq.eq_of_lt_of_lt (ZMod.natCast_eq_natCast_iff a b p |>.mp hab)
      · have := (Finset.mem_Icc.mp haIcc).2
        omega
      · have := (Finset.mem_Icc.mp hbIcc).2
        omega
    · intro b hb
      have hroot : IsPrimitiveRoot b n := (mem_primitiveRoots hn).mp hb
      have hbne : b ≠ 0 := hroot.ne_zero hn.ne'
      have hbvalpos : 0 < b.val := Nat.pos_of_ne_zero (fun he => hbne ((ZMod.val_eq_zero b).mp he))
      have hbval_lt : b.val < p := ZMod.val_lt b
      have hcop : Nat.Coprime b.val p := by
        apply (ZMod.isUnit_iff_coprime b.val p).mp
        simpa [ZMod.natCast_val] using hroot.isUnit hn.ne'
      refine ⟨b.val, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, hcop, ?_⟩
        change orderOf (ZMod.unitOfCoprime b.val hcop) = Nat.totient p
        rw [← orderOf_units, ZMod.coe_unitOfCoprime, ZMod.natCast_val,
          Nat.totient_prime hp]
        simpa [n] using IsPrimitiveRoot.iff_orderOf.mp hroot
      · exact ZMod.natCast_zmod_val b
    · intro a ha
      rfl
  have hmodcast : ((∑ a ∈ S, (a : ℤ) : ℤ) : ZMod p) = (ArithmeticFunction.moebius n : ZMod p) := by
    calc
      ((∑ a ∈ S, (a : ℤ) : ℤ) : ZMod p) = ∑ a ∈ S, (a : ZMod p) := by simp
      _ = ∑ x ∈ primitiveRoots n (ZMod p), x := hsum
      _ = (ArithmeticFunction.moebius n : ZMod p) := hrootsum
  exact (ZMod.intCast_eq_intCast_iff _ _ p).mp (by simpa [S, n] using hmodcast)

end Apostol_Ch10_Ex8
