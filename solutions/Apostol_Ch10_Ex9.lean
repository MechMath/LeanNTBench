/- @problem
id:          NT-0005
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex9
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch10_Ex9.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/14
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped Classical

/-! ### Exercise 10.9 -/
namespace Apostol_Ch10_Ex9

/-- The exponent of `a` mod `m` (Apostol's `exp_m(a)`): for `(a, m) = 1`, the
order of the unit determined by `a` in `(ZMod m)ˣ`. -/
noncomputable def expMod (m a : ℕ) (h : Nat.Coprime a m) : ℕ :=
  orderOf (ZMod.unitOfCoprime a h)

/-- `a` is a primitive root mod `m` (with `(a, m) = 1`) when `exp_m(a) = φ(m)`. -/
def IsPrimitiveRootMod (m a : ℕ) (h : Nat.Coprime a m) : Prop :=
  expMod m a h = Nat.totient m

/-- Exercise 9.  If `p` is an odd prime `> 3` then the product of the primitive
roots mod `p` is congruent to `1 (mod p)`.  We take the product over residue
representatives `1 ≤ a ≤ p - 1` that are primitive roots.

In LaTeX: `\prod_{\substack{1\le a\le p-1\\ a \text{ a primitive root}}} a
\equiv 1 \pmod p` for an odd prime `p > 3`.

(Apostol Ch.10, Ex. 9) -/
theorem statement (p : ℕ) (hp : p.Prime) (hodd : Odd p) (hp3 : 3 < p) :
    (∏ a ∈ (Finset.filter
        (fun a : ℕ => ∃ hcop : Nat.Coprime a p, IsPrimitiveRootMod p a hcop)
        (Finset.Icc 1 (p - 1))), (a : ℤ)) ≡ 1 [ZMOD p] := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let n := p - 1
  have hn : 0 < n := by dsimp [n]; omega
  have hn2 : 2 < n := by dsimp [n]; omega
  have hpne2 : p ≠ 2 := by
    intro h
    subst p
    norm_num [Odd] at hodd
  letI : Fintype (ZMod p)ˣ := inferInstance
  obtain ⟨u, hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (ZMod.isCyclic_units_prime hp)
  have huorder : orderOf (u : ZMod p) = n := by
    rw [orderOf_units, hu, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hp]
  have huprim : IsPrimitiveRoot (u : ZMod p) n := by
    rw [IsPrimitiveRoot.iff_orderOf]
    simpa [n] using huorder
  have hrootsprod : (∏ x ∈ primitiveRoots n (ZMod p), x) = 1 := by
    have hcoeff := Polynomial.cyclotomic_coeff_zero (ZMod p) (n := n) (by omega)
    rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots huprim] at hcoeff
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod] at hcoeff
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub] at hcoeff
    have hcardEven : Even (primitiveRoots n (ZMod p)).card := by
      rw [IsPrimitiveRoot.card_primitiveRoots huprim]
      exact Nat.totient_even hn2
    have hneg : (-1 : ZMod p) ^ (primitiveRoots n (ZMod p)).card = 1 := by
      rcases hcardEven with ⟨k, hk⟩
      rw [hk]
      simp
    rw [Finset.prod_neg, hneg] at hcoeff
    simpa using hcoeff
  let S : Finset ℕ := Finset.filter
    (fun a : ℕ => ∃ hcop : Nat.Coprime a p, IsPrimitiveRootMod p a hcop)
    (Finset.Icc 1 (p - 1))
  have hprod : (∏ a ∈ S, (a : ZMod p)) = ∏ x ∈ primitiveRoots n (ZMod p), x := by
    refine Finset.prod_bij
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
  have hmod : ((∏ a ∈ S, (a : ℤ) : ℤ) : ZMod p) = 1 := by
    calc
      ((∏ a ∈ S, (a : ℤ) : ℤ) : ZMod p) = ∏ a ∈ S, (a : ZMod p) := by simp
      _ = ∏ x ∈ primitiveRoots n (ZMod p), x := hprod
      _ = 1 := hrootsprod
  apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
  simpa [S, n] using hmod

end Apostol_Ch10_Ex9
