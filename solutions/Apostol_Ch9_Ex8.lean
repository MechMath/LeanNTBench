/- @problem
id:          NT-0048
book:        Apostol
source:      Apostol, Introduction to Analytic Number Theory, Ex8
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Apostol_Ch9_Ex8.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/57
upstream:
reviewed_by:
defects:
-/
import Mathlib


/-! ## Exercise 8 -/

namespace Apostol_Ch9_Ex8

private theorem sym_neg (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (h3 : p % 4 = 3) (r : ℕ) :
    legendreSym p ((p:ℤ)-r) = -legendreSym p r := by
  have hneg : legendreSym p (-1) = -1 := by
    rw [legendreSym.at_neg_one hp, ZMod.χ₄_nat_eq_if_mod_four]
    have h2 : p % 2 = 1 := by omega
    simp [h3, h2]
  have hmod : legendreSym p ((p:ℤ)-r) = legendreSym p (-(r : ℤ)) := by
    rw [legendreSym.mod p ((p:ℤ)-r), legendreSym.mod p (-(r:ℤ))]
    congr 1
    simp
  rw [hmod, show -(r:ℤ) = (-1) * r by ring, legendreSym.mul, hneg]
  ring

private theorem split_sum (p : ℕ) (h3 : p % 4 = 3) (F : ℕ → ℤ) :
    ∑ r ∈ Finset.Icc 1 (p-1), F r =
      ∑ r ∈ Finset.Icc 1 ((p-1)/2), (F r + F (p-r)) := by
  let q := (p-1)/2
  have heq : p = 2*q+1 := by dsimp [q]; omega
  have hu : Finset.Icc 1 (p-1) = Finset.Icc 1 q ∪ Finset.Icc (q+1) (p-1) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hd : Disjoint (Finset.Icc 1 q) (Finset.Icc (q+1) (p-1)) := by
    apply Finset.disjoint_left.mpr
    intro r hr hs
    simp only [Finset.mem_Icc] at hr hs
    omega
  have hi : ∑ r ∈ Finset.Icc (q+1) (p-1), F r =
      ∑ r ∈ Finset.Icc 1 q, F (p-r) := by
    symm
    apply Finset.sum_bij (fun r _ => p-r)
    · intro r hr
      simp only [Finset.mem_Icc] at hr ⊢
      omega
    · intro r hr s hs he
      simp only [Finset.mem_Icc] at hr hs
      omega
    · intro s hs
      simp only [Finset.mem_Icc] at hs
      refine ⟨p-s, ?_, ?_⟩
      · simp only [Finset.mem_Icc]; omega
      · omega
    · intro r hr
      rfl
  rw [hu, Finset.sum_union hd, hi, ← Finset.sum_add_distrib]

private theorem full_weight (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (h3 : p % 4 = 3) :
    ∑ r ∈ Finset.Icc 1 (p-1), (r:ℤ)*legendreSym p r =
    2 * ∑ r ∈ Finset.Icc 1 ((p-1)/2), (r:ℤ)*legendreSym p r -
    (p:ℤ) * ∑ r ∈ Finset.Icc 1 ((p-1)/2), legendreSym p r := by
  rw [split_sum p h3]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  have hrp : r ≤ p := by simp only [Finset.mem_Icc] at hr; omega
  rw [Nat.cast_sub hrp, sym_neg p hp h3]
  ring
private theorem even_odd_sum (p : ℕ) (h3 : p % 4 = 3) (F : ℕ → ℤ) :
    ∑ r ∈ Finset.Icc 1 (p-1), F r =
      ∑ r ∈ Finset.Icc 1 ((p-1)/2), (F (2*r) + F (p-2*r)) := by
  let q := (p-1)/2
  have heq : p = 2*q+1 := by dsimp [q]; omega
  let s := (Finset.Icc 1 q) ×ˢ (Finset.univ : Finset Bool)
  have hs : (∑ t ∈ s, F (if t.2 then p-2*t.1 else 2*t.1)) =
      ∑ r ∈ Finset.Icc 1 (p-1), F r := by
    apply Finset.sum_bij (fun t _ => if t.2 then p-2*t.1 else 2*t.1)
    · intro t ht
      simp only [s, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true] at ht
      simp only [Finset.mem_Icc]
      rcases ht with ⟨hlo, hhi⟩
      cases hb : t.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · intro t ht u hu he
      simp only [s, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true] at ht hu
      rcases t with ⟨r, b⟩
      rcases u with ⟨v, c⟩
      cases b <;> cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] at he ⊢ <;> congr <;> omega
    · intro r hr
      simp only [Finset.mem_Icc] at hr
      by_cases hr2 : r % 2 = 0
      · refine ⟨(r/2,false), ?_, ?_⟩
        · simp only [s, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]; omega
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · refine ⟨((p-r)/2,true), ?_, ?_⟩
        · simp only [s, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]; omega
        · simp only [↓reduceIte]; omega
    · intro t ht
      rfl
  rw [← hs]
  simp [s, q, Finset.sum_product, add_comm]
private theorem doubled_weight (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (h3 : p % 4 = 3) :
    ∑ r ∈ Finset.Icc 1 (p-1), (r:ℤ)*legendreSym p r =
    4 * legendreSym p 2 * ∑ r ∈ Finset.Icc 1 ((p-1)/2), (r:ℤ)*legendreSym p r -
    (p:ℤ) * legendreSym p 2 * ∑ r ∈ Finset.Icc 1 ((p-1)/2), legendreSym p r := by
  rw [even_odd_sum p h3]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  have hrp : 2*r ≤ p := by simp only [Finset.mem_Icc] at hr; omega
  rw [Nat.cast_sub hrp, sym_neg p hp h3]
  simp only [Nat.cast_mul, Nat.cast_ofNat, legendreSym.mul]
  ring

private theorem two_sq (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : (legendreSym p 2)^2 = 1 := by
  have hn : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    have := (Nat.dvd_prime Nat.prime_two).mp hd
    rcases this with h | h
    · exact (Nat.Prime.ne_one (Fact.out : p.Prime)) h
    · exact hp h
  rcases legendreSym.eq_one_or_neg_one (p:=p) (a:=2) (by simpa using hn) with h | h <;> rw [h] <;> norm_num



/-- **Exercise 8(a)** (Apostol Ch.9, Ex. 8).
Let `p` be an odd prime with `p ≡ 3 (mod 4)`, and let `q = (p-1)/2`.  Then
`{1 - 2(2 | p)}·∑_{r=1}^{q} r·(r | p) = p·((1 - (2 | p))/2)·∑_{r=1}^{q} (r | p)`. -/
theorem statement_a (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (h3 : p % 4 = 3) :
    (1 - 2 * legendreSym p 2) *
        ∑ r ∈ Finset.Icc 1 ((p - 1) / 2), (r : ℤ) * legendreSym p r =
      (p : ℤ) * ((1 - legendreSym p 2) / 2) *
        ∑ r ∈ Finset.Icc 1 ((p - 1) / 2), legendreSym p r := by
  have h1 := full_weight p hp h3
  have h2 := doubled_weight p hp h3
  have hc := two_sq p hp
  have hf : (legendreSym p 2 - 1) * (legendreSym p 2 + 1) = 0 := by nlinarith [hc]
  rcases mul_eq_zero.mp hf with h | h
  · have he : legendreSym p 2 = 1 := by linarith
    rw [he] at h2 ⊢
    norm_num
    nlinarith
  · have he : legendreSym p 2 = -1 := by linarith
    rw [he] at h2 ⊢
    norm_num
    nlinarith

/-- **Exercise 8(b)** (Apostol Ch.9, Ex. 8).
Under the same hypotheses (`p ≡ 3 (mod 4)`, `q = (p-1)/2`),
`{(2 | p) - 2}·∑_{r=1}^{p-1} r·(r | p) = p·∑_{r=1}^{q} (r | p)`. -/
theorem statement_b (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (h3 : p % 4 = 3) :
    (legendreSym p 2 - 2) *
        ∑ r ∈ Finset.Icc 1 (p - 1), (r : ℤ) * legendreSym p r =
      (p : ℤ) * ∑ r ∈ Finset.Icc 1 ((p - 1) / 2), legendreSym p r := by
  have h1 := full_weight p hp h3
  have h2 := doubled_weight p hp h3
  have hc := two_sq p hp
  have hc1 : legendreSym p 2 = 1 ∨ legendreSym p 2 = -1 := by
    have hf : (legendreSym p 2 - 1) * (legendreSym p 2 + 1) = 0 := by nlinarith [hc]
    rcases mul_eq_zero.mp hf with h | h
    · left; linarith
    · right; linarith
  rcases hc1 with hc1 | hc1 <;> rw [hc1] at h2 ⊢ <;> nlinarith

end Apostol_Ch9_Ex8
