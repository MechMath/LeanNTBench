/- @problem
id:          NT-0228
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 2.20
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_2_20.lean
status:      staging
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/238
upstream:
reviewed_by:
defects:
-/
import Mathlib

open scoped BigOperators

namespace ENT_2_ex20

/-- (J&J, Ex 2.20, first part)
"Show that if $n, q \ge 1$ then the number of multiples of $q$ among
$1, 2, \ldots, n$ is $\lfloor n/q \rfloor$."

`n / q` is `ℕ`-division, which is exactly $\lfloor n/q \rfloor$. -/
theorem statement_a (n q : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q) :
    ((Finset.Icc 1 n).filter fun m => q ∣ m).card = n / q := by
  classical
  have hset : (Finset.Icc 1 n).filter (fun m => q ∣ m) =
      (Finset.Icc 1 (n / q)).image (fun k => q * k) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hm1, hmn⟩, hdiv⟩
      obtain ⟨k, hkm⟩ := hdiv
      have hk0 : k ≠ 0 := by
        intro hk
        simp [hk] at hkm
        omega
      have hkpos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      subst m
      refine ⟨k, ⟨hkpos, ?_⟩, rfl⟩
      · rw [Nat.le_div_iff_mul_le hq]
        nlinarith [Nat.mul_comm q k]
    · rintro ⟨k, ⟨hk1, hkq⟩, rfl⟩
      constructor
      · constructor
        · nlinarith
        · rw [Nat.le_div_iff_mul_le hq] at hkq
          nlinarith [Nat.mul_comm q k]
      · exact ⟨k, rfl⟩
  rw [hset, Finset.card_image_of_injOn]
  · simp
  · intro a ha b hb hab
    exact Nat.mul_left_cancel (by omega) hab

/-- (J&J, Ex 2.20, second part)
"Hence show that if $p$ is prime and $p^e \,\Vert\, n!$, then
$e = \lfloor n/p \rfloor + \lfloor n/p^2 \rfloor + \lfloor n/p^3 \rfloor + \cdots$"
(Legendre's formula).  Here $p^e \Vert m$ means $p^e \mid m$ and
$p^{e+1} \nmid m$ (J&J §2.2).

The infinite sum has only finitely many non-zero terms; it is truncated at
$i = n$, which is safe since $p^i > n$ (hence $\lfloor n/p^i \rfloor = 0$)
for all $i > n$. -/
theorem statement_b (n p e : ℕ) (hp : Nat.Prime p)
    (hdvd : p ^ e ∣ Nat.factorial n) (hndvd : ¬ p ^ (e + 1) ∣ Nat.factorial n) :
    e = ∑ i ∈ Finset.Icc 1 n, n / p ^ i := by
  letI : Fact p.Prime := ⟨hp⟩
  have hval : padicValNat p (Nat.factorial n) = e := by
    have hle : e ≤ padicValNat p (Nat.factorial n) :=
      (padicValNat_dvd_iff_le (Nat.factorial_ne_zero n)).mp hdvd
    have hnot : ¬ e + 1 ≤ padicValNat p (Nat.factorial n) := by
      intro h
      apply hndvd
      exact (padicValNat_dvd_iff_le (Nat.factorial_ne_zero n)).mpr h
    omega
  have hbound : Nat.log p n < n + 1 := by
    exact Nat.lt_succ_of_le (Nat.log_le_self p n)
  rw [← hval, padicValNat_factorial hbound]
  rw [show Finset.Ico 1 (n + 1) = Finset.Icc 1 n by
    ext i
    simp [Finset.mem_Ico, Finset.mem_Icc]]

end ENT_2_ex20
