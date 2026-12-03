import solutions.ProofSupport.NT9028QuadraticEquiv

namespace NT9028Arithmetic

theorem three_not_dvd_x (d g : ℕ) (x : ℤ) (hg_odd : Odd g) (hg_gt1 : 1 < g)
    (hd_eq : (d : ℤ) = 3 ^ g - x ^ 2) (hd_sqfree : Squarefree d) :
    ¬ (3 : ℤ) ∣ x := by
  intro hx
  have hg3 : 3 ≤ g := by
    rcases hg_odd with ⟨k, hk⟩
    omega
  have h9g : (9 : ℤ) ∣ 3 ^ g := by
    have hpow : (3 : ℤ) ^ 2 ∣ 3 ^ g := pow_dvd_pow 3 (by omega : 2 ≤ g)
    simpa using hpow
  have h9x : (9 : ℤ) ∣ x ^ 2 := by
    obtain ⟨y, rfl⟩ := hx
    refine ⟨y ^ 2, ?_⟩
    ring
  have h9d : (9 : ℤ) ∣ d := by
    rw [hd_eq]
    exact dvd_sub h9g h9x
  have h9dn : 9 ∣ d := by exact_mod_cast h9d
  exact (Nat.squarefree_iff_prime_squarefree.mp hd_sqfree 3 (by norm_num))
    (by simpa using h9dn)

theorem d_mod_four (d g : ℕ) (x : ℤ) (hg_odd : Odd g) (hx_odd : Odd x)
    (hd_eq : (d : ℤ) = 3 ^ g - x ^ 2) : d % 4 = 2 := by
  have h3 : (3 : ℤ) ^ g % 4 = 3 := by
    obtain ⟨n, rfl⟩ := hg_odd
    rw [pow_add, pow_mul]
    have h9 : ∀ n : ℕ, (9 : ℤ) ^ n % 4 = 1 := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ih =>
        rw [pow_succ, Int.mul_emod, ih]
        norm_num
    change ((9 : ℤ) ^ n * 3) % 4 = 3
    rw [Int.mul_emod, h9]
    norm_num
  have hx : x ^ 2 % 4 = 1 := Int.sq_mod_four_eq_one_of_odd hx_odd
  have hi : (d : ℤ) % 4 = 2 := by
    rw [hd_eq, Int.sub_emod, h3, hx]
    decide
  exact_mod_cast hi

end NT9028Arithmetic
