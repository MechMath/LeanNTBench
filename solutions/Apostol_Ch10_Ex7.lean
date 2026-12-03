import Mathlib

open scoped Classical

/-! ### Exercise 10.7 -/
namespace Apostol_Ch10_Ex7

/-- Exercise 7.  Let `S_n(p) = ∑_{k=1}^{p-1} kⁿ`, where `p` is an odd prime and
`n ≥ 1`.  Then
`S_n(p) ≡ 0 (mod p)`  if `n ≢ 0 (mod p-1)` (equivalently `(p-1) ∤ n)`, and
`S_n(p) ≡ -1 (mod p)` if `n ≡ 0 (mod p-1)` (equivalently `(p-1) ∣ n)`.

In LaTeX: with `S_n(p) = \sum_{k=1}^{p-1} k^{n}`,
`S_n(p) \equiv \begin{cases} 0 \pmod p & \text{if } (p-1)\nmid n,\\
-1 \pmod p & \text{if } (p-1)\mid n. \end{cases}`

(Apostol Ch.10, Ex. 7) -/
theorem statement (p : ℕ) (hp : p.Prime) (hodd : Odd p) (n : ℕ) (hn : 1 ≤ n) :
    ((¬ (p - 1) ∣ n) →
        (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℤ) ^ n) ≡ 0 [ZMOD p]) ∧
    ((p - 1) ∣ n →
        (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℤ) ^ n) ≡ -1 [ZMOD p]) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let K := ZMod p
  have hsumUnits : (∑ u : Kˣ, ((u : K) ^ n)) = if p - 1 ∣ n then -1 else 0 := by
    simpa [K, ZMod.card] using (FiniteField.sum_pow_units (K := K) n)
  let e : {k : ℕ // k ∈ Finset.Icc 1 (p - 1)} ≃ Kˣ :=
    { toFun := fun k =>
        ZMod.unitOfCoprime k.1 <| Nat.coprime_comm.mpr <| hp.coprime_iff_not_dvd.mpr (by
          intro hdiv
          have hk := Finset.mem_Icc.mp k.2
          have hle : p ≤ k.1 := Nat.le_of_dvd (by omega) hdiv
          omega)
      invFun := fun u =>
        ⟨(u : K).val, Finset.mem_Icc.mpr ⟨ZMod.val_pos.mpr (Units.ne_zero u), by
          have hv := ZMod.val_lt (u : K)
          omega⟩⟩
      left_inv := by
        intro k
        apply Subtype.ext
        change ((ZMod.unitOfCoprime k.1 _ : Kˣ) : K).val = k.1
        rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt]
        have hk := Finset.mem_Icc.mp k.2
        omega
      right_inv := by
        intro u
        apply Units.ext
        rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val] }
  have hsumZ :
      (∑ k ∈ Finset.Icc 1 (p - 1), ((k : K) ^ n)) = ∑ u : Kˣ, ((u : K) ^ n) := by
    rw [← Finset.sum_attach]
    exact Fintype.sum_equiv e (fun k => ((k.1 : K) ^ n)) (fun u => ((u : K) ^ n)) (by
      intro k
      simp [e, ZMod.coe_unitOfCoprime])
  let S : ℤ := ∑ k ∈ Finset.Icc 1 (p - 1), (k : ℤ) ^ n
  have hcast : (S : K) = if p - 1 ∣ n then -1 else 0 := by
    calc
      _ = ∑ k ∈ Finset.Icc 1 (p - 1), ((k : K) ^ n) := by
        change (Int.castRingHom K) (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℤ) ^ n) = _
        rw [map_sum]
        simp
      _ = ∑ u : Kˣ, ((u : K) ^ n) := hsumZ
      _ = if p - 1 ∣ n then -1 else 0 := hsumUnits
  constructor
  · intro hnot
    have hzero : (S : K) = 0 := by simpa [hnot] using hcast
    exact (ZMod.intCast_eq_intCast_iff S 0 p).mp (by simpa using hzero)
  · intro hdiv
    have hone : (S : K) = -1 := by simpa [hdiv] using hcast
    exact (ZMod.intCast_eq_intCast_iff S (-1) p).mp (by simpa using hone)

end Apostol_Ch10_Ex7
