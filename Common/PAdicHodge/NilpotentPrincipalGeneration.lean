import Mathlib

/-! A nilpotent principal thickening with a coefficient-field section is
finitely generated as a module. No linear independence is asserted. -/
namespace LeanNTBench.PAdicHodge
noncomputable section
variable (k R : Type*) [CommRing k] [CommRing R] [Algebra k R]
variable (q : R →+* k) (hq : q.comp (algebraMap k R) = RingHom.id k)
variable (π : R) (hker : RingHom.ker q = Ideal.span {π})

/-- The span of the powers below `n`. -/
def powerSpan (n : ℕ) : Submodule k R :=
  Submodule.span k {x | ∃ i : ℕ, i < n ∧ x = π ^ i}

private theorem powerSpan_mono (n : ℕ) :
    powerSpan k R π n ≤ powerSpan k R π (n + 1) := by
  apply Submodule.span_mono
  rintro x ⟨i, hi, rfl⟩
  exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩

private theorem powerSpan_pow_mem (n : ℕ) :
    π ^ n ∈ powerSpan k R π (n + 1) :=
  Submodule.subset_span ⟨n, Nat.lt_succ_self n, rfl⟩

include q hq hker

private theorem powerSpan_approx (n : ℕ) (x : R) :
    ∃ y : R, y ∈ powerSpan k R π n ∧ ∃ z : R, x = y + π ^ n * z := by
  induction n generalizing x with
  | zero => exact ⟨0, (powerSpan k R π 0).zero_mem, x, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy, z, hz⟩ := ih x
    have hzero : q (z - algebraMap k R (q z)) = 0 := by
      rw [map_sub]
      have he := congrArg (fun f : k →+* k => f (q z)) hq
      change q (algebraMap k R (q z)) = q z at he
      rw [he, sub_self]
    have hmem : z - algebraMap k R (q z) ∈ Ideal.span {π} := by
      rw [← hker]
      exact hzero
    obtain ⟨w, hw⟩ := (Ideal.mem_span_singleton.mp hmem)
    refine ⟨y + (q z) • π ^ n, ?_, w, ?_⟩
    · exact Submodule.add_mem _ ((powerSpan_mono k R π n) hy)
        (Submodule.smul_mem _ (q z) (powerSpan_pow_mem k R π n))
    · rw [hz]
      simp only [Algebra.smul_def]
      calc
        y + π ^ n * z = y + π ^ n *
            (algebraMap k R (q z) + π * w) := by rw [← hw]; ring
        _ = y + algebraMap k R (q z) * π ^ n + π ^ (n + 1) * w := by
          rw [pow_succ]
          ring

/-- Powers below the nilpotence exponent generate the whole thickening. -/
theorem powerSpan_eq_top (e : ℕ) (hπ : π ^ e = 0) :
    powerSpan k R π e = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨y, hy, z, hz⟩ := powerSpan_approx k R q hq π hker e x
  rw [hπ, zero_mul, add_zero] at hz
  exact hz ▸ hy

end
end LeanNTBench.PAdicHodge
