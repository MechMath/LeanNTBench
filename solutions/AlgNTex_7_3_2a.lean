import Mathlib

namespace AlgNTex_7_3_2a

/-- Let $p$ and $q$ be odd primes. If $q \equiv 1 \pmod 4$,
quadratic residuosity of $q$ modulo $p$ is determined by $p$ modulo $q$. -/
theorem algNTex_7_3_2a (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : p ≠ 2) (hq : q % 4 = 1) :
    legendreSym p q = 1 ↔ ∃ r : ℕ, legendreSym q r = 1 ∧ p ≡ r [ZMOD q] := by
  have hrec : legendreSym p (q : ℤ) = legendreSym q (p : ℤ) :=
    legendreSym.quadratic_reciprocity_one_mod_four hq hp
  constructor
  · intro h
    exact ⟨p, hrec.symm ▸ h, rfl⟩
  · rintro ⟨r, hr, hmod⟩
    have hcast : (p : ZMod q) = (r : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff p r q).mpr (Int.natCast_modEq_iff.mp hmod)
    have hsym : legendreSym q (p : ℤ) = legendreSym q (r : ℤ) := by
      simpa [legendreSym] using congrArg (quadraticChar (ZMod q)) hcast
    rw [hrec, hsym]
    exact hr

end AlgNTex_7_3_2a
