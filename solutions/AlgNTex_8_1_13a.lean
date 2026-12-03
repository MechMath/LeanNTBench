import Mathlib

namespace AlgNTex_8_1_13a

open NumberField Polynomial

/-- Show that, if $\alpha \in K$ is a root of a monic polynomial $f \in \mathbb{Z}[x]$
and $f(r) = \pm 1$, for some $r \in \mathbb{Z}$, then $\alpha - r$ is a unit in $K$. -/
theorem algNTex_8_1_13a (K : Type*) [Field K] [NumberField K] (a : 𝓞 K)
  (f : ℤ[X]) (hf : f.Monic) (ha : aeval a f = 0) (r : ℤ) (hr : aeval r f = 1 ∨ aeval r f = -1) :
  IsUnit <| a - r := by
  have heval : eval r f = 1 ∨ eval r f = -1 := by simpa using hr
  obtain ⟨g, hg⟩ := X_sub_C_dvd_sub_C_eval (a := r) (p := f)
  have hident : -((eval r f : ℤ) : 𝓞 K) = (a - r) * aeval a g := by
    have h := congrArg (aeval a) hg
    simpa [ha] using h
  apply isUnit_iff_dvd_one.mpr
  rcases heval with heval | heval
  · refine ⟨-(aeval a g), ?_⟩
    rw [heval] at hident
    simp at hident
    calc
      1 = -((a - r) * aeval a g) := by rw [← hident]; norm_num
      _ = (a - r) * -(aeval a g) := by ring
  · refine ⟨aeval a g, ?_⟩
    rw [heval] at hident
    simpa using hident

end AlgNTex_8_1_13a
