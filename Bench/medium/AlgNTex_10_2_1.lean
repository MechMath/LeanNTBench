/- @problem
id:          NT-9001
book:        Murty
source:      Murty & Esmonde, Problems in Algebraic Number Theory, Exercise 10.2.1
difficulty:  medium
origin:      LeanANT@043bb01:LeanANT/AlgNTex_10_2_1.lean
status:      accepted
targets:     instIrreducible, algNTex_10_2_1
interface:   none
issue:
upstream:    https://github.com/ahhwuhu/LeanANT/issues/86 https://github.com/ahhwuhu/LeanANT/pull/150
reviewed_by: @jjaassoonn @ryfeng78
defects:
-/
import Mathlib

namespace AlgNTex_10_2_1

open NumberField Polynomial

variable (d : ℤ) [hd_sqf : Fact (Squarefree d)] [hd_ne_one : Fact (d ≠ 1)]

/-- The minimal polynomial $f$ of $\sqrt{d}$ over $\mathbb{Q}$ studying in this problem. -/
noncomputable abbrev f : ℚ[X] := X ^ 2 - C (d : ℚ)

/-- The minimal polynomial $f$ is irreducible. -/
instance instIrreducible (d : ℤ) [hd_sqf : Fact (Squarefree d)] [hd_ne_one : Fact (d ≠ 1)] : Fact (Irreducible (f d)) where
  out := sorry

/-- The field of adjoining a root of $f$. -/
noncomputable abbrev K := AdjoinRoot (f d)

/-- The sequence $a_n$ of the number of ideals in $\mathcal{O}_K$ of norm $n$. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card {I : Ideal (𝓞 (K d)) // Ideal.absNorm I = n}

/--
Let $K = \mathbb{Q}(\sqrt{d})$ with $d$ squarefree, and denote by $a_{n}$ the number of ideals
in $\mathcal{O}\_{K}$ of norm $n$. Show that $a_{n}$ is multiplicative.
(That is, prove that if $(n, m) = 1$, then $a_{nm} = a_{n}a_{m}$.)
-/
theorem algNTex_10_2_1 {m n : ℕ} (h : m.Coprime n) : a d (m * n) = a d m * a d n := by sorry

end AlgNTex_10_2_1
