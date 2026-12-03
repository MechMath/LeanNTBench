import Mathlib



/- ═══════════ [AM 6.1] surjective/injective endomorphisms of Noetherian/Artinian
   modules (Ch 6, Ex 1) ═══════════ -/

namespace AM_6_ex1

/-- **A&M, Ch 6, Ex 1(a).** "Let `M` be a Noetherian `A`-module and
`u : M → M` a module homomorphism. If `u` is surjective, then `u` is an
isomorphism." -/
theorem statement_a {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [IsNoetherian A M] (u : M →ₗ[A] M) (hu : Function.Surjective u) :
    Function.Bijective u := by
  refine ⟨?_, hu⟩
  intro x y hxy
  have hkerAll :=
    (monotone_stabilizes_iff_noetherian (R := A) (M := M)).mpr inferInstance u.iterateKer
  obtain ⟨n, hn⟩ := hkerAll
  have hker : LinearMap.ker (u ^ n) = LinearMap.ker (u ^ (n + 1)) := by
    simpa [LinearMap.iterateKer] using hn (n + 1) (Nat.le_succ n)
  have hz : u (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  obtain ⟨w, hw⟩ := (Module.End.iterate_surjective hu n) (x - y)
  have hwnext : (u ^ (n + 1)) w = 0 := by
    rw [Module.End.iterate_succ']
    simp [LinearMap.comp_apply, hw, hz]
  have hwn : w ∈ LinearMap.ker (u ^ n) := by
    rw [hker]
    exact LinearMap.mem_ker.mpr hwnext
  have hzero : x - y = 0 := by
    have hwzero : (u ^ n) w = 0 := LinearMap.mem_ker.mp hwn
    rw [hw] at hwzero
    exact hwzero
  exact sub_eq_zero.mp hzero

/-- **A&M, Ch 6, Ex 1(b).** "If `M` is Artinian and `u` is injective, then
again `u` is an isomorphism." -/
theorem statement_b {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [IsArtinian A M] (u : M →ₗ[A] M) (hu : Function.Injective u) :
    Function.Bijective u := by
  refine ⟨hu, ?_⟩
  obtain ⟨n, hn⟩ :=
    (monotone_stabilizes_iff_artinian (R := A) (M := M)).mpr inferInstance u.iterateRange
  have hrange : LinearMap.range (u ^ n) = LinearMap.range (u ^ (n + 1)) := by
    simpa [LinearMap.iterateRange] using hn (n + 1) (Nat.le_succ n)
  intro y
  have hy : (u ^ n) y ∈ LinearMap.range (u ^ (n + 1)) := by
    rw [← hrange]
    exact LinearMap.mem_range_self (u ^ n) y
  obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hy
  have heq : (u ^ n) (u x) = (u ^ n) y := by
    calc
      (u ^ n) (u x) = (u ^ (n + 1)) x := by
        rw [Module.End.iterate_succ]
        rfl
      _ = (u ^ n) y := hx
  exact ⟨x, Module.End.iterate_injective hu n heq⟩
end AM_6_ex1
