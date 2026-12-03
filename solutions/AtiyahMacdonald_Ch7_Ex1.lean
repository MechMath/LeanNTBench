import Mathlib

/- ═══════════ [AM 7.1] maximal non-finitely-generated ideals are prime; Cohen's
   theorem (Ch 7, Ex 1) ═══════════ -/

namespace AM_7_ex1

/-- **A&M, Ch 7, Ex 1, first part.** "Let `A` be a non-Noetherian ring and let
`Σ` be the set of ideals in `A` which are not finitely generated. Show that `Σ`
has maximal elements …" -/
theorem statement_a {A : Type*} [CommRing A] (hA : ¬ IsNoetherianRing A) :
    ∃ a : Ideal A, ¬ a.FG ∧ ∀ b : Ideal A, ¬ b.FG → a ≤ b → b = a := by
  classical
  have hnot : ¬ ∀ I : Ideal A, I.FG := by
    intro h
    exact hA ((isNoetherianRing_iff_ideal_fg A).2 h)
  obtain ⟨I, hI⟩ := not_forall.mp hnot
  obtain ⟨a, hIa, ha⟩ := zorn_le_nonempty₀ {J : Ideal A | ¬ J.FG}
    (fun C hC hchain J hJ => by
      refine ⟨sSup C, ?_, fun K hK => le_sSup hK⟩
      intro hs
      have hcompact : IsCompactElement (sSup C) := (Submodule.fg_iff_compact _).mp hs
      obtain ⟨K, hK, hle⟩ :=
        (CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le (Ideal A) (sSup C)).mp hcompact C
          ⟨J, hJ⟩ hchain.directedOn le_rfl
      exact hC hK (show K.FG from (hle.antisymm (le_sSup hK)) ▸ hs)) I hI
  exact ⟨a, ha.1, fun b hb hab => (hab.antisymm (ha.2 hb hab)).symm⟩

/-- **A&M, Ch 7, Ex 1, second part.** "… and that the maximal elements of `Σ`
are prime ideals." -/
theorem statement_b {A : Type*} [CommRing A] (hA : ¬ IsNoetherianRing A)
    (a : Ideal A) (ha : ¬ a.FG) (hmax : ∀ b : Ideal A, ¬ b.FG → a ≤ b → b = a) :
    a.IsPrime := by
  exact Ideal.isOka_fg.isPrime_of_maximal_not ⟨ha, fun {b} hb hab => (hmax b hb hab).le⟩

/-- **A&M, Ch 7, Ex 1, conclusion (I. S. Cohen).** "Hence a ring in which every
prime ideal is finitely generated is Noetherian." -/
theorem statement_c {A : Type*} [CommRing A]
    (h : ∀ p : Ideal A, p.IsPrime → p.FG) :
    IsNoetherianRing A := by
  exact IsNoetherianRing.of_prime h

end AM_7_ex1
