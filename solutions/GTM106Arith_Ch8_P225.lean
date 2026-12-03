/- @problem
id:          NT-0177
book:        GTM106_Arith
source:      Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. 3/5/7/8, P225
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/GTM106Arith_Ch8_P225.lean
status:      staging
targets:     ext_formula_5_2, ext_formula_5_2_finite
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/187
upstream:
reviewed_by:
defects:
-/
import Mathlib

set_option maxErrors 800

namespace GTM106.NumberTheoryBenchmark.Ch8

open scoped Classical
open WeierstrassCurve NumberField

/-! ## §VIII.5 Heights on Projective Space -/

/-- (P225, Formula 5.2, **Extension Formula**).  *Let `L/K/ℚ` be a tower of number
fields, and let `M_K`, `M_L` be complete sets of inequivalent absolute values on
`K`, `L`.  For `v ∈ M_K` with local degree `n_v = [K_v : ℚ_v]`,*
`∑_{w ∈ M_L, w | v} n_w = [L : K] · n_v`,
*where `w | v` means `w` restricted to `K` equals `v`.*

FIDELITY (audit / correction): the book's `M_K`, `M_L` are complete sets of
**all** places — finite *and* infinite — so Formula 5.2 ranges over both kinds.
We split it into two faithful companion theorems:

* `ext_formula_5_2` (this one) handles the **infinite** places: `n_v = mult v`
  via `InfinitePlace.mult`, `w | v` is `w.comap (algebraMap K L) = v`, and
  `[L:K]` is `Module.finrank K L`.
* `ext_formula_5_2_finite` (below) handles the **finite** places: a finite
  place of `K` is a nonzero prime (maximal) ideal `p` of `𝓞 K`, and the local
  degree of a place `P | p` is `e_P · f_P` (ramification × inertia), so the
  formula reads `∑_{P | p} e_P f_P = [L:K]` via `Ideal.sum_ramification_inertia`.

Together the two theorems state Formula 5.2 over all of `M_K`. -/
theorem ext_formula_5_2 (K L : Type*) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (v : InfinitePlace K) :
    (∑ w : InfinitePlace L with w.comap (algebraMap K L) = v, (w.mult : ℕ))
      = Module.finrank K L * v.mult := by
  classical
  by_cases hv : v.IsReal
  · have h := NumberField.InfinitePlace.unramifedPlacesOver_ncard_add_eq_finrank
      (K := K) (L := L) (v := v)
    let F : Finset (InfinitePlace L) := Finset.univ.filter
      (fun w => w.comap (algebraMap K L) = v)
    have hreal (w : InfinitePlace L) (hw : w ∈ F) :
        (w.IsUnramified K ↔ w.IsReal) := by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp [InfinitePlace.IsUnramified, hw, InfinitePlace.mult, hv]
    have hPlaces {w : InfinitePlace L} (hw : w.comap (algebraMap K L) = v) :
        w ∈ InfinitePlace.placesOver L v := by
      change AbsoluteValue.LiesOver w.1 v.1
      constructor
      apply AbsoluteValue.ext
      intro x
      exact congrArg (fun z : InfinitePlace K => z.1 x) hw
    have hU : InfinitePlace.unramifiedPlacesOver L v =
        ↑(F.filter (fun w => w.IsReal)) := by
      ext w
      constructor
      · intro hu
        change w ∈ InfinitePlace.placesOver L v ∧ w.IsUnramified K at hu
        letI : AbsoluteValue.LiesOver w.1 v.1 := hu.1
        have hf : w.comap (algebraMap K L) = v :=
          NumberField.InfinitePlace.LiesOver.comap_eq w v
        have hfw : w ∈ F := by simp [F, hf]
        change w ∈ F.filter (fun w => w.IsReal)
        exact Finset.mem_filter.mpr ⟨hfw, (hreal w hfw).mp hu.2⟩
      · intro hw
        change w ∈ F.filter (fun w => w.IsReal) at hw
        rcases Finset.mem_filter.mp hw with ⟨hfw, hr⟩
        have hf : w.comap (algebraMap K L) = v := by simpa [F] using hfw
        exact ⟨hPlaces hf, (hreal w hfw).mpr hr⟩
    have hR : InfinitePlace.ramifiedPlacesOver L v =
        ↑(F.filter (fun w => ¬ w.IsReal)) := by
      ext w
      constructor
      · intro hr
        change w ∈ InfinitePlace.placesOver L v ∧ w.IsRamified K at hr
        letI : AbsoluteValue.LiesOver w.1 v.1 := hr.1
        have hf : w.comap (algebraMap K L) = v :=
          NumberField.InfinitePlace.LiesOver.comap_eq w v
        have hfw : w ∈ F := by simp [F, hf]
        change w ∈ F.filter (fun w => ¬ w.IsReal)
        exact Finset.mem_filter.mpr ⟨hfw, (hreal w hfw).not.mp hr.2⟩
      · intro hr
        change w ∈ F.filter (fun w => ¬ w.IsReal) at hr
        rcases Finset.mem_filter.mp hr with ⟨hfw, hnr⟩
        have hf : w.comap (algebraMap K L) = v := by simpa [F] using hfw
        exact ⟨hPlaces hf, (hreal w hfw).not.mpr hnr⟩
    have hsumU : (F.filter (fun w => w.IsReal)).sum (fun w => w.mult) =
        (InfinitePlace.unramifiedPlacesOver L v).ncard := by
      rw [hU, Set.ncard_coe_finset]
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_congr rfl
      intro w hw
      simp [InfinitePlace.mult, (Finset.mem_filter.mp hw).2]
    have hsumR : (F.filter (fun w => ¬ w.IsReal)).sum (fun w => w.mult) =
      2 * (InfinitePlace.ramifiedPlacesOver L v).ncard := by
      rw [hR, Set.ncard_coe_finset]
      calc
        _ = (F.filter (fun w => ¬ w.IsReal)).sum (fun _ => 2) := by
          apply Finset.sum_congr rfl
          intro w hw
          simp [InfinitePlace.mult, (Finset.mem_filter.mp hw).2]
        _ = 2 * (F.filter (fun w => ¬ w.IsReal)).card := by
          simp [Finset.sum_const, Nat.mul_comm]
    rw [show Finset.univ.filter (fun w : InfinitePlace L =>
      w.comap (algebraMap K L) = v) = F from rfl]
    rw [← Finset.sum_filter_add_sum_filter_not F (fun w => w.IsReal)]
    rw [hsumU, hsumR]
    simpa [InfinitePlace.mult, hv] using h
  · have hvC : v.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hv
    have h := NumberField.InfinitePlace.unramifedPlacesOver_ncard_add_eq_finrank
      (K := K) (L := L) (v := v)
    let F : Finset (InfinitePlace L) := Finset.univ.filter
      (fun w => w.comap (algebraMap K L) = v)
    have hPlaces {w : InfinitePlace L} (hw : w.comap (algebraMap K L) = v) :
        w ∈ InfinitePlace.placesOver L v := by
      change AbsoluteValue.LiesOver w.1 v.1
      constructor
      apply AbsoluteValue.ext
      intro x
      exact congrArg (fun z : InfinitePlace K => z.1 x) hw
    have hcomplex (w : InfinitePlace L) (hw : w ∈ F) : w.IsComplex := by
      have hf : w.comap (algebraMap K L) = v := by simpa [F] using hw
      letI : AbsoluteValue.LiesOver w.1 v.1 := hPlaces hf
      exact NumberField.InfinitePlace.LiesOver.isComplex_of_isComplex_under
        (w := w) (v := v) hvC
    have hU : InfinitePlace.unramifiedPlacesOver L v = (F : Set (InfinitePlace L)) := by
      ext w
      constructor
      · intro hu
        change w ∈ InfinitePlace.placesOver L v ∧ w.IsUnramified K at hu
        letI : AbsoluteValue.LiesOver w.1 v.1 := hu.1
        have hf : w.comap (algebraMap K L) = v :=
          NumberField.InfinitePlace.LiesOver.comap_eq w v
        exact Finset.mem_coe.mpr (by simp [F, hf])
      · intro hw
        have hfw : w ∈ F := by simpa using hw
        have hf : w.comap (algebraMap K L) = v := by simpa [F] using hfw
        have hp := hPlaces hf
        letI : AbsoluteValue.LiesOver w.1 v.1 := hp
        have hu : w.IsUnramified K := by
          rw [InfinitePlace.IsUnramified, hf]
          simp [InfinitePlace.mult,
            InfinitePlace.not_isReal_iff_isComplex.mpr hvC,
            InfinitePlace.not_isReal_iff_isComplex.mpr (hcomplex w hfw)]
        exact ⟨hp, hu⟩
    have hR : InfinitePlace.ramifiedPlacesOver L v = ∅ := by
      ext w
      constructor
      · intro hr
        change w ∈ InfinitePlace.placesOver L v ∧ w.IsRamified K at hr
        letI : AbsoluteValue.LiesOver w.1 v.1 := hr.1
        have hf : w.comap (algebraMap K L) = v :=
          NumberField.InfinitePlace.LiesOver.comap_eq w v
        have hfw : w ∈ F := by simp [F, hf]
        have hu : w.IsUnramified K := by
          rw [InfinitePlace.IsUnramified, hf]
          simp [InfinitePlace.mult,
            InfinitePlace.not_isReal_iff_isComplex.mpr hvC,
            InfinitePlace.not_isReal_iff_isComplex.mpr (hcomplex w hfw)]
        exact (hr.2 hu).elim
      · simp
    have hdeg : (InfinitePlace.unramifiedPlacesOver L v).ncard = Module.finrank K L := by
      simpa [hR] using h
    have hsum : F.sum (fun w => w.mult) =
        2 * (InfinitePlace.unramifiedPlacesOver L v).ncard := by
      calc
        F.sum (fun w => w.mult) = F.sum (fun _ => 2) := by
          apply Finset.sum_congr rfl
          intro w hw
          simp [InfinitePlace.mult,
            InfinitePlace.not_isReal_iff_isComplex.mpr (hcomplex w hw)]
        _ = 2 * F.card := by simp [Finset.sum_const, Nat.mul_comm]
        _ = 2 * (InfinitePlace.unramifiedPlacesOver L v).ncard := by
          rw [hU, Set.ncard_coe_finset]
    rw [show Finset.univ.filter (fun w : InfinitePlace L =>
      w.comap (algebraMap K L) = v) = F from rfl]
    calc
      F.sum (fun w => w.mult) = 2 * (InfinitePlace.unramifiedPlacesOver L v).ncard := hsum
      _ = Module.finrank K L * v.mult := by
        rw [hdeg]
        simp [InfinitePlace.mult, hvC, Nat.mul_comm]

/-- (P225, Formula 5.2, **Extension Formula** — finite-place analogue).  Companion
to `ext_formula_5_2` covering the **finite** places of the tower `L/K` of number
fields.  A finite place of `K` is a nonzero prime (maximal) ideal `p` of the ring
of integers `𝓞 K`; the places `P ∈ M_L` lying over it are the primes of `𝓞 L`
dividing `p` (`primesOverFinset p (𝓞 L)`), and the local degree of `P` is
`e_P · f_P` (ramification index times inertia degree).  Then
`∑_{P | p} e_P · f_P = [L : K]`, the finite-place form of Formula 5.2.

FIDELITY: this is Mathlib's fundamental identity `Ideal.sum_ramification_inertia`;
`e_P = p.ramificationIdx P`, `f_P = p.inertiaDeg P`, and `[L:K]` is
`Module.finrank K L`.  See the note on `ext_formula_5_2` for the split. -/
theorem ext_formula_5_2_finite (K L : Type*) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (p : Ideal (𝓞 K)) [p.IsMaximal] (hp : p ≠ ⊥) :
      (∑ P ∈ primesOverFinset p (𝓞 L),
        p.ramificationIdx P * p.inertiaDeg P)
      = Module.finrank K L := by
  classical
  exact Ideal.sum_ramification_inertia (𝓞 L) K L hp

end GTM106.NumberTheoryBenchmark.Ch8
