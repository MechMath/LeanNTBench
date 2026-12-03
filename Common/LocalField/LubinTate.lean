import Common.LocalField.NormedIntegers

/-! Concrete formal series and convergent evaluation for Lubin–Tate statements.
Only the objects used in the statements and convergence of their evaluation
are developed here; division and descent are not assumptions. -/

namespace LeanNTBench.LocalField.LubinTate

noncomputable section

/-- The actual valuation ring of a nonarchimedean normed field. -/
abbrev integers (K : Type*) [NormedField K] [IsUltrametricDist K] : Subring K :=
  LeanNTBench.LocalField.normedIntegers K

/-- Formal substitution of a single variable into a multivariable series ring. -/
def inVariable {R : Type*} [CommRing R] {σ : Type*} (i : σ)
    (f : PowerSeries R) : MvPowerSeries σ R :=
  MvPowerSeries.subst (fun _ : Unit => MvPowerSeries.X i) f

/-- A commutative one-dimensional formal group law, given by its actual
bivariate power series, with the defining unit and associativity identities. -/
structure FormalGroup (R : Type*) [CommRing R] where
  series : MvPowerSeries (Fin 2) R
  zero_constant : MvPowerSeries.constantCoeff series = 0
  left_unit : MvPowerSeries.subst ![(0 : PowerSeries R), PowerSeries.X] series =
    PowerSeries.X
  right_unit : MvPowerSeries.subst ![PowerSeries.X, (0 : PowerSeries R)] series =
    PowerSeries.X
  comm : MvPowerSeries.subst ![MvPowerSeries.X 1, MvPowerSeries.X 0] series = series
  assoc :
    (MvPowerSeries.subst
      ![MvPowerSeries.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1] series,
        MvPowerSeries.X 2] series : MvPowerSeries (Fin 3) R) =
    MvPowerSeries.subst
      ![MvPowerSeries.X 0,
        MvPowerSeries.subst ![MvPowerSeries.X 1, MvPowerSeries.X 2] series] series

/-- A Lubin–Tate series and its formal group. The endomorphism is the actual
series `e`, with linear coefficient π and residue X^q. The formal identity
pins it to the group law; no torsion-point, division or descent property is
included in this data. -/
structure GroupData (R : Type*) [CommRing R] [IsLocalRing R] (π : R) where
  formalGroup : FormalGroup R
  e : PowerSeries R
  constant_zero : PowerSeries.constantCoeff e = 0
  linear : PowerSeries.coeff 1 e = π
  residue : PowerSeries.map (IsLocalRing.residue R) e =
    PowerSeries.X ^ Nat.card (IsLocalRing.ResidueField R)
  endomorphism :
    MvPowerSeries.subst (fun _ : Unit => formalGroup.series) e =
      MvPowerSeries.subst ![inVariable 0 e, inVariable 1 e] formalGroup.series

variable {K C : Type*} [NormedField K] [IsUltrametricDist K] [NormedField C]

/-- Coefficients are sent along the actual field embedding. -/
def coefficientMap (ι : K →+* C) : integers K →+* C :=
  ι.comp (integers K).subtype

/-- Analytic evaluation on the open unit disc, as the sum of the actual
coefficients. The convergence theorem below prevents default nonsummable
`tsum` values from being used at points in the statement. -/
def evaluate (ι : K →+* C) (g : PowerSeries (integers K)) (x : C) : C :=
  ∑' n : ℕ, coefficientMap ι (PowerSeries.coeff n g) * x ^ n

/-- Evaluation of the actual bivariate group law on two points. -/
def evaluate₂ (ι : K →+* C) (F : MvPowerSeries (Fin 2) (integers K))
    (x y : C) : C :=
  ∑' ij : ℕ × ℕ, coefficientMap ι
    (MvPowerSeries.coeff (Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2) F) *
      x ^ ij.1 * y ^ ij.2

variable [CompleteSpace C]

theorem evaluation_summable (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (g : PowerSeries (integers K)) {x : C} (hx : ‖x‖ < 1) :
    Summable (fun n : ℕ => coefficientMap ι (PowerSeries.coeff n g) * x ^ n) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg x) hx)
  intro n
  rw [norm_mul, norm_pow]
  have hc : ‖coefficientMap ι (PowerSeries.coeff n g)‖ ≤ 1 := by
    rw [coefficientMap, RingHom.comp_apply, hι]
    exact (PowerSeries.coeff n g).property
  simpa using mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg x) n)

/-- The bivariate evaluation also converges on the open bidisc. -/
theorem evaluation₂_summable (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (F : MvPowerSeries (Fin 2) (integers K)) {x y : C}
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    Summable (fun ij : ℕ × ℕ => coefficientMap ι
      (MvPowerSeries.coeff (Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2) F) *
        x ^ ij.1 * y ^ ij.2) := by
  have hgeom := (summable_geometric_of_lt_one (norm_nonneg x) hx).mul_of_nonneg
    (summable_geometric_of_lt_one (norm_nonneg y) hy)
    (fun n => pow_nonneg (norm_nonneg x) n)
    (fun n => pow_nonneg (norm_nonneg y) n)
  apply Summable.of_norm_bounded hgeom
  intro ij
  simp only [norm_mul, norm_pow]
  have hc : ‖coefficientMap ι
      (MvPowerSeries.coeff (Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2) F)‖ ≤ 1 := by
    rw [coefficientMap, RingHom.comp_apply, hι]
    exact (MvPowerSeries.coeff _ F).property
  calc
    _ ≤ (1 * ‖x‖ ^ ij.1) * ‖y‖ ^ ij.2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg x) ij.1))
        (pow_nonneg (norm_nonneg y) ij.2)
    _ = _ := by simp

/-- The formal group law takes the open unit bidisc to the open unit disc,
so its value is a legitimate argument of a further convergent evaluation. -/
theorem evaluate₂_norm_lt_one [IsUltrametricDist C]
    (ι : K →+* C) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (F : FormalGroup (integers K)) {x y : C}
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖evaluate₂ ι F.series x y‖ < 1 := by
  have hb : ‖evaluate₂ ι F.series x y‖ ≤ max ‖x‖ ‖y‖ := by
    apply le_of_tendsto' (evaluation₂_summable ι hι F.series hx hy).hasSum.norm
    intro s
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      ((norm_nonneg x).trans (le_max_left _ _))
    intro ij _
    have hc : ‖coefficientMap ι
        (MvPowerSeries.coeff (Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2)
          F.series)‖ ≤ 1 := by
      rw [coefficientMap, RingHom.comp_apply, hι]
      exact (MvPowerSeries.coeff _ F.series).property
    rcases ij with ⟨i, j⟩
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j
        simp [MvPowerSeries.coeff_zero_eq_constantCoeff, F.zero_constant]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
        simp only [pow_zero, mul_one, norm_mul, norm_pow]
        calc
          _ ≤ 1 * ‖y‖ ^ (j + 1) :=
            mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg y) _)
          _ ≤ ‖y‖ := by
            simp only [one_mul, pow_succ]
            exact mul_le_of_le_one_left (norm_nonneg y)
              (pow_le_one₀ (norm_nonneg y) hy.le)
          _ ≤ _ := le_max_right _ _
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      simp only [norm_mul, norm_pow]
      calc
        _ ≤ (1 * ‖x‖ ^ (i + 1)) * 1 :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg x) _))
            (pow_le_one₀ (norm_nonneg y) hy.le)
            (pow_nonneg (norm_nonneg y) _) (by positivity)
        _ ≤ ‖x‖ := by
          simp only [one_mul, mul_one, pow_succ]
          exact mul_le_of_le_one_left (norm_nonneg x)
            (pow_le_one₀ (norm_nonneg x) hx.le)
        _ ≤ _ := le_max_left _ _
  exact hb.trans_lt (max_lt hx hy)

/-- The first division points are precisely the roots of the actual
Lubin–Tate series in the open unit disc. -/
def divisionPoints [IsLocalRing (integers K)] {π : integers K}
    (L : GroupData (integers K) π) (ι : K →+* C) : Set C :=
  {x | ‖x‖ < 1 ∧ evaluate ι L.e x = 0}

end
end LeanNTBench.LocalField.LubinTate
