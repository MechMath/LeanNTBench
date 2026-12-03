/- @problem
id:          NT-0252
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 10.26
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/JonesJones_Ex_10_26.lean
status:      in-review
targets:     statement, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/262
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace JonesJones_Ex_10_26



open scoped BigOperators

open Filter Topology


/-! ### Exercise 10.26 -/
namespace ENT_10_ex26

/-- `r(n)`: the number of representations of `n` as a sum of two squares, i.e.
the number of pairs `(x, y) ∈ ℤ²` with `x² + y² = n` (order and signs both
counted; thus `r(2) = 4` and `r(p) = 8` for primes `p ≡ 1 mod 4`). -/
noncomputable def r (n : ℕ) : ℕ :=
  Nat.card {q : ℤ × ℤ // q.1 ^ 2 + q.2 ^ 2 = (n : ℤ)}

/-- `r_k(n)`: the number of representations of `n` as a sum of `k` squares, i.e.
the number of `(x₁, …, x_k) ∈ ℤᵏ` with `x₁² + ⋯ + x_k² = n`. -/
noncomputable def rk (k n : ℕ) : ℕ :=
  Nat.card {v : Fin k → ℤ // ∑ i, (v i) ^ 2 = (n : ℤ)}

open MeasureTheory Metric Set
open scoped Pointwise
private def unitBallSet (k : ℕ) : Set (Fin k → ℝ) :=
  WithLp.toLp 2 ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin k)) 1
private theorem mem_unitBallSet (k : ℕ) (v : Fin k → ℝ) :
    v ∈ unitBallSet k ↔ ∑ i, v i ^ 2 ≤ 1 := by
  simp [unitBallSet,EuclideanSpace.closedBall_zero_eq _ zero_le_one]
private theorem unitBall_bounded (k : ℕ) : Bornology.IsBounded (unitBallSet k) := by
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm.toHomeomorph.isCompact_preimage.mpr
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)).isBounded
private theorem unitBall_measurable (k : ℕ) : MeasurableSet (unitBallSet k) :=
  measurableSet_closedBall.preimage (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).measurable
private theorem unitBall_boundary (k : ℕ) : volume (frontier (unitBallSet k))=0 := by
  change volume (frontier ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm.toHomeomorph ⁻¹' closedBall 0 1))=0
  rw [← (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm.toHomeomorph.preimage_frontier]
  change volume (WithLp.toLp 2 ⁻¹' frontier (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1))=0
  rw [(PiLp.volume_preserving_toLp (Fin k)).measure_preimage (isClosed_frontier.measurableSet.nullMeasurableSet)]
  rw [frontier_closedBall _ one_ne_zero]
  exact MeasureTheory.Measure.addHaar_sphere_of_ne_zero volume _ one_ne_zero
private theorem unitBall_nested (k : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    x • unitBallSet k ⊆ y • unitBallSet k := by
  rintro z ⟨v,hv,rfl⟩
  have hy : 0 < y := hx.trans_le hxy
  refine ⟨(x/y) • v, ?_, ?_⟩
  · rw [mem_unitBallSet] at hv ⊢
    simp only [Pi.smul_apply, smul_eq_mul,mul_pow,← Finset.mul_sum]
    have hsum : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hratio : 0 ≤ x/y ∧ x/y ≤ 1 := ⟨by positivity,(div_le_one hy).mpr hxy⟩
    nlinarith [sq_nonneg (x/y),mul_nonneg (sq_nonneg (x/y)) (sub_nonneg.mpr hv)]
  · ext i
    simp only [Pi.smul_apply,smul_eq_mul]
    field_simp
private theorem unitBall_limit (k : ℕ) :
    Tendsto (fun x : ℝ =>
      (Nat.card ↑(unitBallSet k ∩ x⁻¹ •
        (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin k))) : Set (Fin k → ℝ))) : ℝ) / x^k)
      atTop (𝓝 (volume.real (unitBallSet k))) := by
  simpa using tendsto_card_div_pow_atTop_volume' (unitBallSet k)
    (unitBall_bounded k) (unitBall_measurable k) (unitBall_boundary k) (fun {x y} hx hxy => unitBall_nested k hx hxy)

private def intNorm (k : ℕ) (v : Fin k → ℤ) : ℤ := ∑ i, v i ^ 2
private theorem intNorm_nonneg (k : ℕ) (v : Fin k → ℤ) : 0 ≤ intNorm k v :=
  Finset.sum_nonneg fun i _ => sq_nonneg _
private theorem intNorm_coord (k : ℕ) (v : Fin k → ℤ) (i : Fin k) : v i ^ 2 ≤ intNorm k v :=
  Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
private theorem finite_intBall (k n : ℕ) : Finite {v : Fin k → ℤ // intNorm k v ≤ n} := by
  let I := {z : ℤ // -(n:ℤ)-1 ≤ z ∧ z ≤ n+1}
  haveI : Finite I := (Set.finite_Icc (-(n:ℤ)-1) (n+1)).to_subtype
  let f (v : {v : Fin k → ℤ // intNorm k v ≤ n}) : Fin k → I := fun i =>
    ⟨v.1 i,by have := intNorm_coord k v.1 i; have := v.2; constructor <;> nlinarith⟩
  apply Finite.of_injective f
  intro v w h
  apply Subtype.ext
  funext i
  exact congrArg Subtype.val (congrFun h i)
private theorem finite_intSphere (k n : ℕ) : Finite {v : Fin k → ℤ // intNorm k v=n} := by
  haveI := finite_intBall k n
  apply Finite.of_injective (fun v : {v : Fin k → ℤ // intNorm k v=n} =>
    (⟨v.1,v.2.le⟩ : {v : Fin k → ℤ // intNorm k v ≤ n}))
  intro v w h
  exact Subtype.ext (congrArg (fun z : {v : Fin k → ℤ // intNorm k v ≤ n} => z.1) h)
private def ballSigmaEquiv (k n : ℕ) :
    {v : Fin k → ℤ // intNorm k v ≤ n} ≃
      (Σ m : {m : ℕ // m ≤ n}, {v : Fin k → ℤ // intNorm k v=m.1}) where
  toFun v := ⟨⟨(intNorm k v.1).toNat,by omega⟩,v.1,by
    exact (Int.toNat_of_nonneg (intNorm_nonneg k v.1)).symm⟩
  invFun v := ⟨v.2.1,by rw [v.2.2]; exact_mod_cast v.1.2⟩
  left_inv v := rfl
  right_inv v := by
    obtain ⟨⟨m,hm⟩,v,hv⟩ := v
    change intNorm k v=(m:ℤ) at hv
    have hm' : (intNorm k v).toNat=m := by omega
    subst m
    rfl
private theorem ball_card_sum (k n : ℕ) :
    Nat.card {v : Fin k → ℤ // intNorm k v ≤ n} = ∑ m ∈ Finset.range (n+1), rk k m := by
  classical
  haveI (m : ℕ) := finite_intSphere k m
  rw [Nat.card_congr (ballSigmaEquiv k n),Nat.card_sigma]
  exact (Finset.sum_subtype (Finset.range (n+1)) (by simp [Nat.lt_succ_iff])
    (fun m => rk k m)).symm

private theorem unitBall_volume (k : ℕ) (hk : 0 < k) :
    volume.real (unitBallSet k)=Real.pi^((k:ℝ)/2)/Real.Gamma ((k:ℝ)/2+1) := by
  haveI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  rw [measureReal_def,unitBallSet,
    (PiLp.volume_preserving_toLp (Fin k)).measure_preimage measurableSet_closedBall.nullMeasurableSet,
    EuclideanSpace.volume_closedBall]
  simp only [ENNReal.ofReal_one,one_pow,one_mul,Fintype.card_fin]
  rw [ENNReal.toReal_ofReal (by positivity)]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
  congr 1
  ring
private theorem rk_zero (k : ℕ) : rk k 0=1 := by
  let T := {v : Fin k → ℤ // intNorm k v=0}
  haveI : Nonempty T := ⟨⟨0,by simp [intNorm]⟩⟩
  have hz (v : T) : v.1=0 := by
    funext i
    have h := intNorm_coord k v.1 i
    have := v.2
    change v.1 i=0
    nlinarith [sq_nonneg (v.1 i)]
  haveI : Subsingleton T := ⟨fun v w => Subtype.ext ((hz v).trans (hz w).symm)⟩
  exact Nat.card_unique (α:=T)
private theorem ball_card_sum_pos (k n : ℕ) :
    Nat.card {v : Fin k → ℤ // intNorm k v ≤ n}=1+∑ m ∈ Finset.Icc 1 n, rk k m := by
  rw [ball_card_sum]
  have hsplit := Finset.sum_range_add_sum_Ico (rk k) (show 1 ≤ n+1 by omega)
  have hsets : Finset.Icc 1 n=Finset.Ico 1 (n+1) := by ext m; simp
  simpa [hsets,Finset.sum_range_one,rk_zero] using hsplit.symm


private theorem scaled_mem_ball (k n : ℕ) (hn : 0 < n) (v : Fin k → ℤ) :
    (fun i => (Real.sqrt n)⁻¹ * (v i : ℝ)) ∈ unitBallSet k ↔ intNorm k v ≤ n := by
  rw [mem_unitBallSet]
  simp only [mul_pow]
  rw [← Finset.mul_sum,inv_pow,← div_eq_inv_mul]
  rw [Real.sq_sqrt (Nat.cast_nonneg n),div_le_one (by positivity : (0:ℝ) < n)]
  change (∑ i, (v i : ℝ)^2 ≤ (n:ℝ)) ↔ _
  exact_mod_cast (Iff.rfl : intNorm k v ≤ (n:ℤ) ↔ intNorm k v ≤ (n:ℤ))
private noncomputable def scaledBallEquiv (k n : ℕ) (hn : 0 < n) :
    {v : Fin k → ℤ // intNorm k v ≤ n} ≃
    ↑(unitBallSet k ∩ (Real.sqrt n)⁻¹ •
      (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin k))) : Set (Fin k → ℝ))) := by
  classical
  let f (v : {v : Fin k → ℤ // intNorm k v ≤ n}) :=
    (⟨fun i => (Real.sqrt n)⁻¹*(v.1 i:ℝ), (scaled_mem_ball k n hn v.1).mpr v.2,by
      refine ⟨fun i => (v.1 i:ℝ),?_,rfl⟩
      rw [SetLike.mem_coe,Module.Basis.mem_span_iff_repr_mem]
      intro i
      exact ⟨v.1 i,by simp⟩⟩ :
    ↑(unitBallSet k ∩ (Real.sqrt n)⁻¹ •
      (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin k))) : Set (Fin k → ℝ))))
  apply Equiv.ofBijective f
  constructor
  · intro v w h
    apply Subtype.ext
    funext i
    have hi := congrArg (fun z => z.1 i) h
    dsimp [f] at hi
    have hz : (Real.sqrt n)⁻¹≠0 := by positivity
    exact_mod_cast (mul_left_cancel₀ hz hi)
  · rintro ⟨x,hx,hgrid⟩
    obtain ⟨z,hz,rfl⟩ := hgrid
    rw [SetLike.mem_coe,Module.Basis.mem_span_iff_repr_mem] at hz
    have hz' : ∀ i, ∃ a : ℤ, (a:ℝ)=z i := by simpa using hz
    choose v hv using hz'
    have heq : z=fun i => (v i:ℝ) := by funext i; exact (hv i).symm
    subst z
    refine ⟨⟨v,(scaled_mem_ball k n hn v).mp hx⟩,rfl⟩

private theorem sqrt_pow (k n : ℕ) : (Real.sqrt n)^k=(n:ℝ)^((k:ℝ)/2) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg n)]
  congr 1
  ring
private theorem average_k (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ =>
      (∑ m ∈ Finset.Icc 1 n,(rk k m:ℝ))/(n:ℝ)^((k:ℝ)/2))
      atTop (𝓝 (Real.pi^((k:ℝ)/2)/Real.Gamma ((k:ℝ)/2+1))) := by
  have ht := (unitBall_limit k).comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  rw [unitBall_volume k (by omega)] at ht
  have hi : Tendsto (fun n : ℕ => ((n:ℝ)^((k:ℝ)/2))⁻¹) atTop (𝓝 0) :=
    (tendsto_rpow_atTop (by positivity : (0:ℝ)<(k:ℝ)/2)).inv_tendsto_atTop.comp tendsto_natCast_atTop_atTop
  have hsub := ht.sub hi
  simp only [sub_zero] at hsub
  apply hsub.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp only [Function.comp_apply]
  rw [← Nat.card_congr (scaledBallEquiv k n hn),sqrt_pow,ball_card_sum_pos]
  push_cast
  rw [add_div,one_div]
  ring
private def twoSquaresEquiv (n : ℕ) :
    {q : ℤ×ℤ // q.1^2+q.2^2=(n:ℤ)} ≃
    {v : Fin 2 → ℤ // ∑ i,v i^2=(n:ℤ)} where
  toFun q := ⟨![q.1.1,q.1.2],by simpa [Fin.sum_univ_two] using q.2⟩
  invFun v := ⟨(v.1 0,v.1 1),by simpa [Fin.sum_univ_two] using v.2⟩
  left_inv q := by cases q; rfl
  right_inv v := by apply Subtype.ext; funext i; fin_cases i <;> rfl

/-- **J&J Exercise 10.26 (main part).** "Show that `r(n)` has average value `π`,
that is, $\frac{1}{n}\sum_{m=1}^{n} r(m) \to \pi$ as `n → ∞`.  (Hint:
representations `m = x² + y²` of integers `m ≤ n` correspond to integer lattice
points `(x, y)` within distance `√n` of the origin.)"  The hint is not formal
content. -/
theorem statement :
    Tendsto (fun n : ℕ => (∑ m ∈ Finset.Icc 1 n, (r m : ℝ)) / (n : ℝ))
      atTop (𝓝 Real.pi) := by
  have h := average_k 2 (by omega)
  have hr (m : ℕ) : r m=rk 2 m := Nat.card_congr (twoSquaresEquiv m)
  norm_num [Real.Gamma_add_one,Real.Gamma_one] at h
  simpa [hr] using h

/-- **J&J Exercise 10.26 (trailing question).** "What can be said about the
average number of representations of `n` as a sum of `k` squares?"

This is open-ended; the canonical answer (counting lattice points in the
`k`-ball of radius `√n`) is
$\sum_{m\le n} r_k(m) \sim v_k\, n^{k/2}$ where
$v_k = \pi^{k/2}/\Gamma(k/2+1)$ is the volume of the unit ball in `ℝᵏ`; i.e.
$n^{-k/2}\sum_{m=1}^{n} r_k(m) \to \pi^{k/2}/\Gamma(k/2+1)$, which for `k = 2`
recovers the average value `π`.  We state that as the formal content, for
`k ≥ 1`. -/
theorem statement_b (k : ℕ) (hk : 1 ≤ k) :
    Tendsto
      (fun n : ℕ =>
        (∑ m ∈ Finset.Icc 1 n, (rk k m : ℝ)) / (n : ℝ) ^ ((k : ℝ) / 2))
      atTop
      (𝓝 (Real.pi ^ ((k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2 + 1))) := by
  exact average_k k hk

end ENT_10_ex26

end JonesJones_Ex_10_26
