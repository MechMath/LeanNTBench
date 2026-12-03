/- @problem
id:          NT-0114
book:        BrinonConrad
source:      Brinon & Conrad, p-adic Hodge Theory, Prop.4.4.2
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/BrinonConrad_Prop_4_4_2.lean
status:      in-review
targets:     prop_4_4_2
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/123
upstream:
reviewed_by:
defects:
-/
import Common.PAdicHodge.ValuedFontaineObjects
import Mathlib

namespace BrinonConrad_Prop_4_4_2.PAdicHodge.Section04
open scoped NNReal
open scoped Topology
open LeanNTBench.PAdicHodge.ValuedFontaine

noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C]
variable [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]
variable (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p]

omit [CompleteSpace C] [Fact (Valued.v (p : C) ≠ 0)]
  [Fact (Valued.v (p : C) < 1)] in
private theorem constantsModP_teich (h : WittVector p k →+* Integers C) (x : k) :
    constantsModP C p k h x =
      Ideal.Quotient.mk (Ideal.span {(p : Integers C)}) (h (WittVector.teichmuller p x)) := by
  have hx : (WittVector.quotientPEquiv (p := p) (k := k)).symm x =
      Ideal.Quotient.mk _ (WittVector.teichmuller p x) := by
    apply (WittVector.quotientPEquiv (p := p) (k := k)).injective
    rw [RingEquiv.apply_symm_apply]
    change x = (WittVector.teichmuller p x).coeff 0
    simp
  simp only [constantsModP, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, hx, Ideal.quotientMap_mk]

private theorem sharp_constants (h : WittVector p k →+* Integers C) (x : k) :
    sharp C p (constantsToTilt C p k h x) = h (WittVector.teichmuller p x) := by
  change Perfection.teichmullerFun _ = _
  apply Perfection.teichmullerFun_spec
  intro n
  refine ⟨h (WittVector.teichmuller p (((frobeniusEquiv k p).symm : k →+* k)^[n] x)), ?_, ?_⟩
  · change _ = constantsModP C p k h (((frobeniusEquiv k p).symm : k →+* k)^[n] x)
    exact (constantsModP_teich p C k h _).symm
  · have hpow : (((frobeniusEquiv k p).symm : k →+* k)^[n] x) ^ p ^ n = x := by
      simpa only [RingEquiv.coe_toRingHom] using
        iterate_frobeniusEquiv_symm_pow_p_pow k p x n
    rw [← map_pow, ← map_pow, hpow]
    rfl

private theorem theta_constants (h : WittVector p k →+* Integers C) :
    (theta C p).comp (wittConstants C p k h) = h := by
  have ht (x : k) :
      ((theta C p).comp (wittConstants C p k h)) (WittVector.teichmuller p x) =
        h (WittVector.teichmuller p x) := by
    simp only [RingHom.comp_apply, wittConstants, WittVector.map_teichmuller]
    rw [theta_teichmuller]
    exact sharp_constants p C k h x
  apply RingHom.ext
  intro w
  apply (IsHausdorff.eq_iff_smodEq (I := Ideal.span {(p : Integers C)})).mpr
  intro n
  rw [smul_eq_mul, Ideal.mul_top]
  have heq :
      (Ideal.Quotient.mk ((Ideal.span {(p : Integers C)}) ^ n)).comp
        ((theta C p).comp (wittConstants C p k h)) =
      (Ideal.Quotient.mk ((Ideal.span {(p : Integers C)}) ^ n)).comp h := by
    apply WittVector.eq_of_apply_teichmuller_eq
    · refine ⟨n, ?_⟩
      rw [← map_natCast (Ideal.Quotient.mk ((Ideal.span {(p : Integers C)}) ^ n)),
        ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self (p : Integers C)) n
    · intro x
      simp only [RingHom.comp_apply, ht]
  exact (SModEq.idealQuotientMk).mpr (congrArg (fun f => f w) heq)

private theorem tilt_value_eq_sharp (x : Tilt C p) :
    Valued.v x = Valued.v ((sharp C p x : Integers C) : C) := by
  by_cases hx : x = 0
  · subst x
    change Valued.v (0 : Tilt C p) = Valued.v
      ((Perfection.teichmuller₀ p (Ideal.span {(p : Integers C)}) 0 : Integers C) : C)
    simp
  · obtain ⟨n, hn⟩ : ∃ n, PreTilt.coeff n x ≠ 0 := by
      by_contra! hall
      exact hx (Perfection.ext hall)
    let y := ((frobeniusEquiv (Tilt C p) p).symm^[n]) x
    have hy : Ideal.Quotient.mk (Ideal.span {(p : Integers C)}) (sharp C p y) =
        PreTilt.coeff n x := by
      simp [sharp, y]
    have hv : Valuation.Integers (Valued.v : Valuation C ℝ≥0) (Integers C) :=
      Valuation.integer.integers _
    change PreTilt.valAux C (Valued.v : Valuation C ℝ≥0) (Integers C) p x = _
    rw [PreTilt.valAux_eq hv hn, ← hy, ModP.preVal_mk hv (hy.symm ▸ hn), ← map_pow]
    have hpow : sharp C p y ^ p ^ n = sharp C p x :=
      PreTilt.untilt_iterate_frobeniusEquiv_symm_pow x n
    rw [← map_pow, hpow]
    rfl

private theorem sharp_surjective [IsAlgClosed C] : Function.Surjective (sharp C p) := by
  classical
  have hroot (a : Integers C) : ∃ b : Integers C, b ^ p = a := by
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (a : C) (Fact.out : Nat.Prime p).pos
    have hvb : Valued.v b ≤ 1 := by
      have hp : Valued.v b ^ p ≤ 1 := by rw [← map_pow, hb]; exact a.property
      by_contra! hb
      exact (not_lt_of_ge hp) (one_lt_pow₀ hb (Fact.out : Nat.Prime p).ne_zero)
    refine ⟨⟨b, hvb⟩, ?_⟩
    exact Subtype.ext hb
  choose root hroot using hroot
  intro a
  let seq : Perfection (Integers C) p :=
    ⟨fun n => root^[n] a, fun n => by
      change (root^[n + 1] a) ^ p = root^[n] a
      rw [Function.iterate_succ_apply']; exact hroot _⟩
  let x : Tilt C p :=
    Perfection.mapMonoidHom p (Ideal.Quotient.mk (Ideal.span {(p : Integers C)})) seq
  refine ⟨x, ?_⟩
  change Perfection.teichmuller₀ p (Ideal.span {(p : Integers C)})
      (Perfection.mapMonoidHom p (Ideal.Quotient.mk (Ideal.span {(p : Integers C)})) seq) = a
  rw [Perfection.teichmuller₀_mapMonoidHom_idealQuotientMk]
  rfl

omit [CompleteSpace C] [Fact (Valued.v (p : C) ≠ 0)] in
private theorem aInf_add_cont :
    Continuous (fun z : AInf C p × AInf C p => z.1 + z.2) := by
  have hcoeff (n : ℕ) : Continuous (fun w : AInf C p => w.coeff n) :=
    (continuous_apply n).comp continuous_induced_dom
  have hpair (i : Fin 2 × ℕ) :
      Continuous (fun z : AInf C p × AInf C p =>
        Function.uncurry ![z.1.coeff, z.2.coeff] i) := by
    rcases i with ⟨j, m⟩
    fin_cases j
    · simpa using (hcoeff m).comp continuous_fst
    · simpa using (hcoeff m).comp continuous_snd
  have hpoly (φ : MvPolynomial (Fin 2 × ℕ) ℤ) :
      Continuous (fun z : AInf C p × AInf C p =>
        MvPolynomial.aeval (Function.uncurry ![z.1.coeff, z.2.coeff]) φ) := by
    induction φ using MvPolynomial.induction_on with
    | C a => simpa using (continuous_const : Continuous
        (fun _ : AInf C p × AInf C p => (a : Tilt C p)))
    | add f g hf hg => simpa only [map_add] using hf.add hg
    | mul_X f i hf => simpa only [map_mul, MvPolynomial.aeval_X] using hf.mul (hpair i)
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro n
  change Continuous (fun z : AInf C p × AInf C p => (z.1 + z.2).coeff n)
  simp_rw [WittVector.add_coeff]
  unfold WittVector.peval
  exact hpoly _

omit [CompleteSpace C] [Fact (Valued.v (p : C) ≠ 0)] in
private theorem teich_cont :
    Continuous (WittVector.teichmuller p : Tilt C p → AInf C p) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro n
  by_cases hn : n = 0
  · subst n
    simpa only [Function.comp_def, WittVector.teichmuller_coeff_zero] using
      (continuous_id : Continuous (fun x : Tilt C p => x))
  · have hp : 0 < n := Nat.pos_of_ne_zero hn
    convert
      (continuous_const : Continuous (fun _ : Tilt C p => (0 : Tilt C p)))
      using 1
    funext x
    exact WittVector.teichmuller_coeff_pos p x n hp

omit [CompleteSpace C] [Fact (Valued.v (p : C) ≠ 0)] in
private theorem aInf_neg_cont : Continuous (fun w : AInf C p => -w) := by
  have hcoeff (n : ℕ) : Continuous (fun w : AInf C p => w.coeff n) :=
    (continuous_apply n).comp continuous_induced_dom
  have hpair (i : Fin 1 × ℕ) :
      Continuous (fun w : AInf C p => Function.uncurry ![w.coeff] i) := by
    rcases i with ⟨j, m⟩
    fin_cases j
    simpa using hcoeff m
  have hpoly (φ : MvPolynomial (Fin 1 × ℕ) ℤ) :
      Continuous (fun w : AInf C p =>
        MvPolynomial.aeval (Function.uncurry ![w.coeff]) φ) := by
    induction φ using MvPolynomial.induction_on with
    | C a => simpa using (continuous_const : Continuous
        (fun _ : AInf C p => (a : Tilt C p)))
    | add f g hf hg => simpa only [map_add] using hf.add hg
    | mul_X f i hf => simpa only [map_mul, MvPolynomial.aeval_X] using hf.mul (hpair i)
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro n
  change Continuous (fun w : AInf C p => (-w).coeff n)
  simp_rw [WittVector.neg_coeff]
  unfold WittVector.peval
  exact hpoly _

private instance : ContinuousAdd (AInf C p) := ⟨aInf_add_cont p C⟩
private instance : ContinuousNeg (AInf C p) := ⟨aInf_neg_cont p C⟩
private instance : IsTopologicalAddGroup (AInf C p) := ⟨⟩
private instance : IsTopologicalAddGroup (Integers C) :=
  inferInstanceAs (IsTopologicalAddGroup (Integers C).toSubring)

omit [Fact p.Prime] [CompleteSpace C] [Fact (Valued.v (p : C) ≠ 0)]
  [Fact (Valued.v (p : C) < 1)] in
private theorem intBall_open (n : ℕ) :
    IsOpen {a : Integers C | Valued.v (a : C) < Valued.v ((p : C) ^ n)} := by
  have h := Valued.isOpen_ball C (Valued.v.restrict ((p : C) ^ n))
  have heq : (MonoidWithZeroHom.ValueGroup₀.embedding
      (Valued.v.restrict ((p : C) ^ n))) = Valued.v ((p : C) ^ n) :=
    Valuation.embedding_restrict _ _
  rw [← heq]
  simpa only [Set.preimage_setOf_eq, Valuation.restrict_lt_iff_lt_embedding] using
    h.preimage (continuous_subtype_val : Continuous (fun a : Integers C => (a : C)))

private theorem theta_open
    (hsharp : Function.Surjective (sharp C p))
    (hvalue : ∀ x : Tilt C p,
      Valued.v x = Valued.v ((sharp C p x : Integers C) : C)) :
    IsOpenMap (theta C p) := by
  apply (IsTopologicalAddGroup.isOpenMap_iff_nhds_zero
    (f := (theta C p).toAddMonoidHom)).2
  rw [Filter.le_map_iff]
  intro U hU
  have hpre : (WittVector.teichmuller p : Tilt C p → AInf C p) ⁻¹' U ∈
      𝓝 (0 : Tilt C p) := by
    have ht := (teich_cont p C).continuousAt (x := (0 : Tilt C p))
    have hz : (WittVector.teichmuller p : Tilt C p → AInf C p) 0 = 0 := by simp
    exact ht (by simpa only [hz] using hU)
  obtain ⟨γ, hγ⟩ := (Valued.mem_nhds_zero).mp hpre
  have hγpos : (0 : ℝ≥0) < MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := by
    exact MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
      (bot_lt_iff_ne_bot.mpr γ.ne_zero)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hγpos
    (Fact.out : Valued.v (p : C) < 1)
  let B : Set (Integers C) :=
    {a | Valued.v (a : C) < Valued.v ((p : C) ^ n)}
  have hBopen : IsOpen B := intBall_open p C n
  have hBzero : (0 : Integers C) ∈ B := by
    dsimp [B]
    have hp : Valued.v (p : C) ≠ 0 := Fact.out
    simpa only [map_zero, map_pow] using (pos_iff_ne_zero.mpr (pow_ne_zero n hp))
  have hBsubset : B ⊆ (theta C p) '' U := by
    intro a ha
    obtain ⟨x, rfl⟩ := hsharp a
    refine ⟨WittVector.teichmuller p x, ?_, ?_⟩
    · apply hγ
      apply ((Valued.v : Valuation (Tilt C p) ℝ≥0).restrict_lt_iff_lt_embedding).2
      rw [hvalue]
      dsimp [B] at ha
      exact lt_trans ha (by simpa only [map_pow] using hn)
    · exact theta_teichmuller C p x
  exact Filter.mem_of_superset (hBopen.mem_nhds hBzero) hBsubset

end

/-- Brinon--Conrad Proposition 4.4.2 (printed p. 58).

The actual Fontaine map is open for the weak/product topology on W(R)
and the valuation topology on O_C, and respects the independent Witt
coefficient map h. Here R is the actual inverse Frobenius limit of O_C/p;
neither R nor theta nor their topology is supplied as unrelated data.

The book's completed algebraic closure C_K is an instance of the complete
algebraically closed valued field C used here. This explicitly generalizes
the ambient field, while retaining the actual constructions and full conclusions.
The residue-field identification pins k and h to the book's coefficient field.
The tilt constants map is constructed from h modulo p, not chosen independently.
No openness, surjectivity, continuity, or compatibility with theta is assumed. -/
theorem prop_4_4_2
    (p : ℕ) [Fact p.Prime]
    (C : Type*) [Field C] [Valued C ℝ≥0] [CompleteSpace C] [IsAlgClosed C]
    [Fact (Valued.v (p : C) ≠ 0)] [Fact (Valued.v (p : C) < 1)]
    (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
    (ρ : IsLocalRing.ResidueField (Integers C) ≃+* k)
    (h : WittVector p k →+* Integers C)
    (hres : ∀ w : WittVector p k,
      ρ (IsLocalRing.residue (Integers C) (h w)) = w.coeff 0) :
    IsOpenMap (theta C p) ∧
      (theta C p).comp (wittConstants C p k h) = h := by
  have _ := hres
  exact ⟨theta_open p C (sharp_surjective p C) (tilt_value_eq_sharp p C),
    theta_constants p C k h⟩

end BrinonConrad_Prop_4_4_2.PAdicHodge.Section04
