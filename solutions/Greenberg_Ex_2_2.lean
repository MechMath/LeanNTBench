import Common.Iwasawa.ContinuousH1

set_option autoImplicit false

namespace Greenberg_Ex_2_2
namespace Greenberg.IwasawaBenchmark

open scoped Classical TensorProduct WeierstrassCurve.Affine
open LeanNTBench.Iwasawa
open Filter

def cyclicOneCocycles (m : ℕ) {A : Type} [AddCommGroup A] (σ : A ≃+ A) :
    AddSubgroup (ZMod m → A) where
  carrier := {f | ∀ i j : ZMod m, f (i + j) = f i + (σ ^ i.val) (f j)}
  zero_mem' := by intro i j; simp
  add_mem' := by
    intro f g hf hg i j
    simp only [Pi.add_apply, hf i j, hg i j, map_add]
    abel
  neg_mem' := by
    intro f hf i j
    simp only [Pi.neg_apply, hf i j, map_neg]
    abel

def cyclicOneCoboundary (m : ℕ) {A : Type} [AddCommGroup A] (σ : A ≃+ A) :
    A →+ (ZMod m → A) :=
  AddMonoidHom.mk' (fun b => fun i => (σ ^ i.val) b - b) (by
    intro a b
    funext i
    simp only [map_add, Pi.add_apply]
    abel)

abbrev cyclicH1 (m : ℕ) {A : Type} [AddCommGroup A] (σ : A ≃+ A) : Type :=
  cyclicOneCocycles m σ ⧸
    ((cyclicOneCoboundary m σ).range.addSubgroupOf (cyclicOneCocycles m σ))

private theorem cocycle_zero (m : ℕ) {A : Type} [AddCommGroup A]
    (σ : A ≃+ A) (f : cyclicOneCocycles m σ) : f.1 0 = 0 := by
  have h := f.2 0 0
  simp only [zero_add, ZMod.val_zero, pow_zero] at h
  have h' := congrArg (fun a : A => a - f.1 0) h
  simpa using h'.symm

private theorem cocycle_eq_zero_of_one_eq_zero (m : ℕ) {A : Type} [AddCommGroup A]
    (hm : 0 < m) (σ : A ≃+ A) (f : cyclicOneCocycles m σ)
    (hf : f.1 1 = 0) : f = 0 := by
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hnat (n : ℕ) : f.1 (n : ZMod m) = 0 := by
    induction n with
    | zero => simpa using cocycle_zero m σ f
    | succ n ih =>
      have h := f.2 (n : ZMod m) 1
      simpa [Nat.cast_succ, ih, hf] using h
  apply Subtype.ext
  funext i
  simpa only [Pi.zero_apply] using (ZMod.natCast_zmod_val i ▸ hnat i.val)

private theorem cocycle_eval_one_injective (m : ℕ) {A : Type} [AddCommGroup A]
    (hm : 0 < m) (σ : A ≃+ A) :
    Function.Injective (fun f : cyclicOneCocycles m σ => f.1 1) := by
  intro f g h
  apply sub_eq_zero.mp
  apply cocycle_eq_zero_of_one_eq_zero m hm σ
  simpa using sub_eq_zero.mpr h

private def partialNorm {A : Type} [AddCommGroup A] (σ : A ≃+ A)
    (a : A) (n : ℕ) : A :=
  ∑ i ∈ Finset.range n, (σ ^ i) a

private theorem partialNorm_succ {A : Type} [AddCommGroup A]
    (σ : A ≃+ A) (a : A) (n : ℕ) :
    partialNorm σ a (n + 1) = partialNorm σ a n + (σ ^ n) a := by
  simp only [partialNorm, Finset.sum_range_succ]

private theorem partialNorm_add {A : Type} [AddCommGroup A]
    (σ : A ≃+ A) (a : A) (n k : ℕ) :
    partialNorm σ a (n + k) = partialNorm σ a n +
      (σ ^ n) (partialNorm σ a k) := by
  induction k with
  | zero => simp [partialNorm]
  | succ k ih =>
      rw [Nat.add_succ, partialNorm_succ, ih, partialNorm_succ,
        map_add, pow_add]
      abel

private theorem pow_val_natCast {A : Type} [AddCommGroup A]
    (m : ℕ) (σ : A ≃+ A) (hσ : σ ^ m = 1) (n : ℕ) :
    σ ^ (n : ZMod m).val = σ ^ n := by
  rw [ZMod.val_natCast]
  calc
    σ ^ (n % m) = σ ^ (n % m + m * (n / m)) := by
      rw [pow_add, pow_mul, hσ]
      simp
    _ = σ ^ n := by rw [Nat.mod_add_div]

private theorem cocycle_partialNorm (m : ℕ) {A : Type} [AddCommGroup A]
    (σ : A ≃+ A) (hσ : σ ^ m = 1)
    (f : cyclicOneCocycles m σ) (n : ℕ) :
    f.1 (n : ZMod m) = partialNorm σ (f.1 1) n := by
  induction n with
  | zero => simp [partialNorm, cocycle_zero m σ f]
  | succ n ih =>
      have h := f.2 (n : ZMod m) 1
      rw [Nat.cast_succ, h, ih, pow_val_natCast m σ hσ n,
        partialNorm_succ]

private theorem partialNorm_mod (m : ℕ) {A : Type} [AddCommGroup A]
    (σ : A ≃+ A) (a : A) (ha : partialNorm σ a m = 0) (n : ℕ) :
    partialNorm σ a (n % m) = partialNorm σ a n := by
  have hmul (r k : ℕ) : partialNorm σ a (r + m * k) = partialNorm σ a r := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Nat.mul_succ, ← add_assoc, partialNorm_add, ha, map_zero,
          add_zero, ih]
  calc
    partialNorm σ a (n % m) = partialNorm σ a (n % m + m * (n / m)) :=
      (hmul _ _).symm
    _ = partialNorm σ a n := by rw [Nat.mod_add_div]

private theorem partialNorm_cocycle (m : ℕ) {A : Type} [AddCommGroup A]
    (hm : 0 < m) (σ : A ≃+ A) (a : A) (ha : partialNorm σ a m = 0)
    (i j : ZMod m) :
    partialNorm σ a (i + j).val =
      partialNorm σ a i.val + (σ ^ i.val) (partialNorm σ a j.val) := by
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  rw [ZMod.val_add, partialNorm_mod m σ a ha,
    partialNorm_add]

private theorem partialNorm_one (m : ℕ) {A : Type} [AddCommGroup A]
    (σ : A ≃+ A) (a : A) (ha : partialNorm σ a m = 0) :
    partialNorm σ a (1 : ZMod m).val = a := by
  rw [show (1 : ZMod m).val = 1 % m by simpa using ZMod.val_natCast m 1,
    partialNorm_mod m σ a ha]
  simp [partialNorm]

private theorem norm_apply_eq_partialNorm (m : ℕ) {A : Type} [AddCommGroup A]
    (σ : A ≃+ A) (norm : A →+ A)
    (hnorm : norm = ∑ i ∈ Finset.range m, (σ ^ i : A ≃+ A).toAddMonoidHom)
    (a : A) : norm a = partialNorm σ a m := by
  rw [hnorm]
  clear norm hnorm
  change (∑ i ∈ Finset.range m, (σ ^ i : A ≃+ A).toAddMonoidHom) a =
    ∑ i ∈ Finset.range m, (σ ^ i) a
  induction m with
  | zero => simp
  | succ m ih =>
      simp only [Finset.sum_range_succ, AddMonoidHom.add_apply, ih]
      rfl

private def cyclicEval (m : ℕ) {A : Type} [AddCommGroup A]
    (_hm : 0 < m) (σ : A ≃+ A) (hσ : σ ^ m = 1)
    (norm : A →+ A)
    (hnorm : norm = ∑ i ∈ Finset.range m, (σ ^ i : A ≃+ A).toAddMonoidHom) :
    cyclicOneCocycles m σ →+ norm.ker where
  toFun f := ⟨f.1 1, by
    change norm (f.1 1) = 0
    rw [norm_apply_eq_partialNorm m σ norm hnorm]
    have h := cocycle_partialNorm m σ hσ f m
    rw [ZMod.natCast_self, cocycle_zero] at h
    exact h.symm⟩
  map_zero' := by ext; simp
  map_add' f g := by ext; simp

private noncomputable def cyclicEvalEquiv (m : ℕ) {A : Type} [AddCommGroup A]
    (hm : 0 < m) (σ : A ≃+ A) (hσ : σ ^ m = 1)
    (norm : A →+ A)
    (hnorm : norm = ∑ i ∈ Finset.range m, (σ ^ i : A ≃+ A).toAddMonoidHom) :
    cyclicOneCocycles m σ ≃+ norm.ker := by
  apply AddEquiv.ofBijective (cyclicEval m hm σ hσ norm hnorm)
  constructor
  · intro f g h
    apply cocycle_eval_one_injective m hm σ
    exact congrArg Subtype.val h
  · intro a
    have ha : partialNorm σ a.1 m = 0 := by
      rw [← norm_apply_eq_partialNorm m σ norm hnorm]
      exact a.2
    let f : cyclicOneCocycles m σ :=
      ⟨fun i => partialNorm σ a.1 i.val,
        partialNorm_cocycle m hm σ a.1 ha⟩
    refine ⟨f, ?_⟩
    apply Subtype.ext
    exact partialNorm_one m σ a.1 ha

private theorem cyclicCoboundary_mem_cocycle (m : ℕ) {A : Type}
    [AddCommGroup A] (hm : 0 < m) (σ : A ≃+ A) (hσ : σ ^ m = 1)
    (b : A) : cyclicOneCoboundary m σ b ∈ cyclicOneCocycles m σ := by
  intro i j
  have hpow : σ ^ (i + j).val = σ ^ i.val * σ ^ j.val := by
    letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
    rw [ZMod.val_add]
    calc
      σ ^ ((i.val + j.val) % m) = σ ^ (i.val + j.val) := by
        have hdiv := Nat.mod_add_div (i.val + j.val) m
        calc
          σ ^ ((i.val + j.val) % m) =
              σ ^ ((i.val + j.val) % m + m * ((i.val + j.val) / m)) := by
              rw [pow_add, pow_mul, hσ]
              simp
          _ = σ ^ (i.val + j.val) := by rw [hdiv]
      _ = σ ^ i.val * σ ^ j.val := pow_add σ _ _
  change (σ ^ (i + j).val) b - b =
    (σ ^ i.val) b - b + (σ ^ i.val) ((σ ^ j.val) b - b)
  rw [hpow, map_sub]
  change (σ ^ i.val) ((σ ^ j.val) b) - b =
    (σ ^ i.val) b - b + ((σ ^ i.val) ((σ ^ j.val) b) - (σ ^ i.val) b)
  abel

private noncomputable def cyclicH1Equiv (m : ℕ) {A : Type} [AddCommGroup A]
    (hm : 0 < m) (σ : A ≃+ A) (hσ : σ ^ m = 1)
    (norm sub : A →+ A)
    (hnorm : norm = ∑ i ∈ Finset.range m, (σ ^ i : A ≃+ A).toAddMonoidHom)
    (hsub : sub = (σ : A ≃+ A).toAddMonoidHom - AddMonoidHom.id A) :
    cyclicH1 m σ ≃+ norm.ker ⧸ sub.range.addSubgroupOf norm.ker := by
  let e := cyclicEvalEquiv m hm σ hσ norm hnorm
  let S := (cyclicOneCoboundary m σ).range.addSubgroupOf (cyclicOneCocycles m σ)
  let T := sub.range.addSubgroupOf norm.ker
  have hpow1 : σ ^ (1 : ZMod m).val = σ := by
    simpa using pow_val_natCast m σ hσ 1
  have hmem (f : cyclicOneCocycles m σ) : f ∈ S ↔ e f ∈ T := by
    constructor
    · intro hf
      obtain ⟨b, hb⟩ := hf
      refine ⟨b, ?_⟩
      change sub b = f.1 1
      have hb1 := congrArg (fun t : ZMod m → A => t 1) hb
      simpa [cyclicOneCoboundary, hsub, hpow1] using hb1
    · intro hf
      obtain ⟨b, hb⟩ := hf
      have hc := cyclicCoboundary_mem_cocycle m hm σ hσ b
      let c : cyclicOneCocycles m σ := ⟨cyclicOneCoboundary m σ b, hc⟩
      have he : e f = e c := by
        apply Subtype.ext
        change f.1 1 = (σ ^ (1 : ZMod m).val) b - b
        change sub b = f.1 1 at hb
        simpa [hsub, hpow1] using hb.symm
      have : f = c := e.injective he
      exact this ▸ ⟨b, rfl⟩
  let F := QuotientAddGroup.map S T e.toAddMonoidHom (by
    intro f hf
    exact (hmem f).mp hf)
  let B := QuotientAddGroup.map T S e.symm.toAddMonoidHom (by
    intro a ha
    exact (hmem (e.symm a)).mpr (by simpa using ha))
  refine AddEquiv.ofBijective F ?_
  constructor
  · intro x y h
    have hB := congrArg B h
    have hx : B (F x) = x := by
      induction x using QuotientAddGroup.induction_on with
      | _ a => simp [B, F]; rfl
    have hy : B (F y) = y := by
      induction y using QuotientAddGroup.induction_on with
      | _ a => simp [B, F]; rfl
    exact hx.symm.trans (hB.trans hy)
  · intro y
    refine ⟨B y, ?_⟩
    induction y using QuotientAddGroup.induction_on with
    | _ a => simp [B, F]; rfl

theorem ex_2_2 {A : Type} [AddCommGroup A] (m : ℕ) (hm : 0 < m) (σ : A ≃+ A)
    (hσ : σ ^ m = 1)
    (norm : A →+ A) (sub : A →+ A)
    (hnorm : norm = ∑ i ∈ Finset.range m, (σ ^ i : A ≃+ A).toAddMonoidHom)
    (hsub : sub = (σ : A ≃+ A).toAddMonoidHom - AddMonoidHom.id A) :
    -- `H¹(G,A) ≅ ker(N)/im(σ-1)`:
    Nonempty (cyclicH1 m σ ≃+ (norm.ker ⧸ (sub.range.addSubgroupOf norm.ker))) := by
  exact ⟨cyclicH1Equiv m hm σ hσ norm sub hnorm hsub⟩

private theorem exists_generator_fixed_power {p : ℕ} [Fact p.Prime]
    {A : Type} [AddCommGroup A] (ρ : ZpAction p A) (a : A) :
    ∃ n : ℕ, (ρ.generator ^ (p ^ n)) a = a := by
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  let f : ℤ_[p] → A := fun z => ρ.toHom (Multiplicative.ofAdd z) a
  have hf : Continuous f := ρ.continuous_orbit a
  have hU : f ⁻¹' {a} ∈ nhds (0 : ℤ_[p]) := by
    apply (hf.isOpen_preimage {a} (isOpen_discrete {a})).mem_nhds
    change ρ.toHom (Multiplicative.ofAdd (0 : ℤ_[p])) a = a
    simp
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hnorm : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hnorm
  refine ⟨n, ?_⟩
  have hmem : (p : ℤ_[p]) ^ n ∈ Metric.ball (0 : ℤ_[p]) ε := by
    simpa [Metric.mem_ball, dist_eq_norm, norm_pow] using hn
  have hfix := hball hmem
  change ρ.toHom (Multiplicative.ofAdd ((p : ℤ_[p]) ^ n)) a = a at hfix
  change ((ρ.toHom (Multiplicative.ofAdd (1 : ℤ_[p]))) ^ (p ^ n)) a = a
  rw [← map_pow, ← ofAdd_nsmul]
  convert hfix using 1
  simp

private theorem zp_cocycle_zero {p : ℕ} [Fact p.Prime]
    {A : Type} [AddCommGroup A] (ρ : ZpAction p A)
    (f : continuousOneCocycles
      (fun g : Multiplicative ℤ_[p] => (ρ.toHom g).toAddMonoidHom)) :
    f.1 1 = 0 := by
  have h := f.2.2 1 1
  simp only [one_mul, map_one] at h
  have h' := congrArg (fun a : A => a - f.1 1) h
  simpa using h'.symm

private theorem zp_cocycle_eval_injective {p : ℕ} [Fact p.Prime]
    {A : Type} [AddCommGroup A] (ρ : ZpAction p A) :
    Function.Injective (fun f : continuousOneCocycles
      (fun g : Multiplicative ℤ_[p] => (ρ.toHom g).toAddMonoidHom) =>
      f.1 (Multiplicative.ofAdd 1)) := by
  intro f g hfg
  change f.1 (Multiplicative.ofAdd 1) = g.1 (Multiplicative.ofAdd 1) at hfg
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  have hf0 : f.1 1 = 0 := zp_cocycle_zero ρ f
  have hg0 : g.1 1 = 0 := zp_cocycle_zero ρ g
  have hnat (n : ℕ) : f.1 (Multiplicative.ofAdd (n : ℤ_[p])) =
      g.1 (Multiplicative.ofAdd (n : ℤ_[p])) := by
    induction n with
    | zero => simpa using hf0.trans hg0.symm
    | succ n ih =>
        have hf := f.2.2 (Multiplicative.ofAdd (n : ℤ_[p]))
          (Multiplicative.ofAdd (1 : ℤ_[p]))
        have hg := g.2.2 (Multiplicative.ofAdd (n : ℤ_[p]))
          (Multiplicative.ofAdd (1 : ℤ_[p]))
        have hs : Multiplicative.ofAdd ((n+1 : ℕ) : ℤ_[p]) =
            Multiplicative.ofAdd (n : ℤ_[p]) * Multiplicative.ofAdd (1 : ℤ_[p]) := by
          simp [Nat.cast_add, ofAdd_add]
        rw [hs, hf, hg, ih, hfg]
  have hcontf : Continuous (fun z : ℤ_[p] => f.1 (Multiplicative.ofAdd z)) :=
    f.2.1.comp continuous_ofAdd
  have hcontg : Continuous (fun z : ℤ_[p] => g.1 (Multiplicative.ofAdd z)) :=
    g.2.1.comp continuous_ofAdd
  have hall : ∀ z : ℤ_[p], f.1 (Multiplicative.ofAdd z) =
      g.1 (Multiplicative.ofAdd z) := by
    intro z
    exact PadicInt.denseRange_natCast.induction_on z
      (isClosed_eq hcontf hcontg) hnat
  apply Subtype.ext
  funext z
  exact hall (Multiplicative.toAdd z)

private theorem zp_action_nat {p : ℕ} [Fact p.Prime]
    {A : Type} [AddCommGroup A] (ρ : ZpAction p A)
    (n : ℕ) (a : A) :
    ρ.toHom (Multiplicative.ofAdd (n : ℤ_[p])) a =
      (ρ.generator ^ n) a := by
  change ρ.toHom (Multiplicative.ofAdd (n : ℤ_[p])) a =
    ((ρ.toHom (Multiplicative.ofAdd (1 : ℤ_[p]))) ^ n) a
  rw [← map_pow, ← ofAdd_nsmul]
  simp

private theorem zp_action_periodic {p : ℕ} [Fact p.Prime]
    {A : Type} [AddCommGroup A] (ρ : ZpAction p A)
    (m : ℕ) (a : A) (ha : (ρ.generator ^ m) a = a) (n : ℕ) :
    (ρ.generator ^ (n % m)) a = (ρ.generator ^ n) a := by
  conv_rhs => rw [← Nat.mod_add_div n m]
  rw [pow_add, pow_mul]
  have hpower (k : ℕ) : ((ρ.generator ^ m) ^ k) a = a := by
    induction k with
    | zero => simp
    | succ k ih => simpa only [pow_succ, AddAut.mul_apply, ha] using ih
  rw [AddAut.mul_apply, hpower]

private theorem continuous_reduction {p : ℕ} [Fact p.Prime] (n : ℕ) :
    Continuous (PadicInt.toZModPow n : ℤ_[p] → ZMod (p ^ n)) := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_exists_open]
  intro z
  refine ⟨Metric.ball z ((p : ℝ) ^ (-(n : ℤ))), Metric.isOpen_ball,
    Metric.mem_ball_self (by positivity), ?_⟩
  intro w hw
  apply sub_eq_zero.mp
  rw [← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow]
  exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hw)

private theorem zp_action_mod {p : ℕ} [Fact p.Prime]
    {A : Type} [AddCommGroup A] (ρ : ZpAction p A)
    (n : ℕ) (a : A) (ha : (ρ.generator ^ (p ^ n)) a = a)
    (z : ℤ_[p]) :
    ρ.toHom (Multiplicative.ofAdd z) a =
      (ρ.generator ^ (PadicInt.toZModPow n z).val) a := by
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  have hleft : Continuous (fun z : ℤ_[p] =>
      ρ.toHom (Multiplicative.ofAdd z) a) := ρ.continuous_orbit a
  have hright : Continuous (fun z : ℤ_[p] =>
      (ρ.generator ^ (PadicInt.toZModPow n z).val) a) :=
    (continuous_of_discreteTopology (f := fun i : ZMod (p ^ n) =>
      (ρ.generator ^ i.val) a)).comp (continuous_reduction n)
  apply PadicInt.denseRange_natCast.induction_on
    (p := fun z : ℤ_[p] => ρ.toHom (Multiplicative.ofAdd z) a =
      (ρ.generator ^ (PadicInt.toZModPow n z).val) a)
    z (isClosed_eq hleft hright)
  intro k
  rw [zp_action_nat]
  have hcast : PadicInt.toZModPow n (k : ℤ_[p]) = (k : ZMod (p ^ n)) := by
    exact map_natCast _ k
  rw [hcast, ZMod.val_natCast]
  exact (zp_action_periodic ρ (p ^ n) a ha k).symm

private theorem partialNorm_fixed {A : Type} [AddCommGroup A]
    (σ : A ≃+ A) (m : ℕ) (a : A) (ha : (σ ^ m) a = a)
    (n : ℕ) : (σ ^ m) (partialNorm σ a n) = partialNorm σ a n := by
  induction n with
  | zero => simp [partialNorm]
  | succ n ih =>
      rw [partialNorm_succ, map_add, ih]
      have hcomm : (σ ^ m) ((σ ^ n) a) = (σ ^ n) ((σ ^ m) a) := by
        rw [← AddAut.mul_apply, ← AddAut.mul_apply, ← pow_add,
          add_comm m n, pow_add]
      rw [hcomm, ha]

private theorem partialNorm_periodic_mul {A : Type} [AddCommGroup A]
    (σ : A ≃+ A) (m : ℕ) (a : A) (ha : (σ ^ m) a = a)
    (k : ℕ) : partialNorm σ a (m * k) = k • partialNorm σ a m := by
  induction k with
  | zero => simp [partialNorm]
  | succ k ih =>
      rw [Nat.mul_succ, partialNorm_add, ih, pow_mul]
      have hfix (j : ℕ) : ((σ ^ m) ^ j) (partialNorm σ a m) =
          partialNorm σ a m := by
        induction j with
        | zero => simp
        | succ j hj =>
            rw [pow_succ, AddAut.mul_apply, partialNorm_fixed σ m a ha, hj]
      rw [hfix]
      simp [succ_nsmul]

private theorem exists_norm_zero_power {p : ℕ} [Fact p.Prime]
    {A : Type} [AddCommGroup A]
    (hp : ∀ a : A, ∃ n : ℕ, (p ^ n : ℤ) • a = 0)
    (ρ : ZpAction p A) (a : A) :
    ∃ N : ℕ, (ρ.generator ^ (p ^ N)) a = a ∧
      partialNorm ρ.generator a (p ^ N) = 0 := by
  obtain ⟨n, hn⟩ := exists_generator_fixed_power ρ a
  obtain ⟨k, hk⟩ := hp (partialNorm ρ.generator a (p ^ n))
  refine ⟨n + k, ?_, ?_⟩
  · have hpow (j : ℕ) : ((ρ.generator ^ (p ^ n)) ^ j) a = a := by
      induction j with
      | zero => simp
      | succ j ih => simpa only [pow_succ, AddAut.mul_apply, hn] using ih
    rw [pow_add, pow_mul]
    exact hpow (p ^ k)
  · rw [pow_add, partialNorm_periodic_mul ρ.generator (p ^ n) a hn]
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hk
    exact hk

private noncomputable def zp_cocycle_of_element {p : ℕ} [Fact p.Prime]
    {A : Type} [AddCommGroup A]
    (ρ : ZpAction p A) (a : A) (N : ℕ)
    (hfix : (ρ.generator ^ (p ^ N)) a = a)
    (hnorm : partialNorm ρ.generator a (p ^ N) = 0) :
    continuousOneCocycles
      (fun g : Multiplicative ℤ_[p] => (ρ.toHom g).toAddMonoidHom) := by
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  let σ := ρ.generator
  let f : Multiplicative ℤ_[p] → A := fun g =>
    partialNorm σ a (PadicInt.toZModPow N (Multiplicative.toAdd g)).val
  refine ⟨f, ?_, ?_⟩
  · have hc : Continuous (fun i : ZMod (p ^ N) => partialNorm σ a i.val) :=
      continuous_of_discreteTopology
    exact hc.comp ((continuous_reduction N).comp continuous_toAdd)
  · intro g h
    let i : ZMod (p ^ N) := PadicInt.toZModPow N (Multiplicative.toAdd g)
    let j : ZMod (p ^ N) := PadicInt.toZModPow N (Multiplicative.toAdd h)
    have hsum : PadicInt.toZModPow N (Multiplicative.toAdd (g * h)) = i + j := by
      simp [i, j, map_add]
    change partialNorm σ a
        (PadicInt.toZModPow N (Multiplicative.toAdd (g * h))).val =
      partialNorm σ a i.val + ρ.toHom g (partialNorm σ a j.val)
    rw [hsum]
    have hp0 : 0 < p ^ N := pow_pos (Fact.out : p.Prime).pos _
    rw [partialNorm_cocycle (p ^ N) hp0 σ a hnorm i j]
    have hjfix : (σ ^ (p ^ N)) (partialNorm σ a j.val) =
        partialNorm σ a j.val := partialNorm_fixed σ (p ^ N) a hfix j.val
    have hjact := zp_action_mod ρ N (partialNorm σ a j.val) hjfix
      (Multiplicative.toAdd g)
    simpa [σ, i] using hjact.symm

private theorem zp_cocycle_of_element_eval {p : ℕ} [Fact p.Prime]
    {A : Type} [AddCommGroup A]
    (ρ : ZpAction p A) (a : A) (N : ℕ)
    (hfix : (ρ.generator ^ (p ^ N)) a = a)
    (hnorm : partialNorm ρ.generator a (p ^ N) = 0) :
    (zp_cocycle_of_element ρ a N hfix hnorm).1 (Multiplicative.ofAdd 1) = a := by
  change partialNorm ρ.generator a (PadicInt.toZModPow N (1 : ℤ_[p])).val = a
  rw [map_one]
  exact partialNorm_one (p ^ N) ρ.generator a hnorm

private noncomputable def zp_cocycle_eval {p : ℕ} [Fact p.Prime]
    {A : Type} [AddCommGroup A] (ρ : ZpAction p A) :
    continuousOneCocycles
      (fun g : Multiplicative ℤ_[p] => (ρ.toHom g).toAddMonoidHom) →+ A where
  toFun f := f.1 (Multiplicative.ofAdd 1)
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable def zp_cocycle_eval_equiv {p : ℕ} [Fact p.Prime]
    {A : Type} [AddCommGroup A]
    (hp : ∀ a : A, ∃ n : ℕ, (p ^ n : ℤ) • a = 0)
    (ρ : ZpAction p A) :
    continuousOneCocycles
      (fun g : Multiplicative ℤ_[p] => (ρ.toHom g).toAddMonoidHom) ≃+ A := by
  apply AddEquiv.ofBijective (zp_cocycle_eval ρ)
  constructor
  · exact zp_cocycle_eval_injective ρ
  · intro a
    obtain ⟨N, hfix, hnorm⟩ := exists_norm_zero_power hp ρ a
    exact ⟨zp_cocycle_of_element ρ a N hfix hnorm,
      zp_cocycle_of_element_eval ρ a N hfix hnorm⟩

private theorem zp_coboundary_mem_cocycle {p : ℕ} [Fact p.Prime]
    {A : Type} [AddCommGroup A] (ρ : ZpAction p A) (b : A) :
    oneCoboundary (fun g : Multiplicative ℤ_[p] =>
      (ρ.toHom g).toAddMonoidHom) b ∈
      continuousOneCocycles (fun g : Multiplicative ℤ_[p] =>
        (ρ.toHom g).toAddMonoidHom) := by
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  constructor
  · exact ((ρ.continuous_orbit b).comp continuous_toAdd).sub continuous_const
  · intro g h
    change ρ.toHom (g * h) b - b =
      (ρ.toHom g b - b) + ρ.toHom g (ρ.toHom h b - b)
    rw [map_mul, AddAut.mul_apply, map_sub]
    abel

private noncomputable def zpH1EquivCoinvariants {p : ℕ} [Fact p.Prime]
    {A : Type} [AddCommGroup A]
    (hp : ∀ a : A, ∃ n : ℕ, (p ^ n : ℤ) • a = 0)
    (ρ : ZpAction p A) :
    ρ.H1 ≃+ A ⧸ (ρ.generator.toAddMonoidHom - AddMonoidHom.id A).range := by
  let e := zp_cocycle_eval_equiv hp ρ
  let sub : A →+ A := ρ.generator.toAddMonoidHom - AddMonoidHom.id A
  let S := (oneCoboundary (fun g : Multiplicative ℤ_[p] =>
    (ρ.toHom g).toAddMonoidHom)).range.addSubgroupOf
      (continuousOneCocycles (fun g : Multiplicative ℤ_[p] =>
        (ρ.toHom g).toAddMonoidHom))
  let T := sub.range
  have hmem (f : continuousOneCocycles (fun g : Multiplicative ℤ_[p] =>
        (ρ.toHom g).toAddMonoidHom)) : f ∈ S ↔ e f ∈ T := by
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨b, ?_⟩
      have hb1 := congrArg (fun t : Multiplicative ℤ_[p] → A =>
        t (Multiplicative.ofAdd 1)) hb
      simpa [sub, e, zp_cocycle_eval_equiv, zp_cocycle_eval,
        oneCoboundary, ZpAction.generator] using hb1
    · rintro ⟨b, hb⟩
      let c : continuousOneCocycles (fun g : Multiplicative ℤ_[p] =>
          (ρ.toHom g).toAddMonoidHom) :=
        ⟨oneCoboundary (fun g => (ρ.toHom g).toAddMonoidHom) b,
          zp_coboundary_mem_cocycle ρ b⟩
      have he : e f = e c := by
        change f.1 (Multiplicative.ofAdd 1) =
          ρ.generator b - b
        simpa [sub] using hb.symm
      have : f = c := e.injective he
      exact this ▸ ⟨b, rfl⟩
  let F := QuotientAddGroup.map S T e.toAddMonoidHom (by
    intro f hf; exact (hmem f).mp hf)
  let B := QuotientAddGroup.map T S e.symm.toAddMonoidHom (by
    intro a ha
    apply (hmem (e.symm a)).mpr
    simpa only [e.apply_symm_apply] using ha)
  refine AddEquiv.ofBijective F ?_
  constructor
  · intro x y h
    have hB := congrArg B h
    have hx : B (F x) = x := by
      induction x using QuotientAddGroup.induction_on with
      | _ a =>
          change ((e.symm (e a) : _) : _ ⧸ S) = (a : _ ⧸ S)
          rw [e.symm_apply_apply]
    have hy : B (F y) = y := by
      induction y using QuotientAddGroup.induction_on with
      | _ a =>
          change ((e.symm (e a) : _) : _ ⧸ S) = (a : _ ⧸ S)
          rw [e.symm_apply_apply]
    exact hx.symm.trans (hB.trans hy)
  · intro y
    refine ⟨B y, ?_⟩
    induction y using QuotientAddGroup.induction_on with
    | _ a =>
        change ((e (e.symm a) : A) : A ⧸ T) = (a : A ⧸ T)
        rw [e.apply_symm_apply]

theorem ex_2_2_1 {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A] [Finite A]
    (hp : ∀ a : A, ∃ n : ℕ, (p ^ n : ℤ) • a = 0)
    (ρ : ZpAction p A) :
    Nonempty (ρ.H1 ≃+
      (A ⧸ (ρ.generator.toAddMonoidHom - AddMonoidHom.id A).range)) := by
  exact ⟨zpH1EquivCoinvariants hp ρ⟩

theorem ex_2_2_2 {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A]
    (hp : ∀ a : A, ∃ n : ℕ, (p ^ n : ℤ) • a = 0)
    (ρ : ZpAction p A) :
    (∀ a : A, ∃ n : ℕ, (ρ.generator ^ (p ^ n)) a = a) ∧
    Nonempty (ρ.H1 ≃+
      (A ⧸ (ρ.generator.toAddMonoidHom - AddMonoidHom.id A).range)) := by
  exact ⟨exists_generator_fixed_power ρ, ⟨zpH1EquivCoinvariants hp ρ⟩⟩

namespace GreenbergDualScalar
private abbrev Q (p : ℕ) [Fact p.Prime] : Type :=
  ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup

private def integerSubmodule (p : ℕ) [Fact p.Prime] : Submodule ℤ_[p] ℚ_[p] where
  carrier := PadicInt.subring p
  add_mem' := (PadicInt.subring p).add_mem
  zero_mem' := (PadicInt.subring p).zero_mem
  smul_mem' := by
    intro a x hx
    change ‖a • x‖ ≤ 1
    rw [Algebra.smul_def, norm_mul]
    calc
      ‖(a : ℚ_[p])‖ * ‖x‖ ≤ 1 * ‖x‖ :=
        mul_le_mul_of_nonneg_right a.property (norm_nonneg _)
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hx (by norm_num)
      _ = 1 := by ring

private noncomputable instance (p : ℕ) [Fact p.Prime] : Module ℤ_[p] (Q p) :=
  inferInstanceAs (Module ℤ_[p] (ℚ_[p] ⧸ integerSubmodule p))

private noncomputable def j (p n : ℕ) [Fact p.Prime] : ℤ_[p] →+ Q p where
  toFun z := QuotientAddGroup.mk (((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p]))
  map_zero' := by simp
  map_add' a b := by
    simp only [PadicInt.coe_add, mul_add]
    rfl

private theorem j_torsion (p n : ℕ) [Fact p.Prime] (z : ℤ_[p]) :
    (p ^ n) • j p n z = 0 := by
  letI : (PadicInt.subring p).toAddSubgroup.Normal :=
    AddSubgroup.normal_of_comm _
  change (p ^ n) • (QuotientAddGroup.mk _ : Q p) = 0
  rw [← QuotientAddGroup.mk_nsmul]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  change ((p ^ n : ℕ) • (((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p]))) ∈
    (PadicInt.subring p).toAddSubgroup
  have hp : ((p ^ n : ℕ) : ℚ_[p]) ≠ 0 := by
    exact_mod_cast pow_ne_zero n (Nat.ne_of_gt (Fact.out : p.Prime).pos)
  have heq : (p ^ n : ℕ) • (((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p])) = z := by
    rw [nsmul_eq_mul]
    field_simp [hp]
  rw [heq]
  exact z.property

private theorem j_eq_zero_iff (p n : ℕ) [Fact p.Prime] (z : ℤ_[p]) :
    j p n z = 0 ↔ PadicInt.toZModPow n z = 0 := by
  letI : (PadicInt.subring p).toAddSubgroup.Normal :=
    AddSubgroup.normal_of_comm _
  change (QuotientAddGroup.mk _ : Q p) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  change ‖(((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p]))‖ ≤ 1 ↔ _
  have hp : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) := by
    exact zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hnorm : ‖(((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p]))‖ =
      ‖z‖ / ((p : ℝ) ^ (-(n : ℤ))) := by
    rw [norm_mul, norm_inv, Nat.cast_pow, Padic.norm_p_pow]
    simp only [PadicInt.norm_def, div_eq_mul_inv]
    ring
  rw [hnorm, div_le_iff₀ hp, one_mul, PadicInt.norm_le_pow_iff_mem_span_pow,
    ← PadicInt.ker_toZModPow, RingHom.mem_ker]

private noncomputable def T (p n : ℕ) [Fact p.Prime] : AddSubgroup (Q p) :=
  (nsmulAddMonoidHom (p ^ n)).ker

private theorem j_surj_T (p n : ℕ) [Fact p.Prime] (q : Q p) (hq : q ∈ T p n) :
    ∃ z : ℤ_[p], j p n z = q := by
  letI : (PadicInt.subring p).toAddSubgroup.Normal :=
    AddSubgroup.normal_of_comm _
  induction q using QuotientAddGroup.induction_on with
  | _ x =>
    have hq' : (p ^ n) • (QuotientAddGroup.mk x : Q p) = 0 := hq
    rw [← QuotientAddGroup.mk_nsmul] at hq'
    have hz : (p ^ n) • x ∈ (PadicInt.subring p).toAddSubgroup :=
      (QuotientAddGroup.eq_zero_iff _).mp hq'
    let z : ℤ_[p] := ⟨(p ^ n) • x, hz⟩
    refine ⟨z, ?_⟩
    change (QuotientAddGroup.mk (((p ^ n : ℕ) : ℚ_[p])⁻¹ * ((p ^ n) • x)) : Q p) =
      QuotientAddGroup.mk x
    have hp : ((p ^ n : ℕ) : ℚ_[p]) ≠ 0 := by
      exact_mod_cast pow_ne_zero n (Nat.ne_of_gt (Fact.out : p.Prime).pos)
    congr 1
    rw [nsmul_eq_mul]
    field_simp [hp]

private theorem zmod_surj (p n : ℕ) [Fact p.Prime] :
    Function.Surjective (PadicInt.toZModPow n : ℤ_[p] → ZMod (p ^ n)) := by
  intro a
  refine ⟨(a.val : ℤ_[p]), ?_⟩
  simp only [map_natCast, ZMod.natCast_zmod_val]

private theorem q_primary (p : ℕ) [Fact p.Prime] (a : Q p) :
    ∃ n : ℕ, p ^ n • a = 0 := by
  letI : (PadicInt.subring p).toAddSubgroup.Normal := AddSubgroup.normal_of_comm _
  induction a using QuotientAddGroup.induction_on with
  | _ x =>
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p
      (show 0 < (‖x‖ + 1)⁻¹ by positivity)
    refine ⟨n, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    change ‖(p ^ n : ℕ) • x‖ ≤ 1
    rw [nsmul_eq_mul, norm_mul, Nat.cast_pow, Padic.norm_p_pow]
    have hlt : (p : ℝ) ^ (-(n : ℤ)) * (‖x‖ + 1) < 1 := by
      rw [inv_eq_one_div] at hn
      exact (lt_div_iff₀ (by positivity)).mp hn
    nlinarith [norm_nonneg x,
      zpow_nonneg (show (0 : ℝ) ≤ p by positivity) (-(n : ℤ))]

private theorem j_eq_smul (p n : ℕ) [Fact p.Prime] (z : ℤ_[p]) :
    j p n z = z • j p n 1 := by
  have hsmul (x : ℚ_[p]) :
      z • (QuotientAddGroup.mk x : Q p) = QuotientAddGroup.mk (z • x) := by
    rfl
  simp only [j, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [hsmul]
  congr 1
  simp [Algebra.smul_def, mul_comm]

private theorem j_eq_iff_digits (p n : ℕ) [Fact p.Prime] (z w : ℤ_[p]) :
    j p n z = j p n w ↔
      PadicInt.toZModPow n z = PadicInt.toZModPow n w := by
  rw [← sub_eq_zero, ← map_sub, j_eq_zero_iff,
    map_sub, sub_eq_zero]

private theorem j_succ_mul_p (p n : ℕ) [Fact p.Prime] (z : ℤ_[p]) :
    p • j p (n + 1) z = j p n z := by
  change p • (QuotientAddGroup.mk
      (((p ^ (n + 1) : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p])) : Q p) =
    QuotientAddGroup.mk (((p ^ n : ℕ) : ℚ_[p])⁻¹ * (z : ℚ_[p]))
  rw [← QuotientAddGroup.mk_nsmul]
  congr 1
  rw [nsmul_eq_mul]
  have hp : (p : ℚ_[p]) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : ((p ^ n : ℕ) : ℚ_[p]) ≠ 0 := by
    exact_mod_cast pow_ne_zero n (Nat.ne_of_gt (Fact.out : p.Prime).pos)
  push_cast
  rw [pow_succ]
  field_simp

private theorem j_shift (p m k : ℕ) [Fact p.Prime] (z : ℤ_[p]) :
    p ^ k • j p (m + k) z = j p m z := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_nsmul]
      rw [show m + (k + 1) = (m + k) + 1 by omega,
        j_succ_mul_p p (m + k) z]
      exact ih

private theorem exists_padic_of_compatible_digits (p : ℕ) [Fact p.Prime]
    (a : ∀ n : ℕ, ZMod (p ^ n))
    (ha : ∀ m n (_h : m ≤ n),
      ZMod.cast (a n) = a m) :
    ∃ z : ℤ_[p], ∀ n, PadicInt.toZModPow n z = a n := by
  let f : ∀ n : ℕ, Polynomial ℤ →+* ZMod (p ^ n) :=
    fun n => Polynomial.eval₂RingHom (Int.castRingHom _) (a n)
  have hf : ∀ m n (h : m ≤ n),
      (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))).comp (f n) = f m := by
    intro m n h
    apply Polynomial.ringHom_ext
    · intro z
      simp [f]
    · simpa [f] using ha m n h
  refine ⟨PadicInt.lift hf Polynomial.X, ?_⟩
  intro n
  have hh := congrArg (fun F : Polynomial ℤ →+* ZMod (p ^ n) => F Polynomial.X)
    (PadicInt.lift_spec hf n)
  simpa [f] using hh

private theorem addEnd_is_scalar (p : ℕ) [Fact p.Prime] (f : Q p →+ Q p) :
    ∃ z : ℤ_[p], ∀ q : Q p, f q = z • q := by
  have hT (n : ℕ) : f (j p n 1) ∈ T p n := by
    change p ^ n • f (j p n 1) = 0
    rw [← f.map_nsmul, j_torsion, map_zero]
  let w (n : ℕ) : ℤ_[p] := Classical.choose
    (j_surj_T p n (f (j p n 1)) (hT n))
  have hw (n : ℕ) : j p n (w n) = f (j p n 1) :=
    Classical.choose_spec (j_surj_T p n (f (j p n 1)) (hT n))
  let a (n : ℕ) : ZMod (p ^ n) := PadicInt.toZModPow n (w n)
  have ha (m n : ℕ) (h : m ≤ n) : ZMod.cast (a n) = a m := by
    have hh : j p m (w n) = j p m (w m) := by
      have hs := j_shift p m (n - m) (w n)
      rw [Nat.add_sub_of_le h] at hs
      calc
        j p m (w n) = p ^ (n - m) • j p n (w n) := hs.symm
        _ = p ^ (n - m) • f (j p n 1) := by rw [hw]
        _ = f (p ^ (n - m) • j p n 1) := (f.map_nsmul _ _).symm
        _ = f (j p m 1) := by
          have hs1 := j_shift p m (n - m) (1 : ℤ_[p])
          rw [Nat.add_sub_of_le h] at hs1
          rw [hs1]
        _ = j p m (w m) := (hw m).symm
    exact (PadicInt.cast_toZModPow m n h (w n)).trans
      ((j_eq_iff_digits p m (w n) (w m)).mp hh)
  obtain ⟨z, hz⟩ := exists_padic_of_compatible_digits p a ha
  have hgen (n : ℕ) : f (j p n 1) = j p n z := by
    rw [← hw]
    exact (j_eq_iff_digits p n (w n) z).mpr ((hz n).symm)
  refine ⟨z, ?_⟩
  intro q
  obtain ⟨n, hn⟩ := q_primary p q
  obtain ⟨x, hx⟩ := j_surj_T p n q hn
  let k : ℕ := (PadicInt.toZModPow n x).val
  have hk : j p n (k : ℤ_[p]) = j p n x :=
    (j_eq_iff_digits p n (k : ℤ_[p]) x).mpr (by
      simp [k])
  have hq : q = k • j p n 1 := by
    rw [← hx, ← hk, j_eq_smul]
    exact Nat.cast_smul_eq_nsmul ℤ_[p] k (j p n 1)
  rw [hq, f.map_nsmul, hgen, j_eq_smul]
  exact smul_comm k z (j p n 1)

noncomputable def endEquiv (p : ℕ) [Fact p.Prime] :
    ℤ_[p] ≃+* AddMonoid.End (Q p) := by
  apply RingEquiv.ofBijective (Module.toAddMonoidEnd ℤ_[p] (Q p))
  constructor
  · intro z w h
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    apply (j_eq_iff_digits p n z w).mp
    have he := congrArg (fun f : AddMonoid.End (Q p) => f (j p n 1)) h
    change z • j p n 1 = w • j p n 1 at he
    calc
      j p n z = z • j p n 1 := j_eq_smul p n z
      _ = w • j p n 1 := he
      _ = j p n w := (j_eq_smul p n w).symm
  · intro f
    obtain ⟨z, hz⟩ := addEnd_is_scalar p f
    refine ⟨z, ?_⟩
    apply AddMonoidHom.ext
    intro q
    exact (hz q).symm

theorem endEquiv_apply (p : ℕ) [Fact p.Prime] (z : ℤ_[p]) (q : Q p) :
    endEquiv p z q = z • q := rfl

theorem endEquiv_symm_apply (p : ℕ) [Fact p.Prime] (f : AddMonoid.End (Q p))
    (q : Q p) : f q = (endEquiv p).symm f • q := by
  rw [← endEquiv_apply, (endEquiv p).apply_symm_apply]
end GreenbergDualScalar

private noncomputable def qScalarEquiv {p : ℕ} [Fact p.Prime] :
    GreenbergDualScalar.Q p ≃+ QpZp p := by
  letI : (PadicInt.subring p).toAddSubgroup.Normal := AddSubgroup.normal_of_comm _
  letI : (PadicInt.Coe.ringHom (p := p)).range.toAddSubgroup.Normal :=
    AddSubgroup.normal_of_comm _
  have hs : (PadicInt.subring p).toAddSubgroup =
      PadicInt.Coe.ringHom.range.toAddSubgroup := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      exact z.property
  exact QuotientAddGroup.quotientAddEquivOfEq hs

private theorem qScalarEquiv_smul {p : ℕ} [Fact p.Prime]
    (z : ℤ_[p]) (q : GreenbergDualScalar.Q p) :
    qScalarEquiv (z • q) = z • qScalarEquiv q := by
  induction q using QuotientAddGroup.induction_on with
  | _ x =>
      change qScalarEquiv (QuotientAddGroup.mk (z • x)) =
        z • qScalarEquiv (QuotientAddGroup.mk x)
      simp only [qScalarEquiv, QuotientAddGroup.quotientAddEquivOfEq_mk]
      exact (Submodule.Quotient.mk_smul (integerSubmodule p) z x).symm

private theorem q_end_is_scalar {p : ℕ} [Fact p.Prime]
    (f : QpZp p →+ QpZp p) :
    ∃ z : ℤ_[p], ∀ q : QpZp p, f q = z • q := by
  let E := qScalarEquiv (p := p)
  let fl : GreenbergDualScalar.Q p →+ GreenbergDualScalar.Q p :=
    E.symm.toAddMonoidHom.comp (f.comp E.toAddMonoidHom)
  obtain ⟨z, hz⟩ := GreenbergDualScalar.addEnd_is_scalar p fl
  refine ⟨z, fun q => ?_⟩
  let ql := E.symm q
  have hq : E ql = q := E.apply_symm_apply q
  calc
    f q = E (fl ql) := by simp [fl, hq]
    _ = E (z • ql) := by rw [hz]
    _ = z • q := by rw [qScalarEquiv_smul, hq]

private noncomputable def qEndEquiv {p : ℕ} [Fact p.Prime] :
    ℤ_[p] ≃+* AddMonoid.End (QpZp p) := by
  apply RingEquiv.ofBijective (Module.toAddMonoidEnd ℤ_[p] (QpZp p))
  constructor
  · intro z w h
    apply (GreenbergDualScalar.endEquiv p).injective
    apply AddMonoidHom.ext
    intro q
    let E := qScalarEquiv (p := p)
    have hh := congrArg (fun f : AddMonoid.End (QpZp p) => f (E q)) h
    change z • E q = w • E q at hh
    change z • q = w • q
    apply E.injective
    rw [qScalarEquiv_smul, qScalarEquiv_smul]
    exact hh
  · intro f
    obtain ⟨z, hz⟩ := q_end_is_scalar f
    refine ⟨z, ?_⟩
    apply AddMonoidHom.ext
    intro q
    exact (hz q).symm

private theorem q_primary {p : ℕ} [Fact p.Prime] (q : QpZp p) :
    ∃ n : ℕ, p ^ n • q = 0 := by
  let E := qScalarEquiv (p := p)
  obtain ⟨n, hn⟩ := GreenbergDualScalar.q_primary p (E.symm q)
  refine ⟨n, ?_⟩
  have hh := congrArg E hn
  simpa only [map_nsmul, map_zero, E.apply_symm_apply] using hh

private theorem q_divisible {p : ℕ} [Fact p.Prime]
    (n : ℕ) (hn : 0 < n) (q : QpZp p) :
    ∃ y : QpZp p, n • y = q := by
  induction q using QuotientAddGroup.induction_on with
  | _ x =>
      refine ⟨QuotientAddGroup.mk (x / n), ?_⟩
      rw [← QuotientAddGroup.mk_nsmul]
      congr 1
      rw [nsmul_eq_mul]
      have hn0 : (n : ℚ_[p]) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp

private noncomputable def vecEval {p : ℕ} [Fact p.Prime] (r : ℕ) (i : Fin r) :
    DiscreteDual p (Fin r → QpZp p) where
  toFun a := a i
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable def vecSingle {p : ℕ} [Fact p.Prime] (r : ℕ) (i : Fin r) :
    QpZp p →+ (Fin r → QpZp p) where
  toFun q := Pi.single i q
  map_zero' := by funext j; simp [Pi.single_apply]
  map_add' a b := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [h]

private theorem vec_dual_finite {p : ℕ} [Fact p.Prime] (r : ℕ) :
    Module.Finite ℤ_[p] (DiscreteDual p (Fin r → QpZp p)) := by
  let L : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]]
      DiscreteDual p (Fin r → QpZp p) :=
    Fintype.linearCombination ℤ_[p] (vecEval r)
  apply Module.Finite.of_surjective L
  intro f
  have hcoeff (i : Fin r) : ∃ z : ℤ_[p], ∀ q : QpZp p,
      f (Pi.single i q) = z • q :=
    q_end_is_scalar (f.comp (vecSingle r i))
  choose z hz using hcoeff
  refine ⟨z, ?_⟩
  apply AddMonoidHom.ext
  intro a
  calc
    L z a = ∑ i : Fin r, z i • a i := by
      simp [L, Fintype.linearCombination_apply, vecEval]
    _ = ∑ i : Fin r, f (Pi.single i (a i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (hz i (a i)).symm
    _ = f a := by
      rw [← map_sum, Finset.univ_sum_single]

private noncomputable def dualPrecompEquiv {p : ℕ} [Fact p.Prime]
    {A B : Type} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    DiscreteDual p B →ₗ[ℤ_[p]] DiscreteDual p A where
  toFun f := f.comp e.toAddMonoidHom
  map_add' f g := by ext a; rfl
  map_smul' z f := by ext a; rfl

private theorem dual_finite_of_vec {p : ℕ} [Fact p.Prime] (r : ℕ)
    {A : Type} [AddCommGroup A]
    (hA : Nonempty (A ≃+ (Fin r → QpZp p))) :
    Module.Finite ℤ_[p] (DiscreteDual p A) := by
  letI : Module.Finite ℤ_[p] (DiscreteDual p (Fin r → QpZp p)) :=
    vec_dual_finite r
  obtain ⟨e⟩ := hA
  apply Module.Finite.of_surjective (dualPrecompEquiv e)
  intro f
  refine ⟨f.comp e.symm.toAddMonoidHom, ?_⟩
  apply AddMonoidHom.ext
  intro a
  change f (e.symm (e a)) = f a
  rw [e.symm_apply_apply]

private theorem vec_primary {p : ℕ} [Fact p.Prime] (r : ℕ)
    (a : Fin r → QpZp p) : ∃ n : ℕ, p ^ n • a = 0 := by
  choose n hn using fun i => q_primary (a i)
  let N := Finset.univ.sup n
  refine ⟨N, funext fun i => ?_⟩
  have hi : n i ≤ N := Finset.le_sup (f := n) (Finset.mem_univ i)
  change p ^ N • a i = 0
  obtain ⟨c, hc⟩ := Nat.pow_dvd_pow p hi
  rw [hc, mul_nsmul, hn i, smul_zero]

private theorem primary_of_vec {p : ℕ} [Fact p.Prime] (r : ℕ)
    {A : Type} [AddCommGroup A]
    (hA : Nonempty (A ≃+ (Fin r → QpZp p))) (a : A) :
    ∃ n : ℕ, (p ^ n : ℤ) • a = 0 := by
  obtain ⟨e⟩ := hA
  obtain ⟨n, hn⟩ := vec_primary r (e a)
  refine ⟨n, ?_⟩
  apply e.injective
  rw [map_zsmul, map_zero]
  change ((p ^ n : ℕ) : ℤ) • e a = 0
  exact (Nat.cast_smul_eq_nsmul ℤ (p ^ n) (e a)).trans hn

private noncomputable def vecDualCoeff {p : ℕ} [Fact p.Prime] (r : ℕ)
    (f : DiscreteDual p (Fin r → QpZp p)) : Fin r → ℤ_[p] :=
  fun i => (qEndEquiv (p := p)).symm (f.comp (vecSingle r i))

private theorem vecDualCoeff_injective {p : ℕ} [Fact p.Prime] (r : ℕ) :
    Function.Injective (vecDualCoeff (p := p) r) := by
  intro f g h
  apply AddMonoidHom.ext
  intro a
  have hi (i : Fin r) (q : QpZp p) :
      f (Pi.single i q) = g (Pi.single i q) := by
    have hh := congrFun h i
    have he := congrArg (qEndEquiv (p := p)) hh
    apply_fun (fun φ : AddMonoid.End (QpZp p) => φ q) at he
    simpa [vecDualCoeff] using he
  calc
    f a = f (∑ i : Fin r, Pi.single i (a i)) := by rw [Finset.univ_sum_single]
    _ = ∑ i : Fin r, f (Pi.single i (a i)) := map_sum _ _ _
    _ = ∑ i : Fin r, g (Pi.single i (a i)) := by
      apply Finset.sum_congr rfl
      intro i _; exact hi i (a i)
    _ = g a := by rw [← map_sum, Finset.univ_sum_single]

private theorem vecDualCoeff_smul {p : ℕ} [Fact p.Prime] (r : ℕ)
    (z : ℤ_[p]) (f : DiscreteDual p (Fin r → QpZp p)) :
    vecDualCoeff r (z • f) = z • vecDualCoeff r f := by
  funext i
  apply (qEndEquiv (p := p)).injective
  apply AddMonoidHom.ext
  intro q
  have hl : (qEndEquiv (p := p) (vecDualCoeff r (z • f) i)) q =
      z • f (Pi.single i q) := by
    rw [show qEndEquiv (p := p) (vecDualCoeff r (z • f) i) =
        (z • f).comp (vecSingle r i) from
      (qEndEquiv (p := p)).apply_symm_apply _]
    rfl
  have hr : (qEndEquiv (p := p) ((z • vecDualCoeff r f) i)) q =
      z • f (Pi.single i q) := by
    change (qEndEquiv (p := p) (z * vecDualCoeff r f i)) q = _
    rw [map_mul]
    change z • ((qEndEquiv (p := p) (vecDualCoeff r f i)) q) = _
    rw [show qEndEquiv (p := p) (vecDualCoeff r f i) =
        f.comp (vecSingle r i) from
      (qEndEquiv (p := p)).apply_symm_apply _]
    rfl
  exact hl.trans hr.symm

private theorem dual_torsionfree_of_vec {p : ℕ} [Fact p.Prime] (r : ℕ)
    {A : Type} [AddCommGroup A]
    (hA : Nonempty (A ≃+ (Fin r → QpZp p))) :
    Module.IsTorsionFree ℤ_[p] (DiscreteDual p A) := by
  obtain ⟨e⟩ := hA
  let coeff : DiscreteDual p A → (Fin r → ℤ_[p]) :=
    fun f => vecDualCoeff r (f.comp e.symm.toAddMonoidHom)
  have hcoeff : Function.Injective coeff := by
    intro f g h
    have hh := vecDualCoeff_injective r h
    apply AddMonoidHom.ext
    intro a
    have hval := congrArg (fun k : DiscreteDual p (Fin r → QpZp p) => k (e a)) hh
    simpa [coeff] using hval
  exact hcoeff.moduleIsTorsionFree coeff (by
    intro z f
    exact vecDualCoeff_smul r z (f.comp e.symm.toAddMonoidHom))

namespace GreenbergDualScratch
@[reducible] noncomputable def integer_divisible (p : ℕ) [Fact p.Prime]
    (hQ : ∀ (n : ℕ), 0 < n → ∀ q : QpZp p, ∃ y, n • y = q) :
    DivisibleBy (QpZp p) ℤ := by
  classical
  have hdiv (q : QpZp p) (n : ℤ) (hn : n ≠ 0) : ∃ y, n • y = q := by
    cases n with
    | ofNat m =>
        have hm : 0 < m := Nat.pos_of_ne_zero (by simpa using hn)
        obtain ⟨y, hy⟩ := hQ m hm q
        exact ⟨y, by simpa using hy⟩
    | negSucc m =>
        obtain ⟨y, hy⟩ := hQ (m + 1) (by omega) q
        refine ⟨-y, ?_⟩
        simpa using hy
  refine { div := fun q n => if hn : n = 0 then 0 else (hdiv q n hn).choose
           div_zero := ?_
           div_cancel := ?_ }
  · intro q
    simp
  · intro n q hn
    simp only [dif_neg hn]
    exact (hdiv q n hn).choose_spec

variable {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A]

def dualMap (f : A →+ A) : DiscreteDual p A →ₗ[ℤ_[p]] DiscreteDual p A where
  toFun χ := χ.comp f
  map_add' χ ψ := by ext a; rfl
  map_smul' r χ := by ext a; rfl

private def dualRestrict (f : A →+ A) :
    DiscreteDual p A →ₗ[ℤ_[p]] DiscreteDual p f.ker where
  toFun χ := χ.comp f.ker.subtype
  map_add' χ ψ := by ext a; rfl
  map_smul' r χ := by ext a; rfl

private theorem dualRestrict_surjective (f : A →+ A)
    (hQ : ∀ (n : ℕ), 0 < n → ∀ q : QpZp p, ∃ y, n • y = q) :
    Function.Surjective (dualRestrict (p := p) f) := by
  letI : DivisibleBy (QpZp p) ℤ := integer_divisible p hQ
  intro χ
  obtain ⟨ψ, hψ⟩ :=
    (Module.Baer.of_divisible (QpZp p)).extension_property_addMonoidHom
      f.ker.subtype Subtype.val_injective χ
  refine ⟨ψ, ?_⟩
  ext a
  have := congrArg (fun u : f.ker →+ QpZp p => u a) hψ
  exact this

private theorem dualRestrict_ker_eq_range (f : A →+ A)
    (hQ : ∀ (n : ℕ), 0 < n → ∀ q : QpZp p, ∃ y, n • y = q) :
    (dualRestrict (p := p) f).ker = (dualMap (p := p) f).range := by
  letI : DivisibleBy (QpZp p) ℤ := integer_divisible p hQ
  ext χ
  constructor
  · intro hχ
    have hker : f.ker ≤ χ.ker := by
      intro a ha
      have heq := congrArg (fun u : DiscreteDual p f.ker => u ⟨a, ha⟩)
        ((LinearMap.mem_ker.mp hχ) : dualRestrict (p := p) f χ = 0)
      simpa [dualRestrict] using heq
    let χq : A ⧸ f.ker →+ QpZp p := QuotientAddGroup.lift f.ker χ hker
    let χr : f.range →+ QpZp p :=
      χq.comp (QuotientAddGroup.quotientKerEquivRange f).symm.toAddMonoidHom
    obtain ⟨ψ, hψ⟩ :=
      (Module.Baer.of_divisible (QpZp p)).extension_property_addMonoidHom
        f.range.subtype Subtype.val_injective χr
    refine ⟨ψ, ?_⟩
    ext a
    have heq := congrArg (fun u : f.range →+ QpZp p => u ⟨f a, ⟨a, rfl⟩⟩) hψ
    change ψ (f a) = χr ⟨f a, ⟨a, rfl⟩⟩ at heq
    change ψ (f a) = χ a
    calc
      ψ (f a) = χr ⟨f a, ⟨a, rfl⟩⟩ := heq
      _ = χ a := by
        have he : (QuotientAddGroup.quotientKerEquivRange f).symm
            ⟨f a, ⟨a, rfl⟩⟩ = QuotientAddGroup.mk' f.ker a := by
          apply (QuotientAddGroup.quotientKerEquivRange f).injective
          simp only [AddEquiv.apply_symm_apply]
          rfl
        simp [χr, χq, he]
  · rintro ⟨ψ, rfl⟩
    apply LinearMap.mem_ker.mpr
    ext a
    have ha : f (a : A) = 0 := a.2
    simp [dualRestrict, dualMap, ha]

def dualQuot (f : A →+ A) :
    DiscreteDual p (A ⧸ f.range) →ₗ[ℤ_[p]] DiscreteDual p A where
  toFun χ := χ.comp (QuotientAddGroup.mk' f.range)
  map_add' χ ψ := by ext a; rfl
  map_smul' r χ := by ext a; rfl

theorem dualQuot_injective (f : A →+ A) :
    Function.Injective (dualQuot (p := p) f) := by
  intro χ ψ h
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective f.range x
  rw [← ha]
  have := congrArg (fun u : DiscreteDual p A => u a) h
  exact this

theorem dualQuot_range_eq_ker (f : A →+ A) :
    (dualQuot (p := p) f).range = (dualMap (p := p) f).ker := by
  ext χ
  constructor
  · rintro ⟨ψ, rfl⟩
    apply LinearMap.mem_ker.mpr
    ext a
    have ha : (QuotientAddGroup.mk' f.range) (f a) = 0 := by
      exact (QuotientAddGroup.eq_zero_iff (f a)).mpr ⟨a, rfl⟩
    simpa [dualMap, dualQuot] using congrArg ψ ha
  · intro hχ
    have hrange : f.range ≤ χ.ker := by
      rintro a ⟨b, rfl⟩
      have heq := congrArg (fun u : DiscreteDual p A => u b)
        ((LinearMap.mem_ker.mp hχ) : dualMap (p := p) f χ = 0)
      simpa [dualMap] using heq
    let ψ : DiscreteDual p (A ⧸ f.range) :=
      QuotientAddGroup.lift f.range χ hrange
    refine ⟨ψ, ?_⟩
    ext a
    rfl

theorem dual_corank_ker_eq_coker
    (f : A →+ A)
    (hQ : ∀ (n : ℕ), 0 < n → ∀ q : QpZp p, ∃ y, n • y = q)
    (hfinite : Module.Finite ℤ_[p] (DiscreteDual p A)) :
    zpCorank p f.ker = zpCorank p (A ⧸ f.range) := by
  letI : Module.Finite ℤ_[p] (DiscreteDual p A) := hfinite
  let T := dualMap (p := p) f
  let R := dualRestrict (p := p) f
  let Q := dualQuot (p := p) f
  have hD : Module.rank ℤ_[p] (DiscreteDual p A) < Cardinal.aleph0 :=
    Module.rank_lt_aleph0 ℤ_[p] (DiscreteDual p A)
  have hR : Module.rank ℤ_[p] T.range < Cardinal.aleph0 :=
    (Submodule.rank_le T.range).trans_lt hD
  have hK : Module.rank ℤ_[p] T.ker < Cardinal.aleph0 :=
    (Submodule.rank_le T.ker).trans_lt hD
  have hKer : Module.rank ℤ_[p] (DiscreteDual p f.ker) < Cardinal.aleph0 := by
    calc
      _ = Module.rank ℤ_[p] R.range :=
        (rank_range_of_surjective R (dualRestrict_surjective f hQ)).symm
      _ ≤ Module.rank ℤ_[p] (DiscreteDual p A) := rank_range_le R
      _ < Cardinal.aleph0 := hD
  have hEq1 : Module.rank ℤ_[p] (DiscreteDual p f.ker) +
      Module.rank ℤ_[p] T.range = Module.rank ℤ_[p] (DiscreteDual p A) := by
    have hh := R.rank_range_add_rank_ker
    rw [rank_range_of_surjective R (dualRestrict_surjective f hQ),
      show R.ker = T.range from dualRestrict_ker_eq_range f hQ] at hh
    exact hh
  have hEq2 : Module.rank ℤ_[p] T.range + Module.rank ℤ_[p] T.ker =
      Module.rank ℤ_[p] (DiscreteDual p A) := T.rank_range_add_rank_ker
  have hEqNat1 := congrArg Cardinal.toNat hEq1
  have hEqNat2 := congrArg Cardinal.toNat hEq2
  rw [Cardinal.toNat_add hKer hR] at hEqNat1
  rw [Cardinal.toNat_add hR hK] at hEqNat2
  have hNat : Cardinal.toNat (Module.rank ℤ_[p] (DiscreteDual p f.ker)) =
      Cardinal.toNat (Module.rank ℤ_[p] T.ker) := by omega
  have hEq : Module.rank ℤ_[p] (DiscreteDual p f.ker) =
      Module.rank ℤ_[p] T.ker := by
    calc
      _ = (Cardinal.toNat (Module.rank ℤ_[p] (DiscreteDual p f.ker)) : Cardinal) :=
        (Cardinal.cast_toNat_of_lt_aleph0 hKer).symm
      _ = (Cardinal.toNat (Module.rank ℤ_[p] T.ker) : Cardinal) := by rw [hNat]
      _ = _ := Cardinal.cast_toNat_of_lt_aleph0 hK
  have hQuot : Module.rank ℤ_[p] (DiscreteDual p (A ⧸ f.range)) =
      Module.rank ℤ_[p] T.ker := by
    have hh := rank_range_of_injective Q (dualQuot_injective f)
    rw [show Q.range = T.ker from dualQuot_range_eq_ker f] at hh
    exact hh.symm
  exact congrArg Cardinal.toENat (hEq.trans hQuot.symm)

end GreenbergDualScratch

private theorem exists_nonzero_p_torsion {p : ℕ} [Fact p.Prime] :
    ∃ q : QpZp p, q ≠ 0 ∧ p • q = 0 := by
  let E := qScalarEquiv (p := p)
  let q := E (GreenbergDualScalar.j p 1 1)
  refine ⟨q, ?_, ?_⟩
  · intro hq
    have hj : GreenbergDualScalar.j p 1 (1 : ℤ_[p]) = 0 := E.injective hq
    have hmod := (GreenbergDualScalar.j_eq_zero_iff p 1 1).mp hj
    have hp : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    letI : NeZero p := hp
    rw [map_one, pow_one] at hmod
    exact one_ne_zero hmod
  · have hj := GreenbergDualScalar.j_torsion p 1 (1 : ℤ_[p])
    have hq' := congrArg E hj
    simpa only [q, map_nsmul, map_zero, pow_one] using hq'

private theorem pprimary_dual_faithful {p : ℕ} [Fact p.Prime]
    {B : Type} [AddCommGroup B]
    (hp : ∀ b : B, ∃ n : ℕ, p ^ n • b = 0)
    (hdual : Subsingleton (DiscreteDual p B)) : Subsingleton B := by
  classical
  refine subsingleton_iff_forall_eq 0 |>.2 ?_
  intro b
  by_contra hb
  obtain ⟨n, hn⟩ := hp b
  let t := addOrderOf b
  have htdvd : t ∣ p ^ n := (addOrderOf_dvd_iff_nsmul_eq_zero).2 hn
  obtain ⟨k, -, htk⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 htdvd
  have hk : 0 < k := by
    by_contra h
    have hk0 : k = 0 := by omega
    have : t = 1 := by simpa [hk0] using htk
    exact hb ((AddMonoid.addOrderOf_eq_one_iff).mp this)
  obtain ⟨q, hq, hpq⟩ := exists_nonzero_p_torsion (p := p)
  have htq : t • q = 0 := by
    rw [htk]
    have hdiv : p ∣ p ^ k := dvd_pow_self p (by omega)
    obtain ⟨d, hd⟩ := hdiv
    rw [hd, mul_nsmul, hpq, smul_zero]
  let C := AddSubgroup.zmultiples b
  let g : C := ⟨b, AddSubgroup.mem_zmultiples b⟩
  have hg : ∀ x : C, x ∈ AddSubgroup.zmultiples g := by
    intro x
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp x.property
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨z, Subtype.ext hz⟩
  have hcard : Nat.card C = t := Nat.card_zmultiples b
  let e : ZMod t ≃+ C := zmodAddEquivOfGenerator hg hcard
  let χz : ZMod t →+ QpZp p := ZMod.lift t
    ⟨zmultiplesHom (QpZp p) q, by simpa only [zmultiplesHom_apply, natCast_zsmul] using htq⟩
  let χC : C →+ QpZp p := χz.comp e.symm.toAddMonoidHom
  have hχg : χC g = q := by
    change χz (e.symm g) = q
    rw [zmodAddEquivOfGenerator_symm_apply_generator hg hcard]
    have h1 : χz ((1 : ℤ) : ZMod t) = q := by
      rw [show χz ((1 : ℤ) : ZMod t) = (zmultiplesHom (QpZp p) q) 1 from
        ZMod.lift_coe t _ 1]
      simp
    simpa only [Int.cast_one] using h1
  letI : DivisibleBy (QpZp p) ℤ := GreenbergDualScratch.integer_divisible p q_divisible
  obtain ⟨χ, hχ⟩ := (Module.Baer.of_divisible (QpZp p)).extension_property_addMonoidHom
    C.subtype Subtype.val_injective χC
  have : χ b = q := by
    calc
      χ b = χC g := by simpa [g] using congrArg (fun f : C →+ QpZp p => f g) hχ
      _ = q := hχg
  apply hq
  calc
    q = χ b := this.symm
    _ = 0 := by rw [Subsingleton.elim χ 0]; rfl

private theorem zpCorank_addEquiv {p : ℕ} [Fact p.Prime]
    {B C : Type} [AddCommGroup B] [AddCommGroup C]
    (e : B ≃+ C) : zpCorank p B = zpCorank p C := by
  let L := dualPrecompEquiv (p := p) e
  have hI : Function.Injective L := by
    intro f g h
    apply AddMonoidHom.ext
    intro c
    have hc := congrArg (fun u : DiscreteDual p B => u (e.symm c)) h
    change f (e (e.symm c)) = g (e (e.symm c)) at hc
    simpa using hc
  have hS : Function.Surjective L := by
    intro f
    refine ⟨f.comp e.symm.toAddMonoidHom, ?_⟩
    apply AddMonoidHom.ext
    intro b
    change f (e.symm (e b)) = f b
    rw [e.symm_apply_apply]
  unfold zpCorank
  exact congrArg Cardinal.toENat
    (((rank_range_of_injective L hI).symm.trans (rank_range_of_surjective L hS)).symm)

private theorem finite_primary_corank_zero {p : ℕ} [Fact p.Prime]
    {B : Type} [AddCommGroup B] [Finite B]
    (hp : ∀ b : B, ∃ n : ℕ, p ^ n • b = 0) : zpCorank p B = 0 := by
  classical
  letI : Fintype B := Fintype.ofFinite B
  choose n hn using hp
  let N := Finset.univ.sup n
  have hN (b : B) : p ^ N • b = 0 := by
    have hb : n b ≤ N := Finset.le_sup (f := n) (Finset.mem_univ b)
    obtain ⟨d, hd⟩ := Nat.pow_dvd_pow p hb
    rw [hd, mul_nsmul, hn b, smul_zero]
  have hscalar : (p : ℤ_[p]) ^ N ≠ 0 := by
    apply pow_ne_zero
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hkill (χ : DiscreteDual p B) : ((p : ℤ_[p]) ^ N) • χ = 0 := by
    have hχ : (p ^ N) • χ = 0 := by
      apply AddMonoidHom.ext
      intro b
      have hb := congrArg χ (hN b)
      change (p ^ N) • χ b = 0
      simpa only [map_nsmul, map_zero] using hb
    simpa only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] using hχ
  have hrank : Module.rank ℤ_[p] (DiscreteDual p B) = 0 :=
    rank_eq_zero_iff.mpr (fun χ => ⟨(p : ℤ_[p]) ^ N, hscalar, hkill χ⟩)
  simpa [zpCorank] using congrArg Cardinal.toENat hrank

private theorem finite_kernel_coinvariants_subsingleton {p : ℕ} [Fact p.Prime]
    (r : ℕ) {A : Type} [AddCommGroup A]
    (hA : Nonempty (A ≃+ (Fin r → QpZp p)))
    (f : A →+ A) [Finite f.ker] : Subsingleton (A ⧸ f.range) := by
  letI : Module.Finite ℤ_[p] (DiscreteDual p A) := dual_finite_of_vec r hA
  letI : Module.IsTorsionFree ℤ_[p] (DiscreteDual p A) := dual_torsionfree_of_vec r hA
  have hprimary (b : f.ker) : ∃ n : ℕ, p ^ n • b = 0 := by
    obtain ⟨n, hn⟩ := primary_of_vec r hA b.val
    refine ⟨n, Subtype.ext ?_⟩
    have hn' : p ^ n • b.val = 0 := by
      simpa only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] using hn
    simpa only [AddSubgroup.coe_nsmul] using hn'
  have hKzero : zpCorank p f.ker = 0 := finite_primary_corank_zero hprimary
  have hCzero : zpCorank p (A ⧸ f.range) = 0 := by
    rw [← GreenbergDualScratch.dual_corank_ker_eq_coker f q_divisible inferInstance]
    exact hKzero
  have hCrank : Module.rank ℤ_[p] (DiscreteDual p (A ⧸ f.range)) = 0 := by
    exact Cardinal.toENat_eq_zero.mp hCzero
  have hTkerRank : Module.rank ℤ_[p] (GreenbergDualScratch.dualMap (p := p) f).ker = 0 := by
    rw [← GreenbergDualScratch.dualQuot_range_eq_ker f]
    exact (rank_range_of_injective (GreenbergDualScratch.dualQuot (p := p) f)
      (GreenbergDualScratch.dualQuot_injective f)).trans hCrank
  have hTker : Subsingleton (GreenbergDualScratch.dualMap (p := p) f).ker :=
    rank_zero_iff.mp hTkerRank
  have hCdual : Subsingleton (DiscreteDual p (A ⧸ f.range)) := by
    constructor
    intro χ ψ
    apply GreenbergDualScratch.dualQuot_injective f
    have hχ : GreenbergDualScratch.dualQuot (p := p) f χ ∈
        (GreenbergDualScratch.dualMap (p := p) f).ker := by
      rw [← GreenbergDualScratch.dualQuot_range_eq_ker f]
      exact ⟨χ, rfl⟩
    have hψ : GreenbergDualScratch.dualQuot (p := p) f ψ ∈
        (GreenbergDualScratch.dualMap (p := p) f).ker := by
      rw [← GreenbergDualScratch.dualQuot_range_eq_ker f]
      exact ⟨ψ, rfl⟩
    exact congrArg Subtype.val (Subsingleton.elim
      (⟨_, hχ⟩ : (GreenbergDualScratch.dualMap (p := p) f).ker)
      (⟨_, hψ⟩ : (GreenbergDualScratch.dualMap (p := p) f).ker))
  have hCprimary (b : A ⧸ f.range) : ∃ n : ℕ, p ^ n • b = 0 := by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective f.range b
    obtain ⟨n, hn⟩ := primary_of_vec r hA a
    refine ⟨n, ?_⟩
    have hn' : p ^ n • a = 0 := by
      simpa only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] using hn
    have h := congrArg (QuotientAddGroup.mk' f.range) hn'
    simpa only [map_nsmul, map_zero] using h
  exact pprimary_dual_faithful hCprimary hCdual

theorem ex_2_2_3 {p : ℕ} [Fact p.Prime] (r : ℕ) {A : Type}
    [AddCommGroup A]
    (hA : Nonempty (A ≃+ (Fin r → QpZp p)))
    (ρ : ZpAction p A) :
    zpCorank p (ρ.generator.toAddMonoidHom - AddMonoidHom.id A).ker =
      zpCorank p (ρ.H1) ∧
    (Finite (ρ.generator.toAddMonoidHom - AddMonoidHom.id A).ker →
      Subsingleton (ρ.H1)) := by
  let f : A →+ A := ρ.generator.toAddMonoidHom - AddMonoidHom.id A
  have hp : ∀ a : A, ∃ n : ℕ, (p ^ n : ℤ) • a = 0 :=
    primary_of_vec r hA
  let e : ρ.H1 ≃+ A ⧸ f.range := zpH1EquivCoinvariants hp ρ
  constructor
  · exact (GreenbergDualScratch.dual_corank_ker_eq_coker f q_divisible
      (dual_finite_of_vec r hA)).trans (zpCorank_addEquiv e).symm
  · intro hfinite
    letI : Finite f.ker := hfinite
    have hC : Subsingleton (A ⧸ f.range) :=
      finite_kernel_coinvariants_subsingleton r hA f
    exact ⟨fun a b => e.injective (Subsingleton.elim (e a) (e b))⟩


end Greenberg.IwasawaBenchmark
end Greenberg_Ex_2_2
