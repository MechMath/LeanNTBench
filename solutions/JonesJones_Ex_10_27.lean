import Mathlib

namespace JonesJones_Ex_10_27

open scoped BigOperators
open Filter Topology

namespace ENT_10_ex27

noncomputable def r (n : ℕ) : ℕ :=
  Nat.card {q : ℤ × ℤ // q.1 ^ 2 + q.2 ^ 2 = (n : ℤ)}

noncomputable def L (s : ℝ) : ℝ := ∑' j : ℕ, (-1 : ℝ) ^ j / (2 * j + 1 : ℝ) ^ s

private def gaussianNormFiber (n : ℕ) := {z : GaussianInt // z.norm = (n : ℤ)}

private def gaussianNormEquiv (n : ℕ) :
    {q : ℤ × ℤ // q.1 ^ 2 + q.2 ^ 2 = (n : ℤ)} ≃ gaussianNormFiber n where
  toFun q := ⟨⟨q.1.1, q.1.2⟩, by simpa [gaussianNormFiber, Zsqrtd.norm_def, sq] using q.2⟩
  invFun z := ⟨(z.1.re, z.1.im), by
    simpa [gaussianNormFiber, Zsqrtd.norm_def, sq] using z.2⟩
  left_inv q := by cases q; rfl
  right_inv z := by cases z with | mk z hz => cases z; rfl

private theorem finite_gaussianNormFiber (n : ℕ) : Finite (gaussianNormFiber n) := by
  let I := {z : ℤ // -(n : ℤ) - 1 ≤ z ∧ z ≤ (n : ℤ) + 1}
  haveI : Finite I := (Set.finite_Icc (-(n : ℤ) - 1) ((n : ℤ) + 1)).to_subtype
  let f : gaussianNormFiber n → I × I := fun z =>
    (⟨z.1.re, by
      have hsq : z.1.re ^ 2 ≤ (n : ℤ) := by
        have h := z.2
        simp only [Zsqrtd.norm_def] at h
        nlinarith [sq_nonneg z.1.im]
      constructor <;> nlinarith⟩,
     ⟨z.1.im, by
      have hsq : z.1.im ^ 2 ≤ (n : ℤ) := by
        have h := z.2
        simp only [Zsqrtd.norm_def] at h
        nlinarith [sq_nonneg z.1.re]
      constructor <;> nlinarith⟩)
  exact Finite.of_injective f (by
    intro z w h
    apply Subtype.ext
    apply Zsqrtd.ext
    · simpa [f] using congrArg (fun a => a.1.1) h
    · simpa [f] using congrArg (fun a => a.2.1) h)

private theorem r_eq_gaussianNormFiber_card (n : ℕ) :
    r n = Nat.card (gaussianNormFiber n) := by
  exact Nat.card_congr (gaussianNormEquiv n)

private theorem prime_three_dvd_of_dvd_norm (p : ℕ) (hp : p.Prime)
    (hp3 : p % 4 = 3) (z : GaussianInt) (h : (p : ℤ) ∣ z.norm) :
    (p : GaussianInt) ∣ z := by
  letI : Fact p.Prime := ⟨hp⟩
  have hprime : Prime (p : GaussianInt) :=
    (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).mpr hp3
  have hgauss : (p : GaussianInt) ∣ z * star z := by
    rw [← Zsqrtd.norm_eq_mul_conj]
    exact_mod_cast h
  rcases hprime.dvd_mul.mp hgauss with hz | hz
  · exact hz
  · have hs : star (p : GaussianInt) ∣ star (star z) := map_dvd (starRingEnd GaussianInt) hz
    simpa using hs

private theorem prime_three_sq_dvd_norm (p : ℕ) (hp : p.Prime)
    (hp3 : p % 4 = 3) (z : GaussianInt) (h : (p : ℤ) ∣ z.norm) :
    (p : ℤ) ^ 2 ∣ z.norm := by
  obtain ⟨w, hw⟩ := prime_three_dvd_of_dvd_norm p hp hp3 z h
  rw [hw, Zsqrtd.norm_mul]
  have hn : (p : GaussianInt).norm = (p : ℤ) ^ 2 := by
    simp [Zsqrtd.norm_def, pow_two]
  rw [hn]
  exact dvd_mul_right _ _

private theorem prime_one_gaussian_norm (p : ℕ) (hp : p.Prime)
    (hp1 : p % 4 = 1) :
    ∃ z : GaussianInt, z.norm = (p : ℤ) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (by omega : p % 4 ≠ 3)
  refine ⟨⟨(a : ℤ), (b : ℤ)⟩, ?_⟩
  rw [Zsqrtd.norm_def]
  ring_nf
  exact_mod_cast hab

private theorem prime_three_no_gaussian_norm (p : ℕ) (hp : p.Prime)
    (hp3 : p % 4 = 3) : IsEmpty (gaussianNormFiber p) := by
  refine ⟨fun z => ?_⟩
  have hdiv : (p : ℤ) ∣ z.1.norm := by rw [z.2]
  have hsq := prime_three_sq_dvd_norm p hp hp3 z.1 hdiv
  rw [z.2] at hsq
  have hnat : p ^ 2 ∣ p := by exact_mod_cast hsq
  have hle := Nat.le_of_dvd hp.pos hnat
  nlinarith [hp.two_le]

private theorem r_prime_three_zero (p : ℕ) (hp : p.Prime)
    (hp3 : p % 4 = 3) : r p = 0 := by
  rw [r_eq_gaussianNormFiber_card]
  letI : IsEmpty (gaussianNormFiber p) := prime_three_no_gaussian_norm p hp hp3
  simp

private def fourUnits : Fin 4 → gaussianNormFiber 1
  | ⟨0, _⟩ => ⟨⟨1, 0⟩, by norm_num [Zsqrtd.norm_def]⟩
  | ⟨1, _⟩ => ⟨⟨-1, 0⟩, by norm_num [Zsqrtd.norm_def]⟩
  | ⟨2, _⟩ => ⟨⟨0, 1⟩, by norm_num [Zsqrtd.norm_def]⟩
  | ⟨3, _⟩ => ⟨⟨0, -1⟩, by norm_num [Zsqrtd.norm_def]⟩

private theorem fourUnits_injective : Function.Injective fourUnits := by
  intro i j h
  have hr := congrArg (fun z : gaussianNormFiber 1 => z.1.re) h
  have hi := congrArg (fun z : gaussianNormFiber 1 => z.1.im) h
  fin_cases i <;> fin_cases j
  all_goals (try norm_num [fourUnits] at hr; try norm_num [fourUnits] at hi; try rfl)

private theorem fourUnits_surjective : Function.Surjective fourUnits := by
  rintro ⟨⟨a, b⟩, hab⟩
  have h : a ^ 2 + b ^ 2 = 1 := by
    simpa [Zsqrtd.norm_def, sq] using hab
  have ha : -1 ≤ a ∧ a ≤ 1 := by
    constructor
    · by_contra hh
      have ha' : a ≤ -2 := by omega
      nlinarith [sq_nonneg b]
    · by_contra hh
      have ha' : 2 ≤ a := by omega
      nlinarith [sq_nonneg b]
  have hb : -1 ≤ b ∧ b ≤ 1 := by
    constructor
    · by_contra hh
      have hb' : b ≤ -2 := by omega
      nlinarith [sq_nonneg a]
    · by_contra hh
      have hb' : 2 ≤ b := by omega
      nlinarith [sq_nonneg a]
  have haa : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hbb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases haa with ha | ha | ha <;> rcases hbb with hb | hb | hb
  all_goals subst_vars
  all_goals norm_num at h
  all_goals first
    | exact ⟨0, rfl⟩
    | exact ⟨1, rfl⟩
    | exact ⟨2, rfl⟩
    | exact ⟨3, rfl⟩

private theorem r_one : r 1 = 4 := by
  rw [r_eq_gaussianNormFiber_card]
  let e : Fin 4 ≃ gaussianNormFiber 1 :=
    Equiv.ofBijective fourUnits ⟨fourUnits_injective, fourUnits_surjective⟩
  rw [Nat.card_congr e.symm]
  simp

private theorem prime_norm_irreducible (p : ℕ) (hp : p.Prime)
    (z : GaussianInt) (hz : z.norm = (p : ℤ)) : Irreducible z := by
  have hnotunit : ¬IsUnit z := by
    intro hu
    have hnorm : z.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) z).mpr hu
    have hp1 : p = 1 := by exact_mod_cast hz.symm.trans hnorm
    exact hp.ne_one hp1
  refine irreducible_iff.mpr ⟨hnotunit, ?_⟩
  intro a b hab
  have habnorm : a.norm.natAbs * b.norm.natAbs = p := by
    have h := congrArg Int.natAbs (congrArg Zsqrtd.norm hab.symm)
    rw [Zsqrtd.norm_mul, Int.natAbs_mul, hz, Int.natAbs_natCast] at h
    exact h
  rcases hp.isUnit_or_isUnit habnorm.symm with ha | hb
  · left
    exact Zsqrtd.norm_eq_one_iff.mp (by simpa using ha)
  · right
    exact Zsqrtd.norm_eq_one_iff.mp (by simpa using hb)

private theorem prime_norm_associated_or_conj (p : ℕ) (hp : p.Prime)
    (g z : GaussianInt) (hg : g.norm = (p : ℤ)) (hz : z.norm = (p : ℤ)) :
    Associated z g ∨ Associated z (star g) := by
  have hzprime : Prime z := irreducible_iff_prime.mp (prime_norm_irreducible p hp z hz)
  have hzp : z ∣ (p : GaussianInt) := by
    have hcast : (p : GaussianInt) = (z.norm : GaussianInt) := by exact_mod_cast hz.symm
    rw [hcast, Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right _ _
  have hzg : z ∣ g * star g := by
    have hcast : g * star g = (p : GaussianInt) := by
      rw [← Zsqrtd.norm_eq_mul_conj]
      exact_mod_cast hg
    rw [hcast]
    exact hzp
  rcases hzprime.dvd_mul.mp hzg with h | h
  · exact Or.inl ((prime_norm_irreducible p hp z hz).associated_of_dvd
      (prime_norm_irreducible p hp g hg) h)
  · exact Or.inr ((prime_norm_irreducible p hp z hz).associated_of_dvd
      (prime_norm_irreducible p hp (star g) (by simpa using hg)) h)

private theorem prime_one_norm_re_ne_zero (p : ℕ) (hp : p.Prime)
    (g : GaussianInt) (hg : g.norm = (p : ℤ)) : g.re ≠ 0 := by
  intro hzero
  have hsquare : IsSquare p := by
    refine ⟨g.im.natAbs, ?_⟩
    have h : g.im ^ 2 = (p : ℤ) := by
      simpa [Zsqrtd.norm_def, hzero, sq] using hg
    have hnat : g.im.natAbs ^ 2 = p := by
      apply Nat.cast_injective (R := ℤ)
      simpa [Int.natCast_natAbs, sq_abs] using h
    simpa [sq, mul_comm] using hnat.symm
  exact hp.not_isSquare hsquare

private theorem prime_one_norm_im_ne_zero (p : ℕ) (hp : p.Prime)
    (g : GaussianInt) (hg : g.norm = (p : ℤ)) : g.im ≠ 0 := by
  intro hzero
  have hsquare : IsSquare p := by
    refine ⟨g.re.natAbs, ?_⟩
    have h : g.re ^ 2 = (p : ℤ) := by
      simpa [Zsqrtd.norm_def, hzero, sq] using hg
    have hnat : g.re.natAbs ^ 2 = p := by
      apply Nat.cast_injective (R := ℤ)
      simpa [Int.natCast_natAbs, sq_abs] using h
    simpa [sq, mul_comm] using hnat.symm
  exact hp.not_isSquare hsquare

private theorem prime_one_norm_not_associated_conj (p : ℕ) (hp : p.Prime)
    (hp1 : p % 4 = 1) (g : GaussianInt) (hg : g.norm = (p : ℤ)) :
    ¬ Associated g (star g) := by
  rintro ⟨u, hu⟩
  have hunit : u.val.norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) u.val).mpr u.isUnit
  obtain ⟨i, hi⟩ := fourUnits_surjective ⟨u.val, hunit⟩
  have huv : (fourUnits i).1 = u.val := congrArg Subtype.val hi
  rw [← huv] at hu
  fin_cases i
  · have him := congrArg Zsqrtd.im hu
    simp [fourUnits, Zsqrtd.im_mul] at him
    exact prime_one_norm_im_ne_zero p hp g hg (by omega)
  · have hre := congrArg Zsqrtd.re hu
    simp [fourUnits, Zsqrtd.re_mul] at hre
    exact prime_one_norm_re_ne_zero p hp g hg (by omega)
  · have hre := congrArg Zsqrtd.re hu
    have him := congrArg Zsqrtd.im hu
    simp [fourUnits, Zsqrtd.re_mul, Zsqrtd.im_mul] at hre him
    have hnorm : g.re ^ 2 + g.im ^ 2 = (p : ℤ) := by
      simpa [Zsqrtd.norm_def, sq] using hg
    have hpodd : p % 2 = 1 := by omega
    have hpodd' : (p : ℤ) % 2 = 1 := by exact_mod_cast hpodd
    have heven : (p : ℤ) = 2 * g.im ^ 2 := by rw [← hre] at hnorm; nlinarith [hnorm]
    omega
  · have hre := congrArg Zsqrtd.re hu
    have him := congrArg Zsqrtd.im hu
    simp [fourUnits, Zsqrtd.re_mul, Zsqrtd.im_mul] at hre him
    have hnorm : g.re ^ 2 + g.im ^ 2 = (p : ℤ) := by
      simpa [Zsqrtd.norm_def, sq] using hg
    have hpodd : p % 2 = 1 := by omega
    have hpodd' : (p : ℤ) % 2 = 1 := by exact_mod_cast hpodd
    have heven : (p : ℤ) = 2 * g.im ^ 2 := by rw [← hre] at hnorm; nlinarith [hnorm]
    omega

private def unitOrbit (p : ℕ) (g : GaussianInt) (hg : g.norm = (p : ℤ))
    (i : Fin 4) : gaussianNormFiber p :=
  ⟨g * (fourUnits i).1, by
    rw [Zsqrtd.norm_mul, (fourUnits i).2]
    simpa using hg⟩

private theorem unitOrbit_injective (p : ℕ) (hp : p.Prime)
    (g : GaussianInt) (hg : g.norm = (p : ℤ)) :
    Function.Injective (unitOrbit p g hg) := by
  intro i j h
  have hg0 : g ≠ 0 := by
    intro hzero
    rw [hzero, Zsqrtd.norm_zero] at hg
    exact hp.ne_zero (by exact_mod_cast hg.symm)
  have hmul : g * (fourUnits i).1 = g * (fourUnits j).1 := congrArg Subtype.val h
  exact fourUnits_injective (Subtype.ext (mul_left_cancel₀ hg0 hmul))

private theorem unitOrbit_of_associated (p : ℕ) (g z : GaussianInt)
    (hg : g.norm = (p : ℤ)) (hz : z.norm = (p : ℤ))
    (hassoc : Associated z g) :
    ∃ i : Fin 4, unitOrbit p g hg i = ⟨z, hz⟩ := by
  obtain ⟨u, hu⟩ := hassoc.symm
  have hunit : u.val.norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) u.val).mpr u.isUnit
  obtain ⟨i, hi⟩ := fourUnits_surjective ⟨u.val, hunit⟩
  refine ⟨i, Subtype.ext ?_⟩
  change g * (fourUnits i).1 = z
  rw [congrArg Subtype.val hi]
  exact hu

private theorem unitOrbit_disjoint (p : ℕ) (hp : p.Prime)
    (hp1 : p % 4 = 1) (g : GaussianInt) (hg : g.norm = (p : ℤ))
    (i j : Fin 4) :
    unitOrbit p g hg i ≠
      unitOrbit p (star g) (by simpa using hg) j := by
  intro h
  have hmul : g * (fourUnits i).1 = star g * (fourUnits j).1 :=
    congrArg Subtype.val h
  have hui : IsUnit (fourUnits i).1 :=
    (Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) _).mp (fourUnits i).2
  have huj : IsUnit (fourUnits j).1 :=
    (Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) _).mp (fourUnits j).2
  have hleft : Associated (g * (fourUnits i).1) g :=
    (associated_mul_isUnit_left_iff hui).mpr (Associated.refl g)
  have hright : Associated (star g * (fourUnits j).1) (star g) :=
    (associated_mul_isUnit_left_iff huj).mpr (Associated.refl (star g))
  exact prime_one_norm_not_associated_conj p hp hp1 g hg
    (hleft.symm.trans ((Associated.of_eq hmul).trans hright))

private theorem r_prime_one_eight (p : ℕ) (hp : p.Prime)
    (hp1 : p % 4 = 1) : r p = 8 := by
  obtain ⟨g, hg⟩ := prime_one_gaussian_norm p hp hp1
  let hstar : (star g).norm = (p : ℤ) := by simpa using hg
  let e : Fin 4 ⊕ Fin 4 → gaussianNormFiber p :=
    Sum.elim (unitOrbit p g hg) (unitOrbit p (star g) hstar)
  have hinj : Function.Injective e := by
    intro i j hij
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        exact congrArg Sum.inl ((unitOrbit_injective p hp g hg) hij)
      | inr j =>
        exact False.elim (unitOrbit_disjoint p hp hp1 g hg i j hij)
    | inr i =>
      cases j with
      | inl j =>
        exact False.elim (unitOrbit_disjoint p hp hp1 g hg j i hij.symm)
      | inr j =>
        exact congrArg Sum.inr ((unitOrbit_injective p hp (star g) hstar) hij)
  have hsurj : Function.Surjective e := by
    intro z
    rcases prime_norm_associated_or_conj p hp g z.1 hg z.2 with h | h
    · obtain ⟨i, hi⟩ := unitOrbit_of_associated p g z.1 hg z.2 h
      exact ⟨Sum.inl i, hi⟩
    · obtain ⟨i, hi⟩ := unitOrbit_of_associated p (star g) z.1 hstar z.2 h
      exact ⟨Sum.inr i, hi⟩
  let equiv : (Fin 4 ⊕ Fin 4) ≃ gaussianNormFiber p :=
    Equiv.ofBijective e ⟨hinj, hsurj⟩
  rw [r_eq_gaussianNormFiber_card, Nat.card_congr equiv.symm]
  simp

private def fourTwos : Fin 4 → gaussianNormFiber 2
  | ⟨0, _⟩ => ⟨⟨1, 1⟩, by norm_num [Zsqrtd.norm_def]⟩
  | ⟨1, _⟩ => ⟨⟨1, -1⟩, by norm_num [Zsqrtd.norm_def]⟩
  | ⟨2, _⟩ => ⟨⟨-1, 1⟩, by norm_num [Zsqrtd.norm_def]⟩
  | ⟨3, _⟩ => ⟨⟨-1, -1⟩, by norm_num [Zsqrtd.norm_def]⟩

private theorem fourTwos_injective : Function.Injective fourTwos := by
  intro i j h
  have hr := congrArg (fun z : gaussianNormFiber 2 => z.1.re) h
  have hi := congrArg (fun z : gaussianNormFiber 2 => z.1.im) h
  fin_cases i <;> fin_cases j
  all_goals (try norm_num [fourTwos] at hr; try norm_num [fourTwos] at hi; try rfl)

private theorem fourTwos_surjective : Function.Surjective fourTwos := by
  rintro ⟨⟨a, b⟩, hab⟩
  have h : a ^ 2 + b ^ 2 = 2 := by
    simpa [Zsqrtd.norm_def, sq] using hab
  have ha : -1 ≤ a ∧ a ≤ 1 := by
    constructor
    · by_contra hh
      have ha' : a ≤ -2 := by omega
      nlinarith [sq_nonneg b]
    · by_contra hh
      have ha' : 2 ≤ a := by omega
      nlinarith [sq_nonneg b]
  have hb : -1 ≤ b ∧ b ≤ 1 := by
    constructor
    · by_contra hh
      have hb' : b ≤ -2 := by omega
      nlinarith [sq_nonneg a]
    · by_contra hh
      have hb' : 2 ≤ b := by omega
      nlinarith [sq_nonneg a]
  have haa : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hbb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases haa with ha | ha | ha <;> rcases hbb with hb | hb | hb
  all_goals subst_vars
  all_goals norm_num at h
  all_goals first
    | exact ⟨0, rfl⟩
    | exact ⟨1, rfl⟩
    | exact ⟨2, rfl⟩
    | exact ⟨3, rfl⟩

private theorem r_two : r 2 = 4 := by
  rw [r_eq_gaussianNormFiber_card]
  let e : Fin 4 ≃ gaussianNormFiber 2 :=
    Equiv.ofBijective fourTwos ⟨fourTwos_injective, fourTwos_surjective⟩
  rw [Nat.card_congr e.symm]
  simp

private theorem prime_one_dvd_or_conj (p m : ℕ) (hp : p.Prime)
    (g : GaussianInt) (hg : g.norm = (p : ℤ))
    (z : GaussianInt) (hz : z.norm = (p * m : ℤ)) :
    g ∣ z ∨ star g ∣ z := by
  have hgprime : Prime g := irreducible_iff_prime.mp (prime_norm_irreducible p hp g hg)
  have hgp : g ∣ (p : GaussianInt) := by
    have hcast : (p : GaussianInt) = (g.norm : GaussianInt) := by exact_mod_cast hg.symm
    rw [hcast, Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right _ _
  have hgn : g ∣ (p * m : GaussianInt) := by
    exact hgp.trans (dvd_mul_right _ _)
  have hgzz : g ∣ z * star z := by
    rw [← Zsqrtd.norm_eq_mul_conj]
    have hcast : (z.norm : GaussianInt) = (p * m : GaussianInt) := by
      exact_mod_cast hz
    rw [hcast]
    exact hgn
  rcases hgprime.dvd_mul.mp hgzz with h | h
  · exact Or.inl h
  · right
    have hs : star g ∣ star (star z) := map_dvd (starRingEnd GaussianInt) h
    simpa using hs

private def normMulFiber (p m : ℕ) (g : GaussianInt)
    (hg : g.norm = (p : ℤ)) :
    gaussianNormFiber m → gaussianNormFiber (p * m) := fun z =>
  ⟨g * z.1, by
    rw [Zsqrtd.norm_mul, hg, z.2]
    norm_cast⟩

private theorem normMulFiber_injective (p m : ℕ) (hp : p.Prime)
    (g : GaussianInt) (hg : g.norm = (p : ℤ)) :
    Function.Injective (normMulFiber p m g hg) := by
  intro z w h
  have hg0 : g ≠ 0 := by
    intro hzero
    rw [hzero, Zsqrtd.norm_zero] at hg
    exact hp.ne_zero (by exact_mod_cast hg.symm)
  exact Subtype.ext (mul_left_cancel₀ hg0 (congrArg Subtype.val h))

private theorem normMulFiber_iff_dvd (p m : ℕ) (hp : p.Prime)
    (g : GaussianInt) (hg : g.norm = (p : ℤ)) (z : gaussianNormFiber (p * m)) :
    (∃ w, normMulFiber p m g hg w = z) ↔ g ∣ z.1 := by
  constructor
  · rintro ⟨w, rfl⟩
    exact dvd_mul_right _ _
  · rintro ⟨w, hw⟩
    have hnorm : w.norm = (m : ℤ) := by
      have h := z.2
      rw [hw, Zsqrtd.norm_mul, hg] at h
      exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero) h
    exact ⟨⟨w, hnorm⟩, Subtype.ext hw.symm⟩

private noncomputable def normMulFiberEquivDvd (p m : ℕ) (hp : p.Prime)
    (g : GaussianInt) (hg : g.norm = (p : ℤ)) :
    gaussianNormFiber m ≃
      {z : gaussianNormFiber (p * m) // g ∣ z.1} := by
  let f : gaussianNormFiber m → {z : gaussianNormFiber (p * m) // g ∣ z.1} :=
    fun z => ⟨normMulFiber p m g hg z, dvd_mul_right _ _⟩
  apply Equiv.ofBijective f
  constructor
  · intro z w h
    exact normMulFiber_injective p m hp g hg (congrArg Subtype.val h)
  · rintro ⟨z, hz⟩
    obtain ⟨w, hw⟩ := (normMulFiber_iff_dvd p m hp g hg z).mpr hz
    exact ⟨w, Subtype.ext hw⟩

private theorem prime_one_dvd_and_conj_iff_p_dvd (p : ℕ) (hp : p.Prime)
    (hp1 : p % 4 = 1) (g : GaussianInt) (hg : g.norm = (p : ℤ))
    (z : GaussianInt) :
    (g ∣ z ∧ star g ∣ z) ↔ (p : GaussianInt) ∣ z := by
  have hpcast : (p : GaussianInt) = g * star g := by
    rw [← Zsqrtd.norm_eq_mul_conj]
    exact_mod_cast hg.symm
  constructor
  · rintro ⟨hgz, hsz⟩
    obtain ⟨w, hw⟩ := hsz
    have hprime : Prime g := irreducible_iff_prime.mp (prime_norm_irreducible p hp g hg)
    have hnotdvd : ¬g ∣ star g := by
      intro hdvd
      have hassoc : Associated g (star g) :=
        (prime_norm_irreducible p hp g hg).associated_of_dvd
          (prime_norm_irreducible p hp (star g) (by simpa using hg)) hdvd
      exact prime_one_norm_not_associated_conj p hp hp1 g hg hassoc
    have hgw : g ∣ w := (hprime.dvd_mul.mp (hw ▸ hgz)).resolve_left hnotdvd
    obtain ⟨v, hv⟩ := hgw
    refine ⟨v, ?_⟩
    rw [hw, hv, hpcast]
    ring
  · intro hz
    rw [hpcast] at hz
    constructor
    · exact (dvd_mul_right g (star g)).trans hz
    · exact (dvd_mul_left (star g) g).trans hz

private noncomputable def primeOneIntersectionEquiv (p m : ℕ) (hp : p.Prime)
    (hp1 : p % 4 = 1) (g : GaussianInt) (hg : g.norm = (p : ℤ)) :
    gaussianNormFiber m ≃
      {z : gaussianNormFiber (p * (p * m)) // g ∣ z.1 ∧ star g ∣ z.1} := by
  let f : gaussianNormFiber m →
      {z : gaussianNormFiber (p * (p * m)) // g ∣ z.1 ∧ star g ∣ z.1} :=
    fun z => ⟨⟨(p : GaussianInt) * z.1, by
      rw [Zsqrtd.norm_mul, z.2]
      simp [Zsqrtd.norm_natCast]
      ring⟩,
      (prime_one_dvd_and_conj_iff_p_dvd p hp hp1 g hg _).mpr (dvd_mul_right _ _)⟩
  apply Equiv.ofBijective f
  constructor
  · intro z w h
    have hp0 : (p : GaussianInt) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact Subtype.ext (mul_left_cancel₀ hp0 (congrArg (fun a => a.1.1) h))
  · rintro ⟨z, hz⟩
    obtain ⟨w, hw⟩ := (prime_one_dvd_and_conj_iff_p_dvd p hp hp1 g hg _).mp hz
    have hnorm : w.norm = (m : ℤ) := by
      have h := z.2
      rw [hw, Zsqrtd.norm_mul] at h
      have hcast : (p : GaussianInt).norm = (p : ℤ) ^ 2 := by
        simp [Zsqrtd.norm_def, pow_two]
      rw [hcast] at h
      have hp0 : (p : ℤ) ^ 2 ≠ 0 := by exact_mod_cast (pow_ne_zero 2 hp.ne_zero)
      have h' : (p : ℤ) ^ 2 * w.norm = (p : ℤ) ^ 2 * (m : ℤ) := by
        convert h using 1
        push_cast
        ring
      exact mul_left_cancel₀ hp0 h'
    refine ⟨⟨w, hnorm⟩, ?_⟩
    exact Subtype.ext (Subtype.ext hw.symm)

private theorem r_prime_one_recurrence (p m : ℕ) (hp : p.Prime)
    (hp1 : p % 4 = 1) :
    r (p * (p * m)) + r m = 2 * r (p * m) := by
  classical
  obtain ⟨g, hg⟩ := prime_one_gaussian_norm p hp hp1
  let hstar : (star g).norm = (p : ℤ) := by simpa using hg
  letI : Finite (gaussianNormFiber (p * (p * m))) :=
    finite_gaussianNormFiber (p * (p * m))
  letI : Finite (gaussianNormFiber (p * m)) := finite_gaussianNormFiber (p * m)
  letI : Finite (gaussianNormFiber m) := finite_gaussianNormFiber m
  letI : Fintype (gaussianNormFiber (p * (p * m))) :=
    Fintype.ofFinite (gaussianNormFiber (p * (p * m)))
  letI : Fintype (gaussianNormFiber (p * m)) :=
    Fintype.ofFinite (gaussianNormFiber (p * m))
  letI : Fintype (gaussianNormFiber m) := Fintype.ofFinite (gaussianNormFiber m)
  let A : Finset (gaussianNormFiber (p * (p * m))) :=
    Finset.univ.filter (fun z => g ∣ z.1)
  let B : Finset (gaussianNormFiber (p * (p * m))) :=
    Finset.univ.filter (fun z => star g ∣ z.1)
  have hU : A ∪ B = Finset.univ := by
    ext z
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    simpa [A, B] using prime_one_dvd_or_conj p (p * m) hp g hg z.1 z.2
  have hA : A.card = r (p * m) := by
    calc
      A.card = Fintype.card {z : gaussianNormFiber (p * (p * m)) // g ∣ z.1} := by
        simpa [A] using (Fintype.card_subtype (fun z : gaussianNormFiber (p * (p * m)) => g ∣ z.1)).symm
      _ = Fintype.card (gaussianNormFiber (p * m)) :=
        Fintype.card_congr (normMulFiberEquivDvd p (p * m) hp g hg).symm
      _ = r (p * m) := by simp [r_eq_gaussianNormFiber_card]
  have hB : B.card = r (p * m) := by
    calc
      B.card = Fintype.card {z : gaussianNormFiber (p * (p * m)) // star g ∣ z.1} := by
        simpa [B] using (Fintype.card_subtype (fun z : gaussianNormFiber (p * (p * m)) => star g ∣ z.1)).symm
      _ = Fintype.card (gaussianNormFiber (p * m)) :=
        Fintype.card_congr (normMulFiberEquivDvd p (p * m) hp (star g) hstar).symm
      _ = r (p * m) := by simp [r_eq_gaussianNormFiber_card]
  have hI : (A ∩ B).card = r m := by
    calc
      (A ∩ B).card = Fintype.card
          {z : gaussianNormFiber (p * (p * m)) // g ∣ z.1 ∧ star g ∣ z.1} := by
        simpa [A, B, Finset.filter_and] using
          (Fintype.card_subtype (fun z : gaussianNormFiber (p * (p * m)) =>
            g ∣ z.1 ∧ star g ∣ z.1)).symm
      _ = Fintype.card (gaussianNormFiber m) :=
        Fintype.card_congr (primeOneIntersectionEquiv p m hp hp1 g hg).symm
      _ = r m := by simp [r_eq_gaussianNormFiber_card]
  have hcard := Finset.card_union_add_card_inter A B
  rw [hU, hA, hB, hI] at hcard
  simpa [r_eq_gaussianNormFiber_card, two_mul] using hcard

private theorem p_dvd_m_of_p_dvd_gaussian (p m : ℕ) (hp : p.Prime)
    (z : gaussianNormFiber (p * m)) (hz : (p : GaussianInt) ∣ z.1) : p ∣ m := by
  obtain ⟨w, hw⟩ := hz
  have h := z.2
  rw [hw, Zsqrtd.norm_mul] at h
  have hnorm : (p : GaussianInt).norm = (p : ℤ) ^ 2 := by
    simp [Zsqrtd.norm_def, pow_two]
  rw [hnorm] at h
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h' : (p : ℤ) * (m : ℤ) = (p : ℤ) * ((p : ℤ) * w.norm) := by
    convert h.symm using 1
    ring
  have hdiv : (p : ℤ) ∣ (m : ℤ) :=
    ⟨w.norm, mul_left_cancel₀ hp0 h'⟩
  exact_mod_cast hdiv

private theorem r_prime_one_coprime_step (p m : ℕ) (hp : p.Prime)
    (hp1 : p % 4 = 1) (hpm : ¬p ∣ m) :
    r (p * m) = 2 * r m := by
  classical
  obtain ⟨g, hg⟩ := prime_one_gaussian_norm p hp hp1
  let hstar : (star g).norm = (p : ℤ) := by simpa using hg
  letI : Finite (gaussianNormFiber (p * m)) := finite_gaussianNormFiber (p * m)
  letI : Finite (gaussianNormFiber m) := finite_gaussianNormFiber m
  letI : Fintype (gaussianNormFiber (p * m)) := Fintype.ofFinite (gaussianNormFiber (p * m))
  letI : Fintype (gaussianNormFiber m) := Fintype.ofFinite (gaussianNormFiber m)
  let A : Finset (gaussianNormFiber (p * m)) := Finset.univ.filter (fun z => g ∣ z.1)
  let B : Finset (gaussianNormFiber (p * m)) := Finset.univ.filter (fun z => star g ∣ z.1)
  have hU : A ∪ B = Finset.univ := by
    ext z
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    simpa [A, B] using prime_one_dvd_or_conj p m hp g hg z.1 z.2
  have hD : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro z hzA hzB
    have hboth : g ∣ z.1 ∧ star g ∣ z.1 := by
      simpa [A, B] using And.intro hzA hzB
    exact hpm (p_dvd_m_of_p_dvd_gaussian p m hp z
      ((prime_one_dvd_and_conj_iff_p_dvd p hp hp1 g hg z.1).mp hboth))
  have hA : A.card = r m := by
    calc
      A.card = Fintype.card {z : gaussianNormFiber (p * m) // g ∣ z.1} := by
        simpa [A] using (Fintype.card_subtype (fun z : gaussianNormFiber (p * m) => g ∣ z.1)).symm
      _ = Fintype.card (gaussianNormFiber m) :=
        Fintype.card_congr (normMulFiberEquivDvd p m hp g hg).symm
      _ = r m := by simp [r_eq_gaussianNormFiber_card]
  have hB : B.card = r m := by
    calc
      B.card = Fintype.card {z : gaussianNormFiber (p * m) // star g ∣ z.1} := by
        simpa [B] using (Fintype.card_subtype (fun z : gaussianNormFiber (p * m) => star g ∣ z.1)).symm
      _ = Fintype.card (gaussianNormFiber m) :=
        Fintype.card_congr (normMulFiberEquivDvd p m hp (star g) hstar).symm
      _ = r m := by simp [r_eq_gaussianNormFiber_card]
  have hcard := Finset.card_union_of_disjoint hD
  rw [hU, hA, hB] at hcard
  simpa [r_eq_gaussianNormFiber_card, two_mul] using hcard

private theorem r_prime_one_pow_coprime (p m k : ℕ) (hp : p.Prime)
    (hp1 : p % 4 = 1) (hpm : ¬p ∣ m) :
    r (p ^ k * m) = (k + 1) * r m := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simpa using r_prime_one_coprime_step p m hp hp1 hpm
  | more k ih0 ih1 =>
    have hrec := r_prime_one_recurrence p (p ^ k * m) hp hp1
    have hpow1 : p ^ (k + 1) * m = p * (p ^ k * m) := by
      simp [pow_succ, mul_comm, mul_left_comm]
    have hpow2 : p ^ (k + 2) * m = p * (p * (p ^ k * m)) := by
      simp [pow_add, pow_two, mul_assoc, mul_comm, mul_left_comm]
    rw [← hpow2, ← hpow1, ih0, ih1] at hrec
    ring_nf at hrec ⊢
    omega

private theorem prime_three_no_coprime_norm (p m : ℕ) (hp : p.Prime)
    (hp3 : p % 4 = 3) (hpm : ¬p ∣ m) : IsEmpty (gaussianNormFiber (p * m)) := by
  refine ⟨fun z => ?_⟩
  have hpdiv : (p : ℤ) ∣ z.1.norm := by rw [z.2]; exact_mod_cast (dvd_mul_right p m)
  have hp2div := prime_three_sq_dvd_norm p hp hp3 z.1 hpdiv
  rw [z.2] at hp2div
  have hnat : p ^ 2 ∣ p * m := by exact_mod_cast hp2div
  have hpd : p ∣ m := by
    have h : p * p ∣ p * m := by simpa [pow_two] using hnat
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp h
  exact hpm hpd

private noncomputable def primeThreeDoubleEquiv (p m : ℕ) (hp : p.Prime)
    (hp3 : p % 4 = 3) :
    gaussianNormFiber m ≃ gaussianNormFiber (p * (p * m)) := by
  let f : gaussianNormFiber m → gaussianNormFiber (p * (p * m)) :=
    fun z => ⟨(p : GaussianInt) * z.1, by
      rw [Zsqrtd.norm_mul, z.2]
      simp [Zsqrtd.norm_natCast]
      ring⟩
  apply Equiv.ofBijective f
  constructor
  · intro z w h
    have hp0 : (p : GaussianInt) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact Subtype.ext (mul_left_cancel₀ hp0 (congrArg Subtype.val h))
  · intro z
    have hpdiv : (p : ℤ) ∣ z.1.norm := by
      rw [z.2]
      exact_mod_cast (dvd_mul_right p (p * m))
    obtain ⟨w, hw⟩ := prime_three_dvd_of_dvd_norm p hp hp3 z.1 hpdiv
    have hnorm : w.norm = (m : ℤ) := by
      have h := z.2
      rw [hw, Zsqrtd.norm_mul] at h
      have hcast : (p : GaussianInt).norm = (p : ℤ) ^ 2 := by
        simp [Zsqrtd.norm_def, pow_two]
      rw [hcast] at h
      have hp0 : (p : ℤ) ^ 2 ≠ 0 := by exact_mod_cast (pow_ne_zero 2 hp.ne_zero)
      have h' : (p : ℤ) ^ 2 * w.norm = (p : ℤ) ^ 2 * (m : ℤ) := by
        convert h using 1
        push_cast
        ring
      exact mul_left_cancel₀ hp0 h'
    exact ⟨⟨w, hnorm⟩, Subtype.ext hw.symm⟩

private theorem r_prime_three_double (p m : ℕ) (hp : p.Prime)
    (hp3 : p % 4 = 3) : r (p * (p * m)) = r m := by
  simp only [r_eq_gaussianNormFiber_card]
  exact (Nat.card_congr (primeThreeDoubleEquiv p m hp hp3)).symm

private theorem r_prime_three_pow_coprime (p m k : ℕ) (hp : p.Prime)
    (hp3 : p % 4 = 3) (hpm : ¬p ∣ m) :
    r (p ^ k * m) = if k % 2 = 0 then r m else 0 := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    haveI : IsEmpty (gaussianNormFiber (p * m)) :=
      prime_three_no_coprime_norm p m hp hp3 hpm
    simp [r_eq_gaussianNormFiber_card]
  | more k ih0 ih1 =>
    have hpow : p ^ (k + 2) * m = p * (p * (p ^ k * m)) := by
      simp [pow_add, pow_two, mul_assoc, mul_comm, mul_left_comm]
    rw [hpow, r_prime_three_double p (p ^ k * m) hp hp3, ih0]
    have heq : (k + 2) % 2 = k % 2 := by omega
    rw [heq]

private theorem two_gaussian_dvd_of_even_norm (m : ℕ)
    (z : gaussianNormFiber (2 * m)) : (⟨1, 1⟩ : GaussianInt) ∣ z.1 := by
  let g : GaussianInt := ⟨1, 1⟩
  have hg : g.norm = (2 : ℤ) := by norm_num [g, Zsqrtd.norm_def]
  rcases prime_one_dvd_or_conj 2 m Nat.prime_two g hg z.1 z.2 with h | h
  · exact h
  · have hstar : star g = g * (⟨0, -1⟩ : GaussianInt) := by
      apply Zsqrtd.ext
      · norm_num [g, Zsqrtd.re_mul]
      · norm_num [g, Zsqrtd.im_mul]
    change g ∣ z.1
    exact (hstar.symm ▸ dvd_mul_right g (⟨0, -1⟩ : GaussianInt)).trans h

private noncomputable def twoNormEquiv (m : ℕ) :
    gaussianNormFiber m ≃ gaussianNormFiber (2 * m) := by
  let g : GaussianInt := ⟨1, 1⟩
  have hg : g.norm = (2 : ℤ) := by norm_num [g, Zsqrtd.norm_def]
  apply Equiv.ofBijective (normMulFiber 2 m g hg)
  constructor
  · exact normMulFiber_injective 2 m Nat.prime_two g hg
  · intro z
    exact (normMulFiber_iff_dvd 2 m Nat.prime_two g hg z).mpr
      (two_gaussian_dvd_of_even_norm m z)

private theorem r_two_step (m : ℕ) : r (2 * m) = r m := by
  simp only [r_eq_gaussianNormFiber_card]
  exact (Nat.card_congr (twoNormEquiv m)).symm

private theorem r_two_pow (m k : ℕ) : r (2 ^ k * m) = r m := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      r (2 ^ (k + 1) * m) = r (2 * (2 ^ k * m)) := by congr 1; ring
      _ = r (2 ^ k * m) := r_two_step _
      _ = r m := ih

private def chi4 (n : ℕ) : ℂ :=
  if n % 2 = 0 then 0 else (-1 : ℂ) ^ (n / 2)

private theorem chi4_bound (n : ℕ) : ‖chi4 n‖ ≤ 1 := by
  simp only [chi4]
  split_ifs <;> simp

private theorem chi4_eq_mulChar (n : ℕ) :
    chi4 n = (ZMod.χ₄ (n : ZMod 4) : ℂ) := by
  by_cases he : n % 2 = 0
  · have hz : ZMod.χ₄ (n : ZMod 4) = 0 := by
      rw [ZMod.χ₄_nat_eq_if_mod_four]
      simp [he]
    simp [chi4, he, hz]
  · have ho : n % 2 = 1 := by omega
    rw [ZMod.χ₄_eq_neg_one_pow ho]
    simp [chi4, he]

private theorem chi4_mul (m n : ℕ) : chi4 (m * n) = chi4 m * chi4 n := by
  rw [chi4_eq_mulChar, chi4_eq_mulChar, chi4_eq_mulChar]
  simp [map_mul]

private def chiAF : ArithmeticFunction ℂ :=
  ⟨chi4, by simp [chi4]⟩

private theorem chiAF_multiplicative : chiAF.IsMultiplicative := by
  constructor
  · simp [chiAF, chi4]
  · intro m n _
    exact chi4_mul m n

private def countAF : ArithmeticFunction ℂ := chiAF * (ArithmeticFunction.zeta : ArithmeticFunction ℂ)

private theorem countAF_multiplicative : countAF.IsMultiplicative :=
  chiAF_multiplicative.mul ArithmeticFunction.isMultiplicative_zeta.natCast

private theorem countAF_prime_pow (p k : ℕ) (hp : p.Prime) :
    countAF (p ^ k) = ∑ j ∈ Finset.range (k + 1), chi4 (p ^ j) := by
  rw [countAF, ArithmeticFunction.coe_mul_zeta_apply,
    Nat.sum_divisors_prime_pow hp]
  simp [chiAF]

private theorem chi4_pow (p k : ℕ) : chi4 (p ^ k) = chi4 p ^ k := by
  induction k with
  | zero => simp [chi4]
  | succ k ih =>
    rw [pow_succ, chi4_mul, ih, pow_succ]

private theorem chi4_prime_one (p : ℕ) (hp1 : p % 4 = 1) : chi4 p = 1 := by
  rw [chi4_eq_mulChar, ZMod.χ₄_nat_one_mod_four hp1]
  simp

private theorem chi4_prime_three (p : ℕ) (hp3 : p % 4 = 3) : chi4 p = -1 := by
  rw [chi4_eq_mulChar, ZMod.χ₄_nat_three_mod_four hp3]
  simp

private theorem chi4_two : chi4 2 = 0 := by norm_num [chi4]

private theorem countAF_prime_one_pow (p k : ℕ) (hp : p.Prime)
    (hp1 : p % 4 = 1) : countAF (p ^ k) = (k + 1 : ℂ) := by
  rw [countAF_prime_pow p k hp]
  simp_rw [chi4_pow, chi4_prime_one p hp1, one_pow]
  simp

private theorem countAF_two_pow (k : ℕ) : countAF (2 ^ k) = 1 := by
  rw [countAF_prime_pow 2 k Nat.prime_two]
  simp_rw [chi4_pow, chi4_two]
  simp

private theorem countAF_prime_three_pow (p k : ℕ) (hp : p.Prime)
    (hp3 : p % 4 = 3) :
    countAF (p ^ k) = if k % 2 = 0 then 1 else 0 := by
  rw [countAF_prime_pow p k hp]
  simp_rw [chi4_pow, chi4_prime_three p hp3]
  rw [← Fin.sum_univ_eq_sum_range]
  rw [Fin.sum_neg_one_pow]
  by_cases hk : k % 2 = 0
  · have hne : ¬Even (k + 1) := by rw [Nat.even_iff]; omega
    simp [hk, hne]
  · have he : Even (k + 1) := by rw [Nat.even_iff]; omega
    simp [hk, he]

private theorem r_prime_pow_coprime_as_countAF (p m k : ℕ) (hp : p.Prime)
    (hpm : ¬p ∣ m) :
    (r (p ^ k * m) : ℂ) = countAF (p ^ k) * (r m : ℂ) := by
  by_cases hp2 : p = 2
  · subst p
    rw [r_two_pow, countAF_two_pow]
    simp
  have hodd : p % 2 = 1 := by
    rcases hp.odd_of_ne_two hp2 with ⟨t, ht⟩
    omega
  have hcase : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hcase with hp1 | hp3
  · rw [r_prime_one_pow_coprime p m k hp hp1 hpm,
      countAF_prime_one_pow p k hp hp1]
    push_cast
    ring
  · rw [r_prime_three_pow_coprime p m k hp hp3 hpm,
      countAF_prime_three_pow p k hp hp3]
    split_ifs <;> simp

private theorem count_formula_nat (n : ℕ) (hn : n ≠ 0) :
    (r n : ℂ) = 4 * countAF n := by
  suffices hall : ∀ n : ℕ, n ≠ 0 → (r n : ℂ) = 4 * countAF n from hall n hn
  intro n
  induction n using Nat.recOnPrimePow with
  | zero => intro h; contradiction
  | one =>
    intro _
    simp [r_one, countAF_multiplicative.map_one]
  | prime_pow_mul m p k hp hpm hk ih =>
    intro _
    have hm : m ≠ 0 := by
      intro hz
      subst m
      exact hpm (dvd_zero p)
    have hcop : (p ^ k).Coprime m :=
      ((hp.coprime_iff_not_dvd).mpr hpm).pow_left k
    rw [r_prime_pow_coprime_as_countAF p m k hp hpm,
      countAF_multiplicative.map_mul_of_coprime hcop, ih hm]
    ring

private theorem countAF_eq_convolution (n : ℕ) :
    countAF n = LSeries.convolution chi4 (fun _ => 1) n := by
  have hf : (chiAF : ℕ → ℂ) = chi4 := rfl
  have hg : ∀ {j : ℕ}, j ≠ 0 →
      ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) j) = 1 := by
    intro j hj
    simp [ArithmeticFunction.zeta_apply_ne hj]
  have hconv := LSeries.convolution_congr
    (f := (chiAF : ℕ → ℂ)) (f' := chi4)
    (g := ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) : ℕ → ℂ))
    (g' := fun _ => 1) (fun _ => hf ▸ rfl) (fun hj => hg hj)
  have hmul := ArithmeticFunction.coe_mul chiAF
    (ArithmeticFunction.zeta : ArithmeticFunction ℂ)
  exact congrFun (hmul.symm.trans hconv) n

private theorem chi4_lseries (s : ℝ) (hs : 1 < s) :
    LSeries chi4 (s : ℂ) = (L s : ℂ) := by
  have hsum : LSeriesSummable chi4 (s : ℂ) :=
    LSeriesSummable_of_bounded_of_one_lt_re
      (fun n _ => chi4_bound n) (by simpa using hs)
  have he : Summable (fun j : ℕ => LSeries.term chi4 (s : ℂ) (2 * j)) :=
    summable_zero.congr (by
      intro j
      simp [LSeries.term_def, chi4])
  have ho : Summable (fun j : ℕ => LSeries.term chi4 (s : ℂ) (2 * j + 1)) :=
    hsum.comp_injective (by intro a b h; dsimp only at h; omega : Function.Injective (fun j : ℕ => 2 * j + 1))
  have hsplit := tsum_even_add_odd he ho
  rw [show (∑' j : ℕ, LSeries.term chi4 (s : ℂ) (2 * j)) = 0 by
    simp [LSeries.term_def, chi4]] at hsplit
  rw [zero_add] at hsplit
  change (∑' j : ℕ, LSeries.term chi4 (s : ℂ) (2 * j + 1)) =
    LSeries chi4 (s : ℂ) at hsplit
  rw [← hsplit, L, Complex.ofReal_tsum]
  congr 1
  funext j
  simp [chi4, Complex.ofReal_div,
    Complex.ofReal_cpow (show 0 ≤ (2 * j + 1 : ℝ) by positivity),
    show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 1) / 2 = j by omega]

private theorem statement_of_count_formula
    (hcount : ∀ n : ℕ, n ≠ 0 →
      (r n : ℂ) = 4 * LSeries.convolution chi4 (fun _ => 1) n)
    (s : ℝ) (hs : 1 < s) :
    LSeries (fun n => (r n : ℂ)) s = 4 * (L s : ℂ) * riemannZeta s := by
  have hχ : LSeriesSummable chi4 (s : ℂ) :=
    LSeriesSummable_of_bounded_of_one_lt_re
      (fun n _ => chi4_bound n) (by simpa using hs)
  have hone : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) (s : ℂ) :=
    LSeriesSummable_one_iff.mpr (by simpa using hs)
  calc
    LSeries (fun n => (r n : ℂ)) s =
        LSeries (fun n => 4 * LSeries.convolution chi4 (fun _ => 1) n) s :=
      LSeries_congr (fun hn => hcount _ hn) _
    _ = 4 * LSeries (LSeries.convolution chi4 (fun _ => 1)) s := by
      convert (LSeries_smul (LSeries.convolution chi4 (fun _ => 1)) 4 (s : ℂ)) using 1
    _ = 4 * (L s : ℂ) * riemannZeta s := by
      rw [LSeries_convolution' hχ hone, chi4_lseries s hs]
      have hz : LSeries (fun _ : ℕ => (1 : ℂ)) (s : ℂ) = riemannZeta s := by
        simpa using LSeries_one_eq_riemannZeta (by simpa using hs)
      rw [hz, mul_assoc]

theorem statement (s : ℝ) (hs : 1 < s) :
    LSeries (fun n => (r n : ℂ)) s
      = 4 * (L s : ℂ) * riemannZeta s := by
  apply statement_of_count_formula (s := s) ?_ hs
  intro n hn
  rw [count_formula_nat n hn, countAF_eq_convolution]

end ENT_10_ex27
end JonesJones_Ex_10_27
