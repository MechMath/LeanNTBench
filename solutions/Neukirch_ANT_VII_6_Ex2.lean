import Mathlib

namespace Neukirch_ANT_VII_6_Ex2
namespace Neukirch.Chapter7.Section6

open scoped Classical Real Complex nonZeroDivisors
open NumberField IsDedekindDomain

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [NumberField K]
  [Module.Free ℤ R] [Module.Finite ℤ R]

noncomputable def def_6_5_moebius (a : Ideal R) : ℤ :=
  if a = ⊤ then 1
  else if Squarefree a then (-1) ^ (UniqueFactorizationMonoid.factors a).toFinset.card
  else 0

omit [Module.Free ℤ R] [Module.Finite ℤ R] in
private theorem moebius_eq_ufm (a : Ideal R) :
    def_6_5_moebius R a = UniqueFactorizationMonoid.moebius a := by
  classical
  by_cases htop : a = ⊤
  · subst a
    simp [def_6_5_moebius, ← Ideal.one_eq_top]
  by_cases hs : Squarefree a
  · simp only [def_6_5_moebius, if_neg htop, if_pos hs,
      hs.moebius_eq]
    rw [Multiset.toFinset_card_of_nodup]
    rw [UniqueFactorizationMonoid.factors_eq_normalizedFactors]
    exact (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors
      hs.ne_zero).mp hs
  · simp [def_6_5_moebius, htop, hs]

omit [Module.Free ℤ R] [Module.Finite ℤ R] in
private theorem ideal_mul_div_cancel (b c : Ideal R) (hb : b ≠ ⊥) :
    b * c / b = c := by
  apply le_antisymm
  · apply Ideal.dvd_iff_le.mp
    apply (mul_dvd_mul_iff_left hb).mp
    apply Ideal.dvd_iff_le.mpr
    rw [mul_comm b]
    exact (Submodule.le_div_iff_mul_le).mp le_rfl
  · exact (Submodule.le_div_iff_mul_le).mpr (by rw [mul_comm])

omit [Module.Free ℤ R] [Module.Finite ℤ R] in
private theorem powerset_prod_normalizedFactors (a : Ideal R)
    (s : Finset (Ideal R))
    (hs : s ∈ (UniqueFactorizationMonoid.normalizedFactors a).toFinset.powerset) :
    UniqueFactorizationMonoid.normalizedFactors s.val.prod = s.val := by
  classical
  have hs' : s.val ≤ UniqueFactorizationMonoid.normalizedFactors a := by
    have hle : s.val ≤ (UniqueFactorizationMonoid.normalizedFactors a).toFinset.val :=
      Finset.val_le_iff.mpr (Finset.mem_powerset.mp hs)
    exact le_trans hle (by simpa only [Multiset.toFinset_val] using
      (Multiset.dedup_le (UniqueFactorizationMonoid.normalizedFactors a)))
  have hs0 : s.val.prod ≠ (0 : Ideal R) := by
    rw [ne_eq, Multiset.prod_eq_zero_iff]
    intro hz
    exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor 0
      (Multiset.mem_of_le hs' hz)).ne_zero rfl
  have hrel := UniqueFactorizationMonoid.factors_unique
    (fun x hx => UniqueFactorizationMonoid.irreducible_of_normalized_factor x hx)
    (fun x hx => UniqueFactorizationMonoid.irreducible_of_normalized_factor x
      (Multiset.mem_of_le hs' hx))
    (UniqueFactorizationMonoid.prod_normalizedFactors hs0)
  simpa only [associated_eq_eq, Multiset.rel_eq] using hrel

omit [Module.Free ℤ R] [Module.Finite ℤ R] in
private theorem powerset_prod_injective (a : Ideal R) :
    Set.InjOn (fun s : Finset (Ideal R) => s.val.prod)
      (UniqueFactorizationMonoid.normalizedFactors a).toFinset.powerset := by
  intro s hs t ht h
  change s.val.prod = t.val.prod at h
  apply Finset.val_inj.mp
  rw [← powerset_prod_normalizedFactors R a s hs,
    ← powerset_prod_normalizedFactors R a t ht, h]

omit [Module.Free ℤ R] [Module.Finite ℤ R] in
private theorem squarefree_divisors_eq_powerset
    (div : Ideal R → Finset (Ideal R))
    (hdiv : ∀ a, a ≠ ⊥ → ∀ b, b ∈ div a ↔ b ∣ a)
    (a : Ideal R) (ha : a ≠ ⊥) :
    {b ∈ div a | Squarefree b} =
      (UniqueFactorizationMonoid.normalizedFactors a).toFinset.powerset.image
        (fun s => s.val.prod) := by
  classical
  apply Finset.ext
  intro b
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨hba, hsq⟩
    have hba' : b ∣ a := (hdiv a ha b).mp hba
    have hb : b ≠ ⊥ := by
      intro hb
      subst b
      exact ha (zero_dvd_iff.mp hba')
    refine ⟨(UniqueFactorizationMonoid.normalizedFactors b).toFinset, ?_, ?_⟩
    · exact Multiset.toFinset_subset.mpr
        (by simpa only [Multiset.toFinset_val,
          ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hb).mp hsq).dedup]
          using (Multiset.subset_of_le
            ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hb ha).mp hba')))
    · simpa only [Multiset.toFinset_val,
        ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hb).mp hsq).dedup,
        associated_eq_eq] using UniqueFactorizationMonoid.prod_normalizedFactors hb
  · rintro ⟨s, hs, rfl⟩
    have hs' : s.val ≤ UniqueFactorizationMonoid.normalizedFactors a := by
      have hle : s.val ≤ (UniqueFactorizationMonoid.normalizedFactors a).toFinset.val :=
        Finset.val_le_iff.mpr hs
      exact le_trans hle (by simpa only [Multiset.toFinset_val] using
        (Multiset.dedup_le (UniqueFactorizationMonoid.normalizedFactors a)))
    have hs0 : s.val.prod ≠ ⊥ := by
      change s.val.prod ≠ 0
      rw [ne_eq, Multiset.prod_eq_zero_iff]
      intro hz
      exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor 0
        (Multiset.mem_of_le hs' hz)).ne_zero rfl
    constructor
    · apply (hdiv a ha _).mpr
      calc
        s.val.prod ∣ (UniqueFactorizationMonoid.normalizedFactors a).prod :=
          Multiset.prod_dvd_prod_of_le hs'
        _ = a := by simpa only [associated_eq_eq] using
          UniqueFactorizationMonoid.prod_normalizedFactors ha
    · apply (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hs0).mpr
      have heq : UniqueFactorizationMonoid.normalizedFactors s.val.prod = s.val := by
        have hrel := UniqueFactorizationMonoid.factors_unique
          (fun x hx => UniqueFactorizationMonoid.irreducible_of_normalized_factor x hx)
          (fun x hx => UniqueFactorizationMonoid.irreducible_of_normalized_factor x
            (Multiset.mem_of_le hs' hx))
          (UniqueFactorizationMonoid.prod_normalizedFactors hs0)
        simpa only [associated_eq_eq, Multiset.rel_eq] using hrel
      rw [heq]
      exact s.nodup

omit [Module.Free ℤ R] [Module.Finite ℤ R] in
private theorem sum_moebius_divisors
    (div : Ideal R → Finset (Ideal R))
    (hdiv : ∀ a, a ≠ ⊥ → ∀ b, b ∈ div a ↔ b ∣ a)
    (a : Ideal R) (ha : a ≠ ⊥) :
    (∑ b ∈ div a, def_6_5_moebius R b) = if a = ⊤ then 1 else 0 := by
  classical
  have hfilter :
      (∑ b ∈ div a, def_6_5_moebius R b) =
        ∑ b ∈ {b ∈ div a | Squarefree b}, def_6_5_moebius R b := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro b hb hnot
    have hn : ¬ Squarefree b := by
      intro hs
      exact hnot (Finset.mem_filter.mpr ⟨hb, hs⟩)
    rw [moebius_eq_ufm, UniqueFactorizationMonoid.moebius_of_not_squarefree hn]
  rw [hfilter, squarefree_divisors_eq_powerset R div hdiv a ha]
  rw [Finset.sum_image (powerset_prod_injective R a)]
  have hterm : ∀ s ∈ (UniqueFactorizationMonoid.normalizedFactors a).toFinset.powerset,
      def_6_5_moebius R s.val.prod = (-1 : ℤ) ^ s.card := by
    intro s hs
    have hsq : Squarefree s.val.prod :=
      (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors
        (by
          rw [ne_eq, Multiset.prod_eq_zero_iff]
          intro hz
          have hle : s.val ≤ UniqueFactorizationMonoid.normalizedFactors a := by
            have hle' : s.val ≤ (UniqueFactorizationMonoid.normalizedFactors a).toFinset.val :=
              Finset.val_le_iff.mpr (Finset.mem_powerset.mp hs)
            exact le_trans hle' (by simpa only [Multiset.toFinset_val] using
              (Multiset.dedup_le (UniqueFactorizationMonoid.normalizedFactors a)))
          exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor 0
            (Multiset.mem_of_le hle hz)).ne_zero rfl)).mpr
        (by rw [powerset_prod_normalizedFactors R a s hs]; exact s.nodup)
    rw [moebius_eq_ufm, hsq.moebius_eq,
      UniqueFactorizationMonoid.factors_eq_normalizedFactors,
      powerset_prod_normalizedFactors R a s hs]
    rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_powerset_neg_one_pow_card]
  simp only [Multiset.toFinset_eq_empty]
  congr 1
  exact propext ((UniqueFactorizationMonoid.normalizedFactors_eq_zero_iff ha).trans
    Ideal.isUnit_iff)

omit [Module.Free ℤ R] [Module.Finite ℤ R] in
private theorem ideal_divisor_mul (a b : Ideal R) (ha : a ≠ ⊥) (hb : b ∣ a) :
    b * (a / b) = a := by
  obtain ⟨c, rfl⟩ := hb
  have hb0 : b ≠ ⊥ := by
    intro h
    subst b
    simp at ha
  rw [ideal_mul_div_cancel R b c hb0]

omit [IsDedekindDomain R] [Module.Free ℤ R] [Module.Finite ℤ R] in
private theorem ideal_divisor_ne_zero_left (a b : Ideal R) (ha : a ≠ ⊥) (hb : b ∣ a) :
    b ≠ ⊥ := by
  intro h
  subst b
  exact ha (zero_dvd_iff.mp hb)

omit [Module.Free ℤ R] [Module.Finite ℤ R] in
private theorem ideal_divisor_ne_zero (a b : Ideal R) (ha : a ≠ ⊥) (hb : b ∣ a) :
    a / b ≠ ⊥ := by
  intro h
  have hmul := ideal_divisor_mul R a b ha hb
  rw [h] at hmul
  simp at hmul
  exact ha hmul.symm

omit [Module.Free ℤ R] [Module.Finite ℤ R] in
private theorem ideal_divisor_quotient_dvd (a b : Ideal R) (ha : a ≠ ⊥) (hb : b ∣ a) :
    a / b ∣ a := by
  refine ⟨b, ?_⟩
  simpa only [mul_comm] using (ideal_divisor_mul R a b ha hb).symm

omit [Module.Free ℤ R] [Module.Finite ℤ R] in
private theorem ideal_divisor_quotient_involutive
    (a b : Ideal R) (ha : a ≠ ⊥) (hb : b ∣ a) :
    a / (a / b) = b := by
  calc
    a / (a / b) = ((a / b) * b) / (a / b) := by
      rw [mul_comm]
      exact congrArg (fun x => x / (a / b)) (ideal_divisor_mul R a b ha hb).symm
    _ = b := ideal_mul_div_cancel R (a / b) b
      (ideal_divisor_ne_zero R a b ha hb)

omit [Module.Free ℤ R] [Module.Finite ℤ R] in
private theorem sum_moebius_quotients
    (div : Ideal R → Finset (Ideal R))
    (hdiv : ∀ a, a ≠ ⊥ → ∀ b, b ∈ div a ↔ b ∣ a)
    (a : Ideal R) (ha : a ≠ ⊥) :
    (∑ b ∈ div a, def_6_5_moebius R (a / b)) = if a = ⊤ then 1 else 0 := by
  classical
  calc
    (∑ b ∈ div a, def_6_5_moebius R (a / b)) =
        ∑ b ∈ div a, def_6_5_moebius R b := by
      apply Finset.sum_bij (fun b _ => a / b)
      · intro b hb
        exact (hdiv a ha _).mpr
          (ideal_divisor_quotient_dvd R a b ha ((hdiv a ha b).mp hb))
      · intro b hb c hc h
        have hb' := (hdiv a ha b).mp hb
        have hc' := (hdiv a ha c).mp hc
        calc
          b = a / (a / b) := (ideal_divisor_quotient_involutive R a b ha hb').symm
          _ = a / (a / c) := congrArg (a / ·) h
          _ = c := ideal_divisor_quotient_involutive R a c ha hc'
      · intro b hb
        refine ⟨a / b, ?_, ?_⟩
        · exact (hdiv a ha _).mpr
            (ideal_divisor_quotient_dvd R a b ha ((hdiv a ha b).mp hb))
        · exact ideal_divisor_quotient_involutive R a b ha ((hdiv a ha b).mp hb)
      · intro b hb
        rfl
    _ = if a = ⊤ then 1 else 0 := sum_moebius_divisors R div hdiv a ha

omit [Module.Free ℤ R] [Module.Finite ℤ R] in
private theorem ideal_divisor_quotient_top_iff (a b : Ideal R)
    (ha : a ≠ ⊥) (hb : b ∣ a) : a / b = ⊤ ↔ a = b := by
  constructor
  · intro h
    have hmul := ideal_divisor_mul R a b ha hb
    rw [h, ← Ideal.one_eq_top, mul_one] at hmul
    exact hmul.symm
  · intro h
    subst a
    have hb0 := ideal_divisor_ne_zero_left R b b ha hb
    simpa only [← Ideal.one_eq_top, mul_one] using
      ideal_mul_div_cancel R b (1 : Ideal R) hb0

omit [Module.Free ℤ R] [Module.Finite ℤ R] in
private theorem ideal_divisor_quotient_mul (a b d : Ideal R)
    (ha : a ≠ ⊥) (hb : b ∣ a) (hd : d ∣ a / b) :
    a / (b * d) = (a / b) / d := by
  obtain ⟨t, ht⟩ := hd
  have hb0 := ideal_divisor_ne_zero_left R a b ha hb
  have hd0 : d ≠ ⊥ := by
    intro h
    subst d
    have hq : a / b ≠ ⊥ := ideal_divisor_ne_zero R a b ha hb
    exact hq (by simpa using ht)
  have hbd0 : b * d ≠ ⊥ := mul_ne_zero hb0 hd0
  have hq : a / b = d * t := ht
  have hmul : a = (b * d) * t := by
    calc
      a = b * (a / b) := (ideal_divisor_mul R a b ha hb).symm
      _ = (b * d) * t := by rw [hq, mul_assoc]
  calc
    a / (b * d) = ((b * d) * t) / (b * d) := congrArg (· / (b * d)) hmul
    _ = t := ideal_mul_div_cancel R (b * d) t hbd0
    _ = (d * t) / d := (ideal_mul_div_cancel R d t hd0).symm
    _ = (a / b) / d := by rw [hq]

omit [Module.Free ℤ R] [Module.Finite ℤ R] in
private theorem sum_moebius_over_multiples
    (div : Ideal R → Finset (Ideal R))
    (hdiv : ∀ a, a ≠ ⊥ → ∀ b, b ∈ div a ↔ b ∣ a)
    (a c : Ideal R) (ha : a ≠ ⊥) (hc : c ∣ a) :
    (∑ b ∈ (div a).filter (c ∣ ·), def_6_5_moebius R (a / b)) =
      if a = c then 1 else 0 := by
  classical
  have hc0 := ideal_divisor_ne_zero_left R a c ha hc
  have hq0 := ideal_divisor_ne_zero R a c ha hc
  have hsum :
      (∑ b ∈ (div a).filter (c ∣ ·), def_6_5_moebius R (a / b)) =
        ∑ d ∈ div (a / c), def_6_5_moebius R ((a / c) / d) := by
    symm
    apply Finset.sum_bij (fun d _ => c * d)
    · intro d hd
      have hddvd : d ∣ a / c := (hdiv (a / c) hq0 d).mp hd
      have hcd : c * d ∣ a := by
        obtain ⟨t, ht⟩ := hddvd
        refine ⟨t, ?_⟩
        calc
          a = c * (a / c) := (ideal_divisor_mul R a c ha hc).symm
          _ = (c * d) * t := by rw [ht, mul_assoc]
      exact Finset.mem_filter.mpr ⟨(hdiv a ha _).mpr hcd, dvd_mul_right c d⟩
    · intro d hd e he h
      exact mul_left_cancel₀ hc0 h
    · intro b hb
      obtain ⟨hbdiv, hcb⟩ := Finset.mem_filter.mp hb
      have hba : b ∣ a := (hdiv a ha b).mp hbdiv
      have hb0 := ideal_divisor_ne_zero_left R a b ha hba
      refine ⟨b / c, ?_, ?_⟩
      · apply (hdiv (a / c) hq0 _).mpr
        have hbc : c * (b / c) = b := ideal_divisor_mul R b c hb0 hcb
        have hac : c * (a / c) = a := ideal_divisor_mul R a c ha hc
        apply (mul_dvd_mul_iff_left hc0).mp
        rw [hbc, hac]
        exact hba
      · exact ideal_divisor_mul R b c hb0 hcb
    · intro d hd
      symm
      exact congrArg (def_6_5_moebius R)
        (ideal_divisor_quotient_mul R a c d ha hc ((hdiv (a / c) hq0 d).mp hd))
  rw [hsum, sum_moebius_quotients R div hdiv (a / c) hq0]
  congr 1
  exact propext (ideal_divisor_quotient_top_iff R a c ha hc)

theorem exercise_6_2 {G : Type*} [AddCommGroup G]
    (div : Ideal R → Finset (Ideal R)) (hdiv : ∀ a, a ≠ ⊥ → ∀ b, b ∈ div a ↔ b ∣ a)
    (f g : Ideal R → G)
    (hg : ∀ a, a ≠ ⊥ → g a = ∑ b ∈ div a, f b) (a : Ideal R) (ha : a ≠ ⊥) :
    f a = ∑ b ∈ div a, def_6_5_moebius R (a / b) • g b := by
  classical
  have hrewrite (b : Ideal R) (hb : b ∈ div a) :
      div b = (div a).filter (· ∣ b) := by
    have hba : b ∣ a := (hdiv a ha b).mp hb
    have hb0 := ideal_divisor_ne_zero_left R a b ha hba
    ext c
    simp only [Finset.mem_filter]
    constructor
    · intro hcb
      have hcb' : c ∣ b := (hdiv b hb0 c).mp hcb
      exact ⟨(hdiv a ha c).mpr (dvd_trans hcb' hba), hcb'⟩
    · rintro ⟨_, hcb⟩
      exact (hdiv b hb0 c).mpr hcb
  have hcalc :
      (∑ b ∈ div a, def_6_5_moebius R (a / b) • g b) = f a := by
    calc
      (∑ b ∈ div a, def_6_5_moebius R (a / b) • g b) =
          ∑ b ∈ div a, ∑ c ∈ (div a).filter (· ∣ b),
            def_6_5_moebius R (a / b) • f c := by
        apply Finset.sum_congr rfl
        intro b hb
        have hb0 := ideal_divisor_ne_zero_left R a b ha ((hdiv a ha b).mp hb)
        rw [hg b hb0, hrewrite b hb, Finset.smul_sum]
      _ = ∑ b ∈ div a, ∑ c ∈ div a,
            if c ∣ b then def_6_5_moebius R (a / b) • f c else 0 := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [Finset.sum_filter]
      _ = ∑ c ∈ div a, ∑ b ∈ div a,
            if c ∣ b then def_6_5_moebius R (a / b) • f c else 0 :=
        Finset.sum_comm
      _ = ∑ c ∈ div a, ∑ b ∈ (div a).filter (c ∣ ·),
            def_6_5_moebius R (a / b) • f c := by
        apply Finset.sum_congr rfl
        intro c hc
        rw [Finset.sum_filter]
      _ = ∑ c ∈ div a,
            (if a = c then 1 else 0 : ℤ) • f c := by
        apply Finset.sum_congr rfl
        intro c hc
        rw [← Finset.sum_smul,
          sum_moebius_over_multiples R div hdiv a c ha ((hdiv a ha c).mp hc)]
      _ = f a := by
        simp [hdiv a ha a]
  exact hcalc.symm

#print axioms exercise_6_2

end Neukirch.Chapter7.Section6
end Neukirch_ANT_VII_6_Ex2
