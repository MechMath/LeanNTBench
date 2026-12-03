import Mathlib

open scoped BigOperators

namespace ENT_4_ex18

noncomputable def numRoots (p q : ℕ) [Fact (Nat.Prime p)] : ℕ :=
  (Finset.univ.filter fun a : ZMod p => ∑ i ∈ Finset.range q, a ^ i = 0).card

private lemma roots_units_card (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    Fintype.card {u : (ZMod p)ˣ // u ^ q = 1} = if q ∣ p - 1 then q else 1 := by
  classical
  letI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime Fact.out
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have hupper : Fintype.card {u : (ZMod p)ˣ // u ^ q = 1} ≤ q := by
    rw [Fintype.card_subtype]
    exact IsCyclic.card_pow_eq_one_le (α := (ZMod p)ˣ) (Nat.Prime.pos Fact.out)
  by_cases hdiv : q ∣ p - 1
  · have hdivU : q ∣ Fintype.card (ZMod p)ˣ := by
      rw [hcard]
      exact hdiv
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have horder : orderOf g = Fintype.card (ZMod p)ˣ := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
    have hn : Fintype.card (ZMod p)ˣ ≠ 0 := Fintype.card_pos.ne'
    let y : (ZMod p)ˣ := g ^ (Fintype.card (ZMod p)ˣ / q)
    have hyord : orderOf y = q := by
      change orderOf (g ^ (Fintype.card (ZMod p)ˣ / q)) = q
      rw [orderOf_pow, horder, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdivU),
        Nat.div_div_self hdivU hn]
    have horderdiv : orderOf y ∣ q := by rw [hyord]
    have hy : y ^ q = 1 := orderOf_dvd_iff_pow_eq_one.mp horderdiv
    let f : Fin q → {u : (ZMod p)ˣ // u ^ q = 1} := fun k =>
      ⟨y ^ k.val, by
        calc
          (y ^ k.val) ^ q = y ^ (k.val * q) := by rw [pow_mul]
          _ = y ^ (q * k.val) := by rw [Nat.mul_comm]
          _ = (y ^ q) ^ k.val := by rw [pow_mul]
          _ = 1 := by rw [hy]; simp⟩
    have hf : Function.Injective f := by
      intro a b hab
      apply Fin.ext
      have hv : y ^ a.val = y ^ b.val := congrArg Subtype.val hab
      exact pow_injOn_Iio_orderOf (by simpa [hyord] using a.isLt)
        (by simpa [hyord] using b.isLt) hv
    have hlow : q ≤ Fintype.card {u : (ZMod p)ˣ // u ^ q = 1} := by
      simpa using Fintype.card_le_of_injective f hf
    have heq : Fintype.card {u : (ZMod p)ˣ // u ^ q = 1} = q := by
      exact le_antisymm hupper hlow
    simp [hdiv, heq]
  · have huniq : ∀ u : (ZMod p)ˣ, u ^ q = 1 → u = 1 := by
      intro u hu
      by_contra hne
      have hord := orderOf_dvd_of_pow_eq_one hu
      rcases (Fact.out : Nat.Prime q).eq_one_or_self_of_dvd (orderOf u) hord with h | h
      · exact hne ((orderOf_eq_one_iff.mp h))
      · have hd : q ∣ p - 1 := by
          have ht := orderOf_dvd_card (x := u)
          rw [h, hcard] at ht
          exact ht
        exact hdiv hd
    have hsub : Subsingleton {u : (ZMod p)ˣ // u ^ q = 1} := by
      refine ⟨fun a b => ?_⟩
      apply Subtype.ext
      exact (huniq a.val a.property).trans (huniq b.val b.property).symm
    letI := hsub
    have hne : Nonempty {u : (ZMod p)ˣ // u ^ q = 1} := ⟨⟨1, by simp⟩⟩
    have heq : Fintype.card {u : (ZMod p)ˣ // u ^ q = 1} = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨Classical.choice hne, fun b => Subsingleton.elim b _⟩
    simp [hdiv, heq]

private lemma phi_zero_iff (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hqcast : (q : ZMod p) ≠ 0) (x : ZMod p) :
    (∑ i ∈ Finset.range q, x ^ i) = 0 ↔ x ^ q = 1 ∧ x ≠ 1 := by
  constructor
  · intro hx
    by_cases h1 : x = 1
    · subst x
      have : (q : ZMod p) = 0 := by simpa using hx
      exact (hqcast this).elim
    · have hz : x ^ q - 1 = 0 := by
        simpa [hx] using (geom_sum_mul x q).symm
      exact ⟨sub_eq_zero.mp hz, h1⟩
  · rintro ⟨hpw, hne⟩
    have hz : (∑ i ∈ Finset.range q, x ^ i) * (x - 1) = 0 := by
      rw [geom_sum_mul, hpw]
      simp
    rcases mul_eq_zero.mp hz with hsum | hx1
    · exact hsum
    · exact (hne (sub_eq_zero.mp hx1)).elim

private lemma qroot_eq_one_of_not_dvd (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hndiv : ¬ q ∣ p - 1) (u : (ZMod p)ˣ) (hu : u ^ q = 1) : u = 1 := by
  by_contra hne
  have hord := orderOf_dvd_of_pow_eq_one hu
  rcases (Fact.out : Nat.Prime q).eq_one_or_self_of_dvd (orderOf u) hord with h | h
  · exact hne (orderOf_eq_one_iff.mp h)
  · have hd : q ∣ p - 1 := by
      have ht := orderOf_dvd_card (x := u)
      rw [h, ZMod.card_units p] at ht
      exact ht
    exact hndiv hd

private lemma phi_root_count (p q : ℕ) [Fact p.Prime] (hq : Nat.Prime q) :
    numRoots p q = if p = q then 1 else if q ∣ p - 1 then q - 1 else 0 := by
  classical
  letI : Fact q.Prime := ⟨hq⟩
  by_cases hpq : p = q
  · subst p
    have hrootone (x : {x : ZMod q // ∑ i ∈ Finset.range q, x ^ i = 0}) : x.val = 1 := by
      have hz : x.val ^ q - 1 = 0 := by
        have hg := geom_sum_mul x.val q
        rw [x.property] at hg
        simpa using hg.symm
      have hp := ZMod.pow_card x.val
      rw [hp] at hz
      exact sub_eq_zero.mp hz
    have hsub : Subsingleton {x : ZMod q // ∑ i ∈ Finset.range q, x ^ i = 0} := by
      refine ⟨fun a b => ?_⟩
      apply Subtype.ext
      exact (hrootone a).trans (hrootone b).symm
    letI := hsub
    have hne : Nonempty {x : ZMod q // ∑ i ∈ Finset.range q, x ^ i = 0} := by
      refine ⟨⟨1, ?_⟩⟩
      simp
    have hc : Fintype.card {x : ZMod q // ∑ i ∈ Finset.range q, x ^ i = 0} = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨Classical.choice hne, fun b => Subsingleton.elim b _⟩
    have hnum : numRoots q q = Fintype.card {x : ZMod q // ∑ i ∈ Finset.range q, x ^ i = 0} := by
      simp [numRoots, Fintype.card_subtype]
    simp [hnum, hc]
  · have hqcast : (q : ZMod p) ≠ 0 := by
      intro hz
      have hpdvd : p ∣ q := (CharP.cast_eq_zero_iff (ZMod p) p q).mp hz
      rcases hq.eq_one_or_self_of_dvd p hpdvd with hpone | hpq'
      · exact (Fact.out : Nat.Prime p).ne_one hpone
      · exact hpq hpq'
    have hnum : numRoots p q = Fintype.card {x : ZMod p // ∑ i ∈ Finset.range q, x ^ i = 0} := by
      simp [numRoots, Fintype.card_subtype]
    by_cases hdiv : q ∣ p - 1
    · letI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime Fact.out
      let U := (ZMod p)ˣ
      let T : Type := {u : U // u ^ q = 1}
      let P : Type := {x : ZMod p // ∑ i ∈ Finset.range q, x ^ i = 0}
      have hcardT : Fintype.card T = q := by
        simpa [T, hdiv] using (roots_units_card p q)
      let oneT : T := ⟨1, by simp⟩
      have honeT : Fintype.card {u : T // u.val = 1} = 1 := by
        letI : Subsingleton {u : T // u.val = 1} := ⟨fun a b => by
          apply Subtype.ext
          apply Subtype.ext
          exact a.property.trans b.property.symm⟩
        rw [Fintype.card_eq_one_iff]
        exact ⟨⟨oneT, rfl⟩, fun b => Subsingleton.elim b _⟩
      have hcardTne : Fintype.card {u : T // u.val ≠ 1} = q - 1 := by
        have hc := Fintype.card_subtype_compl (α := T) (p := fun u => u.val = 1)
        simpa [hcardT, honeT, ne_eq] using hc
      let e : P ≃ {u : T // u.val ≠ 1} := {
        toFun := fun x => by
          have hx := (phi_zero_iff p q hqcast x.val).mp x.property
          have hx0 : x.val ≠ 0 := by
            intro hz
            rcases hx with ⟨hxpow, hxx⟩
            rw [hz, zero_pow (Fact.out : Nat.Prime q).ne_zero] at hxpow
            norm_num at hxpow
          let u : U := Units.mk0 x.val hx0
          have hu : u ^ q = 1 := by
            apply Units.ext
            exact hx.1
          refine ⟨⟨u, hu⟩, ?_⟩
          intro hval
          have huone : u = 1 := hval
          apply hx.2
          simpa [u] using congrArg (Units.coeHom (ZMod p)) huone
        invFun := fun u => by
          refine (⟨u.val.val, ?_⟩ : P)
          have hpow : (u.val.val : ZMod p) ^ q = 1 := by
            simpa only [map_pow, Units.coeHom_apply] using
              congrArg (Units.coeHom (ZMod p)) u.val.property
          exact (phi_zero_iff p q hqcast u.val.val).mpr
            ⟨hpow, by
              intro h
              apply u.property
              apply Units.ext
              exact h⟩
        left_inv := by
          intro x
          apply Subtype.ext
          rfl
        right_inv := by
          intro u
          apply Subtype.ext
          apply Subtype.ext
          apply Units.ext
          rfl
      }
      have hcP : Fintype.card P = q - 1 := by
        rw [Fintype.card_congr e]
        exact hcardTne
      simpa [hpq, hdiv, hnum, P] using hcP
    · let P : Type := {x : ZMod p // ∑ i ∈ Finset.range q, x ^ i = 0}
      have hzero : IsEmpty P := by
        refine ⟨fun a => ?_⟩
        have hx := (phi_zero_iff p q hqcast a.val).mp a.property
        have hx0 : a.val ≠ 0 := by
          intro hz
          rcases hx with ⟨hxpow, hxx⟩
          rw [hz, zero_pow (Fact.out : Nat.Prime q).ne_zero] at hxpow
          norm_num at hxpow
        let u : (ZMod p)ˣ := Units.mk0 a.val hx0
        have hu : u ^ q = 1 := by
          apply Units.ext
          exact hx.1
        have huone := qroot_eq_one_of_not_dvd p q hdiv u hu
        apply hx.2
        have huone' : (u : ZMod p) = 1 := congrArg Units.val huone
        simpa [u] using huone'
      letI : IsEmpty P := hzero
      have hc0 : Fintype.card P = 0 := Fintype.card_eq_zero
      have hnum' : numRoots p q = Fintype.card P := by
        simpa [P] using hnum
      simpa [hpq, hdiv, hnum'] using hc0

theorem statement_a (p q : ℕ) [hp : Fact (Nat.Prime p)] (hq : Nat.Prime q)
    (h : p % q = 1) : numRoots p q = q - 1 := by
  have hdecomp : 1 + q * (p / q) = p := by
    simpa [h] using (Nat.mod_add_div p q)
  have hdiv : q ∣ p - 1 := by
    rw [← hdecomp]
    refine ⟨p / q, ?_⟩
    omega
  have hpq : p ≠ q := by
    intro hpq
    subst p
    simp at h
  rw [phi_root_count p q hq, if_neg hpq, if_pos hdiv]

theorem statement_b (p q : ℕ) [hp : Fact (Nat.Prime p)] (hq : Nat.Prime q)
    (h : p = q) : numRoots p q = 1 := by
  rw [phi_root_count p q hq, if_pos h]

theorem statement_c (p q : ℕ) [hp : Fact (Nat.Prime p)] (hq : Nat.Prime q)
    (h1 : p % q ≠ 1) (h2 : p ≠ q) : numRoots p q = 0 := by
  have hdiv : ¬ q ∣ p - 1 := by
    intro hd
    have hmod : (p - 1) % q = 0 := Nat.mod_eq_zero_of_dvd hd
    have hpdecomp : p = p - 1 + 1 := by
      have hpge : 1 ≤ p := (Fact.out : Nat.Prime p).one_lt.le
      omega
    have : p % q = 1 := by
      rw [hpdecomp, Nat.add_mod, hmod]
      simp [Nat.mod_eq_of_lt hq.one_lt]
    exact h1 this
  rw [phi_root_count p q hq, if_neg h2, if_neg hdiv]

end ENT_4_ex18
