import Mathlib

open scoped BigOperators

namespace ENT_3_ex21

/-! ### Exercise 3.21 -/

/-- A *complete set of residues* mod $(m)$ (J&J §3.2): a set of $m$ integers
containing one representative from each of the $m$ congruence classes
mod $(m)$.  Encoded as: the finset has exactly `m` elements and meets every
class of `ZMod m` (cardinality + surjectivity forces exactly one
representative per class). -/
def IsCompleteResidueSystem (m : ℕ) (S : Finset ℤ) : Prop :=
  S.card = m ∧ ∀ a : ZMod m, ∃ x ∈ S, (x : ZMod m) = a

private def mix (k : ℕ) (n : Fin k → ℕ) (r : Fin k → ℤ) : ℤ :=
  ∑ i, r i * ∏ j ∈ Finset.Iio i, (n j : ℤ)

private lemma mix_succ (k : ℕ) (n : Fin (k + 1) → ℕ) (r : Fin (k + 1) → ℤ) :
    mix (k + 1) n r = r 0 + (n 0 : ℤ) * mix k (fun i => n i.succ) (fun i => r i.succ) := by
  have hprod (i : Fin k) :
      Finset.Iio i.succ = insert 0 ((Finset.Iio i).image Fin.succ) := by
    ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp only [Finset.mem_Iio, Finset.mem_insert, Finset.mem_image, Fin.val_succ]
      constructor
      · intro hj
        right
        exact ⟨j, Fin.succ_lt_succ_iff.mp hj, rfl⟩
      · rintro (h | ⟨x, hx, h⟩)
        · simp at h
        · have hxeq : x = j := Fin.ext (by simpa using congrArg Fin.val h)
          subst x
          exact Fin.succ_lt_succ_iff.mpr hx
  have hweight (i : Fin k) :
      ∏ j ∈ Finset.Iio i.succ, (n j : ℤ) =
        (n 0 : ℤ) * ∏ j ∈ Finset.Iio i, (n j.succ : ℤ) := by
    rw [hprod i]
    rw [Finset.prod_insert]
    · rw [Finset.prod_image]
      simp
    · simp
  simp only [mix, Fin.sum_univ_succ]
  have hzero : Finset.Iio (0 : Fin (k + 1)) = ∅ := by
    ext j
    simp
  rw [hzero, Finset.prod_empty]
  simp only [mul_one]
  congr 1
  change Finset.univ.sum (fun i : Fin k => r i.succ *
    ∏ j ∈ Finset.Iio i.succ, (n j : ℤ)) = _
  rw [Finset.mul_sum (Finset.univ : Finset (Fin k))
    (fun i => r i.succ * ∏ j ∈ Finset.Iio i, (n j.succ : ℤ)) (n 0 : ℤ)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hweight i]
  ring

private lemma residue_unique {m : ℕ} {S : Finset ℤ}
    (hS : IsCompleteResidueSystem m S) {x y : ℤ} (hx : x ∈ S) (hy : y ∈ S)
    (heq : (x : ZMod m) = y) : x = y := by
  classical
  have hm : 0 < m := by
    by_contra h
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h
    subst m
    have hS0 : S = ∅ := Finset.card_eq_zero.mp hS.1
    simp [hS0] at hx
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let f : S → ZMod m := fun z => (z.1 : ZMod m)
  have hsur : Function.Surjective f := by
    intro a
    obtain ⟨z, hz, hza⟩ := hS.2 a
    exact ⟨⟨z, hz⟩, hza⟩
  have hdom : Fintype.card {z // z ∈ S} = m := by
    simpa [hS.1] using (Fintype.card_coe S)
  have hinj : Function.Injective f := by
    by_contra hnot
    have hlt := Fintype.card_lt_of_surjective_not_injective f hsur hnot
    rw [hdom, ZMod.card] at hlt
    exact (Nat.lt_irrefl _ hlt)
  have hsub : (⟨x, hx⟩ : S) = ⟨y, hy⟩ := hinj heq
  exact congrArg Subtype.val hsub

private theorem mix_inj_aux : ∀ (k : ℕ) (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i)
    (R : Fin k → Finset ℤ) (hR : ∀ i, IsCompleteResidueSystem (n i) (R i))
    {r s : Fin k → ℤ}, (∀ i, r i ∈ R i) → (∀ i, s i ∈ R i) →
    (mix k n r : ZMod (∏ i, n i)) = mix k n s → r = s := by
  intro k
  induction k with
  | zero =>
      intro n hn R hR r s hr hs heq
      funext i
      exact Fin.elim0 i
  | succ k ih =>
      intro n hn R hR r s hr hs heq
      have hprod : (∏ i : Fin (k + 1), n i) = n 0 * ∏ i : Fin k, n i.succ := by
        simp [Fin.prod_univ_succ]
      have heqZ : ((mix (k + 1) n r - mix (k + 1) n s : ℤ) :
          ZMod (∏ i : Fin (k + 1), n i)) = 0 := by
        rw [Int.cast_sub, sub_eq_zero.mpr heq]
      have hdiv : ((∏ i : Fin (k + 1), n i : ℕ) : ℤ) ∣
          mix (k + 1) n r - mix (k + 1) n s :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp heqZ
      have hn0dvd : (n 0 : ℤ) ∣ ((∏ i : Fin (k + 1), n i : ℕ) : ℤ) := by
        rw [hprod, Nat.cast_mul]
        exact dvd_mul_right _ _
      have htotaldvd : (n 0 : ℤ) ∣ mix (k + 1) n r - mix (k + 1) n s :=
        dvd_trans hn0dvd hdiv
      have hdecomp : mix (k + 1) n r - mix (k + 1) n s =
          (r 0 - s 0) + (n 0 : ℤ) *
            (mix k (fun i => n i.succ) (fun i => r i.succ) -
             mix k (fun i => n i.succ) (fun i => s i.succ)) := by
        rw [mix_succ, mix_succ]
        ring
      have hheaddiv : (n 0 : ℤ) ∣ r 0 - s 0 := by
        have htaildiv : (n 0 : ℤ) ∣ (n 0 : ℤ) *
            (mix k (fun i => n i.succ) (fun i => r i.succ) -
             mix k (fun i => n i.succ) (fun i => s i.succ)) := dvd_mul_right _ _
        have := dvd_sub (hdecomp ▸ htotaldvd) htaildiv
        convert this using 1 <;> ring
      have hheadmod : (r 0 : ZMod (n 0)) = s 0 := by
        apply sub_eq_zero.mp
        rw [← Int.cast_sub]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hheaddiv
      have hhead : r 0 = s 0 := residue_unique (hR 0) (hr 0) (hs 0) hheadmod
      have htailZ : ((n 0 : ℤ) *
          (mix k (fun i => n i.succ) (fun i => r i.succ) -
           mix k (fun i => n i.succ) (fun i => s i.succ)) :
          ZMod (∏ i : Fin (k + 1), n i)) = 0 := by
        have hdiff0 : ((r 0 - s 0 : ℤ) : ZMod (∏ i : Fin (k + 1), n i)) = 0 := by
          rw [hhead, sub_self]
          simp
        rw [hdecomp, Int.cast_add] at heqZ
        rw [hdiff0, zero_add] at heqZ
        simpa [Int.cast_mul, Int.cast_sub] using heqZ
      have htaildiv : ((∏ i : Fin k, n i.succ : ℕ) : ℤ) ∣
          mix k (fun i => n i.succ) (fun i => r i.succ) -
            mix k (fun i => n i.succ) (fun i => s i.succ) := by
        have htailZpack : (((n 0 : ℤ) *
            (mix k (fun i => n i.succ) (fun i => r i.succ) -
             mix k (fun i => n i.succ) (fun i => s i.succ)) : ℤ) :
            ZMod (∏ i : Fin (k + 1), n i)) = 0 := by
          simpa [Int.cast_mul, Int.cast_sub] using htailZ
        have hmuldiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp htailZpack
        have hn0ne : (n 0 : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hn 0))
        rw [hprod, Nat.cast_mul] at hmuldiv
        exact (mul_dvd_mul_iff_left hn0ne).mp hmuldiv
      have htailmod :
          (mix k (fun i => n i.succ) (fun i => r i.succ) :
              ZMod (∏ i : Fin k, n i.succ)) =
            mix k (fun i => n i.succ) (fun i => s i.succ) := by
        apply sub_eq_zero.mp
        rw [← Int.cast_sub]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 htaildiv
      have htail := ih (fun i => n i.succ) (fun i => hn i.succ)
        (fun i => R i.succ) (fun i => hR i.succ)
        (r := fun i => r i.succ) (s := fun i => s i.succ)
        (fun i => hr i.succ) (fun i => hs i.succ) htailmod
      funext i
      refine Fin.cases hhead (fun j => ?_) i
      exact congrFun htail j

/-- (J&J, Ex 3.21)
"Show that if $n = n_1 \cdots n_k$ where $n_1, \ldots, n_k$ are mutually
coprime integers, and $R_i$ is a complete set of residues mod $(n_i)$ for each
$i$, then the integers
$r = r_1 + r_2 n_1 + r_3 n_1 n_2 + \cdots + r_k n_1 n_2 \cdots n_{k-1}$
$(r_i \in R_i)$ form a complete set of residues mod $(n)$."

The moduli are taken positive (`1 ≤ n i`), as required for "complete set of
residues mod $(n_i)$" to make sense.  The term for index `i` is
`r i * ∏_{j < i} n j` (empty product `= 1` for `i = 0`), matching the book's
formula.  The resulting integers are collected as a `Finset.image`, so the
cardinality clause of `IsCompleteResidueSystem` asserts that distinct choices
of $(r_1,\dots,r_k)$ give distinct values — part of the content. -/
theorem statement (k : ℕ) (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (n i) (n j))
    (R : Fin k → Finset ℤ) (hR : ∀ i, IsCompleteResidueSystem (n i) (R i)) :
    IsCompleteResidueSystem (∏ i, n i)
      ((Fintype.piFinset R).image fun r =>
        ∑ i, r i * ∏ j ∈ Finset.Iio i, (n j : ℤ)) := by
  classical
  change IsCompleteResidueSystem (∏ i, n i)
    ((Fintype.piFinset R).image fun r => mix k n r)
  let N : ℕ := ∏ i, n i
  have hNpos : 0 < N := by
    dsimp [N]
    exact Finset.prod_pos fun i hi => hn i
  letI : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  let P := Fintype.piFinset R
  let T := P.image fun r => mix k n r
  have htuple : ∀ r ∈ P, ∀ s ∈ P, mix k n r = mix k n s → r = s := by
    intro r hr s hs hrs
    apply mix_inj_aux k n hn R hR
      (Fintype.mem_piFinset.mp hr) (Fintype.mem_piFinset.mp hs)
    exact congrArg (fun z : ℤ => (z : ZMod N)) hrs
  have hTcard : T.card = N := by
    calc
      T.card = P.card := by
        dsimp [T, P]
        exact Finset.card_image_iff.mpr htuple
      _ = N := by
        dsimp [N, P]
        rw [Fintype.card_piFinset]
        apply Finset.prod_congr rfl
        intro i hi
        exact (hR i).1
  let g : T → ZMod N := fun x => (x.1 : ZMod N)
  have hginj : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    obtain ⟨r, hr, hrval⟩ := Finset.mem_image.mp a.2
    obtain ⟨s, hs, hsval⟩ := Finset.mem_image.mp b.2
    have hres : (mix k n r : ZMod N) = mix k n s := by
      calc
        (mix k n r : ZMod N) = a.1 := by rw [hrval]
        _ = b.1 := hab
        _ = mix k n s := by rw [hsval]
    have hrs : r = s := mix_inj_aux k n hn R hR
      (Fintype.mem_piFinset.mp hr) (Fintype.mem_piFinset.mp hs) hres
    subst s
    exact hrval.symm.trans hsval
  have hcard : Fintype.card T = Fintype.card (ZMod N) := by
    rw [Fintype.card_coe, hTcard, ZMod.card]
  have hgbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).2 ⟨hginj, hcard⟩
  change IsCompleteResidueSystem N T
  constructor
  · exact hTcard
  · intro a
    obtain ⟨x, hx⟩ := hgbij.2 a
    exact ⟨x.1, x.2, hx⟩

end ENT_3_ex21
