/- @problem
id:          NT-0431
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, Thm4.2
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/SilvermanTate_Thm4_2.lean
status:      in-review
targets:     statement_a, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/431
upstream:
reviewed_by:
defects:
-/
import Mathlib


/- ═══════════════ Theorem 4.2 (p. 121) — M_p for x³ + y³ + z³ = 0 over 𝔽_p ═══════════════ -/

namespace SilvermanTate_Thm4_2
noncomputable section

noncomputable def Mp (p : ℕ) [Fact p.Prime] : ℕ :=
  Nat.card {P : Projectivization (ZMod p) (Fin 3 → ZMod p) //
    P.rep 0 ^ 3 + P.rep 1 ^ 3 + P.rep 2 ^ 3 = 0}

-- Adapted from `solutions/SilvermanTate_Ex4_3.lean`, NT-0421.
private theorem projective_zero_card (F V : Type*) [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V]
    (m : ℕ) (Q : V → F) (hQ : ∀ (r : F) v, Q (r • v) = r ^ m * Q v) (h0 : Q 0 = 0) :
    Nat.card {v : V // Q v = 0} =
      Nat.card {P : Projectivization F V // Q P.rep = 0} * (Nat.card F - 1) + 1 := by
  classical
  let P := {P : Projectivization F V // Q P.rep = 0}
  let Z := {v : V // v ≠ 0 ∧ Q v = 0}
  let f : P × Fˣ → Z := fun a =>
    ⟨(a.2 : F) • a.1.val.rep,
      smul_ne_zero a.2.ne_zero a.1.val.rep_nonzero, by rw [hQ,a.1.property,mul_zero]⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨p,r⟩ ⟨q,s⟩ he
      have hv : (r : F) • p.val.rep = (s : F) • q.val.rep := congrArg Subtype.val he
      have hpq : p.val = q.val := by
        rw [← Projectivization.mk_rep p.val, ← Projectivization.mk_rep q.val,
          Projectivization.mk_eq_mk_iff]
        refine ⟨r⁻¹ * s, ?_⟩
        have he' := congrArg (fun v : V => r⁻¹ • v) hv
        simpa [Units.smul_def, ← mul_smul] using he'.symm
      have hpqe : p = q := Subtype.ext hpq
      subst q
      have hrs : r = s := Units.ext ((smul_left_injective F p.val.rep_nonzero) hv)
      subst s
      rfl
    · rintro ⟨v,hv,hq⟩
      let p := Projectivization.mk F v hv
      obtain ⟨r,hr⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
      have hp : Q p.rep = 0 := by rw [← hr]; change Q ((r : F) • v) = 0; rw [hQ,hq,mul_zero]
      refine ⟨(⟨p,hp⟩,r⁻¹), ?_⟩
      apply Subtype.ext
      change (r⁻¹ : Fˣ) • p.rep = v
      rw [← hr, inv_smul_smul]
  have hc : Nat.card Z = Nat.card P * (Nat.card F - 1) := by
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod]
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_units, Nat.card_eq_fintype_card]
  let g : Z ⊕ Unit ≃ {v : V // Q v = 0} :=
    { toFun := Sum.elim (fun v => ⟨v.val,v.property.2⟩) (fun _ => ⟨0,h0⟩)
      invFun := fun v => if h : v.val = 0 then Sum.inr () else Sum.inl ⟨v.val,h,v.property⟩
      left_inv := by
        intro z
        cases z with
        | inl z => simp [z.property.1]
        | inr z => cases z; simp
      right_inv := by
        intro v
        by_cases h : v.val = 0
        · simp [h]; exact Subtype.ext h.symm
        · simp [h] }
  rw [← Nat.card_congr g, Nat.card_sum, hc, Nat.card_unique (α := Unit)]

private def unitPower (p m : ℕ) [Fact p.Prime] (hcop : Nat.Coprime m (p - 1)) :
    (ZMod p)ˣ ≃* (ZMod p)ˣ := by
  classical
  have hc : (Nat.card (ZMod p)ˣ).Coprime m := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card] using hcop.symm
  exact { powCoprime hc with map_mul' := fun a b => mul_pow a b m }

private theorem fieldPower_bijective (p m : ℕ) [Fact p.Prime] (hm : 0 < m)
    (hcop : Nat.Coprime m (p-1)) : Function.Bijective (fun x : ZMod p => x^m) := by
  classical
  have hu := (unitPower p m hcop).bijective
  constructor
  · intro x y h
    by_cases hx : x = 0
    · subst x
      have hy : y = 0 := by simpa [hm.ne'] using h.symm
      exact hy.symm
    · by_cases hy : y = 0
      · subst y
        have hx' : x = 0 := by simpa [hm.ne'] using h
        exact (hx hx').elim
      · have he : (Units.mk0 x hx)^m = (Units.mk0 y hy)^m := Units.ext h
        exact congrArg Units.val (hu.1 he)
  · intro x
    by_cases hx : x = 0
    · exact ⟨0,by simp [hx,hm.ne']⟩
    · obtain ⟨y,hy⟩ := hu.2 (Units.mk0 x hx)
      exact ⟨y.val,congrArg Units.val hy⟩

private def fermatAffineEquiv (p m : ℕ) [Fact p.Prime] (hm : 0 < m)
    (hcop : Nat.Coprime m (p-1)) :
    {v : Fin 3 → ZMod p // v 0^m + v 1^m + v 2^m = 0} ≃ ZMod p × ZMod p := by
  let e : ZMod p ≃ ZMod p := Equiv.ofBijective (fun x => x^m) (fieldPower_bijective p m hm hcop)
  let E : (Fin 3 → ZMod p) ≃ (Fin 3 → ZMod p) := Equiv.piCongrRight (fun _ => e)
  let e₁ : {v : Fin 3 → ZMod p // v 0^m+v 1^m+v 2^m=0} ≃
      {v : Fin 3 → ZMod p // v 0+v 1+v 2=0} := E.subtypeEquiv (fun _ => Iff.rfl)
  let e₂ : {v : Fin 3 → ZMod p // v 0+v 1+v 2=0} ≃ ZMod p × ZMod p :=
    { toFun := fun v => (v.val 0,v.val 1)
      invFun := fun v => ⟨![v.1,v.2,-v.1-v.2],by dsimp; ring⟩
      left_inv := by
        intro v; apply Subtype.ext; funext i; fin_cases i
        · rfl
        · rfl
        · dsimp
          linear_combination -v.property
      right_inv := fun _ => rfl }
  exact e₁.trans e₂

private theorem count_of_coprime (p m : ℕ) [Fact p.Prime] (hm : 0 < m)
    (hcop : Nat.Coprime m (p - 1)) :
    Nat.card {P : Projectivization (ZMod p) (Fin 3 → ZMod p) //
      P.rep 0 ^ m + P.rep 1 ^ m + P.rep 2 ^ m = 0} = p + 1 := by
  classical
  let Q : (Fin 3 → ZMod p) → ZMod p := fun v => v 0^m+v 1^m+v 2^m
  have hQ (r : ZMod p) (v : Fin 3 → ZMod p) : Q (r • v) = r^m * Q v := by
    simp only [Q, Pi.smul_apply, smul_eq_mul, mul_pow]
    ring
  have he := projective_zero_card (ZMod p) (Fin 3 → ZMod p) m Q hQ
    (by simp [Q, Nat.ne_of_gt hm])
  change Nat.card {v : Fin 3 → ZMod p // v 0^m+v 1^m+v 2^m=0} =
    Nat.card {P : Projectivization (ZMod p) (Fin 3 → ZMod p) //
      P.rep 0 ^ m + P.rep 1 ^ m + P.rep 2 ^ m = 0} * (Nat.card (ZMod p)-1)+1 at he
  rw [Nat.card_congr (fermatAffineEquiv p m hm hcop), Nat.card_prod,
    Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] at he
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have he' : (p : ℤ)^2 =
    (Nat.card {P : Projectivization (ZMod p) (Fin 3 → ZMod p) //
      P.rep 0 ^ m + P.rep 1 ^ m + P.rep 2 ^ m = 0} : ℤ) * (p-1)+1 := by
    have heZ := congrArg (fun n : ℕ => (n : ℤ)) he
    push_cast [Nat.cast_sub hp1] at heZ
    nlinarith
  have hp' : (1 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc : (Nat.card {P : Projectivization (ZMod p) (Fin 3 → ZMod p) //
      P.rep 0 ^ m + P.rep 1 ^ m + P.rep 2 ^ m = 0} : ℤ) = p+1 := by nlinarith
  exact_mod_cast hc

theorem statement_a (p : ℕ) [Fact p.Prime] (hp : ¬ p ≡ 1 [MOD 3]) :
    Mp p = p + 1 := by
  have hcop : Nat.Coprime 3 (p - 1) := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro hd
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hmod : p % 3 = 1 := by
      have hd' : (p - 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
      omega
    exact hp hmod
  exact count_of_coprime p 3 (by omega) hcop

private theorem rep_unique (p : ℕ) (hp : p.Prime) (A B A' B' : ℤ)
    (h : 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2)
    (h' : 4 * (p : ℤ) = A' ^ 2 + 27 * B' ^ 2) :
    (A' = A ∨ A' = -A) ∧ (B' = B ∨ B' = -B) := by
  have pp : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hprod : (A * B' - A' * B) * (A * B' + A' * B) =
      4 * (p : ℤ) * (B' ^ 2 - B ^ 2) := by
    calc
      _ = (A ^ 2 + 27 * B ^ 2) * B' ^ 2 -
          (A' ^ 2 + 27 * B' ^ 2) * B ^ 2 := by ring
      _ = 4 * (p : ℤ) * (B' ^ 2 - B ^ 2) := by rw [←h, ←h']; ring
  have hd : (p : ℤ) ∣ A * B' - A' * B ∨ (p : ℤ) ∣ A * B' + A' * B := by
    have hh : (p : ℤ) ∣ (A * B' - A' * B) * (A * B' + A' * B) := by
      rw [hprod]
      exact ⟨4 * (B' ^ 2 - B ^ 2), by ring⟩
    exact (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hh
  have hidminus : 27 * (A * B' - A' * B) ^ 2 +
      (A * A' + 27 * B * B') ^ 2 = 16 * (p : ℤ) ^ 2 := by
    calc
      _ = (A ^ 2 + 27 * B ^ 2) * (A' ^ 2 + 27 * B' ^ 2) := by ring
      _ = 16 * (p : ℤ) ^ 2 := by rw [←h, ←h']; ring
  have hidplus : 27 * (A * B' + A' * B) ^ 2 +
      (A * A' - 27 * B * B') ^ 2 = 16 * (p : ℤ) ^ 2 := by
    calc
      _ = (A ^ 2 + 27 * B ^ 2) * (A' ^ 2 + 27 * B' ^ 2) := by ring
      _ = 16 * (p : ℤ) ^ 2 := by rw [←h, ←h']; ring
  have pp2 : (0 : ℤ) < (p : ℤ) ^ 2 := sq_pos_of_pos pp
  have hsmallminus : -(p : ℤ) < A * B' - A' * B ∧ A * B' - A' * B < p := by
    constructor
    · by_contra hh
      have hm : 0 ≤ ((p : ℤ) - (A * B' - A' * B)) *
          (-(A * B' - A' * B) - (p : ℤ)) := mul_nonneg (by omega) (by omega)
      nlinarith [sq_nonneg (A * A' + 27 * B * B')]
    · by_contra hh
      have hm : 0 ≤ ((A * B' - A' * B) - (p : ℤ)) *
          ((A * B' - A' * B) + (p : ℤ)) := mul_nonneg (by omega) (by omega)
      nlinarith [sq_nonneg (A * A' + 27 * B * B')]
  have hsmallplus : -(p : ℤ) < A * B' + A' * B ∧ A * B' + A' * B < p := by
    constructor
    · by_contra hh
      have hm : 0 ≤ ((p : ℤ) - (A * B' + A' * B)) *
          (-(A * B' + A' * B) - (p : ℤ)) := mul_nonneg (by omega) (by omega)
      nlinarith [sq_nonneg (A * A' - 27 * B * B')]
    · by_contra hh
      have hm : 0 ≤ ((A * B' + A' * B) - (p : ℤ)) *
          ((A * B' + A' * B) + (p : ℤ)) := mul_nonneg (by omega) (by omega)
      nlinarith [sq_nonneg (A * A' - 27 * B * B')]
  have zero_of_dvd_small {x : ℤ} (hx : -(p : ℤ) < x ∧ x < p) (hd : (p : ℤ) ∣ x) : x = 0 := by
    obtain ⟨k, hk⟩ := hd
    have hk0 : k = 0 := by
      by_contra hh
      rcases lt_or_gt_of_ne hh with hh | hh
      · have hm : k ≤ -1 := by omega
        nlinarith
      · have hm : 1 ≤ k := by omega
        nlinarith
    simp [hk0] at hk ⊢
    exact hk
  have hor : A * B' - A' * B = 0 ∨ A * B' + A' * B = 0 :=
    hd.elim (fun h => Or.inl (zero_of_dvd_small hsmallminus h))
      (fun h => Or.inr (zero_of_dvd_small hsmallplus h))
  rcases hor with hzero | hzero
  · have he : B' ^ 2 - B ^ 2 = 0 := by
      have he : 4 * (p : ℤ) * (B' ^ 2 - B ^ 2) = 0 := by rw [← hprod, hzero, zero_mul]
      exact (mul_eq_zero.mp he).resolve_left (by positivity)
    have hs : A ^ 2 = A' ^ 2 ∧ B ^ 2 = B' ^ 2 := by constructor <;> nlinarith
    constructor
    · rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hs.1 with he | he
      · exact Or.inl he.symm
      · exact Or.inr (by omega)
    · rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hs.2 with he | he
      · exact Or.inl he.symm
      · exact Or.inr (by omega)
  · have he : B' ^ 2 - B ^ 2 = 0 := by
      have he : 4 * (p : ℤ) * (B' ^ 2 - B ^ 2) = 0 := by rw [← hprod, hzero, mul_zero]
      exact (mul_eq_zero.mp he).resolve_left (by positivity)
    have hs : A ^ 2 = A' ^ 2 ∧ B ^ 2 = B' ^ 2 := by constructor <;> nlinarith
    constructor
    · rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hs.1 with he | he
      · exact Or.inl he.symm
      · exact Or.inr (by omega)
    · rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hs.2 with he | he
      · exact Or.inl he.symm
      · exact Or.inr (by omega)


end
end SilvermanTate_Thm4_2

namespace SilvermanTate_Thm4_2

open NumberField Polynomial

noncomputable abbrev f : ℚ[X] := X ^ 2 + 3

instance : Fact (Irreducible f) where
  out := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · have hd : f.natDegree = 2 := by
        rw [f, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by norm_num)]
        simp
      simp [hd]
    · intro x hx
      simp [f, Polynomial.IsRoot.def] at hx
      nlinarith [sq_nonneg x]

noncomputable abbrev K := AdjoinRoot f

private theorem root_relation : (AdjoinRoot.root f) ^ 2 + 3 = 0 := by
  have h := AdjoinRoot.eval₂_root f
  simpa [f] using h

noncomputable def ζ : K := (AdjoinRoot.root f - 1) / 2

theorem zeta_relation : ζ^2+ζ+1=0 := by
  dsimp [ζ]
  linear_combination (1/4 : K) * root_relation

private theorem zeta_primitive : IsPrimitiveRoot ζ 3 := by
  have hp : ζ^3=1 := by linear_combination (ζ-1)*zeta_relation
  have hn : ζ ≠ 1 := by intro h; have hh := zeta_relation; rw [h] at hh; norm_num at hh
  apply IsPrimitiveRoot.iff_orderOf.mpr
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one hp) with h | h
  · exact (hn (orderOf_eq_one_iff.mp h)).elim
  · exact h

private instance cyclotomic : IsCyclotomicExtension {3} ℚ K := by
  apply (IsCyclotomicExtension.iff_adjoin_eq_top {3} ℚ K).mpr
  refine ⟨?_, ?_⟩
  · intro n hn _
    have hn3 : n=3 := by simpa using hn
    subst n
    exact ⟨ζ,zeta_primitive⟩
  · apply top_unique
    apply le_trans (le_of_eq (AdjoinRoot.adjoinRoot_eq_top (f := f)).symm)
    apply Algebra.adjoin_le
    intro x hx
    have hxroot : x = AdjoinRoot.root f := by simpa using hx
    subst x
    let S := Algebra.adjoin ℚ {b : K | ∃ n : ℕ, n ∈ ({3} : Set ℕ) ∧ n ≠ 0 ∧ b ^ n = 1}
    have hz : ζ ∈ S := Algebra.subset_adjoin ⟨3, by simp, by norm_num, zeta_primitive.pow_eq_one⟩
    have hh : (2 : K) * ζ + 1 ∈ S := S.add_mem
      (S.mul_mem (by exact S.algebraMap_mem (2 : ℚ)) hz)
      (by exact S.algebraMap_mem (1 : ℚ))
    convert hh using 1
    dsimp [ζ]
    field_simp
    ring

private theorem integer_coordinates (x : 𝓞 K) :
    ∃ a b : ℤ, (x : K) = a + b * ζ := by
  let pb := zeta_primitive.integralPowerBasis
  have hdim : pb.dim = 2 := by
    rw [show pb.dim = Nat.totient 3 by simp [pb]]
    decide
  let a : ℤ := pb.basis.repr x ⟨0, by simpa [hdim]⟩
  let b : ℤ := pb.basis.repr x ⟨1, by simpa [hdim]⟩
  refine ⟨a, b, ?_⟩
  have hu : (Finset.univ : Finset (Fin pb.dim)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hi : i.val < 2 := by simpa [hdim] using i.isLt
    interval_cases hv : i.val
    · left; exact Fin.ext hv
    · right; exact Fin.ext hv
  have hs := pb.basis.sum_repr x
  rw [hu, Finset.sum_pair (by simp)] at hs
  simp only [PowerBasis.basis_eq_pow, pow_zero, pow_one, one_smul] at hs
  rw [Algebra.smul_def] at hs
  apply_fun (fun y : 𝓞 K => (y : K)) at hs
  simpa [a, b, pb, zeta_primitive.integralPowerBasis_gen,
    zeta_primitive.coe_toInteger, map_add, map_mul] using hs.symm

private theorem adjoin_integer_coordinates (z : K) (hz : z ∈ Algebra.adjoin ℤ {ζ}) :
    ∃ c d : ℤ, z = (c : K) + (d : K) * ζ := by
  have hζint : IsIntegral ℤ ζ := zeta_primitive.isIntegral (by norm_num)
  have hzint : IsIntegral ℤ z :=
    (adjoin_le_integralClosure hζint) hz
  obtain ⟨c, d, hcd⟩ := integer_coordinates ⟨z, hzint⟩
  exact ⟨c, d, hcd⟩

private theorem semiprimary_expand (c d : ℤ) :
    (-1 : K) + ((c : K) + (d : K) * ζ) * (ζ - 1) ^ 2 =
      ((-1 + 3 * d : ℤ) : K) + ((3 * (d - c) : ℤ) : K) * ζ := by
  push_cast
  linear_combination ((c : K) + (d : K) * (ζ - 3)) * zeta_relation

theorem jacobi_coordinates (p : ℕ) [Fact p.Prime] (hp : p ≡ 1 [MOD 3]) :
    ∃ χ : MulChar (ZMod p) K, orderOf χ = 3 ∧
      ∃ a b : ℤ, 3 ∣ a + 1 ∧ 3 ∣ b ∧ jacobiSum χ χ = (a : K) + (b : K) * ζ := by
  have hdiv : 3 ∣ p - 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hpmod : p % 3 = 1 := hp
    omega
  obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod p)
    (by simpa using hdiv) zeta_primitive
  refine ⟨χ, hχ, ?_⟩
  have hχpow : χ ^ 3 = 1 := by rw [← hχ, pow_orderOf_eq_one]
  obtain ⟨z, hz, hJ⟩ := exists_jacobiSum_eq_neg_one_add (n := 3) (by omega)
    hχpow hχpow (by simpa [ZMod.card] using hdiv) zeta_primitive
  obtain ⟨c,d,hzcd⟩ := adjoin_integer_coordinates z hz
  subst z
  refine ⟨-1+3*d, 3*(d-c), ⟨d, by ring⟩, ⟨d-c,rfl⟩, ?_⟩
  rw [hJ]
  exact semiprimary_expand c d

noncomputable def sigma : K →ₐ[ℚ] K :=
  AdjoinRoot.liftHom f (-(AdjoinRoot.root f)) (by
    simp only [f, map_add, map_pow, aeval_X, map_ofNat]
    convert root_relation using 1 <;> ring)

private theorem sigma_zeta : sigma ζ = ζ ^ 2 := by
  have hroot : sigma (AdjoinRoot.root f) = -(AdjoinRoot.root f) :=
    AdjoinRoot.liftHom_root _ _
  have hh : sigma ζ = -ζ - 1 := by
    dsimp [ζ]
    rw [map_div₀, map_sub, hroot, map_ofNat]
    simp
    ring
  rw [hh]
  linear_combination zeta_relation.symm

theorem sigma_coordinate (a b : ℤ) :
    sigma ((a : K) + (b : K) * ζ) =
      ((a - b : ℤ) : K) - (b : K) * ζ := by
  rw [map_add, map_mul, map_intCast, map_intCast, sigma_zeta]
  push_cast
  linear_combination (b : K) * zeta_relation

theorem sigma_char (p : ℕ) [Fact p.Prime]
    (χ : MulChar (ZMod p) K) (hχ : χ ^ 3 = 1) (x : ZMod p) :
    sigma (χ x) = χ⁻¹ x := by
  by_cases hx : x = 0
  · subst x
    simp only [MulChar.map_zero, map_zero, MulChar.inv_apply_eq_inv', inv_zero]
  · obtain ⟨k, -, hk⟩ := MulChar.exists_apply_eq_pow hχ zeta_primitive hx
    rw [hk, map_pow, sigma_zeta, MulChar.inv_apply_eq_inv', hk]
    have hzin : ζ ^ 2 = ζ⁻¹ :=
      eq_inv_of_mul_eq_one_left (by
        simpa [pow_succ, mul_comm] using zeta_primitive.pow_eq_one)
    rw [hzin, inv_pow]

theorem jacobi_coordinate_norm (p : ℕ) [Fact p.Prime]
    (χ : MulChar (ZMod p) K) (hχ : orderOf χ = 3)
    (a b : ℤ) (hJ : jacobiSum χ χ = (a : K) + (b : K) * ζ) :
    (p : ℤ) = a ^ 2 - a * b + b ^ 2 := by
  have hχne : χ ≠ 1 := by
    intro he
    simp [he] at hχ
  have hχsq : χ * χ ≠ 1 := by
    simpa only [pow_two] using
      (pow_ne_one_of_lt_orderOf (by omega : 2 ≠ 0) (by simpa [hχ] : 2 < orderOf χ))
  have hchar : ringChar K ≠ ringChar (ZMod p) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact (Fact.out : p.Prime).ne_zero.symm
  have hJprod := jacobiSum_mul_jacobiSum_inv hchar hχne hχne hχsq
  have hconj : jacobiSum χ⁻¹ χ⁻¹ = sigma (jacobiSum χ χ) := by
    have he : χ.ringHomComp sigma.toRingHom = χ⁻¹ := by
      ext x
      exact sigma_char p χ (by rw [← hχ, pow_orderOf_eq_one]) x
    rw [← he]
    exact jacobiSum_ringHomComp χ χ sigma.toRingHom
  rw [hconj, ZMod.card, hJ, sigma_coordinate] at hJprod
  have he : ((a : K) + (b : K) * ζ) *
      (((a - b : ℤ) : K) - (b : K) * ζ) =
      ((a ^ 2 - a * b + b ^ 2 : ℤ) : K) := by
    push_cast
    linear_combination -(b : K) ^ 2 * zeta_relation
  rw [he] at hJprod
  exact_mod_cast hJprod.symm


end SilvermanTate_Thm4_2

namespace SilvermanTate_Thm4_2

set_option maxHeartbeats 1000000
noncomputable section
private theorem char_value_generator (p m : ℕ) [Fact p.Prime]
    (χ : MulChar (ZMod p) K) (hχ : orderOf χ = m)
    (g : (ZMod p)ˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    orderOf (χ g) = m := by
  apply Nat.dvd_antisymm
  · rw [← hχ]
    exact orderOf_dvd_of_pow_eq_one (by
      rw [← χ.pow_apply' χ.orderOf_pos.ne', pow_orderOf_eq_one, MulChar.one_apply_coe])
  · rw [← hχ]
    apply orderOf_dvd_of_pow_eq_one
    apply (MulChar.eq_iff hg _ _).mpr
    rw [MulChar.one_apply_coe]
    by_cases hn : orderOf (χ g) = 0
    · simp [hn]
    · rw [χ.pow_apply' hn, pow_orderOf_eq_one]

private theorem char_kernel_power (p m : ℕ) [Fact p.Prime] (hm : 0 < m)
    (hdiv : m ∣ p-1) (χ : MulChar (ZMod p) K) (hχ : orderOf χ = m)
    (a : (ZMod p)ˣ) : χ a = 1 ↔ ∃ b : (ZMod p)ˣ, b^m = a := by
  classical
  obtain ⟨g,hg⟩ := (inferInstance : IsCyclic (ZMod p)ˣ).exists_generator
  obtain ⟨k,hk⟩ := hg a
  change g^k = a at hk
  have hord := char_value_generator p m χ hχ g hg
  constructor
  · intro ha
    have hpow : (χ g)^k = 1 := by
      have he := congrArg Units.val (map_zpow χ.toUnitHom g k)
      have he' : χ ↑(g^k) = (χ g)^k := by
        simpa only [MulChar.toUnitHom_eq, MulChar.coe_equivToUnitHom, Units.val_zpow_eq_zpow_val] using he
      rw [← he', hk, ha]
    have hd : (m : ℤ) ∣ k := by
      have hu : (χ.toUnitHom g)^k = 1 := by
        apply Units.ext
        simpa only [Units.val_zpow_eq_zpow_val, Units.val_one,
          MulChar.toUnitHom_eq, MulChar.coe_equivToUnitHom] using hpow
      have ho : orderOf (χ.toUnitHom g) = m := by
        rw [← orderOf_units]
        exact hord
      rw [← ho]
      exact orderOf_dvd_iff_zpow_eq_one.mpr hu
    obtain ⟨l,hl⟩ := hd
    refine ⟨g^l, ?_⟩
    rw [← hk, hl, ← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  · rintro ⟨b,rfl⟩
    rw [Units.val_pow_eq_pow_val, map_pow, ← χ.pow_apply' hm.ne', ← hχ,
      pow_orderOf_eq_one, MulChar.one_apply_coe]

private theorem power_fiber_card (p m : ℕ) [Fact p.Prime] (hm : 0 < m)
    (hdiv : m ∣ p-1) (χ : MulChar (ZMod p) K) (hχ : orderOf χ = m)
    (a : ZMod p) (ha : a ≠ 0) :
    Nat.card {x : ZMod p // x^m=a} = if χ a = 1 then m else 0 := by
  classical
  let au : (ZMod p)ˣ := Units.mk0 a ha
  let e : {x : ZMod p // x^m=a} ≃ {x : (ZMod p)ˣ // x^m=au} :=
    { toFun := fun x => ⟨Units.mk0 x.val (by
        intro hx; have he := x.property; rw [hx,zero_pow hm.ne'] at he; exact ha he.symm),
        Units.ext x.property⟩
      invFun := fun x => ⟨x.val.val,congrArg Units.val x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => by apply Subtype.ext; apply Units.ext; rfl }
  rw [Nat.card_congr e]
  by_cases h : χ a = 1
  · rw [if_pos h]
    obtain ⟨b,hb⟩ := (char_kernel_power p m hm hdiv χ hχ au).mp h
    let f : (ZMod p)ˣ →* (ZMod p)ˣ := powMonoidHom m
    have hf : {x : (ZMod p)ˣ // x^m=au} ≃ f.ker := by
      rw [← hb]
      exact f.fiberEquivKer b
    rw [Nat.card_congr hf, IsCyclic.card_powMonoidHom_ker,
      Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card, Nat.gcd_eq_right hdiv]
  · rw [if_neg h]
    haveI : IsEmpty {x : (ZMod p)ˣ // x^m=au} := ⟨fun x =>
      h ((char_kernel_power p m hm hdiv χ hχ au).mpr ⟨x.val,x.property⟩)⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

private theorem root_count_character (p m : ℕ) [Fact p.Prime] (hm : 0 < m)
    (hdiv : m ∣ p-1) (χ : MulChar (ZMod p) K) (hχ : orderOf χ = m)
    (a : ZMod p) :
    (Nat.card {x : ZMod p // x^m=a} : K) =
      1 + ∑ i ∈ Finset.Ico 1 m, (χ^i) a := by
  classical
  by_cases ha : a = 0
  · subst a
    simp only [pow_eq_zero_iff hm.ne', Nat.card_unique, Nat.cast_one, MulChar.map_zero,
      Finset.sum_const_zero, add_zero]
  · have hc := power_fiber_card p m hm hdiv χ hχ a ha
    rw [hc]
    have he : 1 + ∑ i ∈ Finset.Ico 1 m, (χ^i) a =
        ∑ i ∈ Finset.range m, (χ a)^i := by
      have hs : (∑ i ∈ Finset.Ico 1 m, (χ^i) a) =
          ∑ i ∈ Finset.Ico 1 m, (χ a)^i := by
        apply Finset.sum_congr rfl
        intro i hi
        exact χ.pow_apply' (Nat.ne_of_gt (Finset.mem_Ico.mp hi).1) a
      rw [hs]
      rw [Finset.sum_Ico_eq_sub (fun i : ℕ => (χ a)^i) (show 1 ≤ m from hm)]
      simp
    rw [he]
    by_cases h : χ a = 1
    · simp [h]
    · rw [if_neg h, Nat.cast_zero]
      have hmχ : (χ a)^m=1 := by
        rw [← χ.pow_apply' hm.ne', ← hχ, pow_orderOf_eq_one, MulChar.one_apply (isUnit_iff_ne_zero.mpr ha)]
      have hs := geom_sum_mul (χ a) m
      rw [hmχ, sub_self] at hs
      exact (eq_zero_of_ne_zero_of_mul_right_eq_zero (sub_ne_zero.mpr h) hs).symm

private def affineFiber (p m : ℕ) [Fact p.Prime] (t : ZMod p) :
    {v : ZMod p × ZMod p // v.1^m+v.2^m=t} ≃
      (Σ a : ZMod p, {x : ZMod p // x^m=a} × {y : ZMod p // y^m=t-a}) where
  toFun v := ⟨v.val.1^m, ⟨v.val.1,rfl⟩,⟨v.val.2,by linear_combination v.property⟩⟩
  invFun a := ⟨(a.2.1.val,a.2.2.val),by rw [a.2.1.property,a.2.2.property]; ring⟩
  left_inv _ := rfl
  right_inv a := by
    rcases a with ⟨a,⟨x,hx⟩,⟨y,hy⟩⟩
    subst a
    rfl

private theorem char_convolution (p : ℕ) [Fact p.Prime]
    (χ ψ : MulChar (ZMod p) K) (t : ZMod p) (ht : t ≠ 0) :
    ∑ a : ZMod p, χ a * ψ (t-a) = (χ*ψ) t * jacobiSum χ ψ := by
  classical
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ t ht) (fun a => χ a * ψ (t-a))]
  simp only [Equiv.mulLeft₀_apply]
  have he (a : ZMod p) : t-t*a=t*(1-a) := by ring
  simp_rw [he, map_mul]
  rw [jacobiSum, MulChar.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem affine_card_character (p m : ℕ) [Fact p.Prime] (hm : 0 < m)
    (hdiv : m ∣ p-1) (χ : MulChar (ZMod p) K) (hχ : orderOf χ = m)
    (t : ZMod p) (ht : t ≠ 0) :
    (Nat.card {v : ZMod p × ZMod p // v.1^m+v.2^m=t} : K) =
      p + ∑ i ∈ Finset.Ico 1 m, ∑ j ∈ Finset.Ico 1 m,
        (χ^(i+j)) t * jacobiSum (χ^i) (χ^j) := by
  classical
  rw [Nat.card_congr (affineFiber p m t)]
  simp only [Nat.card_sigma, Nat.card_prod, Nat.cast_sum, Nat.cast_mul]
  simp_rw [root_count_character p m hm hdiv χ hχ]
  have he (a : ZMod p) :
      (1 + ∑ i ∈ Finset.Ico 1 m, (χ^i) a) *
      (1 + ∑ j ∈ Finset.Ico 1 m, (χ^j) (t-a)) =
      1 + (∑ i ∈ Finset.Ico 1 m, (χ^i) a) +
      (∑ j ∈ Finset.Ico 1 m, (χ^j) (t-a)) +
      ∑ i ∈ Finset.Ico 1 m, ∑ j ∈ Finset.Ico 1 m, (χ^i) a * (χ^j) (t-a) := by
    rw [← Finset.sum_mul_sum]
    ring
  simp_rw [he]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, ZMod.card]
  have hsum : ∑ a : ZMod p, ∑ i ∈ Finset.Ico 1 m, (χ^i) a = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i hi
    apply MulChar.sum_eq_zero_of_ne_one
    exact pow_ne_one_of_lt_orderOf (by have := Finset.mem_Ico.mp hi; omega)
      (by simpa [hχ] using (Finset.mem_Ico.mp hi).2)
  have hsum' : ∑ a : ZMod p, ∑ i ∈ Finset.Ico 1 m, (χ^i) (t-a) = 0 := by
    simpa only [Equiv.subLeft_apply] using (Equiv.sum_comp (Equiv.subLeft t)
      (fun a => ∑ i ∈ Finset.Ico 1 m, (χ^i) a)).trans hsum
  rw [hsum,hsum',add_zero,add_zero, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [char_convolution p (χ^i) (χ^j) t ht, pow_add]

private def fermatChart (p m : ℕ) [Fact p.Prime] (hm : 0 < m) :
    {P : Projectivization (ZMod p) (Fin 3 → ZMod p) //
      P.rep 0^m+P.rep 1^m+P.rep 2^m=0} ≃
    {v : ZMod p × ZMod p // v.1^m+v.2^m= -1} ⊕ {x : ZMod p // x^m= -1} := by
  classical
  let Q : (Fin 3 → (ZMod p)) → (ZMod p) := fun v => v 0^m+v 1^m+v 2^m
  have hQ (r : (ZMod p)) (v : Fin 3 → (ZMod p)) : Q (r • v) = r^m * Q v := by
    simp only [Q, Pi.smul_apply, smul_eq_mul, mul_pow]; ring
  let af (v : (ZMod p) × (ZMod p)) : Fin 3 → (ZMod p) := ![v.1,v.2,1]
  let inf (x : (ZMod p)) : Fin 3 → (ZMod p) := ![x,1,0]
  have haf (v : (ZMod p) × (ZMod p)) : af v ≠ 0 := by
    intro h; have := congrFun h 2; simp [af] at this
  have hinf (x : (ZMod p)) : inf x ≠ 0 := by
    intro h; have := congrFun h 1; simp [inf] at this
  have hmk (v : Fin 3 → (ZMod p)) (hv : v ≠ 0) (hq : Q v=0) :
      Q (Projectivization.mk (ZMod p) v hv).rep=0 := by
    obtain ⟨r,hr⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod p) v hv
    rw [← hr]
    change Q ((r : (ZMod p)) • v)=0
    rw [hQ,hq,mul_zero]
  let f : ({v : (ZMod p) × (ZMod p) // v.1^m+v.2^m= -1} ⊕ {x : (ZMod p) // x^m= -1}) →
      {P : Projectivization (ZMod p) (Fin 3 → (ZMod p)) // Q P.rep=0} :=
    Sum.elim (fun v => ⟨Projectivization.mk (ZMod p) (af v.val) (haf v.val), hmk _ _ (by
      change v.val.1^m+v.val.2^m+1^m=0
      rw [v.property,one_pow,neg_add_cancel])⟩)
    (fun x => ⟨Projectivization.mk (ZMod p) (inf x.val) (hinf x.val), hmk _ _ (by
      change x.val^m+1^m+0^m=0
      rw [x.property,one_pow,zero_pow hm.ne']; ring)⟩)
  have hbij : Function.Bijective f := by
    constructor
    · intro a b h
      have he := congrArg Subtype.val h
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          obtain ⟨r,hr⟩ := (Projectivization.mk_eq_mk_iff (ZMod p) _ _ _ _).mp he
          have hr1 : (r : (ZMod p))=1 := by simpa [af,Units.smul_def] using congrFun hr 2
          have hab : a=b := by
            apply Subtype.ext
            apply Prod.ext
            · simpa [af,Units.smul_def,hr1] using (congrFun hr 0).symm
            · simpa [af,Units.smul_def,hr1] using (congrFun hr 1).symm
          exact congrArg Sum.inl hab
        | inr b =>
          obtain ⟨r,hr⟩ := (Projectivization.mk_eq_mk_iff (ZMod p) _ _ _ _).mp he
          have := congrFun hr 2
          simp [af,inf] at this
      | inr a =>
        cases b with
        | inl b =>
          obtain ⟨r,hr⟩ := (Projectivization.mk_eq_mk_iff (ZMod p) _ _ _ _).mp he
          have := congrFun hr 2
          have hr0 : (r : (ZMod p))=0 := by simpa [af,inf,Units.smul_def] using this
          exact (r.ne_zero hr0).elim
        | inr b =>
          obtain ⟨r,hr⟩ := (Projectivization.mk_eq_mk_iff (ZMod p) _ _ _ _).mp he
          have hr1 : (r : (ZMod p))=1 := by simpa [inf,Units.smul_def] using congrFun hr 1
          have hab : a=b := by
            apply Subtype.ext
            simpa [inf,Units.smul_def,hr1] using (congrFun hr 0).symm
          exact congrArg Sum.inr hab
    · intro P
      let v := P.val.rep
      have hv : v ≠ 0 := P.val.rep_nonzero
      have hq : v 0^m+v 1^m+v 2^m=0 := P.property
      by_cases hz : v 2=0
      · have hy : v 1 ≠ 0 := by
          intro hy
          have hx : v 0=0 := by simpa [hz,hy,hm.ne'] using hq
          apply hv
          funext i; fin_cases i <;> assumption
        have he : (v 0/v 1)^m= -1 := by
          rw [div_pow,div_eq_iff (pow_ne_zero _ hy)]
          have hq' : v 0^m+v 1^m=0 := by simpa [hz,hm.ne'] using hq
          simpa only [neg_one_mul] using eq_neg_of_add_eq_zero_left hq'
        refine ⟨Sum.inr ⟨v 0/v 1,he⟩, ?_⟩
        apply Subtype.ext
        change Projectivization.mk (ZMod p) (inf (v 0/v 1)) _ = P.val
        rw [← Projectivization.mk_rep P.val, Projectivization.mk_eq_mk_iff]
        refine ⟨(Units.mk0 (v 1) hy)⁻¹, ?_⟩
        change (Units.mk0 (v 1) hy)⁻¹ • v = inf (v 0/v 1)
        funext i; fin_cases i <;> simp [inf,Units.smul_def,hz,hy,div_eq_mul_inv,mul_comm]
      · have he : (v 0/v 2)^m+(v 1/v 2)^m= -1 := by
          rw [div_pow,div_pow,← add_div,div_eq_iff (pow_ne_zero _ hz)]
          simpa only [neg_one_mul] using eq_neg_of_add_eq_zero_left hq
        refine ⟨Sum.inl ⟨(v 0/v 2,v 1/v 2),he⟩, ?_⟩
        apply Subtype.ext
        change Projectivization.mk (ZMod p) (af (v 0/v 2,v 1/v 2)) _ = P.val
        rw [← Projectivization.mk_rep P.val, Projectivization.mk_eq_mk_iff]
        refine ⟨(Units.mk0 (v 2) hz)⁻¹, ?_⟩
        change (Units.mk0 (v 2) hz)⁻¹ • v = af (v 0/v 2,v 1/v 2)
        funext i; fin_cases i <;> simp [af,Units.smul_def,hz,div_eq_mul_inv,mul_comm]
  exact (Equiv.ofBijective f hbij).symm

private theorem cubic_fermat_jacobi (p : ℕ) [Fact p.Prime]
    (hdiv : 3 ∣ p-1) (χ : MulChar (ZMod p) K) (hχ : orderOf χ = 3) :
    (Nat.card {P : Projectivization (ZMod p) (Fin 3 → ZMod p) //
      P.rep 0^3+P.rep 1^3+P.rep 2^3=0} : K) =
      p + 1 + jacobiSum χ χ + jacobiSum χ⁻¹ χ⁻¹ := by
  classical
  have hχne : χ ≠ 1 := by intro he; simp [he] at hχ
  have hχpow : χ ^ 3 = 1 := by rw [← hχ, pow_orderOf_eq_one]
  have hχtwo : χ ^ 2 = χ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simpa [pow_succ, mul_comm] using hχpow
  have hminus : χ (-1) = 1 :=
    MulChar.val_neg_one_eq_one_of_odd_order (by decide : Odd 3) hχpow
  have hico : Finset.Ico 1 3 = ({1,2} : Finset ℕ) := by decide
  have hcard := Nat.card_congr (fermatChart p 3 (by omega))
  rw [Nat.card_sum] at hcard
  have he := congrArg (fun n : ℕ => (n : K)) hcard
  dsimp only at he
  rw [Nat.cast_add, affine_card_character p 3 (by omega) hdiv χ hχ (-1) (by norm_num),
    root_count_character p 3 (by omega) hdiv χ hχ (-1)] at he
  rw [hico] at he
  have hminus2 : (χ ^ 2) (-1) = 1 := by rw [χ.pow_apply' (by omega), hminus, one_pow]
  have hminus3 : (χ ^ 3) (-1) = 1 := by rw [hχpow, MulChar.one_apply (by norm_num)]
  have hfour : χ ^ 4 = χ := by
    rw [show 4=3+1 by omega, pow_add, hχpow, one_mul, pow_one]
  have hminus4 : (χ ^ 4) (-1) = 1 := by rw [hfour, hminus]
  rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    Finset.sum_pair (by decide)] at he
  simp only [pow_one, hχtwo, hminus, hminus2, hminus3, hminus4, one_mul] at he
  rw [MulChar.inv_apply_eq_inv', hminus, inv_one,
      jacobiSum_nontrivial_inv hχne,
      jacobiSum_comm (χ⁻¹) χ,
      jacobiSum_nontrivial_inv hχne,
      Finset.sum_pair (by decide), pow_one, hminus, hminus2] at he
  linear_combination he


private theorem cubic_fermat_coordinates (p : ℕ) [Fact p.Prime] (hp : p ≡ 1 [MOD 3]) :
    ∃ A B : ℤ, 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2 ∧ A ≡ 1 [ZMOD 3] ∧
      (Nat.card {P : Projectivization (ZMod p) (Fin 3 → ZMod p) //
        P.rep 0^3+P.rep 1^3+P.rep 2^3=0} : ℤ) = p + 1 + A := by
  have hdiv : 3 ∣ p - 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have hpmod : p % 3 = 1 := hp
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  obtain ⟨χ,hχ,a,b,ha,hb,hJ⟩ := jacobi_coordinates p hp
  obtain ⟨B,hB⟩ := hb
  have hnorm := jacobi_coordinate_norm p χ hχ a b hJ
  have hcount := cubic_fermat_jacobi p hdiv χ hχ
  have hconj : jacobiSum χ⁻¹ χ⁻¹ = sigma (jacobiSum χ χ) := by
    have he : χ.ringHomComp sigma.toRingHom = χ⁻¹ := by
      ext x
      exact sigma_char p χ (by rw [← hχ, pow_orderOf_eq_one]) x
    rw [← he]
    exact jacobiSum_ringHomComp χ χ sigma.toRingHom
  rw [hconj, hJ, sigma_coordinate] at hcount
  let A : ℤ := 2*a-b
  refine ⟨A,B,?_,?_,?_⟩
  · dsimp [A]
    rw [hB] at hnorm ⊢
    ring_nf at hnorm ⊢
    linarith
  · apply Int.modEq_of_dvd
    obtain ⟨C,hC⟩ := ha
    use 1-2*C+B
    dsimp [A]
    rw [hB] at ⊢
    nlinarith [hC]
  · have hk : ((Nat.card {P : Projectivization (ZMod p) (Fin 3 → ZMod p) //
        P.rep 0^3+P.rep 1^3+P.rep 2^3=0} : ℤ) : K) =
        ((p + 1 + A : ℤ) : K) := by
      push_cast
      dsimp [A]
      rw [show ((a - b : ℤ) : K) = (a : K) - (b : K) by push_cast; ring] at hcount
      push_cast at hcount
      rw [show ((2*a-b : ℤ) : K) = 2*(a : K)-(b : K) by push_cast; ring]
      linear_combination hcount
    exact_mod_cast hk


end
end SilvermanTate_Thm4_2


namespace SilvermanTate_Thm4_2
noncomputable section

theorem statement_b (p : ℕ) [Fact p.Prime] (hp : p ≡ 1 [MOD 3]) :
    (∃ A B : ℤ, 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2 ∧ A ≡ 1 [ZMOD 3]) ∧
    (∀ A B A' B' : ℤ, 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2 →
      4 * (p : ℤ) = A' ^ 2 + 27 * B' ^ 2 →
      (A' = A ∨ A' = -A) ∧ (B' = B ∨ B' = -B)) ∧
    (∀ A B : ℤ, 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2 → A ≡ 1 [ZMOD 3] →
      (Mp p : ℤ) = p + 1 + A) := by
  obtain ⟨A₀,B₀,hrep₀,hmod₀,hcount₀⟩ := cubic_fermat_coordinates p hp
  refine ⟨⟨A₀,B₀,hrep₀,hmod₀⟩, ?_, ?_⟩
  · intro A B A' B' h h'
    exact rep_unique p Fact.out A B A' B' h h'
  · intro A B hrep hmod
    obtain ⟨hA | hA, -⟩ := rep_unique p Fact.out A₀ B₀ A B hrep₀ hrep
    · simpa [hA] using hcount₀
    · exfalso
      have hm : ((A : ℤ) : ZMod 3) = 1 :=
        (ZMod.intCast_eq_intCast_iff A 1 3).mpr hmod
      have hm₀ : ((A₀ : ℤ) : ZMod 3) = 1 :=
        (ZMod.intCast_eq_intCast_iff A₀ 1 3).mpr hmod₀
      rw [hA, Int.cast_neg, hm₀] at hm
      have : (-1 : ZMod 3) ≠ 1 := by decide
      exact this hm

#print axioms statement_a
#print axioms statement_b

end
end SilvermanTate_Thm4_2
