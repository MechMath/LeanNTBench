import Mathlib
set_option maxHeartbeats 800000
open scoped BigOperators
namespace LiftProof
lemma cast_unit (p : ℕ) (hp : p.Prime) (g : ℤ) (hg : (g : ZMod p) ≠ 0) :
    IsUnit (g : ZMod (p^2)) := by
  have hnd : ¬ (p : ℤ) ∣ g := by
    intro hd
    exact hg ((ZMod.intCast_zmod_eq_zero_iff_dvd g p).mpr hd)
  have hc : IsCoprime g (p : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    change g.natAbs.gcd p = 1
    exact (hp.coprime_iff_not_dvd.mpr (by rwa [← Int.natCast_dvd])).symm
  exact (ZMod.unitOfIsCoprime g (by simpa using hc.pow_right (n := 2))).isUnit

lemma order_lift (p : ℕ) (hp : p.Prime) (g : ℤ)
    (hg : orderOf (g : ZMod p) = p-1) :
    orderOf (g : ZMod (p^2)) = p-1 ∨ orderOf (g : ZMod (p^2)) = p*(p-1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hg0 : (g : ZMod p) ≠ 0 := by
    intro hz; rw [hz, orderOf_zero] at hg; have := hp.two_le; omega
  obtain ⟨u, hu⟩ := cast_unit p hp g hg0
  have hpow : (g : ZMod (p^2)) ^ (p * (p-1)) = 1 := by
    have h := congrArg (fun u : (ZMod (p^2))ˣ => (u : ZMod (p^2))) (ZMod.pow_totient u)
    simpa [hu, Nat.totient_prime_pow_succ hp 1] using h
  have hd := orderOf_dvd_of_pow_eq_one hpow
  have hr : p-1 ∣ orderOf (g : ZMod (p^2)) := by
    have h := orderOf_map_dvd (ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)).toMonoidHom (g : ZMod (p^2))
    simpa [hg] using h
  obtain ⟨k, hk⟩ := hr
  have hkp : k ∣ p := by
    apply Nat.dvd_of_mul_dvd_mul_left (show 0 < p-1 by have := hp.two_le; omega)
    simpa [hk, mul_comm] using hd
  rcases hp.eq_one_or_self_of_dvd k hkp with rfl | rfl
  · exact Or.inl (by simpa using hk)
  · exact Or.inr (by simpa [mul_comm] using hk)

lemma nonprimitive_iff (p : ℕ) (hp : p.Prime) (g : ℤ)
    (hg : orderOf (g : ZMod p) = p-1) :
    orderOf (g : ZMod (p^2)) ≠ Nat.totient (p^2) ↔ (g : ZMod (p^2))^(p-1)=1 := by
  have hphi : Nat.totient (p^2) = p*(p-1) := by simpa using Nat.totient_prime_pow_succ hp 1
  have hlt : p-1 < p*(p-1) := by
    have hp1 : 0 < p-1 := by have := hp.two_le; omega
    nlinarith [Nat.sub_add_cancel hp.one_le, hp.two_le]
  rw [hphi]
  rcases order_lift p hp g hg with ho | ho
  · simp only [ho, ne_eq, hlt.ne, not_false_eq_true, true_iff]
    rw [← ho]; exact pow_orderOf_eq_one _
  · simp only [ho, ne_eq, not_true_eq_false, false_iff]
    exact pow_ne_one_of_lt_orderOf (by have := hp.two_le; omega) (ho ▸ hlt)

lemma squarezero_binomial {R : Type*} [CommRing R] (a b : R) (hb : b^2=0) (n : ℕ) :
    (a+b)^(n+1)=a^(n+1)+(n+1)*a^n*b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (a+b), ih, Nat.cast_add, Nat.cast_one]
    have hbb : b*b=0 := by simpa [pow_two] using hb
    simp only [pow_succ]
    linear_combination a^n * ((n: R)+1) * hbb

lemma correction (p : ℕ) (hp : p.Prime) (g c : ℤ)
    (hc : g^(p-1)-1=(p:ℤ)*c) (r : ℕ) :
    ((g+(r:ℤ)*p : ℤ) : ZMod (p^2))^(p-1)=1 ↔
      ((c+(p-1:ℕ)*g^(p-2)*r : ℤ) : ZMod p)=0 := by
  have he : p-1 = (p-2)+1 := by have := hp.two_le; omega
  have hz : ((r:ZMod (p^2)) * p)^2=0 := by
    rw [mul_pow]
    have hpz : (p : ZMod (p^2))^2=0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [hpz, mul_zero]
  have hb := squarezero_binomial (g : ZMod (p^2)) ((r:ZMod (p^2))*p) hz (p-2)
  rw [← he] at hb
  have hc' : (g : ZMod (p^2))^(p-1)-1=(p:ZMod (p^2))*c := by
    simpa using congrArg (Int.cast : ℤ → ZMod (p^2)) hc
  have hf : (((g+(r:ℤ)*p : ℤ) : ZMod (p^2)))^(p-1)-1 =
      ((p * (c+(p-1:ℕ)*g^(p-2)*r) : ℤ) : ZMod (p^2)) := by
    push_cast
    rw [hb]
    have hn : ((p-2:ℕ):ZMod (p^2))+1=((p-1:ℕ):ZMod (p^2)) := by
      simpa using congrArg (Nat.cast : ℕ → ZMod (p^2)) he.symm
    rw [hn]
    linear_combination hc'
  rw [← sub_eq_zero, hf, ZMod.intCast_zmod_eq_zero_iff_dvd,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [pow_two, mul_dvd_mul_iff_left (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)]

lemma reduction_order (p : ℕ) (_hp : p.Prime) (g : ℤ) (r : ℕ)
    (hg : orderOf (g : ZMod p)=p-1) :
    orderOf ((g+(r:ℤ)*p : ℤ) : ZMod p)=p-1 := by simpa using hg

lemma correction_coefficient (p : ℕ) (hp : p.Prime) (g : ℤ)
    (hg : orderOf (g : ZMod p)=p-1) :
    (((p-1:ℕ)*g^(p-2):ℤ):ZMod p) ≠ 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hg0 : (g : ZMod p) ≠ 0 := by
    intro hz; rw [hz, orderOf_zero] at hg; have := hp.two_le; omega
  have hn : ((p-1:ℕ):ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff (p-1) p).mp hz
    have hh := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega) hd
    have := hp.two_le
    omega
  push_cast
  exact mul_ne_zero hn (pow_ne_zero _ hg0)


lemma fermat_quotient (p : ℕ) (_hp : p.Prime) (g : ℤ)
    (hg : orderOf (g : ZMod p)=p-1) : ∃ c : ℤ, g^(p-1)-1=(p:ℤ)*c := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  push_cast
  rw [← hg, pow_orderOf_eq_one, sub_self]

lemma unique_correction (p : ℕ) (hp : p.Prime) (g : ℤ)
    (hg : orderOf (g : ZMod p)=p-1) :
    ∃! r : ℕ, r < p ∧ orderOf ((g+(r:ℤ)*p:ℤ):ZMod (p^2)) ≠ Nat.totient (p^2) := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨c,hc⟩ := fermat_quotient p hp g hg
  let a : ZMod p := ((p-1:ℕ):ZMod p)*(g:ZMod p)^(p-2)
  have ha : a ≠ 0 := by simpa [a] using correction_coefficient p hp g hg
  let r0 : ZMod p := -(c:ZMod p)/a
  have hiff (r : ℕ) :
      orderOf ((g+(r:ℤ)*p:ℤ):ZMod (p^2)) ≠ Nat.totient (p^2) ↔ (r:ZMod p)=r0 := by
    rw [nonprimitive_iff p hp _ (reduction_order p hp g r hg), correction p hp g c hc r]
    push_cast
    change (c:ZMod p)+a*(r:ZMod p)=0 ↔ (r:ZMod p)=r0
    dsimp [r0]
    rw [eq_div_iff ha]
    constructor <;> intro h <;> linear_combination h
  refine ⟨r0.val, ⟨ZMod.val_lt _, (hiff _).mpr (ZMod.natCast_zmod_val _)⟩, ?_⟩
  intro r hr
  have h := congrArg ZMod.val ((hiff r).mp hr.2)
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hr.1] using h

lemma shifted_primitive (p : ℕ) (hp : p.Prime) (g : ℤ)
    (hg : orderOf (g : ZMod p)=p-1)
    (hg2 : orderOf (g : ZMod (p^2)) ≠ Nat.totient (p^2))
    (r : ℕ) (hr0 : 1 ≤ r) (hrp : r < p) :
    orderOf ((g+(r:ℤ)*p:ℤ):ZMod (p^2)) = Nat.totient (p^2) := by
  obtain ⟨r0, hr0', huniq⟩ := unique_correction p hp g hg
  have hz : 0 = r0 := huniq 0 ⟨hp.pos, by simpa using hg2⟩
  by_contra h
  have hr := huniq r ⟨hrp,h⟩
  omega
end LiftProof

/- @problem
id:          NT-0267
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 6.26
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/JonesJones_Ex_6_26.lean
status:      in-review
targets:     statement_a1, statement_a2, statement_b
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/277
upstream:
reviewed_by:
defects:
-/


namespace JonesJones_Ex_6_26



open scoped BigOperators


/-! ### Exercise 6.26 -/
namespace ENT_6_ex26

/-- `g : ℤ` is a primitive root mod `n`: its class has multiplicative order
φ(n) in `ZMod n`. -/
def IsPrimitiveRootMod (g : ℤ) (n : ℕ) : Prop :=
  orderOf (g : ZMod n) = Nat.totient n

/-- (J&J Ex 6.26(a), first claim)
"Show that if $p$ is an odd prime, and $g$ is a primitive root mod $(p)$ but
not mod $(p^2)$, then $g + rp$ is a primitive root mod $(p^2)$ for
$r = 1, 2, \ldots, p-1$." -/
theorem statement_a1 (p : ℕ) (hp : p.Prime) (hodd : Odd p) (g : ℤ)
    (hg : IsPrimitiveRootMod g p) (hg2 : ¬ IsPrimitiveRootMod g (p ^ 2)) :
    ∀ r : ℕ, 1 ≤ r → r < p → IsPrimitiveRootMod (g + (r : ℤ) * (p : ℤ)) (p ^ 2) := by
  rw [IsPrimitiveRootMod, Nat.totient_prime hp] at hg
  intro r hr0 hrp
  exact LiftProof.shifted_primitive p hp g hg hg2 r hr0 hrp

/-- (J&J Ex 6.26(a), second claim)
"By counting primitive roots, deduce that if $g$ is a primitive root mod $(p)$
then exactly one of $g, g+p, g+2p, \ldots, g+(p-1)p$ is not a primitive root
mod $(p^2)$." -/
theorem statement_a2 (p : ℕ) (hp : p.Prime) (hodd : Odd p) (g : ℤ)
    (hg : IsPrimitiveRootMod g p) :
    ∃! r : ℕ, r < p ∧ ¬ IsPrimitiveRootMod (g + (r : ℤ) * (p : ℤ)) (p ^ 2) := by
  rw [IsPrimitiveRootMod, Nat.totient_prime hp] at hg
  exact LiftProof.unique_correction p hp g hg

/-- (J&J Ex 6.26(b))
"Find elements of $U_{25}$ congruent to $2, 3$ mod $(5)$ respectively, which
are not primitive roots mod $(25)$."
Answer: `7` (≡ 2 mod 5, order 4 in U₂₅) and `18` (≡ 3 mod 5, order 4). -/
theorem statement_b :
    (IsUnit (7 : ZMod 25) ∧ (7 : ZMod 5) = 2 ∧ ¬ IsPrimitiveRootMod 7 25) ∧
    (IsUnit (18 : ZMod 25) ∧ (18 : ZMod 5) = 3 ∧ ¬ IsPrimitiveRootMod 18 25) := by
  have h7 : ¬ IsPrimitiveRootMod 7 25 := by
    intro h
    have hd := orderOf_dvd_of_pow_eq_one (show (7:ZMod 25)^4=1 by decide)
    rw [show orderOf (7:ZMod 25)=Nat.totient 25 from h] at hd
    exact (by decide : ¬ Nat.totient 25 ∣ 4) hd
  have h18 : ¬ IsPrimitiveRootMod 18 25 := by
    intro h
    have hd := orderOf_dvd_of_pow_eq_one (show (18:ZMod 25)^4=1 by decide)
    rw [show orderOf (18:ZMod 25)=Nat.totient 25 from h] at hd
    exact (by decide : ¬ Nat.totient 25 ∣ 4) hd
  exact ⟨⟨⟨⟨7,18,by decide,by decide⟩,rfl⟩,by decide,h7⟩,
    ⟨⟨⟨18,7,by decide,by decide⟩,rfl⟩,by decide,h18⟩⟩

end ENT_6_ex26

end JonesJones_Ex_6_26
