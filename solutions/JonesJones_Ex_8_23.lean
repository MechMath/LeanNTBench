/- @problem
id:          NT-0246
book:        JonesJones
source:      Jones & Jones, Elementary Number Theory, Exercise 8.23
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/JonesJones_Ex_8_23.lean
status:      staging
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/256
upstream:
reviewed_by:
defects:
-/
import Mathlib


open scoped BigOperators


/-! ### Exercise 8.23 -/
namespace ENT_8_ex23

open ArithmeticFunction


lemma isSquare_mul_iff_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    IsSquare (m*n) ↔ IsSquare m ∧ IsSquare n := by
  constructor
  · rintro ⟨r, hr⟩
    by_cases hm : m = 0
    · subst m
      have hn : n = 1 := by simpa using hcop
      subst n
      simp
    by_cases hn : n = 0
    · subst n
      have hm1 : m = 1 := by simpa using hcop
      subst m
      simp
    have hfac := congrArg Nat.factorization hr
    simp only [Nat.factorization_mul hm hn] at hfac
    rw [← pow_two r, Nat.factorization_pow] at hfac
    have hzero : ∀ p, m.factorization p = 0 ∨ n.factorization p = 0 := by
      intro p
      by_cases hp : p.Prime
      · by_cases hpm : p ∣ m
        · by_cases hpn : p ∣ n
          · exfalso
            have hpone : p ∣ 1 := by
              have hpg : p ∣ m.gcd n := Nat.dvd_gcd hpm hpn
              simpa [hcop] using hpg
            exact hp.ne_one (Nat.dvd_one.mp hpone)
          · right
            rw [Nat.factorization_eq_zero_iff]
            exact Or.inr (Or.inl hpn)
        · left
          rw [Nat.factorization_eq_zero_iff]
          exact Or.inr (Or.inl hpm)
      · left
        exact Nat.factorization_eq_zero_of_not_prime _ hp
    have hevenm : ∀ p, Even (m.factorization p) := by
      intro p
      rcases hzero p with hm0 | hn0
      · exact ⟨0, by simpa [hm0]⟩
      · have hp := congrArg (fun f : ℕ →₀ ℕ => f p) hfac
        change m.factorization p + n.factorization p = 2 * r.factorization p at hp
        rw [hn0] at hp
        refine ⟨r.factorization p, ?_⟩
        simpa [two_mul] using hp
    have hevenn : ∀ p, Even (n.factorization p) := by
      intro p
      rcases hzero p with hm0 | hn0
      · have hp := congrArg (fun f : ℕ →₀ ℕ => f p) hfac
        change m.factorization p + n.factorization p = 2 * r.factorization p at hp
        rw [hm0] at hp
        refine ⟨r.factorization p, ?_⟩
        simpa [two_mul] using hp
      · exact ⟨0, by simpa [hn0]⟩
    constructor
    · refine ⟨Nat.floorRoot 2 m, ?_⟩
      have heq : m = Nat.floorRoot 2 m ^ 2 := by
        apply Nat.eq_of_factorization_eq hm (pow_ne_zero 2 (Nat.floorRoot_ne_zero.mpr ⟨by decide, hm⟩))
        intro p
        rw [Nat.factorization_pow, Nat.factorization_floorRoot]
        change m.factorization p = 2 * (m.factorization p / 2)
        rcases hevenm p with ⟨k, hk⟩
        omega
      change m = Nat.floorRoot 2 m * Nat.floorRoot 2 m
      simpa [pow_two] using heq
    · refine ⟨Nat.floorRoot 2 n, ?_⟩
      have heq : n = Nat.floorRoot 2 n ^ 2 := by
        apply Nat.eq_of_factorization_eq hn (pow_ne_zero 2 (Nat.floorRoot_ne_zero.mpr ⟨by decide, hn⟩))
        intro p
        rw [Nat.factorization_pow, Nat.factorization_floorRoot]
        change n.factorization p = 2 * (n.factorization p / 2)
        rcases hevenn p with ⟨k, hk⟩
        omega
      change n = Nat.floorRoot 2 n * Nat.floorRoot 2 n
      simpa [pow_two] using heq
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    exact ⟨a*b, by ring⟩


noncomputable def sqPart (g : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if IsSquare n then g n else 0, by simp⟩

noncomputable def sqInd : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else if IsSquare n then 1 else 0, by simp⟩

lemma isMult_sqPart (g : ArithmeticFunction ℂ) (hg : g.IsMultiplicative) :
    (sqPart g).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨?_, ?_⟩
  · simp [sqPart, hg.1]
  · intro m n hm hn hcop
    by_cases hsm : IsSquare m <;> by_cases hsn : IsSquare n <;>
      simp [sqPart, isSquare_mul_iff_of_coprime hcop, hsm, hsn, hg.2 hcop]

lemma isMult_sqInd : sqInd.IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [sqInd], ?_⟩
  intro m n hm hn hcop
  by_cases hsm : IsSquare m <;> by_cases hsn : IsSquare n <;>
    simp [sqInd, hm, hn, Nat.mul_ne_zero hm hn, isSquare_mul_iff_of_coprime hcop, hsm, hsn]

lemma sq_divisors_image (n : ℕ) :
    Finset.image (fun d : ℕ => d ^ 2) (n.divisors.filter (fun d => d ^ 2 ∣ n)) =
      n.divisors.filter (fun e => IsSquare e) := by
  classical
  ext e
  simp only [Finset.mem_image, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨d, ⟨hd, hsqdiv⟩, rfl⟩
    refine ⟨⟨hsqdiv, hd.2⟩, ?_⟩
    exact ⟨d, pow_two d⟩
  · rintro ⟨hed, d, he⟩
    refine ⟨d, ⟨⟨?_, hed.2⟩, ?_⟩, ?_⟩
    · exact dvd_trans (dvd_mul_right d d) (by simpa [he, pow_two] using hed.1)
    · simpa [he, pow_two] using hed.1
    · simpa [pow_two] using he.symm

lemma sq_divisor_pow_inj (n : ℕ) :
    Set.InjOn (fun d : ℕ => d ^ 2) ↑(n.divisors.filter (fun d => d ^ 2 ∣ n)) := by
  intro a ha b hb hab
  exact Nat.mul_self_inj.mp (by simpa [pow_two] using hab)

/-- `f(n) = ∑_{d² ∣ n} g(d²)` as an arithmetic function (for `n ≥ 1` the
index `d` runs over the positive integers with `d² ∣ n`, all of which
divide `n`). -/
noncomputable def f (g : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => ∑ d ∈ n.divisors.filter (fun d => d ^ 2 ∣ n), g (d ^ 2), by simp⟩

/-- `h(n) = ∑_{d² ∣ n} g(n / d²)` as an arithmetic function. -/
noncomputable def h (g : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => ∑ d ∈ n.divisors.filter (fun d => d ^ 2 ∣ n), g (n / d ^ 2), by simp⟩

lemma f_as_conv (g : ArithmeticFunction ℂ) :
    ENT_8_ex23.f g = (ArithmeticFunction.zeta : ArithmeticFunction ℂ) * sqPart g := by
  classical
  ext n
  simp only [ENT_8_ex23.f, ArithmeticFunction.coe_zeta_mul_apply]
  change (∑ d ∈ n.divisors.filter (fun d => d ^ 2 ∣ n), g (d ^ 2)) =
    ∑ e ∈ n.divisors, (if IsSquare e then g e else 0)
  rw [← Finset.sum_filter]
  rw [← sq_divisors_image n, Finset.sum_image (sq_divisor_pow_inj n)]

lemma h_as_conv (g : ArithmeticFunction ℂ) :
    ENT_8_ex23.h g = g * sqInd := by
  classical
  ext n
  by_cases hn : n = 0
  · subst n
    simp [ENT_8_ex23.h, sqInd]
  have hdouble : ∀ d ∈ n.divisors, n / (n / d) = d := by
    intro d hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (Nat.pos_of_ne_zero hn)
    have hdivpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors hd)) hdpos
    have hdivdvd : n / d ∣ n := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)
    apply (Nat.div_eq_iff_eq_mul_left hdivpos hdivdvd).2
    calc
      n = n / d * d := (Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)).symm
      _ = d * (n / d) := Nat.mul_comm _ _
  have hconv : (g * sqInd) n = ∑ d ∈ n.divisors, g d * sqInd (n / d) := by
    rw [ArithmeticFunction.mul_apply]
    exact Nat.sum_divisorsAntidiagonal (fun i j => g i * sqInd j)
  rw [hconv, ← Nat.sum_div_divisors n (fun e => g e * sqInd (n / e))]
  change (∑ d ∈ n.divisors.filter (fun d => d ^ 2 ∣ n), g (n / d ^ 2)) =
    ∑ d ∈ n.divisors, g (n / d) * sqInd (n / (n / d))
  calc
    _ = ∑ d ∈ n.divisors.filter (fun d => IsSquare d), g (n / d) := by
      rw [← sq_divisors_image n, Finset.sum_image (sq_divisor_pow_inj n)]
    _ = ∑ d ∈ n.divisors, if IsSquare d then g (n / d) else 0 := by
      rw [Finset.sum_filter]
    _ = ∑ d ∈ n.divisors, g (n / d) * sqInd d := by
      apply Finset.sum_congr rfl
      intro d hd
      have hd0 : d ≠ 0 := (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))
      simp [sqInd, hd0]
    _ = ∑ d ∈ n.divisors, g (n / d) * sqInd (n / (n / d)) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [hdouble d hd]




/-- (J&J Ex 8.23)
"Show that if $g$ is multiplicative, then the functions
$f(n) = \sum_{d^2 \mid n} g(d^2)$ and $h(n) = \sum_{d^2 \mid n} g(n/d^2)$
are both multiplicative." -/
theorem statement (g : ArithmeticFunction ℂ) (hg : g.IsMultiplicative) :
    (f g).IsMultiplicative ∧ (h g).IsMultiplicative := by
  constructor
  · rw [f_as_conv]
    exact (IsMultiplicative.natCast isMultiplicative_zeta).mul (isMult_sqPart g hg)
  · rw [h_as_conv]
    exact hg.mul isMult_sqInd

end ENT_8_ex23
