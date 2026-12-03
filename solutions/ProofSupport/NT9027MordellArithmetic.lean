import Mathlib
namespace NT9027MordellArithmetic
lemma coprime_xy {k x y : ℤ} (hsq : Squarefree k) (h : x^2+k=y^3) : IsCoprime x y := by
  apply IsRelPrime.isCoprime
  intro d hx hy
  apply hsq d
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  refine ⟨d*b^3-a^2,?_⟩
  linear_combination h
lemma odd_y {k x y : ℤ} (hk : k%4=1 ∨ k%4=2) (h : x^2+k=y^3) : Odd y := by
  have hd : (k:ZMod 4)=1 ∨ (k:ZMod 4)=2 := by
    have hh : ((k%4:ℤ):ZMod 4)=(k:ZMod 4) := ZMod.intCast_mod k 4
    rcases hk with hk | hk <;> rw [hk] at hh
    · exact Or.inl hh.symm
    · exact Or.inr hh.symm
  have he : (x:ZMod 4)^2+(k:ZMod 4)=(y:ZMod 4)^3 := by
    simpa only [map_add,map_pow] using congrArg (Int.castRingHom (ZMod 4)) h
  have ho : ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) (y:ZMod 4)=1 := by
    generalize (x:ZMod 4)=a at *
    generalize (y:ZMod 4)=b at *
    rcases hd with hd | hd <;> rw [hd] at he <;>
      fin_cases a <;> fin_cases b <;> first | decide | (exfalso; exact absurd he (by decide))
  apply ZMod.intCast_eq_one_iff_odd.mp
  simpa using ho
lemma coprime_two_x_y_cube {k x y : ℤ} (hsq : Squarefree k)
    (hk : k%4=1 ∨ k%4=2) (h : x^2+k=y^3) : IsCoprime (2*x) (y^3) := by
  have hxy := coprime_xy hsq h
  have h2y : IsCoprime (2:ℤ) y := by
    obtain ⟨t,ht⟩ := odd_y hk h
    refine ⟨-t,1,?_⟩
    linear_combination ht
  exact (h2y.mul_left hxy).pow_right

def alpha (k x : ℤ) : ℤ√(-k) := ⟨x,1⟩
lemma alpha_add_star (k x : ℤ) : alpha k x + star (alpha k x) = (2*x : ℤ) := by
  ext <;> simp [alpha] <;> ring
lemma alpha_mul_star (k x : ℤ) : alpha k x * star (alpha k x) = (x^2+k : ℤ) := by
  ext <;> simp [alpha,pow_two,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring
lemma alpha_coprime {k x y : ℤ} (hsq : Squarefree k)
    (hk : k%4=1 ∨ k%4=2) (h : x^2+k=y^3) :
    IsCoprime (alpha k x) (star (alpha k x)) := by
  obtain ⟨a,b,hab⟩ := coprime_two_x_y_cube hsq hk h
  refine ⟨(a : ℤ√(-k))+(b : ℤ√(-k))*star (alpha k x), (a : ℤ√(-k)), ?_⟩
  have he : (a : ℤ√(-k))*(2*x : ℤ)+(b : ℤ√(-k))*(y^3 : ℤ)=1 := by
    exact_mod_cast hab
  rw [← h,← alpha_mul_star,← alpha_add_star] at he
  linear_combination he
lemma unit_cube {k : ℤ} (hk : 1<k) (u : ℤ√(-k)) (hu : IsUnit u) : u^3=u := by
  have hn := (Zsqrtd.norm_eq_one_iff' (by omega : -k≤0) u).mpr hu
  rw [Zsqrtd.norm_def] at hn
  have hi : u.im=0 := by nlinarith [sq_nonneg u.re,sq_nonneg (u.im-1),sq_nonneg (u.im+1)]
  have hr : u.re=1 ∨ u.re= -1 := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [hi] at hn
    nlinarith
  have hh : u=1 ∨ u= -1 := by
    rcases hr with hr | hr
    · left; ext <;> simp [hr,hi]
    · right; ext <;> simp [hr,hi]
  rcases hh with rfl | rfl <;> norm_num
lemma cube_alpha_implies_form {k x : ℤ} (z : ℤ√(-k)) (hz : z^3=alpha k x) :
    ∃ a : ℤ, k=3*a^2+1 ∨ k=3*a^2-1 := by
  have him := congrArg Zsqrtd.im hz
  have he : z.im*(3*z.re^2-k*z.im^2)=1 := by
    simp [pow_succ,alpha,Zsqrtd.re_mul,Zsqrtd.im_mul] at him
    linear_combination him
  have hu : IsUnit z.im := isUnit_of_mul_eq_one _ he
  rcases Int.isUnit_iff.mp hu with hb | hb
  · refine ⟨z.re,Or.inr ?_⟩
    rw [hb] at he
    nlinarith
  · refine ⟨z.re,Or.inl ?_⟩
    rw [hb] at he
    nlinarith

end NT9027MordellArithmetic
