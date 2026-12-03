import Mathlib

namespace JonesJones_Ex_11_9
namespace ENT_11_ex9

private def FermatDiff (x y z : ℤ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 4 - y ^ 4 = z ^ 2

private def Minimal (x y z : ℤ) : Prop :=
  FermatDiff x y z ∧
    ∀ x' y' z' : ℤ, FermatDiff x' y' z' → Int.natAbs x ≤ Int.natAbs x'

private lemma exists_minimal {x y z : ℤ} (h : FermatDiff x y z) :
    ∃ x₀ y₀ z₀, Minimal x₀ y₀ z₀ := by
  classical
  let S : Set ℕ := { n | ∃ t : ℤ × ℤ × ℤ, FermatDiff t.1 t.2.1 t.2.2 ∧
    n = Int.natAbs t.1 }
  have hS : S.Nonempty := by
    refine ⟨Int.natAbs x, ⟨x, y, z⟩, h, rfl⟩
  obtain ⟨⟨x₀, y₀, z₀⟩, hsol, hmin⟩ := Nat.find_spec hS
  refine ⟨x₀, y₀, z₀, hsol, ?_⟩
  intro x' y' z' h'
  rw [← hmin]
  exact Nat.find_min' hS ⟨⟨x', y', z'⟩, h', rfl⟩

private lemma coprime_of_minimal {x y z : ℤ} (h : Minimal x y z) :
    IsCoprime x y := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  by_contra hxy
  obtain ⟨p, hp, hpx, hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hxy
  obtain ⟨x₁, rfl⟩ := Int.natCast_dvd.mpr hpx
  obtain ⟨y₁, rfl⟩ := Int.natCast_dvd.mpr hpy
  have hpz : (p : ℤ) ^ 2 ∣ z := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero, ← h.1.2.2.2]
    apply Dvd.intro (x₁ ^ 4 - y₁ ^ 4)
    ring
  obtain ⟨z₁, rfl⟩ := hpz
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hnew : FermatDiff x₁ y₁ z₁ := by
    rcases h.1 with ⟨hx, hy, hz, heq⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith [hp.pos]
    · nlinarith [hp.pos]
    · nlinarith [sq_pos_of_ne_zero hp0]
    · apply (mul_left_cancel₀ (pow_ne_zero 4 hp0))
      linear_combination heq
  have hmin := h.2 x₁ y₁ z₁ hnew
  have hx₁ : 0 < x₁ := hnew.1
  have hp1 : 1 < p := hp.one_lt
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hmin
  have hxpos : 0 < Int.natAbs x₁ := Int.natAbs_pos.mpr (ne_of_gt hx₁)
  nlinarith

private lemma parity_cases {x y z : ℤ} (h : Minimal x y z) :
    (y % 2 = 0 ∧ z % 2 = 1) ∨ (y % 2 = 1 ∧ z % 2 = 0) := by
  have hmod : (x : ZMod 16) ^ 4 - (y : ZMod 16) ^ 4 = (z : ZMod 16) ^ 2 := by
    simpa using congrArg (fun t : ℤ => (t : ZMod 16)) h.1.2.2.2
  have hfinite : ∀ a b c : ZMod 16,
      a ^ 4 - b ^ 4 = c ^ 2 → (a.val % 2 = 1 ∨ b.val % 2 = 1) →
      (b.val % 2 = 0 ∧ c.val % 2 = 1) ∨
        (b.val % 2 = 1 ∧ c.val % 2 = 0) := by decide
  have hprim : (x : ZMod 16).val % 2 = 1 ∨ (y : ZMod 16).val % 2 = 1 := by
    by_contra hh
    have hcop := Int.isCoprime_iff_gcd_eq_one.mp (coprime_of_minimal h)
    have hxv := ZMod.val_intCast x (n := 16)
    have hyv := ZMod.val_intCast y (n := 16)
    have hx2 : (2 : ℤ) ∣ x := by
      apply Int.dvd_of_emod_eq_zero
      omega
    have hy2 : (2 : ℤ) ∣ y := by
      apply Int.dvd_of_emod_eq_zero
      omega
    have hg := Int.dvd_coe_gcd hx2 hy2
    rw [hcop] at hg
    norm_num at hg
  have hh := hfinite (x : ZMod 16) (y : ZMod 16) (z : ZMod 16) hmod hprim
  have hyv := ZMod.val_intCast y (n := 16)
  have hzv := ZMod.val_intCast z (n := 16)
  omega

private lemma odd_x_of_odd_y {x y z : ℤ} (h : Minimal x y z) (hy : y % 2 = 1) :
    x % 2 = 1 := by
  have hmod : (x : ZMod 16) ^ 4 - (y : ZMod 16) ^ 4 = (z : ZMod 16) ^ 2 := by
    simpa using congrArg (fun t : ℤ => (t : ZMod 16)) h.1.2.2.2
  have hfinite : ∀ a b c : ZMod 16,
      a ^ 4 - b ^ 4 = c ^ 2 → b.val % 2 = 1 → a.val % 2 = 1 := by decide
  have hyv := ZMod.val_intCast y (n := 16)
  have hxv := ZMod.val_intCast x (n := 16)
  have hyval : (y : ZMod 16).val % 2 = 1 := by omega
  have hxval := hfinite _ _ _ hmod hyval
  omega

private lemma odd_square_mod_two (u : ℤ) (hu : u % 2 = 1) : u ^ 2 % 2 = 1 := by
  rw [pow_two, Int.mul_emod, hu]
  decide

private lemma odd_y_descent {x y z : ℤ} (h : Minimal x y z)
    (hyodd : y % 2 = 1) (hzeven : z % 2 = 0) : False := by
  let A : ℤ := (x ^ 2 + y ^ 2) / 2
  let B : ℤ := (x ^ 2 - y ^ 2) / 2
  have hxodd := odd_x_of_odd_y h hyodd
  have hx2odd := odd_square_mod_two x hxodd
  have hy2odd := odd_square_mod_two y hyodd
  have hAeq : 2 * A = x ^ 2 + y ^ 2 := by
    have hd : (2 : ℤ) ∣ x ^ 2 + y ^ 2 := by
      apply Int.dvd_of_emod_eq_zero
      omega
    exact Int.mul_ediv_cancel' hd
  have hBeq : 2 * B = x ^ 2 - y ^ 2 := by
    have hd : (2 : ℤ) ∣ x ^ 2 - y ^ 2 := by
      apply Int.dvd_of_emod_eq_zero
      omega
    exact Int.mul_ediv_cancel' hd
  have hAB : A * B = (z / 2) ^ 2 := by
    have hzdiv : (2 : ℤ) ∣ z := Int.dvd_of_emod_eq_zero hzeven
    have hzdecomp : 2 * (z / 2) = z := Int.mul_ediv_cancel' hzdiv
    have hprod : 4 * (A * B) = x ^ 4 - y ^ 4 := by
      calc
        4 * (A * B) = (2 * A) * (2 * B) := by ring
        _ = (x ^ 2 + y ^ 2) * (x ^ 2 - y ^ 2) := by rw [hAeq, hBeq]
        _ = x ^ 4 - y ^ 4 := by ring
    have hsquare : 4 * (z / 2) ^ 2 = z ^ 2 := by
      calc
        4 * (z / 2) ^ 2 = (2 * (z / 2)) ^ 2 := by ring
        _ = z ^ 2 := by rw [hzdecomp]
    nlinarith [hprod, hsquare, h.1.2.2.2]
  have hApos : 0 < A := by nlinarith [sq_nonneg x, sq_pos_of_pos h.1.2.1]
  have hBpos : 0 < B := by
    have hzpos : 0 < z / 2 := by
      have hzdiv : (2 : ℤ) ∣ z := Int.dvd_of_emod_eq_zero hzeven
      have hzdecomp : 2 * (z / 2) = z := Int.mul_ediv_cancel' hzdiv
      have := h.1.2.2.1
      omega
    nlinarith [sq_pos_of_pos hzpos]
  have hcop : IsCoprime A B := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    by_contra hab
    obtain ⟨p, hp, hpA, hpB⟩ := Nat.Prime.not_coprime_iff_dvd.mp hab
    have hpA' : (p : ℤ) ∣ A := (Int.natCast_dvd).mpr hpA
    have hpB' : (p : ℤ) ∣ B := (Int.natCast_dvd).mpr hpB
    have hpx2 : (p : ℤ) ∣ x ^ 2 := by
      have hd := dvd_add hpA' hpB'
      have hs : A + B = x ^ 2 := by omega
      rwa [hs] at hd
    have hpy2 : (p : ℤ) ∣ y ^ 2 := by
      have hd := dvd_sub hpA' hpB'
      have hs : A - B = y ^ 2 := by omega
      rwa [hs] at hd
    have hpx : (p : ℤ) ∣ x := Int.Prime.dvd_pow' hp hpx2
    have hpy : (p : ℤ) ∣ y := Int.Prime.dvd_pow' hp hpy2
    have hg := Int.dvd_coe_gcd hpx hpy
    rw [Int.isCoprime_iff_gcd_eq_one.mp (coprime_of_minimal h)] at hg
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hg)
  obtain ⟨u, hu⟩ := Int.sq_of_gcd_eq_one
    (Int.isCoprime_iff_gcd_eq_one.mp hcop) hAB
  have hu2 : A = u ^ 2 := Or.resolve_right hu (by
    intro hh
    nlinarith [hApos, sq_nonneg u])
  have hBAsq : B * A = (z / 2) ^ 2 := by rw [mul_comm, hAB]
  obtain ⟨v, hv⟩ := Int.sq_of_gcd_eq_one
    (Int.isCoprime_iff_gcd_eq_one.mp hcop.symm) hBAsq
  have hv2 : B = v ^ 2 := Or.resolve_right hv (by
    intro hh
    nlinarith [hBpos, sq_nonneg v])
  let U := |u|
  let V := |v|
  have hUpos : 0 < U := by
    have : 0 < u ^ 2 := by rw [← hu2]; exact hApos
    exact abs_pos.mpr (by intro hu0; simp [hu0] at this)
  have hVpos : 0 < V := by
    have : 0 < v ^ 2 := by rw [← hv2]; exact hBpos
    exact abs_pos.mpr (by intro hv0; simp [hv0] at this)
  have hU2 : U ^ 2 = A := by simpa [U] using hu2.symm
  have hV2 : V ^ 2 = B := by simpa [V] using hv2.symm
  have hsum : A + B = x ^ 2 := by omega
  have hdiff : A - B = y ^ 2 := by omega
  have hnew : FermatDiff U V (x * y) := by
    refine ⟨hUpos, hVpos, mul_pos h.1.1 h.1.2.1, ?_⟩
    calc
      U ^ 4 - V ^ 4 = A ^ 2 - B ^ 2 := by
        rw [show U ^ 4 = (U ^ 2) ^ 2 by ring,
          show V ^ 4 = (V ^ 2) ^ 2 by ring, hU2, hV2]
      _ = (A + B) * (A - B) := by ring
      _ = (x * y) ^ 2 := by rw [hsum, hdiff]; ring
  have hlt : U < x := by
    have hb0 : 0 < B := hBpos
    have hxpos : 0 < x := h.1.1
    nlinarith [hU2, hsum]
  have hmin := h.2 U V (x * y) hnew
  have hxmin : 0 < x := h.1.1
  have hUcast : (Int.natAbs U : ℤ) = U := Int.natAbs_of_nonneg hUpos.le
  have hxcast : (Int.natAbs x : ℤ) = x := Int.natAbs_of_nonneg hxmin.le
  have hmin' : x ≤ U := by
    have hnat : (Int.natAbs x : ℤ) ≤ (Int.natAbs U : ℤ) := by exact_mod_cast hmin
    simpa [hxcast, hUcast] using hnat
  omega

private lemma coprime_z_y {x y z : ℤ} (h : Minimal x y z) : IsCoprime z y := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  by_contra hzy
  obtain ⟨p, hp, hpz, hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hzy
  have hpz' : (p : ℤ) ∣ z := (Int.natCast_dvd).mpr hpz
  have hpy' : (p : ℤ) ∣ y := (Int.natCast_dvd).mpr hpy
  have hpx4 : (p : ℤ) ∣ x ^ 4 := by
    have hsum : x ^ 4 = z ^ 2 + y ^ 4 := by linear_combination h.1.2.2.2
    rw [hsum]
    exact dvd_add (dvd_pow hpz' (by decide)) (dvd_pow hpy' (by decide))
  have hpx : (p : ℤ) ∣ x := Int.Prime.dvd_pow' hp hpx4
  have hg := Int.dvd_coe_gcd hpx hpy'
  rw [Int.isCoprime_iff_gcd_eq_one.mp (coprime_of_minimal h)] at hg
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hg)

private lemma even_y_first_classification {x y z : ℤ} (h : Minimal x y z)
    (hz : z % 2 = 1) :
    ∃ m n : ℤ, z = m ^ 2 - n ^ 2 ∧ y ^ 2 = 2 * m * n ∧
      x ^ 2 = m ^ 2 + n ^ 2 ∧ Int.gcd m n = 1 ∧
      (m % 2 = 0 ∧ n % 2 = 1 ∨ m % 2 = 1 ∧ n % 2 = 0) ∧
      0 < m ∧ 0 < n := by
  have ht : PythagoreanTriple z (y ^ 2) (x ^ 2) := by
    delta PythagoreanTriple
    nlinarith [h.1.2.2.2]
  have hcop : Int.gcd z (y ^ 2) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp (coprime_z_y h).pow_right
  obtain ⟨m, n, hzmn, hymn, hxmn, hmn, hpar, hmnonneg⟩ :=
    ht.coprime_classification' hcop hz (sq_pos_of_pos h.1.1)
  have hmpos : 0 < m := by
    have := h.1.2.2.1
    nlinarith [hzmn, sq_nonneg n]
  have hnpos : 0 < n := by
    have := h.1.2.1
    nlinarith [hymn, hmpos]
  exact ⟨m, n, hzmn, hymn, hxmn, hmn, hpar, hmpos, hnpos⟩

private lemma coprime_diff_square_mul {r s : ℤ} (hcop : IsCoprime r s) :
    IsCoprime (r ^ 2 - s ^ 2) (r * s) := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  by_contra hbad
  obtain ⟨p, hp, hpP, hprs⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have hpP' : (p : ℤ) ∣ r ^ 2 - s ^ 2 := (Int.natCast_dvd).mpr hpP
  have hprs' : (p : ℤ) ∣ r * s := (Int.natCast_dvd).mpr hprs
  rcases Int.Prime.dvd_mul' hp hprs' with hpr | hps
  · have hps2 : (p : ℤ) ∣ s ^ 2 := by
      have hd := dvd_sub (dvd_pow hpr (by decide : (2 : ℕ) ≠ 0)) hpP'
      convert hd using 1; ring
    have hps := Int.Prime.dvd_pow' hp hps2
    have hg := Int.dvd_coe_gcd hpr hps
    rw [Int.isCoprime_iff_gcd_eq_one.mp hcop] at hg
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hg)
  · have hpr2 : (p : ℤ) ∣ r ^ 2 := by
      have hd := dvd_add hpP' (dvd_pow hps (by decide : (2 : ℕ) ≠ 0))
      convert hd using 1; ring
    have hpr := Int.Prime.dvd_pow' hp hpr2
    have hg := Int.dvd_coe_gcd hpr hps
    rw [Int.isCoprime_iff_gcd_eq_one.mp hcop] at hg
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hg)

private lemma even_y_core {x y z P Q : ℤ} (h : Minimal x y z)
    (hP : 0 < P) (hQ : 0 < Q)
    (hPodd : P % 2 = 1) (hcop : Int.gcd P Q = 1)
    (hx : x ^ 2 = P ^ 2 + Q ^ 2) (hy : y ^ 2 = 2 * P * Q)
    (hyEven : y % 2 = 0) : False := by
  have ht : PythagoreanTriple P Q x := by
    delta PythagoreanTriple
    nlinarith [hx]
  obtain ⟨r, s, hPform, hQform, hxform, hrs, hpar, hrnonneg⟩ :=
    ht.coprime_classification' hcop hPodd h.1.1
  have hrpos : 0 < r := by nlinarith [hxform, h.1.1]
  have hspos : 0 < s := by nlinarith [hQform, hQ]
  have hPcop : Int.gcd P (r * s) = 1 := by
    rw [hPform]
    exact Int.isCoprime_iff_gcd_eq_one.mp
      (coprime_diff_square_mul (Int.isCoprime_iff_gcd_eq_one.mpr hrs))
  have hydiv : (2 : ℤ) ∣ y := Int.dvd_of_emod_eq_zero hyEven
  have hydecomp : 2 * (y / 2) = y := Int.mul_ediv_cancel' hydiv
  have hsquare : (y / 2) ^ 2 = P * (r * s) := by
    have hh : 4 * (P * (r * s)) = y ^ 2 := by
      rw [hy, hQform]
      ring
    have hsquare2 : 4 * (y / 2) ^ 2 = y ^ 2 := by
      calc
        4 * (y / 2) ^ 2 = (2 * (y / 2)) ^ 2 := by ring
        _ = y ^ 2 := by rw [hydecomp]
    nlinarith [hsquare2, hh]
  obtain ⟨u, hu⟩ := Int.sq_of_gcd_eq_one hPcop hsquare.symm
  have hu2 : P = u ^ 2 := Or.resolve_right hu (by
    intro hh
    nlinarith [sq_nonneg u])
  have hsquare' : (y / 2) ^ 2 = (r * s) * P := by rw [mul_comm, hsquare]
  obtain ⟨d, hd⟩ := Int.sq_of_gcd_eq_one
    (by rw [Int.gcd_comm]; exact hPcop) hsquare'.symm
  have hd2 : r * s = d ^ 2 := Or.resolve_right hd (by
    intro hh
    nlinarith [mul_pos hrpos hspos, sq_nonneg d])
  obtain ⟨v, hv⟩ := Int.sq_of_gcd_eq_one hrs hd2
  have hv2 : r = v ^ 2 := Or.resolve_right hv (by
    intro hh
    nlinarith [hrpos, sq_nonneg v])
  have hd2' : s * r = d ^ 2 := by rw [mul_comm, hd2]
  obtain ⟨w, hw⟩ := Int.sq_of_gcd_eq_one
    (by rw [Int.gcd_comm]; exact hrs) hd2'
  have hw2 : s = w ^ 2 := Or.resolve_right hw (by
    intro hh
    nlinarith [hspos, sq_nonneg w])
  let U := |u|
  let V := |v|
  let W := |w|
  have hUpos : 0 < U := by
    apply abs_pos.mpr
    intro heq
    simp [heq] at hu2
    omega
  have hVpos : 0 < V := by
    apply abs_pos.mpr
    intro heq
    simp [heq] at hv2
    omega
  have hWpos : 0 < W := by
    apply abs_pos.mpr
    intro heq
    simp [heq] at hw2
    omega
  have hU2 : U ^ 2 = P := by simpa [U] using hu2.symm
  have hV2 : V ^ 2 = r := by simpa [V] using hv2.symm
  have hW2 : W ^ 2 = s := by simpa [W] using hw2.symm
  have hnew : FermatDiff V W U := by
    refine ⟨hVpos, hWpos, hUpos, ?_⟩
    rw [show V ^ 4 = (V ^ 2) ^ 2 by ring,
      show W ^ 4 = (W ^ 2) ^ 2 by ring,
      hV2, hW2, hU2, hPform]
  have hlt : V < x := by
    have hVr : V ≤ r := by
      rw [← hV2]
      exact Int.le_self_sq V
    have hrx : r < x := by
      rw [hxform]
      have hs2 : 0 < s ^ 2 := sq_pos_of_pos hspos
      have hrle : r ≤ r ^ 2 := Int.le_self_sq r
      omega
    exact lt_of_le_of_lt hVr hrx
  have hmin := h.2 V W U hnew
  have hVcast : (Int.natAbs V : ℤ) = V := Int.natAbs_of_nonneg hVpos.le
  have hxcast : (Int.natAbs x : ℤ) = x := Int.natAbs_of_nonneg h.1.1.le
  have hmin' : x ≤ V := by
    have hh : (Int.natAbs x : ℤ) ≤ (Int.natAbs V : ℤ) := by exact_mod_cast hmin
    simpa [hxcast, hVcast] using hh
  omega

private lemma even_y_descent {x y z : ℤ} (h : Minimal x y z)
    (hy : y % 2 = 0) (hz : z % 2 = 1) : False := by
  obtain ⟨m, n, hzmn, hymn, hxmn, hmn, hpar, hmpos, hnpos⟩ :=
    even_y_first_classification h hz
  rcases hpar with ⟨hm0, hn1⟩ | ⟨hm1, hn0⟩
  · apply even_y_core h hnpos hmpos hn1 (by rwa [Int.gcd_comm])
      (by rw [hxmn]; ring) (by rw [hymn]; ring) hy
  · exact even_y_core h hmpos hnpos hm1 hmn hxmn hymn hy

theorem statement :
    ¬ ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 4 - y ^ 4 = z ^ 2 := by
  rintro ⟨x, y, z, hx, hy, hz, heq⟩
  obtain ⟨x₀, y₀, z₀, hmin⟩ := exists_minimal
    (show FermatDiff x y z from ⟨hx, hy, hz, heq⟩)
  rcases parity_cases hmin with ⟨hyEven, hzOdd⟩ | ⟨hyOdd, hzEven⟩
  · exact even_y_descent hmin hyEven hzOdd
  · exact odd_y_descent hmin hyOdd hzEven

end ENT_11_ex9
end JonesJones_Ex_11_9
