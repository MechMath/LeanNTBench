/- @problem
id:          NT-0414
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, ST.2.ex2.1
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_ST_2_ex2_1.lean
status:      in-review
targets:     statement_a, statement_b, statement_b'
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/414
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_ST_2_ex2_1



/- ═══════════════ [P58] Ex 2.1(a,b,b′) — A_m = {P : mP = O}; #A = M^d and #A_m = m^d for all m ∣ M ⟹ A ≅ (ℤ/M)^d ═══════════════ -/

namespace ST_2_ex2_1

open AddSubgroup

set_option maxHeartbeats 1000000

private theorem cyclic_retraction (A : Type*) [AddCommGroup A] (M : ℕ) [NeZero M]
    (hkill : ∀ a : A, M • a = 0) (x : A) (hx : addOrderOf x = M) :
    ∃ (j : ZMod M →+ A) (r : A →+ ZMod M), ∀ z, r (j z) = z := by
  classical
  let H := zmultiples x
  have hc : Nat.card H = M := (Nat.card_zmultiples x).trans hx
  let e : ZMod M ≃+ H := hc ▸ zmodAddCyclicAddEquiv (inferInstance : IsAddCyclic H)
  let j : ZMod M →+ A := H.subtype.comp e.toAddMonoidHom
  let f : H →+ UnitAddCircle := ZMod.toAddCircle.comp e.symm.toAddMonoidHom
  obtain ⟨g, hg⟩ := (Module.Baer.of_divisible UnitAddCircle).extension_property_addMonoidHom
    H.subtype Subtype.val_injective f
  have hi (a : A) : ∃ z : ZMod M, ZMod.toAddCircle z = g a := by
    have hz : M • g a = 0 := by rw [← map_nsmul, hkill, map_zero]
    obtain ⟨m, hm, he⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos M)).mp hz
    exact ⟨m, by simpa [ZMod.toAddCircle_natCast] using he⟩
  let r : A →+ ZMod M :=
    { toFun := fun a => (hi a).choose
      map_zero' := by
        apply ZMod.toAddCircle_injective M
        rw [(hi 0).choose_spec, map_zero, map_zero]
      map_add' := fun a b => by
        apply ZMod.toAddCircle_injective M
        rw [(hi (a+b)).choose_spec, map_add, map_add,
          (hi a).choose_spec, (hi b).choose_spec] }
  refine ⟨j, r, fun z => ?_⟩
  apply ZMod.toAddCircle_injective M
  change ZMod.toAddCircle ((hi (j z)).choose) = _
  rw [(hi (j z)).choose_spec]
  have he := congrArg (fun k : H →+ UnitAddCircle => k (e z)) hg
  simpa [j, f] using he

private noncomputable def splitRetraction {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (j : B →+ A) (r : A →+ B) (hr : ∀ b, r (j b) = b) : A ≃+ r.ker × B where
  toFun a := (⟨a - j (r a), by simp [AddMonoidHom.mem_ker, hr]⟩, r a)
  invFun b := b.1.val + j b.2
  left_inv a := by simp
  right_inv b := by
    rcases b with ⟨a,b⟩
    have ha : r a = 0 := a.property
    apply Prod.ext
    · apply Subtype.ext
      simp [ha,hr]
    · simp [ha,hr]
  map_add' a b := by
    apply Prod.ext
    · apply Subtype.ext
      change a + b - j (r (a + b)) = (a - j (r a)) + (b - j (r b))
      simp only [map_add]
      abel
    · exact map_add r a b

private def torsionEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (m : ℕ) : {a : A // m • a = 0} ≃ {b : B // m • b = 0} where
  toFun a := ⟨e a, by rw [← map_nsmul, a.property, map_zero]⟩
  invFun b := ⟨e.symm b, by rw [← map_nsmul, b.property, map_zero]⟩
  left_inv a := by ext; simp
  right_inv b := by ext; simp

private def torsionProd (A B : Type*) [AddCommGroup A] [AddCommGroup B]
    (m : ℕ) : {a : A × B // m • a = 0} ≃
      {a : A // m • a = 0} × {b : B // m • b = 0} where
  toFun a := (⟨a.val.1, congrArg Prod.fst a.property⟩,
    ⟨a.val.2, congrArg Prod.snd a.property⟩)
  invFun a := ⟨(a.1.val,a.2.val), Prod.ext a.1.property a.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem cyclic_torsion_card (M m : ℕ) [NeZero M] (hm : m ∣ M) :
    Nat.card {z : ZMod M // m • z = 0} = m := by
  change Nat.card (nsmulAddMonoidHom m : ZMod M →+ ZMod M).ker = m
  rw [IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_eq_fintype_card, ZMod.card,
    Nat.gcd_eq_right hm]

private theorem all_torsion (A : Type*) [AddCommGroup A] [Finite A] (m : ℕ)
    (hc : Nat.card {a : A // m • a = 0} = Nat.card A) : ∀ a : A, m • a = 0 := by
  have hs : Function.Bijective (Subtype.val : {a : A // m • a = 0} → A) :=
    (Nat.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective,hc⟩
  intro a
  obtain ⟨b,rfl⟩ := hs.2 a
  exact b.property

private theorem maximal_order (A : Type*) [AddCommGroup A] [Finite A] (M d : ℕ)
    (hd : 0 < d) (hA : Nat.card A = M ^ d)
    (hAm : ∀ m, m ∣ M → Nat.card {a : A // m • a = 0} = m ^ d) :
    (∀ a : A, M • a = 0) ∧ ∃ x : A, addOrderOf x = M := by
  have hkill := all_torsion A M ((hAm M (dvd_refl M)).trans hA.symm)
  have hdiv : AddMonoid.exponent A ∣ M :=
    AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr hkill
  have hekill : ∀ a : A, AddMonoid.exponent A • a = 0 :=
    AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp (dvd_refl _)
  have hc : Nat.card {a : A // AddMonoid.exponent A • a = 0} = Nat.card A := by
    simp only [hekill, Nat.card_subtype_true]
  have he : AddMonoid.exponent A = M :=
    Nat.pow_left_injective hd.ne' ((hAm _ hdiv).symm.trans (hc.trans hA))
  obtain ⟨x,hx⟩ := AddMonoid.exists_addOrderOf_eq_exponent
    (AddMonoid.exponent_ne_zero.mp AddMonoid.exponent_ne_zero_of_finite : AddMonoid.ExponentExists A)
  exact ⟨hkill,x,hx.trans he⟩

private noncomputable def piSucc (d M : ℕ) :
    (Fin d → ZMod M) × ZMod M ≃+ (Fin (d+1) → ZMod M) where
  toFun a := Fin.cons a.2 a.1
  invFun a := (fun i => a i.succ, a 0)
  left_inv a := by rfl
  right_inv a := by ext i; exact Fin.cases rfl (fun _ => rfl) i
  map_add' a b := by ext i; exact Fin.cases rfl (fun _ => rfl) i

private theorem classification (d : ℕ) (A : Type*) [AddCommGroup A] [Finite A]
    (M : ℕ) (hM : 0 < M) (hA : Nat.card A = M ^ d)
    (hAm : ∀ m, m ∣ M → Nat.card {a : A // m • a = 0} = m ^ d) :
    Nonempty (A ≃+ (Fin d → ZMod M)) := by
  classical
  letI : NeZero M := ⟨hM.ne'⟩
  induction d generalizing A with
  | zero =>
    have hc : Nat.card A = 1 := by simpa using hA
    haveI : Subsingleton A := (Nat.card_eq_one_iff_unique.mp hc).1
    exact ⟨{ toFun := fun _ => 0, invFun := fun _ => 0,
             left_inv := fun _ => Subsingleton.elim _ _,
             right_inv := fun _ => Subsingleton.elim _ _,
             map_add' := fun _ _ => by simp }⟩
  | succ d ih =>
    obtain ⟨hkill,x,hx⟩ := maximal_order A M (d+1) (by omega) hA hAm
    obtain ⟨j,r,hr⟩ := cyclic_retraction A M hkill x hx
    let e := splitRetraction j r hr
    have hb : Nat.card r.ker = M ^ d := by
      have hc := Nat.card_congr e.toEquiv
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ZMod M), ZMod.card,
        hA, pow_succ] at hc
      exact Nat.eq_of_mul_eq_mul_right hM hc.symm
    have hbm (m : ℕ) (hm : m ∣ M) :
        Nat.card {b : r.ker // m • b = 0} = m ^ d := by
      have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hm hM
      have hc := Nat.card_congr ((torsionEquiv e m).trans (torsionProd r.ker (ZMod M) m))
      rw [Nat.card_prod, cyclic_torsion_card M m hm, hAm m hm, pow_succ] at hc
      exact Nat.eq_of_mul_eq_mul_right hmpos hc.symm
    obtain ⟨eb⟩ := ih r.ker hb hbm
    exact ⟨e.trans ((eb.prodCongr (AddEquiv.refl (ZMod M))).trans (piSucc d M))⟩


/-- [P58] Ex 2.1(a): for an abelian group `A` and an integer `m ≥ 1`, the set
`A_m = {P ∈ A : mP = O}` of elements of order dividing `m` is a subgroup of `A`. -/
theorem statement_a (A : Type*) [AddCommGroup A] (m : ℕ) (hm : 1 ≤ m) :
    ∃ H : AddSubgroup A, ∀ P : A, P ∈ H ↔ m • P = 0 := by
  exact ⟨(nsmulAddMonoidHom m : A →+ A).ker, fun _ => Iff.rfl⟩

/-- [P58] Ex 2.1(b): suppose the abelian group `A` has order `M²` and that for
every integer `m` dividing `M` the subgroup `A_m` has order `m²`. Then `A` is the
direct product of two cyclic groups of order `M`.

FIDELITY: the source text says "of order m", an evident typo for `M` (the orders
must multiply to `#A = M²`). Finiteness of `A` ("`A` has order `M²`") is carried
by `[Finite A]` together with `Nat.card A = M ^ 2`. -/
theorem statement_b (A : Type*) [AddCommGroup A] [Finite A] (M : ℕ)
    (hA : Nat.card A = M ^ 2)
    (hAm : ∀ m : ℕ, m ∣ M → Nat.card {P : A // m • P = 0} = m ^ 2) :
    Nonempty (A ≃+ ZMod M × ZMod M) := by
  have hM : 0 < M := by
    by_contra! h
    have hz : M = 0 := Nat.eq_zero_of_le_zero h
    have := Nat.card_pos (α := A)
    simp [hz] at hA
    omega
  obtain ⟨e⟩ := classification 2 A M hM hA hAm
  exact ⟨e.trans (LinearEquiv.finTwoArrow (ZMod M) (ZMod M)).toAddEquiv⟩

/-- [P58] Ex 2.1(b′): more generally, for any integer `d ≥ 2`, if `A` has order
`M^d` and `A_m` has order `m^d` for every `m` dividing `M`, then `A` is the direct
product of `d` cyclic groups of order `M`. -/
theorem statement_b' (A : Type*) [AddCommGroup A] [Finite A] (d : ℕ) (hd : 2 ≤ d)
    (M : ℕ) (hA : Nat.card A = M ^ d)
    (hAm : ∀ m : ℕ, m ∣ M → Nat.card {P : A // m • P = 0} = m ^ d) :
    Nonempty (A ≃+ (Fin d → ZMod M)) := by
  have hM : 0 < M := by
    by_contra! h
    have hz : M = 0 := Nat.eq_zero_of_le_zero h
    have := Nat.card_pos (α := A)
    simp [hz, Nat.ne_of_gt (show 0 < d by omega)] at hA
    omega
  exact classification d A M hM hA hAm

end ST_2_ex2_1

end SilvermanTate_ST_2_ex2_1
