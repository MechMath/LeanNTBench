/- @problem
id:          NT-0290
book:        Neukirch_IV
source:      Neukirch, Algebraic Number Theory, Ch. IV, 7.Ex2
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/Neukirch_ANT_IV_7_Ex2.lean
status:      in-review
targets:     statement
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/300
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_IV_7_Ex2




namespace Sec7

namespace IV_7_ex2

variable {X : Type*} [AddCommGroup X]

/-- The subquotient `ker f / (im g ∩ ker f)` of exercise 1 (duplicated locally). -/
abbrev qModule (f g : X →+ X) : Type _ :=
  ↥f.ker ⧸ (g.range.addSubgroupOf f.ker)

/-- `q_{f,g}(X) = (ker f : im g)/(ker g : im f)` of exercise 1 (duplicated locally). -/
noncomputable def q (f g : X →+ X) : ℚ :=
  (Nat.card (qModule f g) : ℚ) / (Nat.card (qModule g f) : ℚ)

/-- `q_{f,g}(X)` is defined: both subquotients are finite (as in exercise 1). -/
def QDefined (f g : X →+ X) : Prop :=
  Finite (qModule f g) ∧ Finite (qModule g f)

/-- `q_{0,f}` is the quotient `q_{f,g}` of exercise 1 with first endomorphism `0`
and second endomorphism `f`: `q_{0,f}(X) = (ker 0 : im f)/(ker f : im 0)`, i.e.
`(X : fX) / #(ker f)`. (Note `0 ∘ f = f ∘ 0 = 0` holds automatically.) -/
noncomputable def q0 (f : X →+ X) : ℚ := q (0 : X →+ X) f

/-- `q_{0,f}(X)` is defined (both indices finite). -/
def Q0Defined (f : X →+ X) : Prop := QDefined (0 : X →+ X) f

private theorem card_cokernel (f : X →+ X) :
    Nat.card (qModule 0 f) = f.range.index := by
  change f.range.relIndex (0 : X →+ X).ker = _
  simp

private theorem card_kernel (f : X →+ X) :
    Nat.card (qModule f 0) = Nat.card f.ker := by
  change (0 : X →+ X).range.relIndex f.ker = _
  simp

private theorem q0_eq (f : X →+ X) :
    q0 f = (f.range.index : ℚ) / Nat.card f.ker := by
  simp only [q0, q, card_cokernel, card_kernel]

private theorem kernel_card_ne_zero (f : X →+ X) (hf : Q0Defined f) :
    Nat.card f.ker ≠ 0 := by
  haveI := hf.2
  rw [← card_kernel f]
  exact Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩

private theorem index_card_comp (f g : X →+ X) :
    (g.comp f).range.index * Nat.card g.ker * Nat.card f.ker =
      g.range.index * f.range.index * Nat.card (g.comp f).ker := by
  have hle : f.ker ≤ (g.comp f).ker := by
    intro x hx
    change g (f x) = 0
    rw [show f x = 0 from hx, map_zero]
  have hmap : ((g.comp f).ker).map f = f.range ⊓ g.ker := by
    change (g.ker.comap f).map f = _
    exact AddSubgroup.map_comap_eq _ _
  have hk := AddSubgroup.relIndex_mul_relIndex (⊥ : AddSubgroup X)
    f.ker (g.comp f).ker bot_le hle
  simp only [AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_ker, hmap] at hk
  have hg := AddSubgroup.relIndex_mul_relIndex (⊥ : AddSubgroup X)
    (f.range ⊓ g.ker) g.ker bot_le inf_le_right
  simp only [AddSubgroup.relIndex_bot_left, AddSubgroup.inf_relIndex_right] at hg
  have hf := AddSubgroup.relIndex_mul_index
    (show f.range ≤ f.range ⊔ g.ker from le_sup_left)
  simp only [AddSubgroup.relIndex_sup_left] at hf
  rw [AddMonoidHom.range_comp, AddSubgroup.index_map]
  rw [← hg, ← hf, ← hk]
  ring

/-- **IV.§7, Exercise 2** (p. 314). "Let `f, g` be two commuting endomorphisms
of an abelian group `A`. Show that `q_{0,gf}(A) = q_{0,g}(A) q_{0,f}(A)`,
provided all quotients are defined."

Here `gf` is the composite `g ∘ f` (which equals `f ∘ g` by commutativity). -/
theorem statement {A : Type*} [AddCommGroup A]
    (f g : A →+ A) (hcomm : f.comp g = g.comp f)
    (hgf : Q0Defined (g.comp f)) (hg : Q0Defined g) (hf : Q0Defined f) :
    q0 (g.comp f) = q0 g * q0 f := by
  rw [q0_eq, q0_eq, q0_eq]
  have hgf0 : (Nat.card (g.comp f).ker : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (kernel_card_ne_zero _ hgf)
  have hg0 : (Nat.card g.ker : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (kernel_card_ne_zero _ hg)
  have hf0 : (Nat.card f.ker : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (kernel_card_ne_zero _ hf)
  apply (div_eq_iff hgf0).2
  field_simp
  exact_mod_cast index_card_comp f g

end IV_7_ex2

end Sec7

end Neukirch_ANT_IV_7_Ex2
