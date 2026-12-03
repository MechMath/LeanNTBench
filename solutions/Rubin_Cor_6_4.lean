/- @problem
id:          NT-0386
book:        Rubin
source:      Rubin, Euler Systems, Ch. I-II, Cor.6.4
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Rubin_Cor_6_4.lean
status:      staging
targets:     cor_6_4
interface:   conditional
issue:       https://github.com/EonMath/LeanNTBench/issues/7
reviewed_by:
defects:
-/
import Mathlib

set_option autoImplicit false

namespace Rubin.EulerSystemsBenchmark

open scoped Classical

section Rubin_6_4

/-- Interface for Rubin, *Euler Systems*, Ch I, Corollary 6.4. The arithmetic objects
(the strict Selmer group `S_{Σ_p}(K,W*)`, the full Selmer group `S(K,W*)`, the χ-parts
`(O_L^× ⊗ Q_p/Z_p)^χ` and `A_L^χ`, the semilocal group at `p`, the `p`-adic completion of
`O_L^×`, and `(L ⊗ Q_p)^×`) are absent from Mathlib, so they enter as abstract abelian
groups, and this structure axiomatizes the standard facts the corollary rests on:

* `strictToFull`, `strictToFull_injective` — the strict Selmer group `S_{Σ_p}(K,W*)`
  (the outer parameter `SKWstar`) is a subgroup of the full Selmer group
  `SelmerFull = S(K,W*)` (imposing the strict condition at `Σ_p` only shrinks the group);
* `unitToSelmer`, `selmerToClass`, `unitToSelmer_injective`, `exact_unit_class`,
  `selmerToClass_surjective` — the Proposition 6.3(ii) identification: the exact sequence
  `0 → (O_L^× ⊗ Q_p/Z_p)^χ → S(K,W*) → A_L^χ → 0` (with `Uqz = (O_L^× ⊗ Q_p/Z_p)^χ` and
  `ALchi = A_L^χ`), stated at the proposition's own level, for the full Selmer group;
* `classGroup_finite` — finiteness of (the χ-part of) the ideal class group of `L`;
* `locp` — the natural localization-at-`p` map `(O_L^× ⊗ Q_p/Z_p)^χ → ((L⊗Q_p)^× ⊗ Q_p/Z_p)`
  (with `LQpqz` the divisible-level semilocal group at `p`);
* `strict_units_locally_trivial` — the strictness condition at `Σ_p`: a unit class whose
  image in `S(K,W*)` lies in the strict subgroup is locally trivial at `p`;
* `leopoldt_kernel_finite` — the standard divisible-level reformulation of Leopoldt's
  conjecture: if the `p`-adic completion of `O_L^×` injects into `(L ⊗ Q_p)^×` (i.e. `leop`
  is injective) then the kernel of `locp` is finite (for the finitely generated unit group,
  injectivity of the `ℤ_p`-completed map leaves at most a finite kernel after `⊗ Q_p/Z_p`).

None of the fields asserts finiteness of `SKWstar` itself: the conclusion of `cor_6_4`
follows only by composing the fields (the kernel of `S_{Σ_p}(K,W*) → A_L^χ` embeds into the
kernel of `locp`, which Leopoldt makes finite, and the image lies in the finite `A_L^χ`). -/
structure Cor64Setup
    (SKWstar : Type*) [AddCommGroup SKWstar]
    {ULcomp LQp : Type*} [AddCommGroup ULcomp] [AddCommGroup LQp]
    (leop : ULcomp →+ LQp) where
  /-- The full Selmer group `S(K,W*) = S_∅(K,W*)` of Proposition 6.3(ii). -/
  SelmerFull : Type*
  [selmerFull_addCommGroup : AddCommGroup SelmerFull]
  /-- The χ-isotypic component `(O_L^× ⊗ Q_p/Z_p)^χ` of the global units at divisible level. -/
  Uqz : Type*
  [uqz_addCommGroup : AddCommGroup Uqz]
  /-- The χ-isotypic component `A_L^χ` of the `p`-part of the ideal class group of `L`. -/
  ALchi : Type*
  [alchi_addCommGroup : AddCommGroup ALchi]
  /-- The divisible-level semilocal group `((L ⊗ Q_p)^× ⊗ Q_p/Z_p)` at the primes above `p`. -/
  LQpqz : Type*
  [lqpqz_addCommGroup : AddCommGroup LQpqz]
  /-- The inclusion of the strict Selmer group `S_{Σ_p}(K,W*)` into `S(K,W*)`. -/
  strictToFull : SKWstar →+ SelmerFull
  strictToFull_injective : Function.Injective strictToFull
  /-- Proposition 6.3(ii): the unit classes inject into the full Selmer group. -/
  unitToSelmer : Uqz →+ SelmerFull
  /-- Proposition 6.3(ii): the projection of the full Selmer group onto `A_L^χ`. -/
  selmerToClass : SelmerFull →+ ALchi
  unitToSelmer_injective : Function.Injective unitToSelmer
  /-- Proposition 6.3(ii): exactness of
  `0 → (O_L^× ⊗ Q_p/Z_p)^χ → S(K,W*) → A_L^χ → 0` in the middle. -/
  exact_unit_class : Function.Exact unitToSelmer selmerToClass
  selmerToClass_surjective : Function.Surjective selmerToClass
  /-- Finiteness of the ideal class group of `L` (hence of `A_L^χ`). -/
  classGroup_finite : Finite ALchi
  /-- The natural localization map at `p` on divisible-level unit classes, induced by
  `O_L^× → (L ⊗ Q_p)^×`. -/
  locp : Uqz →+ LQpqz
  /-- Strictness at `Σ_p`: a unit class landing in the strict Selmer subgroup is locally
  trivial at `p`. -/
  strict_units_locally_trivial :
    ∀ u : Uqz, (∃ s : SKWstar, strictToFull s = unitToSelmer u) → locp u = 0
  /-- Divisible-level consequence of Leopoldt's conjecture for `L`: if the `p`-adic
  completion of `O_L^×` injects into `(L ⊗ Q_p)^×`, then the kernel of the localization
  map on `(O_L^× ⊗ Q_p/Z_p)^χ` is finite. -/
  leopoldt_kernel_finite :
    Function.Injective leop → Finite (AddMonoidHom.ker locp)

/-- Conditional formalization: the Selmer group `S_{Σ_p}(K,W*)`, the `p`-adic completion of
`O_L^×`, and `(L ⊗ Q_p)^×` are absent from Mathlib, so they enter as abstract abelian groups
and the hypothesis `hsetup : Cor64Setup SKWstar leop` supplies the standard facts the
corollary rests on: the inclusion `S_{Σ_p}(K,W*) ⊆ S(K,W*)`, the Proposition 6.3(ii) exact
sequence `0 → (O_L^× ⊗ Q_p/Z_p)^χ → S(K,W*) → A_L^χ → 0`, finiteness of the ideal class
group, the localization map at `p` with the strictness condition, and the divisible-level
consequence of Leopoldt's conjecture (see the docstring of `Cor64Setup`).

[cor:6.4] *If Leopoldt's conjecture holds for `L` then `S_{Σ_p}(K,W*)` is finite.*

Leopoldt's conjecture for `L` is the assertion that the `p`-adic completion of `O_L^×` injects
into `(L ⊗ Q_p)^×`, i.e. that `leop` is injective. -/
theorem cor_6_4
    {SKWstar : Type*} [AddCommGroup SKWstar]
    {ULcomp LQp : Type*} [AddCommGroup ULcomp] [AddCommGroup LQp]
    (leop : ULcomp →+ LQp)
    (hsetup : Cor64Setup SKWstar leop) :
    Function.Injective leop → Finite SKWstar := by
  letI : AddCommGroup hsetup.SelmerFull := hsetup.selmerFull_addCommGroup
  letI : AddCommGroup hsetup.Uqz := hsetup.uqz_addCommGroup
  letI : AddCommGroup hsetup.ALchi := hsetup.alchi_addCommGroup
  letI : AddCommGroup hsetup.LQpqz := hsetup.lqpqz_addCommGroup
  intro hleop
  letI : Finite (AddMonoidHom.ker hsetup.locp) := hsetup.leopoldt_kernel_finite hleop
  let f : SKWstar →+ hsetup.ALchi := hsetup.selmerToClass.comp hsetup.strictToFull
  letI : Finite hsetup.ALchi := hsetup.classGroup_finite
  have hker : Finite f.ker := by
    apply Finite.of_injective
      (fun x : f.ker =>
        let hu := Classical.choose ((hsetup.exact_unit_class (hsetup.strictToFull x.1)).mp x.2)
        (⟨hu, hsetup.strict_units_locally_trivial hu ⟨x.1, (Classical.choose_spec
          ((hsetup.exact_unit_class (hsetup.strictToFull x.1)).mp x.2)).symm⟩⟩ :
          AddMonoidHom.ker hsetup.locp))
    intro x y hxy
    apply Subtype.ext
    apply hsetup.strictToFull_injective
    have hx := Classical.choose_spec
      ((hsetup.exact_unit_class (hsetup.strictToFull x.1)).mp x.2)
    have hy := Classical.choose_spec
      ((hsetup.exact_unit_class (hsetup.strictToFull y.1)).mp y.2)
    have huv : Classical.choose
        ((hsetup.exact_unit_class (hsetup.strictToFull x.1)).mp x.2) =
        Classical.choose ((hsetup.exact_unit_class (hsetup.strictToFull y.1)).mp y.2) :=
      congrArg Subtype.val hxy
    calc
      hsetup.strictToFull x.1 = hsetup.unitToSelmer
          (Classical.choose ((hsetup.exact_unit_class (hsetup.strictToFull x.1)).mp x.2)) := hx.symm
      _ = hsetup.unitToSelmer
          (Classical.choose ((hsetup.exact_unit_class (hsetup.strictToFull y.1)).mp y.2)) := congrArg hsetup.unitToSelmer huv
      _ = hsetup.strictToFull y.1 := hy
  have hrange : Finite f.range :=
    Finite.of_injective (fun x : f.range => x.1) Subtype.val_injective
  exact (AddMonoidHom.finite_iff_finite_ker_range f).2 ⟨hker, hrange⟩

end Rubin_6_4

end Rubin.EulerSystemsBenchmark
