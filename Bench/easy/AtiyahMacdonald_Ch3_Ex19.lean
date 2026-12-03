/- @problem
id:          NT-0072
book:        AtiyahMacdonald
source:      Atiyah & Macdonald, Introduction to Commutative Algebra, Ex19
difficulty:  easy
origin:      NTbenchmark@21f1a31:easy/AtiyahMacdonald_Ch3_Ex19.lean
status:      in-review
targets:     statement_a, statement_b, statement_c, statement_d, statement_e, statement_f, statement_g, statement_h
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/81
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace AtiyahMacdonald_Ch3_Ex19




/- ═══════════════ [AM 3.19] the support of a module, (a)–(h) ═══════════════ -/

namespace AM_3_ex19

open PrimeSpectrum TensorProduct

/- The book defines `Supp(M) = {𝔭 prime : M_𝔭 ≠ 0}`; this is exactly Mathlib's
`Module.support A M = {𝔭 : Nontrivial (LocalizedModule 𝔭.asIdeal.primeCompl M)}`,
and `V(𝔞)` is `PrimeSpectrum.zeroLocus 𝔞`. -/

variable {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]

/-- **A&M Ch 3, Ex 19(a).** "`M ≠ 0 ⟺ Supp(M) ≠ ∅`." -/
theorem statement_a : Nontrivial M ↔ Module.support A M ≠ ∅ := by
  sorry

/-- **A&M Ch 3, Ex 19(b).** "`V(𝔞) = Supp(A/𝔞)`." -/
theorem statement_b (𝔞 : Ideal A) :
    zeroLocus (𝔞 : Set A) = Module.support A (A ⧸ 𝔞) := by
  sorry

/-- **A&M Ch 3, Ex 19(c).** "If `0 → M' → M → M'' → 0` is an exact sequence, then
`Supp(M) = Supp(M') ∪ Supp(M'')`." -/
theorem statement_c {M' M'' : Type*} [AddCommGroup M'] [Module A M']
    [AddCommGroup M''] [Module A M'']
    (f : M' →ₗ[A] M) (g : M →ₗ[A] M'')
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) :
    Module.support A M = Module.support A M' ∪ Module.support A M'' := by
  sorry

/-- **A&M Ch 3, Ex 19(d).** "If `M = Σ Mᵢ`, then `Supp(M) = ⋃ Supp(Mᵢ)`."
(`M` is the sum of a family of submodules `Mᵢ`.) -/
theorem statement_d {ι : Type*} (N : ι → Submodule A M) (hN : ⨆ i, N i = ⊤) :
    Module.support A M = ⋃ i, Module.support A (N i) := by
  sorry

/-- **A&M Ch 3, Ex 19(e).** "If `M` is finitely generated, then
`Supp(M) = V(Ann(M))` (and is therefore a closed subset of `Spec(A)`)." -/
theorem statement_e [Module.Finite A M] :
    Module.support A M = zeroLocus (Module.annihilator A M : Set A) ∧
      IsClosed (Module.support A M) := by
  sorry

/-- **A&M Ch 3, Ex 19(f).** "If `M`, `N` are finitely generated, then
`Supp(M ⊗_A N) = Supp(M) ∩ Supp(N)`." -/
theorem statement_f {N : Type*} [AddCommGroup N] [Module A N]
    [Module.Finite A M] [Module.Finite A N] :
    Module.support A (M ⊗[A] N) = Module.support A M ∩ Module.support A N := by
  sorry

/-- **A&M Ch 3, Ex 19(g).** "If `M` is finitely generated and `𝔞` is an ideal of `A`,
then `Supp(M/𝔞M) = V(𝔞 + Ann(M))`." -/
theorem statement_g [Module.Finite A M] (𝔞 : Ideal A) :
    Module.support A (M ⧸ (𝔞 • ⊤ : Submodule A M)) =
      zeroLocus ((𝔞 ⊔ Module.annihilator A M : Ideal A) : Set A) := by
  sorry

/-- **A&M Ch 3, Ex 19(h).** "If `f : A → B` is a ring homomorphism and `M` is a finitely
generated `A`-module, then `Supp(B ⊗_A M) = f*⁻¹(Supp(M))`."

The ring homomorphism `f` is encoded as an algebra structure `[Algebra A B]`
(`f = algebraMap A B`), and `f* : Spec(B) → Spec(A)` is `PrimeSpectrum.comap f`. -/
theorem statement_h {B : Type*} [CommRing B] [Algebra A B] [Module.Finite A M] :
    Module.support B (B ⊗[A] M) =
      PrimeSpectrum.comap (algebraMap A B) ⁻¹' Module.support A M := by
  sorry

end AM_3_ex19

end AtiyahMacdonald_Ch3_Ex19
