/- @problem
id:          NT-0359
book:        Neukirch_VI
source:      Neukirch, Algebraic Number Theory, Ch. VI, 3.Ex1
difficulty:  hard
origin:      NTbenchmark@21f1a31:hard/Neukirch_ANT_VI_3_Ex1.lean
status:      in-review
targets:     exercise_3_1
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/368
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace Neukirch_ANT_VI_3_Ex1


open scoped Classical
open NumberField

namespace Neukirch.Chapter6.Exercises

noncomputable section
open IsDedekindDomain
open scoped Pointwise
set_option maxHeartbeats 1000000

private theorem finite_inertia_bad
    (R G : Type*) [CommRing R] [IsDomain R] [IsDedekindDomain R]
    [Group G] [Finite G] [MulSemiringAction G R]
    (hfaith : ∀ g : G, g ≠ 1 → ∃ x : R, g • x ≠ x) :
    {v : HeightOneSpectrum R | v.asIdeal.inertia G ≠ ⊥}.Finite := by
  classical
  have hb (g : {g : G // g ≠ 1}) :
      {v : HeightOneSpectrum R | g.val ∈ v.asIdeal.inertia G}.Finite := by
    obtain ⟨x, hx⟩ := hfaith g.val g.property
    have hn : Ideal.span ({g.val • x - x} : Set R) ≠ 0 := by
      simpa only [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot, sub_eq_zero] using hx
    apply (Ideal.finite_factors hn).subset
    intro v hv
    change v.asIdeal ∣ Ideal.span {g.val • x - x}
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hv x
  apply (Set.finite_iUnion hb).subset
  intro v hv
  obtain ⟨g, hgne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hv
  exact Set.mem_iUnion.mpr ⟨⟨g.val, fun hh => hgne (Subtype.ext hh)⟩, g.property⟩

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
omit [NumberField K] in
private theorem integral_action_faithful (g : L ≃ₐ[K] L) (hg : g ≠ 1) :
    ∃ x : 𝓞 L, g • x ≠ x := by
  by_contra h
  push Not at h
  apply hg
  have he : g.toRingHom = (1 : L ≃ₐ[K] L).toRingHom :=
    IsFractionRing.ringHom_ext (A := 𝓞 L) (fun x => congrArg (fun z : 𝓞 L => (z : L)) (h x))
  exact AlgEquiv.ext (fun x => RingHom.congr_fun he x)

private instance : SMulCommClass (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) where
  smul_comm g a x := by
    apply Subtype.ext
    change g ((algebraMap K L (a : K)) * (x : L)) =
      algebraMap K L (a : K) * g (x : L)
    rw [map_mul, g.commutes]

private theorem cyclic_stabilizer (w : HeightOneSpectrum (𝓞 L))
    (hi : w.asIdeal.inertia (L ≃ₐ[K] L) = ⊥) :
    IsCyclic (MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal) := by
  let v := w.under (𝓞 K)
  letI : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  letI : Field (𝓞 L ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let f := Ideal.Quotient.stabilizerHom w.asIdeal v.asIdeal (L ≃ₐ[K] L)
  apply isCyclic_of_injective f
  apply (MonoidHom.ker_eq_bot_iff f).mp
  rw [Ideal.Quotient.ker_stabilizerHom, hi]
  simp

omit [NumberField K] [NumberField L] in
private theorem unique_prime_stabilizer_top
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal]
    (hu : {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.LiesOver v.asIdeal}.Subsingleton) :
    MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal = ⊤ := by
  apply top_unique
  intro g _
  change g • w.asIdeal = w.asIdeal
  let z : HeightOneSpectrum (𝓞 L) :=
    ⟨g • w.asIdeal, inferInstance, by
      intro h
      have hh := congrArg (fun I : Ideal (𝓞 L) => g⁻¹ • I) h
      exact w.ne_bot (by simpa using hh)⟩
  have hzw : z = w := hu (by change (g • w.asIdeal).LiesOver v.asIdeal; infer_instance) (by change w.asIdeal.LiesOver v.asIdeal; infer_instance)
  exact congrArg HeightOneSpectrum.asIdeal hzw

private theorem noncyclic_unique_prime_bad (hncyc : ¬ IsCyclic (L ≃ₐ[K] L))
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal]
    (hu : {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.LiesOver v.asIdeal}.Subsingleton) :
    w.asIdeal.inertia (L ≃ₐ[K] L) ≠ ⊥ := by
  intro hi
  have hc := cyclic_stabilizer K L w hi
  rw [unique_prime_stabilizer_top K L v w hu] at hc
  letI := hc
  exact hncyc (isCyclic_of_surjective (Subgroup.topEquiv.toMonoidHom)
    Subgroup.topEquiv.surjective)

private theorem finite_nonsplit (hncyc : ¬ IsCyclic (L ≃ₐ[K] L)) :
    {v : HeightOneSpectrum (𝓞 K) |
      {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.LiesOver v.asIdeal}.Subsingleton}.Finite := by
  have hf := finite_inertia_bad (𝓞 L) (L ≃ₐ[K] L) (integral_action_faithful K L)
  apply (hf.image (fun w => w.under (𝓞 K))).subset
  intro v hv
  obtain ⟨P, hP, hPv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  letI := hP
  letI := hPv
  let w : HeightOneSpectrum (𝓞 L) :=
    ⟨P, hP.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  refine ⟨w, noncyclic_unique_prime_bad K L hncyc v w hv, ?_⟩
  apply HeightOneSpectrum.ext
  exact (Ideal.LiesOver.over (P := P) (p := v.asIdeal)).symm

/-- §3 Exercise 1: If the Galois extension `L|K` is **not cyclic**, then there are
only finitely many primes of `K` which **do not split** (do not decompose) in `L`.

"`v` does not split in `L`" means `v` stays essentially prime: there is a single
prime `𝔓` of `L` above it (`g(v) = 1`).  For an unramified `v` this forces the
decomposition group `⟨φ_𝔓⟩` to be all of `G(L|K)`, i.e. `G(L|K)` cyclic; hence
when `G(L|K)` is noncyclic the non-split primes are all ramified, so finite.

We encode "`v` does not split" **non-vacuously** as: the set of height-one primes
`w` of `𝓞_L` lying over `v` (`w ∩ 𝓞_K = v`, i.e. `w.LiesOver v`) is a
subsingleton — at most one prime above `v`, which (as there is always at least
one) means exactly one.  This is tied to the genuine splitting of `v` in `L`; it
is *not* free data.  The claim: `G(L|K)` noncyclic ⟹ `{v | v non-split}` is
finite.  The hypothesis `hncyc` is load-bearing (for cyclic `G`, Chebotarev gives
infinitely many inert primes). -/
theorem exercise_3_1 (K L : Type*) [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] [IsGalois K L]
    (hncyc : ¬ IsCyclic (L ≃ₐ[K] L)) :
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
      {w : IsDedekindDomain.HeightOneSpectrum (𝓞 L) |
        w.asIdeal.LiesOver v.asIdeal}.Subsingleton}.Finite := by
  exact finite_nonsplit K L hncyc

end

end Neukirch.Chapter6.Exercises

end Neukirch_ANT_VI_3_Ex1
