/- @problem
id:          NT-0385
book:        Rubin
source:      Rubin, Euler Systems, Ch. I-II, Prop.6.3
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/Rubin_Prop_6_3.lean
status:      staging
targets:     prop_6_3
interface:   conditional
issue:       https://github.com/EonMath/LeanNTBench/issues/6
reviewed_by:
defects:
-/
import Mathlib

set_option autoImplicit false

namespace Rubin.EulerSystemsBenchmark

open scoped Classical

section Rubin_6_3

/-- Interface for Rubin, *Euler Systems*, Ch. I, Proposition 6.3, in the setting of §6.2:
`χ` is a character of `Δ = Gal(L/K)` of order prime to `p`, `T = O_χ` (so
`T* = O_{χ⁻¹ ε_cyc}` and `W* = T* ⊗ Q_p/Z_p`).  Intended readings of the carriers:

* `H1Wstar = H¹(K, W*)`;
* `Lchi    = (L^× ⊗ Q_p/Z_p)^χ`;
* `Uchi    = (O_L^× ⊗ Q_p/Z_p)^χ`;
* `SKWstar = S(K, W*)`, the Selmer group;
* `ALchi   = A_L^χ`, the `χ`-component of the `p`-part of the ideal class group of `L`.

Since `|Δ|` is prime to `p`, taking `χ`-isotypic components of `Z_p[Δ]`-modules is exact
(the idempotent `e_χ ∈ Z_p[Δ]` exists), so every field below is stated at the level of
`χ`-components.  Every structure map is a plain homomorphism `→+`; no bundled isomorphism
is assumed anywhere.  The fields are the unbundled exactness and vanishing facts that
Rubin's proof combines.  In the intended model:

* `p` is the fixed prime and `cardDelta = |Δ|`; `coprime_p_delta` records the §6.2
  running hypothesis that the order of `χ` — hence `|Δ|` — is prime to `p`;
* `H1L` is `H¹(L, W*)^Δ`, identified with the `χ`-component of `H¹(L, μ_{p^∞})` via
  `W*|_{G_L} ≅ μ_{p^∞} ⊗ O_{χ⁻¹}` and exactness of `e_χ`; `res` is restriction for the
  group extension `1 → G_L → G_K → Δ → 1`;
* `H1Delta = H¹(Δ, (W*)^{G_L})` and `H2Delta = H²(Δ, (W*)^{G_L})`; `inflation` and
  `transgression` are the outer maps of the five-term inflation–restriction
  (Hochschild–Serre) sequence
  `0 → H¹(Δ, (W*)^{G_L}) → H¹(K, W*) → H¹(L, W*)^Δ → H²(Δ, (W*)^{G_L})`;
  `inflation_res_exact` and `res_transgression_exact` are its exactness at the two
  middle terms, and `h1Delta_vanishes`, `h2Delta_vanishes` are the vanishing input
  `p ∤ |Δ| → H^i(Δ, M) = 0` for `i ≥ 1` and `M` `p`-primary;
* `kummer` is the direct-limit Kummer map `(L^× ⊗ Q_p/Z_p)^χ → H¹(L, μ_{p^∞})^χ`,
  `x ⊗ p⁻ⁿ ↦ [σ ↦ σ(x^{1/pⁿ})/x^{1/pⁿ}]`; `kummer_injective` is the left-exactness of
  Kummer theory: at each finite level the cohomology sequence of
  `0 → μ_{pⁿ} → L̄^× → L̄^× → 0` gives `ker δₙ = (L^×)^{pⁿ}`, so `δₙ` is injective on
  `L^×/(L^×)^{pⁿ}` and injectivity passes to the colimit `L^× ⊗ Q_p/Z_p`;
* `H1Lx` is the (`χ`-part of the) `p`-primary part of `H¹(L, L̄^×)`, `toH1Lx` is induced
  by `μ_{p^∞} ⊆ L̄^×`, `kummer_exact` is exactness of the Kummer sequence at
  `H¹(L, μ_{p^∞})`, and `hilbert90` is Hilbert's Theorem 90, `H¹(L, L̄^×) = 0` — the
  vanishing input which, with `kummer_exact`, makes the Kummer map surjective and hence
  makes the comparison map `φ` of `phi_spec` exist in the intended model;
* `phi_spec` pins `φ`: transporting a class through the Kummer map recovers its
  restriction (`kummer ∘ φ = res`); this determines `φ` uniquely because `kummer` is
  injective — it does not by itself make `φ` injective or surjective;
* `selmerIncl` is the inclusion `S(K, W*) ⊆ H¹(K, W*)` of the Selmer subgroup;
* `PQchi` is the `χ`-component of `P_L ⊗ Q_p/Z_p`, where `P_L ⊆ Div_L` is the group of
  principal divisors of `L`, and `prin` is induced by the divisor map `L^× ↠ P_L`
  (`prin_surjective` holds by right-exactness of `⊗ Q_p/Z_p`);
* `unitInc` is induced by the unit inclusion `O_L^× ↪ L^×`; `TorP` is
  `Tor₁(P_L, Q_p/Z_p)^χ` and `torConn` is the connecting map of the tensored unit
  sequence `Tor₁(P_L, Q_p/Z_p) → O_L^× ⊗ Q_p/Z_p → L^× ⊗ Q_p/Z_p → P_L ⊗ Q_p/Z_p → 0`;
  `tor_units_exact` is its exactness at `O_L^× ⊗ Q_p/Z_p`, `torP_vanishes` is the
  vanishing input `Tor₁(P_L, Q_p/Z_p) = 0` (`P_L ⊆ Div_L` is torsion-free), and
  `units_prin_exact` is its exactness at `L^× ⊗ Q_p/Z_p`;
* `torEmb` is the connecting embedding `A_L = Tor₁(Cl_L, Q_p/Z_p) ↪ P_L ⊗ Q_p/Z_p`
  arising from `0 → P_L → Div_L → Cl_L → 0` with `Div_L` free;
* `a_eq` pins `a` as the map induced by the unit inclusion (unit classes satisfy the
  Selmer condition), and `b_eq` pins `b` as the ideal-class map: if a Selmer class is
  `y ⊗ p⁻ⁿ` with `div y = pⁿ D`, then `b` sends it to `[D] ∈ A_L^χ`, whose `torEmb`-image
  is exactly `div(y) ⊗ p⁻ⁿ`;
* `selmer_spec` is the Kummer-theoretic computation of the Selmer condition: a class of
  `(L^× ⊗ Q_p/Z_p)^χ` whose principal-divisor image lies in the `Tor₁`-part
  (equivalently, whose image in `Div_L ⊗ Q_p/Z_p` vanishes) is everywhere unramified,
  hence comes from `S(K, W*)`.

No field states any conjunct of the conclusion of `prop_6_3` for the given maps `φ`,
`a`, `b`; each conjunct is recovered only by a diagram chase through several fields:
injectivity of `φ` from `phi_spec` + `inflation_res_exact` + `h1Delta_vanishes` (with
`coprime_p_delta`); surjectivity of `φ` from `h2Delta_vanishes` +
`res_transgression_exact` + `phi_spec` + `kummer_injective`; injectivity of `a` from
`a_eq` + `tor_units_exact` + `torP_vanishes`; exactness at `S(K, W*)` from `a_eq`,
`b_eq`, `units_prin_exact`, `torEmb_injective` and the injectivity of `φ` and
`selmerIncl`; surjectivity of `b` from `prin_surjective` + `selmer_spec` + `b_eq` +
`torEmb_injective`. -/
structure Prop63Setup
    {H1Wstar Lchi Uchi SKWstar ALchi : Type*}
    [AddCommGroup H1Wstar] [AddCommGroup Lchi] [AddCommGroup Uchi]
    [AddCommGroup SKWstar] [AddCommGroup ALchi]
    (φ : H1Wstar →+ Lchi) (a : Uchi →+ SKWstar) (b : SKWstar →+ ALchi) where
  /-- The rational prime fixed in §6.2. -/
  p : ℕ
  /-- The order of `Δ = Gal(L/K)`, equal to the order of the character `χ`. -/
  cardDelta : ℕ
  /-- §6.2 running hypothesis: the order of `χ` — hence `|Δ|` — is prime to `p`. -/
  coprime_p_delta : Nat.Coprime p cardDelta
  /-- Carrier for `H¹(L, W*)^Δ ≅ (H¹(L, μ_{p^∞}))^χ`. -/
  H1L : Type*
  [instH1L : AddCommGroup H1L]
  /-- Restriction `H¹(K, W*) → H¹(L, W*)^Δ` for `1 → G_L → G_K → Δ → 1`. -/
  res : H1Wstar →+ H1L
  /-- Carrier for `H¹(Δ, (W*)^{G_L})`. -/
  H1Delta : Type*
  [instH1Delta : AddCommGroup H1Delta]
  /-- Inflation `H¹(Δ, (W*)^{G_L}) → H¹(K, W*)`. -/
  inflation : H1Delta →+ H1Wstar
  /-- Exactness of the five-term inflation–restriction sequence at `H¹(K, W*)`:
  `ker(res) = im(inflation)`. -/
  inflation_res_exact : ∀ x : H1Wstar, res x = 0 ↔ ∃ y : H1Delta, inflation y = x
  /-- Vanishing input for injectivity of restriction: if `p ∤ |Δ|` then
  `H¹(Δ, (W*)^{G_L}) = 0` (`Δ` is finite of order prime to `p` and `(W*)^{G_L}` is
  `p`-primary, so multiplication by `|Δ|` is both invertible and locally nilpotent on
  the cohomology). -/
  h1Delta_vanishes : Nat.Coprime p cardDelta → ∀ y : H1Delta, y = 0
  /-- Carrier for `H²(Δ, (W*)^{G_L})`. -/
  H2Delta : Type*
  [instH2Delta : AddCommGroup H2Delta]
  /-- Transgression `H¹(L, W*)^Δ → H²(Δ, (W*)^{G_L})` of the five-term sequence. -/
  transgression : H1L →+ H2Delta
  /-- Exactness of the five-term inflation–restriction sequence at `H¹(L, W*)^Δ`:
  `ker(transgression) = im(res)`. -/
  res_transgression_exact : ∀ y : H1L, transgression y = 0 ↔ ∃ x : H1Wstar, res x = y
  /-- Vanishing input for surjectivity of restriction: if `p ∤ |Δ|` then
  `H²(Δ, (W*)^{G_L}) = 0` (same argument as in degree 1). -/
  h2Delta_vanishes : Nat.Coprime p cardDelta → ∀ z : H2Delta, z = 0
  /-- The direct-limit Kummer map `(L^× ⊗ Q_p/Z_p)^χ → (H¹(L, μ_{p^∞}))^χ`,
  `x ⊗ p⁻ⁿ ↦ [σ ↦ σ(x^{1/pⁿ})/x^{1/pⁿ}]` (the colimit of the connecting maps of
  `0 → μ_{pⁿ} → L̄^× → L̄^× → 0`). -/
  kummer : Lchi →+ H1L
  /-- Left-exactness of Kummer theory: at each finite level, exactness of the cohomology
  sequence of `0 → μ_{pⁿ} → L̄^× → L̄^× → 0` at `H⁰` gives `ker δₙ = (L^×)^{pⁿ}`, i.e.
  `δₙ` is injective on `L^×/(L^×)^{pⁿ}`; injectivity passes to the colimit
  `L^× ⊗ Q_p/Z_p` and to `χ`-components.  (An exactness fact of the Kummer sequence,
  not a bijectivity grant: surjectivity is *not* assumed here.) -/
  kummer_injective : Function.Injective kummer
  /-- Carrier for the (`χ`-part of the) `p`-primary part of `H¹(L, L̄^×)`. -/
  H1Lx : Type*
  [instH1Lx : AddCommGroup H1Lx]
  /-- Induced by `μ_{p^∞} ⊆ L̄^×` on `H¹(L, ·)`. -/
  toH1Lx : H1L →+ H1Lx
  /-- Exactness of the Kummer sequence at `H¹(L, μ_{p^∞})`:
  `ker(toH1Lx) = im(kummer)`. -/
  kummer_exact : ∀ y : H1L, toH1Lx y = 0 ↔ ∃ x : Lchi, kummer x = y
  /-- Hilbert's Theorem 90: `H¹(L, L̄^×) = 0`, so its `p`-primary part vanishes.  With
  `kummer_exact` this is the vanishing input that makes the Kummer map surjective in the
  intended model (hence makes a comparison map `φ` satisfying `phi_spec` exist). -/
  hilbert90 : ∀ z : H1Lx, z = 0
  /-- `φ` is the canonical comparison map: transporting a class through the Kummer map
  recovers its restriction.  Since `kummer` is injective this pins `φ` uniquely; it does
  not by itself make `φ` injective or surjective. -/
  phi_spec : ∀ x : H1Wstar, kummer (φ x) = res x
  /-- Inclusion of the Selmer group `S(K, W*)` into `H¹(K, W*)`. -/
  selmerIncl : SKWstar →+ H1Wstar
  /-- The Selmer group is a subgroup: its inclusion is injective. -/
  selmerIncl_injective : Function.Injective selmerIncl
  /-- Carrier for the `χ`-component of `P_L ⊗ Q_p/Z_p` (`P_L` = principal divisors). -/
  PQchi : Type*
  [instPQchi : AddCommGroup PQchi]
  /-- Induced by the divisor map `L^× ↠ P_L` after `⊗ Q_p/Z_p` and `e_χ`. -/
  prin : Lchi →+ PQchi
  /-- Right-exactness of `⊗ Q_p/Z_p`: the induced map onto `P_L ⊗ Q_p/Z_p` is
  surjective. -/
  prin_surjective : Function.Surjective prin
  /-- Induced by the unit inclusion `O_L^× ↪ L^×` after `⊗ Q_p/Z_p` and `e_χ`. -/
  unitInc : Uchi →+ Lchi
  /-- Carrier for `Tor₁(P_L, Q_p/Z_p)^χ`. -/
  TorP : Type*
  [instTorP : AddCommGroup TorP]
  /-- Connecting map `Tor₁(P_L, Q_p/Z_p) → O_L^× ⊗ Q_p/Z_p` of the long exact sequence
  obtained by tensoring `0 → O_L^× → L^× → P_L → 0` with `Q_p/Z_p`. -/
  torConn : TorP →+ Uchi
  /-- Exactness of the tensored unit sequence at `O_L^× ⊗ Q_p/Z_p`:
  `ker(unitInc) = im(torConn)`. -/
  tor_units_exact : ∀ u : Uchi, unitInc u = 0 ↔ ∃ t : TorP, torConn t = u
  /-- Vanishing input for injectivity of `unitInc`: `Tor₁(P_L, Q_p/Z_p) = 0` because
  `P_L ⊆ Div_L` is torsion-free. -/
  torP_vanishes : ∀ t : TorP, t = 0
  /-- Exactness of the tensored unit sequence at `L^× ⊗ Q_p/Z_p`:
  the kernel of the divisor map is exactly the image of the unit classes. -/
  units_prin_exact : ∀ x : Lchi, prin x = 0 ↔ ∃ u : Uchi, unitInc u = x
  /-- Connecting embedding `A_L^χ = Tor₁(Cl_L, Q_p/Z_p)^χ ↪ (P_L ⊗ Q_p/Z_p)^χ` from the
  divisor–class-group sequence (`Div_L` is free). -/
  torEmb : ALchi →+ PQchi
  /-- The `Tor₁`-connecting map out of the free resolution `0 → P_L → Div_L → Cl_L → 0`
  is injective. -/
  torEmb_injective : Function.Injective torEmb
  /-- `a` is induced by the unit inclusion under the identification `φ ∘ selmerIncl`. -/
  a_eq : ∀ u : Uchi, φ (selmerIncl (a u)) = unitInc u
  /-- `b` is the ideal-class map: the principal-divisor image of a Selmer class equals
  the `torEmb`-image of its ideal class. -/
  b_eq : ∀ s : SKWstar, torEmb (b s) = prin (φ (selmerIncl s))
  /-- Kummer-theoretic computation of the Selmer condition: any class whose
  principal-divisor image lies in the `Tor₁`-part is everywhere unramified, hence lies
  in the image of `S(K, W*)`. -/
  selmer_spec : ∀ x : Lchi, (∃ c : ALchi, torEmb c = prin x) →
      ∃ s : SKWstar, φ (selmerIncl s) = x

/-- Conditional formalization of Rubin, *Euler Systems*, Ch. I:

[prop:6.3] *With `χ, T = O_χ, L, A_L, Δ` as in §6.2 (so `T* = O_{χ⁻¹ ε_cyc}`):*
(i) *There is a natural isomorphism* `H^1(K,W*) ≅ (L^× ⊗ Q_p/Z_p)^χ`.
(ii) *There is an exact sequence* `0 → (O_L^× ⊗ Q_p/Z_p)^χ → S(K,W*) → A_L^χ → 0`.

The Galois-cohomological objects involved are not available in current Mathlib, so the
statement is relative to the explicit interface `Prop63Setup`, whose fields axiomatize
the standard inputs of Rubin's proof as unbundled homomorphisms with exactness and
vanishing facts: the five-term inflation–restriction sequence with the vanishing of
`H^i(Δ, ·)` for `p ∤ |Δ|`, the Kummer sequence of `0 → μ_{pⁿ} → L̄^× → L̄^× → 0` with
Hilbert's Theorem 90, the `Q_p/Z_p`-tensored unit/principal-divisor sequence with
`Tor₁(P_L, Q_p/Z_p) = 0`, the embedding `A_L = Tor₁(Cl_L, Q_p/Z_p) ↪ P_L ⊗ Q_p/Z_p`,
and the computation of the Selmer condition; the maps `φ`, `a`, `b` are pinned by the
defining equations `phi_spec`, `a_eq`, `b_eq`.  No field asserts an isomorphism or any
conjunct of the conclusion; each conjunct is recovered from the interface only by a
diagram chase, and the conclusion is derivable in every model of the interface.  Given
such a model, the conclusion states (i) that `φ` is an isomorphism and (ii) that
`0 → (O_L^× ⊗ Q_p/Z_p)^χ → S(K,W*) → A_L^χ → 0` is exact. -/
theorem prop_6_3
    {H1Wstar Lchi : Type*} [AddCommGroup H1Wstar] [AddCommGroup Lchi]
    (φ : H1Wstar →+ Lchi)
    {Uchi SKWstar ALchi : Type*}
    [AddCommGroup Uchi] [AddCommGroup SKWstar] [AddCommGroup ALchi]
    (a : Uchi →+ SKWstar) (b : SKWstar →+ ALchi)
    (setup : Prop63Setup φ a b) :
    Function.Bijective φ ∧
    (Function.Injective a ∧ Function.Exact a b ∧ Function.Surjective b) := by
  have hcop : Nat.Coprime setup.p setup.cardDelta := setup.coprime_p_delta
  letI := setup.instH1L
  letI := setup.instH1Delta
  letI := setup.instH2Delta
  letI := setup.instTorP
  letI := setup.instPQchi
  have hres_inj : Function.Injective setup.res := by
    intro x y hxy
    have hker : setup.res (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    obtain ⟨z, hz⟩ := (setup.inflation_res_exact (x - y)).mp hker
    have hz0 : z = 0 := setup.h1Delta_vanishes hcop z
    have hsub : x - y = 0 := by
      simpa [hz0] using hz.symm
    exact sub_eq_zero.mp hsub
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    apply hres_inj
    have hk : setup.kummer (φ x) = setup.kummer (φ y) := congrArg setup.kummer hxy
    calc
      setup.res x = setup.kummer (φ x) := (setup.phi_spec x).symm
      _ = setup.kummer (φ y) := hk
      _ = setup.res y := setup.phi_spec y
    
  have hφ_surj : Function.Surjective φ := by
    intro y
    have htrans : setup.transgression (setup.kummer y) = 0 := by
      exact setup.h2Delta_vanishes hcop _
    obtain ⟨x, hx⟩ := (setup.res_transgression_exact _).mp htrans
    refine ⟨x, ?_⟩
    apply setup.kummer_injective
    calc
      setup.kummer (φ x) = setup.res x := setup.phi_spec x
      _ = setup.kummer y := hx
  have ha_inj : Function.Injective a := by
    intro u v huv
    have hunit : setup.unitInc u = setup.unitInc v := by
      calc
        setup.unitInc u = φ (setup.selmerIncl (a u)) := (setup.a_eq u).symm
        _ = φ (setup.selmerIncl (a v)) := congrArg (fun s => φ (setup.selmerIncl s)) huv
        _ = setup.unitInc v := setup.a_eq v
    have hker : setup.unitInc (u - v) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hunit
    obtain ⟨t, ht⟩ := (setup.tor_units_exact (u - v)).mp hker
    have ht0 : t = 0 := setup.torP_vanishes t
    have huv0 : u - v = 0 := by simpa [ht0] using ht.symm
    exact sub_eq_zero.mp huv0
  have hab_exact : Function.Exact a b := by
    change ∀ s : SKWstar, b s = 0 ↔ ∃ u : Uchi, a u = s
    intro s
    constructor
    · intro hs
      have hprin : setup.prin (φ (setup.selmerIncl s)) = 0 := by
        calc
          setup.prin (φ (setup.selmerIncl s)) = setup.torEmb (b s) :=
            (setup.b_eq s).symm
          _ = setup.torEmb 0 := by rw [hs]
          _ = 0 := map_zero _
      obtain ⟨u, hu⟩ := (setup.units_prin_exact _).mp hprin
      have hsame : φ (setup.selmerIncl (a u)) = φ (setup.selmerIncl s) := by
        calc
          φ (setup.selmerIncl (a u)) = setup.unitInc u := setup.a_eq u
          _ = φ (setup.selmerIncl s) := hu
      have hselsame := hφ_inj hsame
      have hsame' : setup.selmerIncl (a u) = setup.selmerIncl s := hselsame
      exact ⟨u, setup.selmerIncl_injective hsame'⟩
    · rintro ⟨u, rfl⟩
      apply setup.torEmb_injective
      calc
        setup.torEmb (b (a u)) = setup.prin (φ (setup.selmerIncl (a u))) :=
          setup.b_eq (a u)
        _ = setup.prin (setup.unitInc u) := by rw [setup.a_eq]
        _ = 0 := (setup.units_prin_exact _).mpr ⟨u, rfl⟩
        _ = setup.torEmb 0 := by simp
  have hb_surj : Function.Surjective b := by
    intro c
    obtain ⟨x, hx⟩ := setup.prin_surjective (setup.torEmb c)
    obtain ⟨s, hs⟩ := setup.selmer_spec x ⟨c, hx.symm⟩
    refine ⟨s, ?_⟩
    apply setup.torEmb_injective
    calc
      setup.torEmb (b s) = setup.prin (φ (setup.selmerIncl s)) := setup.b_eq s
      _ = setup.prin x := by rw [hs]
      _ = setup.torEmb c := hx
  exact ⟨⟨hφ_inj, hφ_surj⟩, ⟨ha_inj, hab_exact, hb_surj⟩⟩

end Rubin_6_3

end Rubin.EulerSystemsBenchmark
