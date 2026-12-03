import Common.ClassField.Modulation

/-! Identity and functoriality laws for the transfer used in the
topological abelianization modulation. -/

namespace LeanNTBench.ClassField.Sec6B.IV_6_ex20

open LeanNTBench.LocalField

variable {K B C : Type*} [Group K] [CommGroup B] [CommGroup C]

/-- Transfer to the whole group is the original homomorphism. -/
theorem transfer_top (φ : (⊤ : Subgroup K) →* B) (g : K) :
    MonoidHom.transfer φ g = φ ⟨g, Subgroup.mem_top g⟩ := by
  classical
  letI : (⊤ : Subgroup K).FiniteIndex := inferInstance
  letI : Subsingleton (K ⧸ (⊤ : Subgroup K)) := QuotientGroup.subsingleton_quotient_top
  letI : Unique (K ⧸ (⊤ : Subgroup K)) := uniqueOfSubsingleton (QuotientGroup.mk (1 : K))
  let T : (⊤ : Subgroup K).LeftTransversal := default
  rw [MonoidHom.transfer_def φ T g]
  simp only [Subgroup.leftTransversals.diff, Fintype.prod_unique]
  rw [Subgroup.smul_apply_eq_smul_apply_inv_smul]
  simp only [Subsingleton.elim (g⁻¹ • default) default, smul_eq_mul]
  let a : K := T.2.leftQuotientEquiv default
  change φ ⟨a⁻¹ * (g * a), _⟩ = φ ⟨g, _⟩
  have ha : (⟨a, Subgroup.mem_top a⟩ : (⊤ : Subgroup K))⁻¹ *
      ⟨g, Subgroup.mem_top g⟩ * ⟨a, Subgroup.mem_top a⟩ =
      ⟨a⁻¹ * (g * a), Subgroup.mem_top _⟩ := by
        apply Subtype.ext
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        group
  rw [← ha, map_mul, map_mul, mul_comm (φ ⟨a, _⟩⁻¹)]
  simp

/-- Postcomposition with a homomorphism of commutative groups commutes with transfer. -/
theorem transfer_map (H : Subgroup K) [H.FiniteIndex]
    (φ : H →* B) (ψ : B →* C) :
    ψ.comp (MonoidHom.transfer φ) = MonoidHom.transfer (ψ.comp φ) := by
  classical
  ext g
  let T : H.LeftTransversal := default
  rw [MonoidHom.comp_apply, MonoidHom.transfer_def φ T g,
    MonoidHom.transfer_def (ψ.comp φ) T g]
  simp only [Subgroup.leftTransversals.diff, map_prod, MonoidHom.comp_apply]

/-- Transfer evaluated using any chosen representative of each left coset. -/
theorem transfer_eq_prod_representatives (H : Subgroup K) [H.FiniteIndex]
    (φ : H →* B) (f : K ⧸ H → K)
    (hf : Function.RightInverse f QuotientGroup.mk) (g : K) :
    letI : Fintype (K ⧸ H) := H.fintypeQuotientOfFiniteIndex
    MonoidHom.transfer φ g =
      ∏ q : K ⧸ H,
        φ ⟨(f q)⁻¹ * g * f (g⁻¹ • q), by
          have hq : QuotientGroup.mk (f q) = q := hf q
          have hq' : QuotientGroup.mk (f (g⁻¹ • q)) = g⁻¹ • q := hf _
          have hrel : (QuotientGroup.mk (f q) : K ⧸ H) =
              QuotientGroup.mk (g * f (g⁻¹ • q)) := by
            calc
              QuotientGroup.mk (f q) = q := hq
              _ = g • (g⁻¹ • q) := by simp
              _ = g • QuotientGroup.mk (f (g⁻¹ • q)) := by rw [hq']
              _ = QuotientGroup.mk (g * f (g⁻¹ • q)) := by
                rw [MulAction.Quotient.smul_mk, smul_eq_mul]
          simpa only [mul_assoc] using (QuotientGroup.eq.mp hrel)⟩ := by
  classical
  let T : H.LeftTransversal := ⟨Set.range f, Subgroup.isComplement_range_left hf⟩
  rw [MonoidHom.transfer_def φ T g]
  unfold Subgroup.leftTransversals.diff
  apply Finset.prod_congr rfl
  intro q _
  have hrep (r : K ⧸ H) : (T.2.leftQuotientEquiv r : K) = f r :=
    Subgroup.IsComplement.leftQuotientEquiv_apply hf r
  have hvalue :
      ((T.2.leftQuotientEquiv q : K)⁻¹ *
        ((g • T).2.leftQuotientEquiv q : K)) =
        (f q)⁻¹ * g * f (g⁻¹ • q) := by
    rw [Subgroup.smul_apply_eq_smul_apply_inv_smul]
    simp only [hrep, smul_eq_mul]
    group
  congr 1
  apply Subtype.ext
  exact hvalue

/-- Transfer from a subgroup containing every group element is evaluation. -/
theorem transfer_of_forall_mem (H : Subgroup K) [H.FiniteIndex]
    (h : ∀ x : K, x ∈ H) (φ : H →* B) (g : K) :
    MonoidHom.transfer φ g = φ ⟨g, h g⟩ := by
  classical
  have htop : H = ⊤ := top_unique (fun x _ => h x)
  letI : Subsingleton (K ⧸ H) := by
    rw [htop]
    exact QuotientGroup.subsingleton_quotient_top
  letI : Unique (K ⧸ H) := uniqueOfSubsingleton (QuotientGroup.mk (1 : K))
  let T : H.LeftTransversal := default
  rw [MonoidHom.transfer_def φ T g]
  simp only [Subgroup.leftTransversals.diff, Fintype.prod_unique]
  have hval : ((g • T).2.leftQuotientEquiv default : K) =
      g * (T.2.leftQuotientEquiv default : K) := by
    rw [Subgroup.smul_apply_eq_smul_apply_inv_smul]
    simp only [Subsingleton.elim (g⁻¹ • default) default, smul_eq_mul]
  let a : K := T.2.leftQuotientEquiv default
  have hterm :
      (⟨(T.2.leftQuotientEquiv default : K)⁻¹ *
        ((g • T).2.leftQuotientEquiv default : K),
        Subgroup.leftTransversals.diff._proof_2 T (g • T) default⟩ : H) =
      ⟨a⁻¹ * (g * a), h _⟩ := by
    apply Subtype.ext
    exact congrArg (fun z : K => a⁻¹ * z) hval
  rw [hterm]
  change φ ⟨a⁻¹ * (g * a), _⟩ = φ ⟨g, _⟩
  have ha : (⟨a, h a⟩ : H)⁻¹ * ⟨g, h g⟩ * ⟨a, h a⟩ =
      ⟨a⁻¹ * (g * a), h _⟩ := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  rw [← ha, map_mul, map_mul, mul_comm (φ ⟨a, _⟩⁻¹)]
  simp

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Restricting a transfer to the same open subgroup is the canonical map to
its topological abelianization. -/
theorem orbitTransferRaw_self (U : Subgroup G)
    (hFI : (U.subgroupOf U).FiniteIndex) (x : U) :
    orbitTransferRaw G U U le_rfl hFI x = QuotientGroup.mk x := by
  unfold orbitTransferRaw
  letI : (U.subgroupOf U).FiniteIndex := hFI
  rw [transfer_of_forall_mem]
  · rfl
  · intro y
    exact y.2

/-- A representative of a left coset in a tower is the product of outer
and inner representatives. This fixes the indexing of the tower transfer. -/
theorem quotientEquivProdOfLE_rep {J H : Subgroup K} (hJH : J ≤ H)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (q : K ⧸ H) (r : H ⧸ J.subgroupOf H) :
    (Subgroup.quotientEquivProdOfLE' hJH f hf).symm (q, r) =
      QuotientGroup.mk (f q * (r.out : K)) := by
  rw [Subgroup.quotientEquivProdOfLE'_symm_apply]
  refine Quotient.ind' ?_ r
  intro b
  change QuotientGroup.mk (f q * (b : K)) =
    QuotientGroup.mk (f q * ((Quotient.mk'' b : H ⧸ J.subgroupOf H).out : K))
  have hb : (QuotientGroup.mk b : H ⧸ J.subgroupOf H) =
      QuotientGroup.mk ((Quotient.mk'' b : H ⧸ J.subgroupOf H).out) := by
    exact (Quotient.out_eq' _).symm
  have hJ : b⁻¹ * (Quotient.mk'' b : H ⧸ J.subgroupOf H).out ∈ J.subgroupOf H :=
    QuotientGroup.eq.mp hb
  apply QuotientGroup.eq.mpr
  change (f q * (b : K))⁻¹ * (f q * ((Quotient.mk'' b : H ⧸ J.subgroupOf H).out : K)) ∈ J
  simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using hJ

/-- The outer coset coordinate of `g⁻¹` acting on a tower coset. -/
theorem quotientEquivProdOfLE_action_fst {J H : Subgroup K} (hJH : J ≤ H)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (g : K) (q : K ⧸ H) (r : H ⧸ J.subgroupOf H) :
    ((Subgroup.quotientEquivProdOfLE' hJH f hf)
      (g⁻¹ • (Subgroup.quotientEquivProdOfLE' hJH f hf).symm (q, r))).1 =
        g⁻¹ • q := by
  rw [quotientEquivProdOfLE_rep hJH f hf]
  rw [Subgroup.quotientEquivProdOfLE'_apply]
  change QuotientGroup.mk (g⁻¹ * (f q * (r.out : K))) = g⁻¹ • q
  calc
    QuotientGroup.mk (g⁻¹ * (f q * (r.out : K))) =
        g⁻¹ • QuotientGroup.mk (f q * (r.out : K)) := by
          exact (MulAction.Quotient.smul_mk H g⁻¹ (f q * (r.out : K))).symm
    _ = g⁻¹ • QuotientGroup.mk (f q) := by
      rw [QuotientGroup.mk_mul_of_mem (f q) r.out.2]
    _ = g⁻¹ • q := by rw [hf q]

/-- The element of the middle subgroup which controls the inner coordinate
of the action on a tower of cosets. -/
noncomputable def towerActionElement (H : Subgroup K)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (g : K) (q : K ⧸ H) : H :=
  ⟨(f q)⁻¹ * g * f (g⁻¹ • q), by
    have hrel : (QuotientGroup.mk (f q) : K ⧸ H) =
        QuotientGroup.mk (g * f (g⁻¹ • q)) := by
      calc
        QuotientGroup.mk (f q) = q := hf q
        _ = g • (g⁻¹ • q) := by simp
        _ = g • QuotientGroup.mk (f (g⁻¹ • q)) := by rw [hf _]
        _ = QuotientGroup.mk (g * f (g⁻¹ • q)) := by
          rw [MulAction.Quotient.smul_mk, smul_eq_mul]
    simpa only [mul_assoc] using (QuotientGroup.eq.mp hrel)⟩

@[simp] theorem towerActionElement_coe (H : Subgroup K)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (g : K) (q : K ⧸ H) :
    (towerActionElement H f hf g q : K) =
      (f q)⁻¹ * g * f (g⁻¹ • q) := rfl

/-- The representative product formula in terms of the subgroup element
determined by the action on a coset. -/
theorem transfer_eq_prod_towerActionElement (H : Subgroup K) [H.FiniteIndex]
    (φ : H →* B) (f : K ⧸ H → K)
    (hf : Function.RightInverse f QuotientGroup.mk) (g : K) :
    letI : Fintype (K ⧸ H) := H.fintypeQuotientOfFiniteIndex
    MonoidHom.transfer φ g =
      ∏ q : K ⧸ H, φ (towerActionElement H f hf g q) :=
  transfer_eq_prod_representatives H φ f hf g

/-- The second coordinate of the action in a tower of left cosets. -/
theorem quotientEquivProdOfLE_action_snd {J H : Subgroup K} (hJH : J ≤ H)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (g : K) (q : K ⧸ H) (r : H ⧸ J.subgroupOf H) :
    ((Subgroup.quotientEquivProdOfLE' hJH f hf)
      (g⁻¹ • (Subgroup.quotientEquivProdOfLE' hJH f hf).symm (q, r))).2 =
        (towerActionElement H f hf g q)⁻¹ • r := by
  rw [quotientEquivProdOfLE_rep hJH f hf]
  rw [MulAction.Quotient.smul_mk, smul_eq_mul]
  rw [Subgroup.quotientEquivProdOfLE'_apply]
  simp only [Quotient.map'_mk'']
  let z : K := g⁻¹ * (f q * (r.out : K))
  have houter : (QuotientGroup.mk z : K ⧸ H) = g⁻¹ • q := by
    calc
      QuotientGroup.mk z = g⁻¹ • QuotientGroup.mk (f q * (r.out : K)) := by
        exact (MulAction.Quotient.smul_mk H g⁻¹ (f q * (r.out : K))).symm
      _ = g⁻¹ • QuotientGroup.mk (f q) := by
        rw [QuotientGroup.mk_mul_of_mem (f q) r.out.2]
      _ = g⁻¹ • q := by rw [hf q]
  have hz : (f (QuotientGroup.mk z : K ⧸ H))⁻¹ * z ∈ H := by
    apply QuotientGroup.eq.mp
    exact hf _
  let zH : H := ⟨(f (QuotientGroup.mk z : K ⧸ H))⁻¹ * z, hz⟩
  have hzval : zH = (towerActionElement H f hf g q)⁻¹ *
      ⟨r.out, r.out.2⟩ := by
    apply Subtype.ext
    change (f (QuotientGroup.mk z : K ⧸ H))⁻¹ * z =
      (((towerActionElement H f hf g q)⁻¹ : H) : K) * (r.out : K)
    rw [houter]
    change (f (g⁻¹ • q))⁻¹ * (g⁻¹ * (f q * (r.out : K))) =
      (((towerActionElement H f hf g q)⁻¹ : H) : K) * (r.out : K)
    simp only [Subgroup.coe_inv, towerActionElement_coe]
    group
  change QuotientGroup.mk zH = _
  rw [hzval]
  change (towerActionElement H f hf g q)⁻¹ •
      (QuotientGroup.mk r.out : H ⧸ J.subgroupOf H) = _
  simp only [Quotient.out_eq' r]

/-- Chosen outer and inner representatives combine into a representative
for every coset of the smallest subgroup. -/
noncomputable def towerRepresentative {J H : Subgroup K} (hJH : J ≤ H)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (s : H ⧸ J.subgroupOf H → H)
    (p : K ⧸ J) : K :=
  let qr := Subgroup.quotientEquivProdOfLE' hJH f hf p
  f qr.1 * (s qr.2 : K)

theorem towerRepresentative_rightInverse {J H : Subgroup K} (hJH : J ≤ H)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (s : H ⧸ J.subgroupOf H → H) (hs : Function.RightInverse s QuotientGroup.mk) :
    Function.RightInverse (towerRepresentative hJH f hf s) QuotientGroup.mk := by
  intro p
  let qr := Subgroup.quotientEquivProdOfLE' hJH f hf p
  have hq : QuotientGroup.mk (f qr.1 * (s qr.2 : K)) =
      (Subgroup.quotientEquivProdOfLE' hJH f hf).symm qr := by
    rw [Subgroup.quotientEquivProdOfLE'_symm_apply]
    have hr : (QuotientGroup.mk (s qr.2) : H ⧸ J.subgroupOf H) =
        QuotientGroup.mk qr.2.out := (hs qr.2).trans (Quotient.out_eq' qr.2).symm
    have hj : (s qr.2)⁻¹ * qr.2.out ∈ J.subgroupOf H := QuotientGroup.eq.mp hr
    conv_rhs => rw [← Quotient.out_eq' qr.2]
    simp only [Quotient.map'_mk'']
    apply QuotientGroup.eq.mpr
    change (f qr.1 * (s qr.2 : K))⁻¹ *
      (f qr.1 * (qr.2.out : K)) ∈ J
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using hj
  exact hq.trans ((Subgroup.quotientEquivProdOfLE' hJH f hf).symm_apply_apply p)

/-- The transfer factor for the combined representative is the inner
transfer factor for the outer transfer's subgroup element. -/
theorem towerRepresentative_factor {J H : Subgroup K} (hJH : J ≤ H)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (s : H ⧸ J.subgroupOf H → H) (g : K)
    (q : K ⧸ H) (r : H ⧸ J.subgroupOf H) :
    (towerRepresentative hJH f hf s
        ((Subgroup.quotientEquivProdOfLE' hJH f hf).symm (q, r)))⁻¹ * g *
      towerRepresentative hJH f hf s
        (g⁻¹ • (Subgroup.quotientEquivProdOfLE' hJH f hf).symm (q, r)) =
      (s r)⁻¹ * (towerActionElement H f hf g q : K) *
        (s ((towerActionElement H f hf g q)⁻¹ • r) : K) := by
  have hcoord :
      (Subgroup.quotientEquivProdOfLE' hJH f hf)
        (g⁻¹ • (Subgroup.quotientEquivProdOfLE' hJH f hf).symm (q, r)) =
      (g⁻¹ • q, (towerActionElement H f hf g q)⁻¹ • r) := by
    apply Prod.ext
    · exact quotientEquivProdOfLE_action_fst hJH f hf g q r
    · exact quotientEquivProdOfLE_action_snd hJH f hf g q r
  unfold towerRepresentative
  rw [(Subgroup.quotientEquivProdOfLE' hJH f hf).apply_symm_apply, hcoord]
  simp only [towerActionElement_coe, Subgroup.coe_inv]
  group

/-- The subgroup elements in the direct and iterated transfer products agree. -/
theorem towerActionElement_towerRepresentative {J H : Subgroup K} (hJH : J ≤ H)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (s : H ⧸ J.subgroupOf H → H)
    (hs : Function.RightInverse s QuotientGroup.mk)
    (g : K) (q : K ⧸ H) (r : H ⧸ J.subgroupOf H) :
    towerActionElement J (towerRepresentative hJH f hf s)
        (towerRepresentative_rightInverse hJH f hf s hs) g
        ((Subgroup.quotientEquivProdOfLE' hJH f hf).symm (q, r)) =
      (Subgroup.subgroupOfEquivOfLe hJH)
        (towerActionElement (J.subgroupOf H) s hs
          (towerActionElement H f hf g q) r) := by
  apply Subtype.ext
  exact towerRepresentative_factor hJH f hf s g q r

/-- Transfer along a tower of finite-index subgroups is the composite
of the two transfers, with the subgroup-of-subgroup identified with `J`. -/
theorem transfer_tower {J H : Subgroup K} (hJH : J ≤ H)
    [J.FiniteIndex] [H.FiniteIndex] [(J.subgroupOf H).FiniteIndex]
    (φ : J →* B) :
    MonoidHom.transfer φ =
      MonoidHom.transfer
        (MonoidHom.transfer
          (φ.comp (Subgroup.subgroupOfEquivOfLe hJH).toMonoidHom)) := by
  classical
  ext g
  let f : K ⧸ H → K := Quotient.out
  have hf : Function.RightInverse f QuotientGroup.mk := Quotient.out_eq'
  let s : H ⧸ J.subgroupOf H → H := Quotient.out
  have hs : Function.RightInverse s QuotientGroup.mk := Quotient.out_eq'
  let t := towerRepresentative hJH f hf s
  have ht : Function.RightInverse t QuotientGroup.mk :=
    towerRepresentative_rightInverse hJH f hf s hs
  let E := Subgroup.quotientEquivProdOfLE' hJH f hf
  let φinner : J.subgroupOf H →* B :=
    φ.comp (Subgroup.subgroupOfEquivOfLe hJH).toMonoidHom
  let φmiddle : H →* B := MonoidHom.transfer φinner
  letI : Fintype (K ⧸ J) := J.fintypeQuotientOfFiniteIndex
  letI : Fintype (K ⧸ H) := H.fintypeQuotientOfFiniteIndex
  letI : Fintype (H ⧸ J.subgroupOf H) :=
    (J.subgroupOf H).fintypeQuotientOfFiniteIndex
  change MonoidHom.transfer φ g = MonoidHom.transfer φmiddle g
  rw [transfer_eq_prod_towerActionElement J φ t ht g,
    transfer_eq_prod_towerActionElement H φmiddle f hf g]
  calc
    ∏ p : K ⧸ J, φ (towerActionElement J t ht g p) =
        ∏ qr : (K ⧸ H) × (H ⧸ J.subgroupOf H),
          φ (towerActionElement J t ht g (E.symm qr)) := by
            exact (E.symm.prod_comp _).symm
    _ = ∏ qr : (K ⧸ H) × (H ⧸ J.subgroupOf H),
          φinner (towerActionElement (J.subgroupOf H) s hs
            (towerActionElement H f hf g qr.1) qr.2) := by
            apply Finset.prod_congr rfl
            intro qr _
            rcases qr with ⟨q, r⟩
            exact congrArg φ (towerActionElement_towerRepresentative hJH f hf s hs g q r)
    _ = ∏ q : K ⧸ H, ∏ r : H ⧸ J.subgroupOf H,
          φinner (towerActionElement (J.subgroupOf H) s hs
            (towerActionElement H f hf g q) r) := Fintype.prod_prod_type _
    _ = ∏ q : K ⧸ H, φmiddle (towerActionElement H f hf g q) := by
          apply Finset.prod_congr rfl
          intro q _
          exact (transfer_eq_prod_towerActionElement
            (J.subgroupOf H) φinner s hs (towerActionElement H f hf g q)).symm

/-- A group equivalence sends left cosets to left cosets of the mapped subgroup. -/
def quotientEquivMap {L : Type*} [Group L] (e : K ≃* L) (H : Subgroup K) :
    K ⧸ H ≃ L ⧸ H.map e.toMonoidHom :=
  Quotient.congr e.toEquiv (by
    intro a b
    dsimp
    rw [← Quotient.eq'', ← Quotient.eq'', QuotientGroup.eq, QuotientGroup.eq,
      ← map_inv, ← map_mul]
    constructor
    · intro hab
      exact Subgroup.mem_map.mpr ⟨a⁻¹ * b, hab, rfl⟩
    · rintro ⟨x, hx, heq⟩
      exact e.injective heq ▸ hx)

theorem quotientEquivMap_mk {L : Type*} [Group L] (e : K ≃* L)
    (H : Subgroup K) (a : K) :
    quotientEquivMap e H (QuotientGroup.mk a) = QuotientGroup.mk (e a) := rfl

theorem quotientEquivMap_smul {L : Type*} [Group L] (e : K ≃* L)
    (H : Subgroup K) (g : K) (p : K ⧸ H) :
    quotientEquivMap e H (g • p) = e g • quotientEquivMap e H p := by
  induction p using Quotient.inductionOn with | h a =>
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, quotientEquivMap_mk, map_mul,
      quotientEquivMap_mk, MulAction.Quotient.smul_mk, smul_eq_mul]

/-- Representatives transported by a group equivalence remain representatives. -/
theorem quotientEquivMap_representatives {L : Type*} [Group L]
    (e : K ≃* L) (H : Subgroup K)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk) :
    Function.RightInverse
      (fun q : L ⧸ H.map e.toMonoidHom =>
        e (f ((quotientEquivMap e H).symm q))) QuotientGroup.mk := by
  intro q
  have h := congrArg (quotientEquivMap e H)
    (hf ((quotientEquivMap e H).symm q))
  rw [quotientEquivMap_mk, Equiv.apply_symm_apply] at h
  exact h

/-- A transfer factor is preserved by transporting the subgroup and its
cosets along a group equivalence. -/
theorem towerActionElement_equiv {L : Type*} [Group L]
    (e : K ≃* L) (H : Subgroup K)
    (f : K ⧸ H → K) (hf : Function.RightInverse f QuotientGroup.mk)
    (g : K) (p : K ⧸ H) :
    (e.subgroupMap H) (towerActionElement H f hf g p) =
      towerActionElement (H.map e.toMonoidHom)
        (fun q : L ⧸ H.map e.toMonoidHom =>
          e (f ((quotientEquivMap e H).symm q)))
        (quotientEquivMap_representatives e H f hf)
        (e g) (quotientEquivMap e H p) := by
  apply Subtype.ext
  have hact : (quotientEquivMap e H).symm ((e g)⁻¹ • quotientEquivMap e H p) =
      g⁻¹ • p := by
    rw [← map_inv, ← quotientEquivMap_smul, Equiv.symm_apply_apply]
  simp only [MulEquiv.coe_subgroupMap_apply, towerActionElement_coe,
    Equiv.symm_apply_apply, hact, map_mul, map_inv]

/-- Transfer is natural under a group equivalence of the ambient groups. -/
theorem transfer_equiv {L : Type*} [Group L] (e : K ≃* L)
    (H : Subgroup K) [H.FiniteIndex] [(H.map e.toMonoidHom).FiniteIndex]
    (φ : H.map e.toMonoidHom →* B) :
    (MonoidHom.transfer φ).comp e.toMonoidHom =
      MonoidHom.transfer (φ.comp (e.subgroupMap H).toMonoidHom) := by
  classical
  ext g
  let E := quotientEquivMap e H
  let f : K ⧸ H → K := Quotient.out
  have hf : Function.RightInverse f QuotientGroup.mk := Quotient.out_eq'
  let fL : L ⧸ H.map e.toMonoidHom → L :=
    fun q => e (f (E.symm q))
  have hfL : Function.RightInverse fL QuotientGroup.mk :=
    quotientEquivMap_representatives e H f hf
  letI : Fintype (K ⧸ H) := H.fintypeQuotientOfFiniteIndex
  letI : Fintype (L ⧸ H.map e.toMonoidHom) :=
    (H.map e.toMonoidHom).fintypeQuotientOfFiniteIndex
  change MonoidHom.transfer φ (e g) =
    MonoidHom.transfer (φ.comp (e.subgroupMap H).toMonoidHom) g
  rw [transfer_eq_prod_towerActionElement (H.map e.toMonoidHom) φ fL hfL (e g),
    transfer_eq_prod_towerActionElement H
      (φ.comp (e.subgroupMap H).toMonoidHom) f hf g]
  calc
    ∏ q : L ⧸ H.map e.toMonoidHom,
        φ (towerActionElement (H.map e.toMonoidHom) fL hfL (e g) q) =
      ∏ p : K ⧸ H,
        φ (towerActionElement (H.map e.toMonoidHom) fL hfL (e g) (E p)) := by
          exact (E.prod_comp _).symm
    _ = ∏ p : K ⧸ H,
        (φ.comp (e.subgroupMap H).toMonoidHom)
          (towerActionElement H f hf g p) := by
          apply Finset.prod_congr rfl
          intro p _
          exact congrArg φ (towerActionElement_equiv e H f hf g p).symm

/-- Mapping the nested subgroup in a tower through the canonical ambient
equivalence gives the subgroup at the middle level. -/
theorem subgroupOfTower_map {J H U : Subgroup K}
    (hHU : H ≤ U) :
    ((J.subgroupOf U).subgroupOf (H.subgroupOf U)).map
      (Subgroup.subgroupOfEquivOfLe hHU).toMonoidHom =
        J.subgroupOf H := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    refine ⟨⟨⟨x.1, hHU x.2⟩, x.2⟩, hx, ?_⟩
    rfl

theorem transfer_subgroup_congr {H H' : Subgroup K} (h : H = H')
    [H.FiniteIndex] [H'.FiniteIndex] (φ : H' →* B) :
    MonoidHom.transfer (φ.comp (MulEquiv.subgroupCongr h).toMonoidHom) =
      MonoidHom.transfer φ := by
  cases h
  rfl

/-- Transfer in an ambient subgroup tower, expressed using the original
middle and small subgroups rather than nested subtype groups. -/
theorem transfer_subgroupOf_tower {J H U : Subgroup K}
    (hJU : J ≤ U) (hHU : H ≤ U) (hJH : J ≤ H)
    [(J.subgroupOf U).FiniteIndex] [(H.subgroupOf U).FiniteIndex]
    [(J.subgroupOf H).FiniteIndex] (φ : J →* B) :
    MonoidHom.transfer
        (φ.comp (Subgroup.subgroupOfEquivOfLe hJU).toMonoidHom) =
      MonoidHom.transfer
        ((MonoidHom.transfer
          (φ.comp (Subgroup.subgroupOfEquivOfLe hJH).toMonoidHom)).comp
            (Subgroup.subgroupOfEquivOfLe hHU).toMonoidHom) := by
  let J' := J.subgroupOf U
  let H' := H.subgroupOf U
  have hJ'H' : J' ≤ H' := by
    intro x hx
    exact hJH hx
  let N := J'.subgroupOf H'
  let e := Subgroup.subgroupOfEquivOfLe hHU
  have hmap : N.map e.toMonoidHom = J.subgroupOf H := subgroupOfTower_map hHU
  letI : N.FiniteIndex := inferInstance
  letI : (N.map e.toMonoidHom).FiniteIndex := hmap ▸ inferInstance
  let φU : J' →* B := φ.comp (Subgroup.subgroupOfEquivOfLe hJU).toMonoidHom
  let φH : J.subgroupOf H →* B :=
    φ.comp (Subgroup.subgroupOfEquivOfLe hJH).toMonoidHom
  let φN : N →* B := φU.comp (Subgroup.subgroupOfEquivOfLe hJ'H').toMonoidHom
  let φmap : N.map e.toMonoidHom →* B :=
    φH.comp (MulEquiv.subgroupCongr hmap).toMonoidHom
  have hφ : φmap.comp (e.subgroupMap N).toMonoidHom = φN := by
    ext x
    rfl
  have htransferMap : MonoidHom.transfer φmap = MonoidHom.transfer φH := by
    exact transfer_subgroup_congr hmap φH
  have hnat := transfer_equiv e N φmap
  rw [hφ, htransferMap] at hnat
  change MonoidHom.transfer φU =
    MonoidHom.transfer ((MonoidHom.transfer φH).comp e.toMonoidHom)
  rw [transfer_tower hJ'H' φU]
  change MonoidHom.transfer (MonoidHom.transfer φN) =
    MonoidHom.transfer ((MonoidHom.transfer φH).comp e.toMonoidHom)
  simpa only [] using congrArg (fun ψ : H' →* B => MonoidHom.transfer ψ) hnat.symm

/-- Raw orbit transfer composes along a tower of open stabilizers. -/
theorem orbitTransferRaw_tower (U V W : Subgroup G)
    (hVU : V ≤ U) (hWV : W ≤ V)
    (hFIWU : (W.subgroupOf U).FiniteIndex)
    (hFIVU : (V.subgroupOf U).FiniteIndex)
    (hFIWV : (W.subgroupOf V).FiniteIndex) :
    orbitTransferRaw G U W (hWV.trans hVU) hFIWU =
      MonoidHom.transfer
        ((orbitTransferRaw G V W hWV hFIWV).comp
          (Subgroup.subgroupOfEquivOfLe hVU).toMonoidHom) := by
  letI : (W.subgroupOf U).FiniteIndex := hFIWU
  letI : (V.subgroupOf U).FiniteIndex := hFIVU
  letI : (W.subgroupOf V).FiniteIndex := hFIWV
  let φ : W →* TopologicalAbelianization W :=
    QuotientGroup.mk' ((commutator W).topologicalClosure)
  change MonoidHom.transfer
      (φ.comp (Subgroup.subgroupOfEquivOfLe (hWV.trans hVU)).toMonoidHom) =
    MonoidHom.transfer
      ((MonoidHom.transfer
        (φ.comp (Subgroup.subgroupOfEquivOfLe hWV).toMonoidHom)).comp
          (Subgroup.subgroupOfEquivOfLe hVU).toMonoidHom)
  exact transfer_subgroupOf_tower (hWV.trans hVU) hVU hWV φ

theorem orbitTopAbelianizationPull_mk
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (U V : Subgroup G) (h : V ≤ U)
    (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G)) (x : U) :
    orbitTopAbelianizationPull G U V h hU hV (QuotientGroup.mk x) =
      orbitTransferRaw G U V h (subgroupOf_finiteIndex G U V hU hV) x := by
  unfold orbitTopAbelianizationPull topAbelianizationLift
  exact QuotientGroup.lift_mk _ _ x

/-- Applying a pull map after raw transfer is transfer with the pulled
coefficient map. -/
theorem orbitTopAbelianizationPull_comp_raw
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    {U V W : Subgroup G} [(V.subgroupOf U).FiniteIndex]
    (hVU : V ≤ U) (hWV : W ≤ V)
    (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
    (hW : IsOpen (W : Set G)) :
    (orbitTopAbelianizationPull G V W hWV hV hW).comp
        (orbitTransferRaw G U V hVU (subgroupOf_finiteIndex G U V hU hV)) =
      MonoidHom.transfer
        ((orbitTransferRaw G V W hWV
          (subgroupOf_finiteIndex G V W hV hW)).comp
            (Subgroup.subgroupOfEquivOfLe hVU).toMonoidHom) := by
  letI : (V.subgroupOf U).FiniteIndex := subgroupOf_finiteIndex G U V hU hV
  let φ : V.subgroupOf U →* TopologicalAbelianization V :=
    (QuotientGroup.mk' ((commutator V).topologicalClosure)).comp
      (Subgroup.subgroupOfEquivOfLe hVU).toMonoidHom
  let ψ := orbitTopAbelianizationPull G V W hWV hV hW
  have hφ : ψ.comp φ =
      (orbitTransferRaw G V W hWV
        (subgroupOf_finiteIndex G V W hV hW)).comp
          (Subgroup.subgroupOfEquivOfLe hVU).toMonoidHom := by
    ext x
    exact orbitTopAbelianizationPull_mk G V W hWV hV hW
      ((Subgroup.subgroupOfEquivOfLe hVU) x)
  change ψ.comp (MonoidHom.transfer φ) = MonoidHom.transfer _
  rw [transfer_map, hφ]

/-- The contravariant map on topological abelianizations composes along
a tower of open subgroups. -/
theorem orbitTopAbelianizationPull_tower
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (U V W : Subgroup G) (hVU : V ≤ U) (hWV : W ≤ V)
    (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
    (hW : IsOpen (W : Set G)) :
    orbitTopAbelianizationPull G U W (hWV.trans hVU) hU hW =
      (orbitTopAbelianizationPull G V W hWV hV hW).comp
        (orbitTopAbelianizationPull G U V hVU hU hV) := by
  letI : (W.subgroupOf U).FiniteIndex := subgroupOf_finiteIndex G U W hU hW
  letI : (V.subgroupOf U).FiniteIndex := subgroupOf_finiteIndex G U V hU hV
  letI : (W.subgroupOf V).FiniteIndex := subgroupOf_finiteIndex G V W hV hW
  apply MonoidHom.ext
  intro q
  induction q using QuotientGroup.induction_on with | H x =>
    rw [MonoidHom.comp_apply,
      orbitTopAbelianizationPull_mk G U W (hWV.trans hVU) hU hW x,
      orbitTopAbelianizationPull_mk G U V hVU hU hV x]
    have hraw := congrArg (fun F : U →* TopologicalAbelianization W => F x)
      (orbitTopAbelianizationPull_comp_raw G hVU hWV hU hV hW)
    have htower := congrArg (fun F : U →* TopologicalAbelianization W => F x)
      (orbitTransferRaw_tower G U V W hVU hWV
        (subgroupOf_finiteIndex G U W hU hW)
        (subgroupOf_finiteIndex G U V hU hV)
        (subgroupOf_finiteIndex G V W hV hW))
    exact htower.trans hraw.symm


end LeanNTBench.ClassField.Sec6B.IV_6_ex20
