import MoT.S28C4H
import MoT.Sk15Join

/-!
# Piece 28.C4, part I: clause 1 of the theorem
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C4

open MoT.For MoT.S28C1 MoT.S28C3 MoT.S13C0 MoT.S13C2 MoT.Anc MoT.Sk13

variable {γ ρ₁ ρ₂ : ℝ}

/-- **Clause 1**: left exterior, middle with its traversals, right exterior are independent wedges. -/
theorem joint (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    HasLawOn (counterWedge γ ρ₁ ρ₂) (fun r => (exterior γ .left r, beads γ (Sk28.mid γ r), exterior γ .right r))
      ((wedge₀ γ (sideW γ ρ₁)).prod (((Sk28.critOut γ).map (beads γ)).prod (wedge₀ γ (sideW γ ρ₂)))) := by
  have hP := prob_line hγ h₁ h₂
  have hC := prob_critical hγ
  have hO := prob_one (critical (dual (γ ^ 2)))
  have hK : 0 < dual (γ ^ 2) := by have := hγ.1; unfold dual; positivity
  obtain ⟨n, v, f, i, j, Fr⟩ := exists_frame hγ h₁ h₂
  have hF : IsProbabilityMeasure (fanLaw γ v) := (SRO4.fanLaw_spec hγ v Fr.pos).2.1
  obtain ⟨G, hG, hGae, hgood, -⟩ := S13C2.sectors_measurable hγ v Fr.pos
  obtain ⟨S⟩ := exists_Sel (V := hWin) γ (measurable_walls i) hG fun c hc => hgood c hc i
  obtain ⟨g, hg, g1, g2, g3⟩ := chain_law hγ h₁ h₂ Fr (goodL_of_sel S (measurable_walls i))
  set D := rawDecorated γ (∑ i, v i) (fanLaw γ v)
  -- the sectors of the frame
  have t1 := law_trans (MoT.Sk15.join_15_text_fan γ hγ n v Fr.pos).1 Fr.tri
  let E : RawChain (Dec hWin n) → Chain (Bead γ) × Chain (Bead γ) := fun R =>
    ((triple γ ρ₁ ρ₂ i j fun a => sector γ a R).1, (triple γ ρ₁ ρ₂ i j fun a => sector γ a R).2.2)
  have hD : ∀ᵐ R ∂D, sector γ i R = plainBeads γ (S.out R) := by
    have hpos : 0 < ∑ i, v i := by rw [Fr.sum]; exact midW_sum hγ h₁ h₂
    have a1 : ∀ᵐ c ∂asProb (fanLaw γ v), c ∈ G := by unfold asProb; rwa [ite_eq_left hF]
    filter_upwards [ae_reg hγ hpos (fanLaw γ v), S15O1.ae_beads (γ := γ) (W := ∑ i, v i) hG a1] with R b1 b2
    exact (sector_chain (labelled_forget b1.labels) i fun k l h c hk => hgood c (b2 k l h c hk) i).2 _
      (S.data_of (labelled_forget b1.labels) b2 fun c _ => gap_ne c)
  have t2 := S15B51.law_comp t1 (measurable_turnIn (A := Chain (Bead γ)) (B := Chain (Bead γ)) (C := Chain (Bead γ)))
  rw [turnIn_law] at t2
  have t3 : HasLawOn D (fun R => (E R, plainBeads γ (S.out R)))
      (((wedge₀ γ (sideW γ ρ₁)).prod (wedge₀ γ (sideW γ ρ₂))).prod (wedge γ (midW γ))) :=
    law_congr t2 (hD.mono fun R hR => Prod.ext rfl hR)
  -- the critical chords in the list
  have t4 := joint_deco hγ (midW_pos hγ) (μ := oneCurve (critical (dual (γ ^ 2)))) (S13R1.inv_chord hK) (S.meas_out (measurable_walls i)) t3
  have t5 : HasLawOn (sample γ ρ₁ ρ₂) (fun ω => (frameChain f ω, chords S.D' g f ω))
      (D.prod (Measure.infinitePi fun _ : ℕ => asProb (oneCurve (critical (dual (γ ^ 2)))))) := ⟨g2.aemeasurable, g3⟩
  have t6 := S15B51.law_comp (law_trans t5 t4) (measurable_turnOut (A := Chain (Bead γ)) (B := Chain (DBead γ 1)) (C := Chain (Bead γ)))
  have pc1 : IsProbabilityMeasure ((rawDecorated γ (midW γ) (oneCurve (critical (dual (γ ^ 2))))).map (beads γ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_beads γ 1).aemeasurable).2 inferInstance
  rw [turnOut_law] at t6
  -- back to the wedge
  let F : RawChain (Dec hWin 1) → Chain (Bead γ) × Chain (DBead γ 1) × Chain (Bead γ) := fun r =>
    ((E (r.map (onCurves (fam f)))).1, beads γ (mk f S g r), (E (r.map (onCurves (fam f)))).2)
  have mX : Measurable fun ω : (RawChain HField × (ℕ → Curve)) × (ℕ → ℕ → Curve) => chainOne ω.1 := measurable_chainOne.comp measurable_fst
  have t7 : HasLawOn (sample γ ρ₁ ρ₂) (fun ω => F (chainOne ω.1))
      ((wedge₀ γ (sideW γ ρ₁)).prod (((Sk28.critOut γ).map (beads γ)).prod (wedge₀ γ (sideW γ ρ₂)))) := by
    have e : (fun ω : (RawChain HField × (ℕ → Curve)) × (ℕ → ℕ → Curve) => F (chainOne ω.1)) =
        fun ω => turnOut (E (frameChain f ω), dress γ S.out (frameChain f ω, chords S.D' g f ω)) := by
      funext ω
      show ((E ((chainOne ω.1).map _)).1, beads γ (mk f S g (chainOne ω.1)), (E ((chainOne ω.1).map _)).2) = _
      rw [mk_sample, onCurves_chainOne]
      rfl
    rw [e]; exact t6
  have mΦ := measurable_onCurves f Fr.meas
  have hΦ : ((sample γ ρ₁ ρ₂).map fun ω => chainOne ω.1).map (fun r => r.map (onCurves (fam f))) = D := by
    rw [Measure.map_map mΦ mX]
    have h1 := congrArg (Measure.map Prod.fst) g3
    rw [Measure.map_map measurable_fst g2, Measure.map_fst_prod, measure_univ, one_smul] at h1
    rw [← h1]
    congr 1
    funext ω
    exact onCurves_chainOne f ω.1
  have t8 : AEMeasurable F ((sample γ ρ₁ ρ₂).map fun ω => chainOne ω.1) := by
    have hE : AEMeasurable E D := measurable_fst.comp_aemeasurable t3.1
    rw [← hΦ] at hE
    have h1 := hE.comp_aemeasurable mΦ.aemeasurable
    exact (measurable_fst.comp_aemeasurable h1).prodMk
      (((measurable_beads γ 1).comp (measurable_mk f S g Fr.meas hg)).aemeasurable.prodMk (measurable_snd.comp_aemeasurable h1))
  have t9 := law_back mX t8 t7
  rw [sample_counter hγ h₁ h₂] at t9
  refine law_congr t9 ?_
  have hGc : ∀ᵐ c ∂adjLaw (dual (γ ^ 2)) ρ₁ ρ₂, f c ∈ G := ae_of_ae_map Fr.meas.aemeasurable (by rw [Fr.law]; exact hGae)
  filter_upwards [ae_chain hγ h₁ h₂ Fr, ae_curves hγ h₁ h₂ hGc, ae_curves hγ h₁ h₂ g1] with r H a1 a2
  have e1 := H.triple_eq Fr.nonneg
  have e2 : beads γ (mk f S g r) = beads γ (Sk28.mid γ r) := middle_unique H.shapes (mk_isMiddle f S g H a1 a2) H.isMiddle_mid
  show ((triple γ ρ₁ ρ₂ i j fun a => sector γ a _).1, _, (triple γ ρ₁ ρ₂ i j fun a => sector γ a _).2.2) = _
  rw [e1, e2]

end MoT.S28C4
