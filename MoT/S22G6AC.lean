import MoT.Sk22Def
import MoT.S22G6AA
import MoT.S22G6AB

/-!
# 22.G6a, part C: field and chord from the half

Text 29-records 104-118. By 19.1 the future half at time zero is one bead of the wedge of weight `2 - k/2` with its filling, which is the
ordinary chord as `K ≥ 8` (part A). The first-hit chart is a Borel function of the bead, and the stage of the chord one of the curve (parts B, A). So field and
chord are read off the half, with the product law. `half_chord_of` is the proof from the conclusion of 19.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S22G6A

open MoT.S29N0 (Chords)

variable {γ : ℝ}

/-- One bead with a field and a curve, as a chain. -/
def oneBead (γ : ℝ) (q : HField × Curve) : Chain (DBead γ 1) := Chain.mk (RawChain.single (DBead.mk γ (q.1, fun _ => q.2)))

theorem measurable_oneBead (γ : ℝ) : Measurable (oneBead γ) :=
  Chain.measurable_mk.comp (RawChain.measurable_single.comp ((DBead.measurable_mk γ 1).comp
    (measurable_fst.prodMk (measurable_pi_iff.2 fun _ => measurable_snd))))

/-- For `k ≤ 2` the half has one bead: field and curve are independent. -/
theorem halfLaw_eq (hk : γ ^ 2 ≤ 2) :
    Sfc.halfLaw γ = ((thickField γ (2 - γ ^ 2 / 2)).prod (Sfc.chordFill γ)).map (oneBead γ) := by
  have e2 : rawWedge γ (2 - γ ^ 2 / 2) = (thickField γ (2 - γ ^ 2 / 2)).map RawChain.single :=
    ite_eq_left (show γ ^ 2 / 2 ≤ 2 - γ ^ 2 / 2 by linarith)
  have hQ : IsProbabilityMeasure (oneCurve (Sfc.chordFill γ)) := inferInstanceAs (IsProbabilityMeasure (Sfc.fillLaw γ))
  have e3 : asProb (Sfc.fillLaw γ) = oneCurve (Sfc.chordFill γ) := asProb_eq (Sfc.fillLaw γ)
  unfold Sfc.halfLaw rawDecorated
  rw [e2, e3, Zip.decorate_single, Measure.map_map (measurable_beads γ 1) Zip.measurable_one]
  congr 1
  funext q
  show Chain.mk (RawChain.map _ (RawChain.single _)) = Chain.mk (RawChain.single _)
  congr 1
  funext n
  by_cases hn : n = 0 <;> simp [RawChain.map, RawChain.single, hn]

/-- **22.G6a from the conclusion of 19.1.** -/
theorem half_chord_of (hγ : γ ∈ Ioo 0 2) (hk : γ ^ 2 ≤ 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}
    {r : Ω → RawChain (Dec hWin 1)} (hr : AEMeasurable r P)
    (hH : ∀ᵐ x ∂P, Sfc.IsHalf γ (h x) (Sfc.quantumCurve γ (h x) (ξ x)) 0 .right (r x)) (hl : P.map (fun x => beads γ (r x)) = Sfc.halfLaw γ) :
    ∃ (h₀ : Ω → HField) (X : Ω → Stage), Sk22.HalfChord γ P h ξ h₀ X := by
  obtain ⟨h8, hfill⟩ := fill_eq hγ hk
  obtain ⟨hrd, hch⟩ := rd_law (K := Sfc.kappa' γ) (by linarith)
  obtain ⟨D, R, hD, hR, hDR, hae⟩ := exists_slice (W := 2 - γ ^ 2 / 2) hγ (by linarith)
  obtain ⟨f, hf, hf1⟩ := exists_only (X := DBead γ 1)
  set μ := thickField γ (2 - γ ^ 2 / 2) with hμ
  set ν := chordal (Sfc.kappa' γ) .bare with hν
  have hνp : IsProbabilityMeasure ν := by rw [← hfill]; infer_instance
  -- field and curve as a function of the chain
  let Φ : Chain (DBead γ 1) → HField × Curve := fun C => ((R (f C)).1, (R (f C)).2 0)
  have hΦ : Measurable Φ := (measurable_fst.comp (hR.comp hf)).prodMk ((measurable_pi_apply 0).comp (measurable_snd.comp (hR.comp hf)))
  have hC : AEMeasurable (fun x => beads γ (r x)) P := (measurable_beads γ 1).comp_aemeasurable hr
  have hlaw : Sfc.halfLaw γ = (μ.prod ν).map (oneBead γ) := by rw [halfLaw_eq hk, hfill]
  have g1 : ∀ᵐ q ∂μ.prod ν, DBead.mk γ (q.1, fun _ : Fin 1 => q.2) ∈ D ∧ R (DBead.mk γ (q.1, fun _ => q.2)) = (q.1, fun _ => q.2) :=
    (Measure.quasiMeasurePreserving_fst.ae hae).mono fun q hq => hq _
  have g2 : ∀ᵐ q ∂μ.prod ν, q.2 ∈ Chords := Measure.quasiMeasurePreserving_snd.ae hch
  have hΦo : ∀ᵐ q ∂μ.prod ν, Φ (oneBead γ q) = q := by
    filter_upwards [g1] with q hq
    show ((R (f (oneBead γ q))).1, (R (f (oneBead γ q))).2 0) = q
    rw [show f (oneBead γ q) = _ from hf1 _, hq.2]
  have hpair : P.map (fun x => Φ (beads γ (r x))) = μ.prod ν := by
    have h1 : P.map (fun x => Φ (beads γ (r x))) = (P.map fun x => beads γ (r x)).map Φ :=
      (AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hC).symm
    rw [h1, hl, hlaw, Measure.map_map hΦ (measurable_oneBead γ)]
    exact (Measure.map_congr hΦo).trans Measure.map_id
  have hΦC : AEMeasurable (fun x => Φ (beads γ (r x))) P := hΦ.comp_aemeasurable hC
  -- the good chains
  set G : Set (Chain (DBead γ 1)) := {C | ∃ b ∈ D, C = Chain.mk (RawChain.single b)} ∩ Φ ⁻¹' (Prod.snd ⁻¹' Chords) with hG
  have hGm : MeasurableSet G := (measurable_only hD).inter (hΦ (measurable_snd S29N0.measurableSet_chords))
  have hGae : ∀ᵐ x ∂P, beads γ (r x) ∈ G := by
    refine ae_of_ae_map hC ?_
    rw [hl, hlaw]
    refine (ae_map_iff (measurable_oneBead γ).aemeasurable hGm).2 ?_
    filter_upwards [g1, g2, hΦo] with q a1 a2 a3
    exact ⟨⟨_, a1.1, rfl⟩, by show (Φ (oneBead γ q)).2 ∈ Chords; rw [a3]; exact a2⟩
  have hfst : HasLawOn P (fun x => (Φ (beads γ (r x))).1) μ := by
    refine ⟨measurable_fst.comp_aemeasurable hΦC, ?_⟩
    have h1 : P.map (fun x => (Φ (beads γ (r x))).1) = (P.map fun x => Φ (beads γ (r x))).map Prod.fst :=
      (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hΦC).symm
    rw [h1, hpair, Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : HasLawOn P (fun x => (Φ (beads γ (r x))).2) ν := by
    refine ⟨measurable_snd.comp_aemeasurable hΦC, ?_⟩
    have h1 : P.map (fun x => (Φ (beads γ (r x))).2) = (P.map fun x => Φ (beads γ (r x))).map Prod.snd :=
      (AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hΦC).symm
    rw [h1, hpair, Measure.map_snd_prod, measure_univ, one_smul]
  have hPp : IsProbabilityMeasure P := by
    have h1 : IsProbabilityMeasure (P.map fun x => (Φ (beads γ (r x))).2) := by rw [hsnd.2]; exact hνp
    exact (Measure.isProbabilityMeasure_map_iff hsnd.1).1 h1
  have hind : IndepFun (fun x => (Φ (beads γ (r x))).1) (fun x => (Φ (beads γ (r x))).2) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hfst.1 hsnd.1, hfst.2, hsnd.2]
    exact hpair
  refine ⟨fun x => (Φ (beads γ (r x))).1, fun x => rd (Φ (beads γ (r x))).2, hfst, ⟨measurable_rd.comp_aemeasurable hsnd.1, ?_⟩,
    hind.comp measurable_id measurable_rd, ?_⟩
  · have h1 : P.map (fun x => rd (Φ (beads γ (r x))).2) = (P.map fun x => (Φ (beads γ (r x))).2).map rd :=
      (AEMeasurable.map_map_of_aemeasurable measurable_rd.aemeasurable hsnd.1).symm
    rw [h1, hsnd.2, hrd]
  · filter_upwards [hGae, hH] with x ⟨⟨b, hb, hbx⟩, hc⟩ hx
    have hfb : f (beads γ (r x)) = b := by rw [hbx, hf1]
    have hp : (rd (Φ (beads γ (r x))).2).path = (R b).2 0 := by
      rw [(rd_drives hc).path]; show (R (f (beads γ (r x)))).2 0 = _; rw [hfb]
    have h0 : (Φ (beads γ (r x))).1 = (R b).1 := by show (R (f (beads γ (r x)))).1 = _; rw [hfb]
    obtain ⟨n, l, h1, h2⟩ := single_iff.1 (show Chain.mk ((r x).map (DBead.mk γ)) = _ from hbx)
    have h1' : (r x n).map (fun q => (q.1, DBead.mk γ q.2)) = some (l, b) := h1
    obtain ⟨⟨l', p⟩, h3, h4⟩ := Option.map_eq_some_iff.1 h1'
    obtain ⟨rfl, hpb⟩ := Prod.mk.inj h4
    have h5 : ∀ m, m ≠ n → r x m = none := fun m hm => Option.map_eq_none_iff.1 (show (r x m).map (fun q => (q.1, DBead.mk γ q.2)) = none from h2 m hm)
    obtain ⟨a, ha, he⟩ := (DBead.mk_eq_iff γ p (R b)).1 (hpb.trans (hDR b hb).symm)
    refine ⟨l', ?_⟩
    have h6 := half_mul hx h3 h5 ha
    rw [← he] at h6
    have h7 : ((Φ (beads γ (r x))).1, fun _ : Fin 1 => (rd (Φ (beads γ (r x))).2).path) = R b := by
      rw [hp, h0]
      exact Prod.ext rfl (funext fun i => by rw [Subsingleton.elim i 0])
    rw [h7]
    exact h6

end MoT.S22G6A
