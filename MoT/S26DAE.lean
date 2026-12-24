import MoT.S26DAC
import MoT.S22G6AB
import MoT.S25JC

/-!
# 26.D, part E: every component has a chart in which the field is fine
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26DA

open MoT.Sfc MoT.Sec25Comp MoT.Sk25 IGBlueprint.Lib

variable {γ : ℝ}

/-- The turn of the plane is `exchange` on the sphere. -/
theorem exchange_turn {w : ℂ} (hw : w ≠ 0) : exchange (pt (turn w)) = pt w := by
  have hn : turn w = -w⁻¹ := rfl
  have h0 : -w⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hw)
  rw [hn]
  show dilation (-1) (if -w⁻¹ = 0 then pole else pt (-w⁻¹)⁻¹) = _
  rw [ite_eq_right h0]
  show pt (((-1 : ℝ) : ℂ) * (-w⁻¹)⁻¹) = _
  congr 1
  rw [inv_neg, inv_inv]; push_cast; ring

/-- The field of a bead, read in a chart of a component of its chord. -/
theorem field_chart {h : PlaneField} {η : Contour} {a : ℝ} {D : Region} {p : Dec hWin 1} {F : SphereMap} {o e : ℝ≥0} {β : ℝ → Sph}
    (hb : BeadPath γ h η a D p F o e β) {c : Curve} {V : Region} (hV : V ∈ c.faces) {χ : SphereMap} (H : RootChart c V χ) :
    chg γ hWin (localCoord χ) (chg γ hWin turn p.1) = chg γ hWin (localCoord (F ∘ χ)) h := by
  obtain ⟨x, y, hc⟩ := hb.bead.chart
  have h1 : Conf (localCoord (F ∘ exchange)) hWin ⊤ := chart_conf hc.1 (S25J.pole_notMem hb) fun _ _ => trivial
  rw [hb.bead.field, chg_comp γ h1 conf_turn, chg_comp γ (h1.comp conf_turn) (H.conf hV)]
  refine S03S2.chg_congr' γ (fun z hz => ?_) h
  have hz' : z ∈ IGBlueprint.H := N4_1.points_hWin ▸ hz
  have hχ : χ (pt z) ∈ V := H.ext.1.2.2.1.mapsTo ⟨z, hz', rfl⟩
  have hs : V ⊆ half := by obtain ⟨z, -, rfl⟩ := hV; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  obtain ⟨w, hw, hwe⟩ := hs hχ
  have hw0 : w ≠ 0 := fun h0 => by
    have h1 : 0 < w.im := hw
    rw [h0] at h1; exact lt_irrefl _ h1
  show value (F (exchange (pt (turn (value (χ (pt z))))))) = value (F (χ (pt z)))
  rw [← hwe]
  show value (F (exchange (pt (turn w)))) = _
  rw [exchange_turn hw0]

/-- **Fine charts.** Almost surely every component of the chord of every bead has, in a suitable chart of the bead, a closed chart with the root at
`∞` in which the field is fine; the times of the filling are the same. -/
theorem fine_charts (hγ : γ ∈ Ioo (√2) 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ D p F o e β, BeadPath γ (h x) η a D p F o e β → ∀ V ∈ (inChord p).faces,
        ∃ p' F' β' V' χ, BeadPath γ (h x) η a D p' F' o e β' ∧ V' ∈ (inChord p').faces ∧ fillStart β' V' = fillStart β V ∧
          fillEnd β' V' = fillEnd β V ∧ RootChart (inChord p') V' χ ∧ chg γ hWin (localCoord (F' ∘ χ)) (h x) ∈ Fine γ := by
  obtain ⟨χ, W, H⟩ := exists_charts (narrow_bigK hγ)
  filter_upwards [ae_chord_in hγ (meas_good0 γ H) (ae_model hγ H) P h ξ hC a, MoT.S25BRC.n25_Fl2_beads hγ P h ξ hC a, S25J.n25_J2 hγ P h ξ hC a]
    with x hS hB hJ
  intro η D p F o e β hb V hV
  have hS' : ∀ᵐ a : ℝ, mulDec γ ((Real.exp a : ℝ) : ℂ) (p.1, fun _ : Fin 1 => (inChord p).map exchange) ∈ Good0 γ χ W :=
    hS D p hb.bead.comp hb.bead.isBlock
  obtain ⟨a₀, ha₀⟩ := hS'.exists
  set s := Real.exp a₀ with hs
  have hs0 : 0 < s := Real.exp_pos _
  have hD := S25J.pole_notMem hb
  obtain ⟨F', o', e', β', hb'⟩ := hB.2.1 D (mulDec γ (s : ℂ) p) hb.bead.comp (S22G6A.block_mul hb.bead.isBlock hD hs0)
  obtain ⟨rfl, rfl⟩ := S25J.same_times hb hb'
  obtain ⟨v, hv, h1, -, -, h4⟩ := hJ D _ F' o e β' p F o e β hb' hb
  have hproj := (hB.2.2 D p F o e β hb).2.2.2.2.1
  have hread : readIn (mulDec γ (s : ℂ) p) = (readIn p).map (dilation s) := by
    have hg : Continuous (atInfinity (mulChart (s : ℂ)⁻¹)) := continuous_mulSph (inv_ne_zero (Complex.ofReal_ne_zero.2 hs0.ne'))
    show (((p.2 0).map (atInfinity (mulChart (s : ℂ)⁻¹))).rev).map exchange = _
    rw [N3_2.rev_map isCompact_univ (subset_univ _) hg.continuousOn]
    exact map_turn _ hs0
  have hch : inChord (mulDec γ (s : ℂ) p) = (inChord p).map (dilation s) := by
    show chordOf _ = _
    rw [hread]; exact S25J.chordOf_dil (S25J.readIn_trace hb) hproj hs0
  have hgood : ((mulDec γ (s : ℂ) (p.1, fun _ : Fin 1 => (inChord p).map exchange)).2 0).map exchange = inChord (mulDec γ (s : ℂ) p) := by
    rw [hch]
    refine (map_turn _ hs0).trans ?_
    rw [N67_1Fin.map_map' N17_2Rev.continuous_exchange.continuousOn N17_2Rev.continuous_exchange.continuousOn,
      show exchange ∘ exchange = id from funext N3_2.exchange_exchange]
    exact congrArg (fun c : Curve => c.map (dilation s)) (N1_1.map_id _)
  obtain ⟨g1, g2⟩ := ha₀
  rw [hgood] at g1
  have hV' := (h4 V).1 hV
  obtain ⟨i, hi⟩ := H.all _ g1 _ hV'
  have hpre : β' ⁻¹' (dilation v '' V) = β ⁻¹' V := by
    ext u
    show β' u ∈ dilation v '' V ↔ β u ∈ V
    rw [h1 u]; exact (S25J.dil_inj hv).mem_set_image
  refine ⟨_, F', β', _, χ i (inChord (mulDec γ (s : ℂ) p)), hb', hV', by unfold fillStart; rw [hpre], by unfold fillEnd; rw [hpre], hi, ?_⟩
  have g3 := g2 i
  rw [hgood] at g3
  have e1 : planeChart χ W i (inChord (mulDec γ (s : ℂ) p)) = localCoord (χ i (inChord (mulDec γ (s : ℂ) p))) := ite_eq_left g1
  rw [e1] at g3
  rw [← field_chart hb' hV' hi]
  exact g3

end MoT.S26DA
