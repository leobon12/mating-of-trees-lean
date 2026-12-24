import IGBlueprint.Lib.N19_4FinLower
import IGBlueprint.Lib.N63_1FinRun
import MoT.S28C1D
import MoT.S28C1E

/-!
# Piece 28.C1: the pieces between the walls are independent critical chords

`critical_between`: if the pieces of `c' = c.map exchange` in the gaps of `(L, R)` are independent critical chords in the charts of the
library, the pieces of `c` in the sense of `IsPiece` are independent critical chords, whatever chart is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S28C1

open IGBlueprint IGBlueprint.Lib MoT.For
open IGBlueprint.Lib.N17_1Fin (Front measurable_piece)
open IGBlueprint.Lib.N17_2Layout (mapK mapK_of measurable_mapK inChart_eq)
open IGBlueprint.Lib.N17_3Fin (Scaled)

variable {K : ℝ} {L R : Curve}

/-- The change of the end, as a map of curves. -/
def ex (c : Curve) : Curve := c.map exchange

theorem measurable_ex : Measurable ex := N61_1.measurable_cmap N17_2Rev.continuous_exchange

theorem ex_ex (c : Curve) : ex (ex c) = c := by
  have hK : IsCompact (univ : Set Sph) := isCompact_univ
  unfold ex
  rw [N17_2Chart.map_map (K := univ) (L := univ) hK hK (subset_univ _) N17_2Rev.continuous_exchange.continuousOn (mapsTo_univ _ _)
    N17_2Rev.continuous_exchange.continuousOn]
  have : exchange ∘ exchange = id := funext N3_2.exchange_exchange
  rw [this]; exact N1_1.map_id c

/-- **Reading a chart backwards.** -/
theorem chart_inverse {Q : Measure Curve} [IsProbabilityMeasure Q] (hQ : ∀ᵐ c ∂Q, halfChord c) {F : SphereMap}
    (hF : ContinuousOn F (closure half)) (hi : InjOn F (closure half)) :
    ∃ g : Curve → Curve, Measurable g ∧ (inChart F Q).map g = Q ∧
      ∀ᵐ d ∂inChart F Q, d.map (InverseOn F (closure half)) = g d ∧
        halfChord (d.map (InverseOn F (closure half))) ∧ (d.map (InverseOn F (closure half))).map F = d := by
  have hK : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
  have hinv := N14_1.continuousOn_inverseOn hK hF hi
  have key : ∀ c : Curve, c.trace ⊆ closure half → (c.map F).map (InverseOn F (closure half)) = c := fun c hc => by
    rw [N17_2Chart.map_map hK (hK.image_of_continuousOn hF) hc hF (mapsTo_image _ _) hinv]
    refine (N17_2Chart.map_congr hc fun z hz => ?_).trans (N1_1.map_id c)
    have h := Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ F x = F z) ⟨z, hz, rfl⟩
    exact hi h.1 hz h.2
  have hm := measurable_mapK hF
  have ht : ∀ᵐ c ∂Q, c.trace ⊆ closure half := hQ.mono fun c h => h.2.2
  have : Nonempty Curve := ⟨Curve.const pole⟩
  obtain ⟨g, h1, h2, h3⟩ := AeFactor.ae_factor (P := Q) hm (φ := id) measurable_id
    (ψ := fun d => d.map (InverseOn F (closure half))) (ht.mono fun c hc => by rw [mapK_of hc, key c hc]; rfl)
  refine ⟨g, h1, ?_, ?_⟩
  · rw [inChart_eq ht, Measure.map_map h1 hm]
    exact (Measure.map_congr (h3.mono fun c h => h.symm)).trans Measure.map_id
  · rw [inChart_eq ht]
    refine h2.and (AeFactor.ae_map_of_ae hm (hQ.mono fun c hc => ?_))
    rw [mapK_of hc.2.2, key c hc.2.2]
    exact ⟨hc, rfl⟩

/-- The law of the piece of a gap, seen from the other end, in any chart. -/
theorem gap_law {Q : Measure Curve} (hQ : Scaled Q) {C : Chamber} (hC : C.gap L R) (hm : C.marked) {F : SphereMap}
    (hF : StripChart F (exH '' C.U) (exH C.enter) (exH C.leave)) : (inChart C.chart Q).map ex = inChart F Q := by
  have hK : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
  have hs := N17_3Fin.chart_spec hm
  have hU := gap_half hC
  have h1 := N17_2Comp.stripChart_comp N17_2Comp.pole_not_mem_half (N17_3Fin.mob_strip N16_1Fin.mob_exchange) hs hU
  have hU' : exH '' C.U ⊆ half := by rw [← exH_half]; exact image_mono hU
  let D : Chamber := ⟨exH '' C.U, exH C.enter, exH C.leave⟩
  have e1 : inChart F Q = inChart (exchange ∘ C.chart) Q :=
    (hQ.chart (C := D) hU' hF).trans (hQ.chart (C := D) hU' h1).symm
  have hcm := measurable_mapK hs.1.1.2
  rw [e1, inChart_eq hQ.trace, Measure.map_map measurable_ex hcm]
  refine Measure.map_congr (hQ.trace.mono fun c hc => ?_)
  show (mapK C.chart c).map exchange = _
  rw [mapK_of hc, N17_2Chart.map_map hK (hK.image_of_continuousOn hs.1.1.2) hc hs.1.1.2 (mapsTo_image _ _)
    N17_2Rev.continuous_exchange.continuousOn]

theorem gap_marked {c : Curve} (h : frontierOrder L R c) {C : Chamber} (hC : C.gap L R) : C.marked := by
  obtain ⟨f, hf, -⟩ := N47_2Fin.gap_fits h hC
  exact ⟨_, N15_7Fin.chart_exchange hf⟩

theorem indep_ex {n : ℕ} {f : Fin n → Curve → Curve} (hf : ∀ i, Measurable (f i)) {μ : Measure Curve} (h : iIndepFun f μ) :
    iIndepFun (fun i c => f i (ex c)) (μ.map ex) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro S sets hsets
  have hm : ∀ i, Measurable fun c => f i (ex c) := fun i => (hf i).comp measurable_ex
  rw [Measure.map_apply measurable_ex (Finset.measurableSet_biInter _ fun i hi => hm i (hsets i hi))]
  refine Eq.trans ?_ ((h S hsets).trans (Finset.prod_congr rfl fun i hi => ?_))
  · congr 1
    ext c; simp [ex_ex]
  · rw [Measure.map_apply measurable_ex (hm i (hsets i hi))]
    congr 1
    ext c; simp [ex_ex]

/-- **The pieces between the walls.** -/
theorem critical_between (hK : 4 < K) (hQ : ∀ᵐ c ∂critical K, halfChord c) {θ : Measure Curve} [IsProbabilityMeasure θ]
    (h1 : independentPieces θ {C | C.gap L R} fun C => inChart C.chart (critical K))
    (h2 : ∀ᵐ c ∂θ.map ex, Front L R (c.map exchange) ∧ NoSimplePiece c ∧ halfChord c) :
    CriticalBetween K (swap L R) (θ.map ex) := by
  have hK0 : 0 < K := by linarith
  have hS : Scaled (critical K) := N19_4Fin.scaled_adj' hK0 _ _
  have hPQ : IsProbabilityMeasure (critical K) := N3_2.prob_adj hK0 _ _
  have hP : IsProbabilityMeasure (θ.map ex) := (Measure.isProbabilityMeasure_map_iff measurable_ex.aemeasurable).2 inferInstance
  obtain ⟨c₀, h0, -⟩ := h2.exists
  -- one piece
  have key : ∀ p, IsPiece half (pair (swap L R)) p → ∃ C : Chamber, ∃ g : Curve → Curve, C.gap L R ∧ p.U = exH '' C.U ∧ Measurable g ∧
      (∀ᵐ c ∂θ.map ex, pieceRead p c = g (ex (C.piece (ex c)))) ∧
      HasLawOn (θ.map ex) (pieceRead p) (critical K) ∧
      ∀ᵐ c ∂θ.map ex, IsChord half (pt 0) pole (pieceRead p c) ∧ (pieceRead p c).map p.F = c.inBlock p.U := by
    intro p hp
    obtain ⟨C, hC, hU, hF, -⟩ := piece_gap h0 hp
    have hF' := hF
    rw [hU] at hF'
    obtain ⟨g, hg, hgl, hga⟩ := chart_inverse hQ hF.1.1.2 hF.2
    have hE : Measurable fun c => ex (C.piece (ex c)) := measurable_ex.comp ((measurable_piece C).comp measurable_ex)
    have hEl : (θ.map ex).map (fun c => ex (C.piece (ex c))) = inChart p.F (critical K) := by
      have hCl : θ.map C.piece = inChart C.chart (critical K) := (h1.1 C hC).2
      rw [← gap_law hS hC (gap_marked h0.order hC) hF', ← hCl, Measure.map_map hE measurable_ex,
        Measure.map_map measurable_ex (measurable_piece C)]
      congr 1
      funext c; simp [ex_ex]
    have hb : ∀ᵐ c ∂θ.map ex, c.inBlock p.U = ex (C.piece (ex c)) := by
      filter_upwards [h2] with c ⟨a1, a2, a3⟩
      have hne : c.start ≠ c.finish := by rw [a3.1, a3.2.1]; exact OnePoint.coe_ne_infty _
      obtain ⟨φ, hφ⟩ := exists_timed hne
      obtain ⟨s, t, hs⟩ := exists_span a1.order hφ hC
      have := hs.block a1.order hφ hC a2
      rw [hU]
      show _ = ex (C.piece (c.map exchange))
      rw [← this]; exact (ex_ex _).symm
    have hga' := ae_of_ae_map hE.aemeasurable (hEl.symm ▸ hga)
    have e : ∀ᵐ c ∂θ.map ex, pieceRead p c = g (ex (C.piece (ex c))) := by
      filter_upwards [hb, hga'] with c a1 a2
      unfold pieceRead; rw [a1]; exact a2.1
    refine ⟨C, g, hC, hU, hg, e, ⟨(hg.comp hE).aemeasurable.congr (e.mono fun _ h => h.symm), ?_⟩, ?_⟩
    · rw [Measure.map_congr e, ← hgl, ← hEl, Measure.map_map hg hE]; rfl
    · filter_upwards [hb, hga'] with c a1 a2
      unfold pieceRead; rw [a1]; exact a2.2
  refine ⟨hP, fun p hp => ?_, fun n f hf hp => ?_⟩
  · obtain ⟨C, g, -, -, -, -, h3, h4⟩ := key p hp
    exact ⟨h3, h4⟩
  · choose C g hC hU hg e _ _ using fun i => key (f i) (hp i)
    have hinj : Function.Injective C := fun i j hij => hf (by show (f i).U = (f j).U; rw [hU i, hU j, hij])
    have h3 := indep_ex (fun i => measurable_piece (C i)) (h1.2 n C hinj hC)
    have h4 := h3.comp (fun i => g i ∘ ex) fun i => (hg i).comp measurable_ex
    exact h4.congr fun i => (e i).mono fun _ h => h.symm

end MoT.S28C1
