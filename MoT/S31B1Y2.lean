import MoT.S31B1Y

/-!
# Piece 31.B1, part Y2: the map is conformal on every open piece (deterministic)

`edge_zero`: a function on an open set `A` which is holomorphic on a circle disk in `A` and vanishes at the chord vanishes on the disk, if the boundary of
the disk meets `A`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Classical

namespace MoT.S31B1

open MoT.For MoT.Zip MoT.Sk28 MoT.Sk31 MoT.S28C1 MoT.S33J1 MoT.S31B3 MoT.S34J1

variable {γ : ℝ} {x x' : HField × Curve} {u : ℝ≥0} {d d' : CutData} {φ φ' : Side → Pos → Pos} {e : Side} {U' A : Set ℂ} {b' : Sweep}

theorem edge_zero (hb : IsBubble (capOf x'.2) e U' b') (ho : b'.op = ⊥) (hA : IsOpen A) (hU : IsOpen U') (hUA : U' ⊆ A) {D : ℂ → ℂ} (hc : ContinuousOn D A)
    (hd : DifferentiableOn ℂ D U') (h0 : ∀ z ∈ A, z ∈ range (capOf x'.2).η → D z = 0) (hne : (A ∩ frontier U').Nonempty) : ∀ z ∈ U', D z = 0 := by
  obtain ⟨z₀, hz₀, hf⟩ := hne
  obtain ⟨⟨hL, hB⟩, hl⟩ := chart_local hb.chart
  have hAs : IsOpen (pt '' A) := OnePoint.isOpenEmbedding_coe.isOpenMap _ hA
  -- a real point whose image is in `A`
  obtain ⟨y₀, hy₀⟩ : ∃ y : ℝ, b'.F (realPt y) ∈ pt '' A := by
    have h1 := mem_shut (frontier_subset_closure hf)
    rw [N77_3Fin.closure_eq hb.chart] at h1
    obtain ⟨p, hp, e⟩ := h1
    have hpA : b'.F p ∈ pt '' A := by rw [e]; exact mem_image_of_mem _ hz₀
    rcases S35S4B.closed_cases hp with ⟨w, hw, rfl⟩ | ⟨y, rfl⟩ | rfl
    · obtain ⟨w', hw', e'⟩ : b'.F (pt w) ∈ pt '' U' := hb.chart.1.2.2.1.mapsTo (mem_image_of_mem _ hw)
      obtain rfl := S33P4.pt_inj (e'.trans e)
      rw [hU.frontier_eq] at hf
      exact absurd hw' hf.2
    · exact ⟨y, hpA⟩
    · have t1 : Tendsto realPt atTop (𝓝[closure half] pole) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun y => N9_8.realPt_mem_closure_half y⟩
        have h2 : Tendsto (fun y : ℝ => (y : ℂ)) atTop (cocompact ℂ) := Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact.mono_left atTop_le_cocompact
        rw [← coclosedCompact_eq_cocompact] at h2
        exact OnePoint.tendsto_coe_infty.comp h2
      exact (((hb.chart.2 _ hp).tendsto.comp t1).eventually (hAs.mem_nhds hpA)).exists
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ z ∈ Metric.ball (y₀ : ℂ) r, 0 ≤ z.im → b'.F (pt z) ∈ pt '' A := by
    have hcl : ContinuousOn (fun z : ℂ => b'.F (pt z)) {z | 0 ≤ z.im} := hb.chart.2.comp OnePoint.continuous_coe.continuousOn fun z hz => by
      rcases lt_or_eq_of_le (show 0 ≤ z.im from hz) with h | h
      · exact subset_closure (mem_image_of_mem _ h)
      · have e1 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h.symm)
        rw [e1]; exact N9_8.realPt_mem_closure_half _
    have h1 := (hcl (y₀ : ℂ) (by simp)).preimage_mem_nhdsWithin (hAs.mem_nhds hy₀)
    obtain ⟨r, hr, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    exact ⟨r, hr, fun z hz hz' => h2 ⟨hz, hz'⟩⟩
  have hval : ∀ z ∈ Metric.ball (y₀ : ℂ) r, 0 ≤ z.im → pt (localCoord b'.F z) = b'.F (pt z) ∧ localCoord b'.F z ∈ A := fun z hz hz' => by
    obtain ⟨w, hw, e⟩ := hball z hz hz'
    have : localCoord b'.F z = w := by show value (b'.F (pt z)) = w; rw [← e]; rfl
    rw [this]; exact ⟨e, hw⟩
  have hcl : ContinuousOn (localCoord b'.F) ({z | 0 ≤ z.im} ∩ Metric.ball (y₀ : ℂ) r) := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 ?_
    refine ContinuousOn.congr (f := fun z => b'.F (pt z)) ?_ fun z hz => (hval z hz.2 hz.1).1
    refine hb.chart.2.comp OnePoint.continuous_coe.continuousOn fun z hz => ?_
    rcases lt_or_eq_of_le (show 0 ≤ z.im from hz.1) with h | h
    · exact subset_closure (mem_image_of_mem _ h)
    · have e1 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h.symm)
      rw [e1]; exact N9_8.realPt_mem_closure_half _
  have hdc : DifferentiableOn ℂ (D ∘ localCoord b'.F) IGBlueprint.H := hd.comp hL hB.mapsTo
  have hreal : ∀ z ∈ Metric.ball (y₀ : ℂ) r, z.im = 0 → D (localCoord b'.F z) = 0 := fun z hz hz' => by
    obtain ⟨h1, h2⟩ := hval z hz hz'.ge
    refine h0 _ h2 ?_
    have e1 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using hz')
    have h3 : b'.F (pt z) = pt ((capOf x'.2).η (b'.T z.re)) := by rw [e1]; exact hb.swept _ (op_lt ho _)
    exact ⟨_, (S33P4.pt_inj (h1.trans h3)).symm⟩
  have key := QuantumZipper.CA.eqOn_const_of_eq_const_on_Ioo (g := D ∘ localCoord b'.F) (x := y₀) (r := r) (hdc.mono inter_subset_left)
    (hc.comp hcl fun z hz => (hval z hz.2 hz.1).2) (fun z hz hz' => by show (D _).im = 0; rw [hreal z hz hz']; rfl)
    (a := y₀ - r) (b := y₀ + r) (by linarith) (c := 0) fun t ht => by
      have h1 : (t : ℂ) ∈ Metric.ball (y₀ : ℂ) r := by
        rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith [ht.1, ht.2]
      exact ⟨h1, hreal _ h1 (by simp)⟩
  -- a point of the half-plane in the ball
  let w₀ : ℂ := y₀ + (r / 2 : ℝ) * Complex.I
  have hw₀ : w₀ ∈ IGBlueprint.H := by show 0 < (w₀).im; simp [w₀]; linarith
  have hw₁ : w₀ ∈ Metric.ball (y₀ : ℂ) r := by
    rw [Metric.mem_ball, Complex.dist_eq, show w₀ - y₀ = (r / 2 : ℝ) * Complex.I by simp [w₀], norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  have hz := (hdc.analyticOnNhd S31B4.isOpen_H).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_halfSpace_im_gt 0).isPreconnected hw₀
    (by filter_upwards [(S31B4.isOpen_H.inter Metric.isOpen_ball).mem_nhds ⟨hw₀, hw₁⟩] with z hz using key z ⟨le_of_lt (show 0 < z.im from hz.1), hz.2⟩)
  intro z hz'
  obtain ⟨w, hw, rfl⟩ := hB.surjOn hz'
  exact hz hw

theorem Both.eq_piece (B : Both γ x x' u d d' φ φ') {q : ℂ → ℂ} (hc : ContinuousOn q (closure (midOpen x'.2))) (hq : EqOn q (onChord γ x x' u) (range (capOf x'.2).η))
    (hD : ∀ e U' b', IsBubble (capOf x'.2) e U' b' → b'.op = ⊥ → ∃ U ψ, Partner γ x x' u e U' U ψ ∧ EqOn q ψ (closure U'))
    {p' : Piece} (hp' : IsPiece half (wall x'.2) p') : DifferentiableOn ℂ q (pt ⁻¹' p'.U) ∧ InjOn q (pt ⁻¹' p'.U) ∧ MapsTo q (pt ⁻¹' p'.U) IGBlueprint.H ∧
    restrictField (win (pt ⁻¹' p'.U)) x'.1 = chg γ (win (pt ⁻¹' p'.U)) q x.1 := by
  have R' := B.ready'
  obtain ⟨Q, h1, h2, h3, h4, h5⟩ := B.piece_map hp'
  have hA := piece_isOpen hp'
  have hAm : pt ⁻¹' p'.U ⊆ midOpen x'.2 := fun z hz => mem_iUnion₂.2 ⟨p', hp', hz⟩
  obtain ⟨⟨hL, hB⟩, -⟩ := piece_chart hp'
  have hAc : IsPreconnected (pt ⁻¹' p'.U) := by
    rw [← hB.image_eq]; exact (convex_halfSpace_im_gt 0).isPreconnected.image _ hL.continuousOn
  have hcA : ContinuousOn (fun z => Q z - q z) (pt ⁻¹' p'.U) := h1.continuousOn.sub (hc.mono (hAm.trans subset_closure))
  obtain ⟨z₁, hz₁, hr₁⟩ : ∃ z ∈ pt ⁻¹' p'.U, z ∈ range (capOf x'.2).η := by
    have h6 := (R'.shape.through _ hp').1
    have hne : (x'.2.inRegion p'.U).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      simp only [Curve.firstIn, Curve.lastIn, h, Real.sInf_empty, Real.sSup_empty, lt_irrefl] at h6
    obtain ⟨r, hr, hr'⟩ := hne
    obtain ⟨z, -, e⟩ := piece_closed hp' hr'
    refine ⟨z, by show pt z ∈ p'.U; rw [e]; exact hr', ?_⟩
    rw [← S33P4.finite_range R'.drives]
    exact ⟨r, hr, e.symm⟩
  have key : EqOn Q q (pt ⁻¹' p'.U) := fun z hz => by
    by_cases hn : z ∈ range (capOf x'.2).η
    · rw [h5 z hz hn, hq hn]
    obtain ⟨V, hV, hzV, ⟨ρ, hρ, k1, -, -⟩, -⟩ := near R' (mid_H (hAm hz)).le hn
    have hzV' : z ∈ V := k1 ⟨Metric.mem_ball_self hρ, mid_H (hAm hz)⟩
    rcases kinds R' hV with ⟨e, b, hb, ho, -⟩ | ⟨e, b, hb⟩
    swap
    · exact absurd (hAm hz) (disjoint_left.1 (bead_mid R' hb) hzV')
    have hVA : V ⊆ pt ⁻¹' p'.U := image_subset_iff.1 (comp_piece R' hp' hV hzV' hz)
    obtain ⟨U, ψ, hP, hψ⟩ := hD e V b hb ho
    refine sub_eq_zero.1 (edge_zero hb ho hA (comp_open R' hV) hVA hcA
      ((h1.mono hVA).sub (hP.diff.congr fun z hz => hψ (subset_closure hz))) (fun z hz hn => by rw [h5 z hz hn, hq hn, sub_self]) ?_ z hzV')
    by_contra hcon
    have h6 : ∀ w ∈ pt ⁻¹' p'.U, w ∈ closure V → w ∈ V := fun w hw h7 => by
      by_contra h8
      exact hcon ⟨w, hw, by rw [(comp_open R' hV).frontier_eq]; exact ⟨h7, h8⟩⟩
    have hz₂ : z₁ ∉ V := fun h => (S29N0.comp_sub hV h).2 hr₁
    obtain ⟨w, -, h7, h8⟩ := hAc V (closure V)ᶜ (comp_open R' hV) isClosed_closure.isOpen_compl
      (fun w hw => (em (w ∈ closure V)).imp (h6 w hw) id) ⟨z, hz, hzV'⟩ ⟨z₁, hz₁, fun h => hz₂ (h6 _ hz₁ h)⟩
    exact h8 (subset_closure h7)
  refine ⟨h1.congr key.symm, h2.congr key, fun z hz => key hz ▸ h3 hz, ?_⟩
  rw [h4]
  exact S03S2.chg_congr' γ (key.mono (interior_subset : interior (pt ⁻¹' p'.U) ⊆ _)) x.1

end MoT.S31B1
