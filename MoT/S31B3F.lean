import MoT.S31B3C
import MoT.S31B3E
import MoT.S33J1I

/-!
# Piece 31.B3, part F: one exterior bead of `x'` and its disk of `x`; the points of a wall

`pair_bead`: every exterior bead of `x'` has a disk of `x` and an identification `ψ` (`Paired`). `wall_once`: the clause `once` of 31.B3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B3

open MoT.For MoT.Zip MoT.Sk31 MoT.S34J1

variable {γ : ℝ} {x x' : HField × Curve} {u : ℝ≥0} {e : Side} {U U' : Set ℂ} {b b' : Sweep} {q : ℂ → ℂ}

theorem bub_bounded (R : Ready γ x u) (hb : IsBubble (capOf x.2) e U b) : Bornology.IsBounded U := by
  obtain ⟨-, t, ht⟩ := bubble_closes hb
  refine S29N0.other_bounded R.drives t ht fun h => ?_
  exact ((S29N0.closing R.drives hb.comp).1 t).2 ⟨h.le, ht⟩

theorem aff_pt (α β y : ℝ) : atInfinity (affChart α β) (realPt y) = realPt (α * y + β) := by
  show pt (affChart α β (y : ℂ)) = _
  rw [S35S4B.aff_real]; rfl

/-- **One exterior bead of `x'`.** -/
theorem pair_bead (R : Ready γ x u) (R' : Ready γ x' u) (T : Triple γ x x' u) (M : MidMap γ x x' u q) (hb' : Bead x' e U' b') :
    ∃ U ψ, Paired γ x x' u q e U' U ψ := by
  obtain ⟨U, b, hb, ht, hmk, -⟩ := T.disk e U' b' hb'.1
  obtain ⟨α, β, hα, hf⟩ := affine_of hmk
  have hi := outer_inj R'.shape (S33J1.open_outer R'.drives hb'.1 hb'.2) hb'.1.chart
  obtain ⟨ψ, hc, hs, g, g1, g2, g3, g4⟩ := exists_bead (β := β) hb'.1.chart hb.chart hi (bub_bounded R hb) hα
  obtain ⟨k1, k2, k3⟩ := bead_conf (γ := γ) (h := x.1) (h' := x'.1) hb'.1.chart hb.chart (bubble_sub hb'.1) (bubble_sub hb) hα g1 g2 g3 g4 hf
  have hF' := N77_3Fin.closure_eq hb'.1.chart
  have times := pair_times R R' T hb hb'.1 ht hα hf
  have hre : ∀ y : ℝ, realPt y ∈ closure half := N9_8.realPt_mem_closure_half
  refine ⟨U, ψ, ⟨b, hb⟩, ht, hc, fun z hzU hzK => ?_, k1, k2, k3, fun t htU htn => ?_⟩
  · obtain ⟨p, hp, hpz, hp'⟩ := bead_edge R' hb' hzU hzK
    set G : Set ℝ := {y | b'.op < (along e y : ℝ) ∧ (b.op < (along e (α * y + β) : ℝ) ∧
      natClock γ x (b.T (α * y + β)) = u + natClock γ x' (b'.T y))} with hG
    have h1 : p ∈ closure (realPt '' G) := by
      refine closure_mono (image_mono ?_) (arc_dense R' hb'.1 times hp')
      rintro y ⟨h1, h2 | h2⟩
      · exact ⟨h1, h2.2.1, h2.2.2.2⟩
      · exact absurd h1 h2.1.not_gt
    set S : Set ℂ := {w | w ∈ closure U' ∧ w ∈ closure (midOpen x'.2) ∧ ψ w = q w} with hS
    have h2 : z ∈ closure S := by
      refine S33P4.closure_plane ?_
      rw [hpz]
      have h3 : ContinuousWithinAt b'.F (realPt '' G) p := (hb'.1.chart.2 p hp).mono (by rintro _ ⟨y, -, rfl⟩; exact hre y)
      refine closure_mono ?_ (h3.mem_closure_image h1)
      rintro _ ⟨_, ⟨y, ⟨y1, y2, y3⟩, rfl⟩, rfl⟩
      have e1 := hb'.1.swept y y1
      refine ⟨(capOf x'.2).η (b'.T y), ⟨?_, trace_mid R' ⟨_, rfl⟩, ?_⟩, e1.symm⟩
      · refine S33P4.closure_plane ?_
        rw [← e1, hF']; exact mem_image_of_mem _ (hre y)
      · refine S33P4.pt_inj ?_
        rw [hs _ (hre y) _ e1.symm, aff_pt, hb.swept _ y2]
        have e2 := M.follows (natClock γ x' (b'.T y))
        rw [R'.clock.2.2.2] at e2
        rw [e2, ← y3, R.clock.2.2.2]
    have hne : (𝓝[S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h2
    have t1 : Tendsto ψ (𝓝[S] z) (𝓝 (ψ z)) := (hc z hzU).mono fun w (hw : w ∈ S) => hw.1
    have t2 : Tendsto q (𝓝[S] z) (𝓝 (q z)) := (M.cont z hzK).mono fun w (hw : w ∈ S) => hw.2.1
    refine tendsto_nhds_unique (t1.congr' ?_) t2
    exact eventually_nhdsWithin_of_forall fun w hw => hw.2.2
  · intro hrest
    have h1 : pt (t : ℂ) ∈ closure (pt '' U') := mem_shut htU
    rw [hF'] at h1
    obtain ⟨p, hp, hpt⟩ := h1
    rcases S35S4B.closed_cases hp with ⟨w, hw, rfl⟩ | ⟨y, rfl⟩ | rfl
    · obtain ⟨w', hw', e'⟩ : b'.F (pt w) ∈ pt '' U' := hb'.1.chart.1.2.2.1.mapsTo (mem_image_of_mem _ hw)
      obtain rfl := S33P4.pt_inj (e'.trans hpt)
      have := bubble_sub hb'.1 hw'
      exact lt_irrefl (0 : ℝ) (by simpa using (show 0 < ((t : ℂ)).im from this))
    · have hy : ((along e y : ℝ) : EReal) ≤ b'.op := not_lt.1 fun h => htn ⟨_, S33P4.pt_inj ((hb'.1.swept y h).symm.trans hpt)⟩
      have hA := S35S4B.affSph_closed β hα
      have hcont : ContinuousOn (fun v : ℝ => b.F (atInfinity (affChart α β) (realPt v))) univ :=
        hb.chart.2.comp ((S35S4B.continuous_affSph β hα).comp N8_1Fin.continuous_realPt).continuousOn fun v _ => hA (hre v)
      have hop : IsOpen (pt '' remains γ x u) := OnePoint.isOpenEmbedding_coe.isOpenMap _ (S29N0.rest_open R.drives _)
      have hB := (continuousOn_univ.1 hcont).isOpen_preimage _ hop
      have hyB : b.F (atInfinity (affChart α β) (realPt y)) ∈ pt '' remains γ x u := ⟨_, hrest, hs _ (hre y) _ hpt.symm⟩
      have hop2 : IsOpen {v : ℝ | along e v < along e y} := isOpen_Iio.preimage (along_cont e)
      have hne : ((fun v : ℝ => b.F (atInfinity (affChart α β) (realPt v))) ⁻¹' (pt '' remains γ x u) ∩ {v : ℝ | along e v < along e y}).Nonempty := by
        have hsg : e.sign * e.sign = 1 := S29N0.sign_sq e
        have h2 : Tendsto (fun r : ℝ => y + e.sign * r) (𝓝[>] 0) (𝓝 y) := by
          have : Continuous fun r : ℝ => y + e.sign * r := by fun_prop
          have h3 := this.tendsto 0
          rw [mul_zero, add_zero] at h3
          exact h3.mono_left nhdsWithin_le_nhds
        obtain ⟨r, h3, h4⟩ := ((h2.eventually (hB.mem_nhds hyB)).and self_mem_nhdsWithin).exists
        refine ⟨_, h3, ?_⟩
        show along e (y + e.sign * r) < along e y
        have : along e (y + e.sign * r) = along e y - r := by unfold along; linear_combination (-r) * hsg
        rw [this]; exact sub_lt_self _ h4
      obtain ⟨v, ⟨hv1, hv2⟩, hv⟩ := ae_meets R' hb'.1 times (hB.inter hop2) hne
      have hv3 : ((along e v : ℝ) : EReal) < b'.op := (EReal.coe_lt_coe_iff.2 hv2).trans_le hy
      obtain ⟨w, hw, hw'⟩ : b.F (atInfinity (affChart α β) (realPt v)) ∈ pt '' remains γ x u := hv1
      rw [aff_pt] at hw'
      rcases hv with hv | ⟨-, hv | ⟨hv, hv'⟩⟩
      · exact absurd hv.1 hv3.not_gt
      · obtain ⟨r, -, h5, -⟩ := hb.bank _ hv
        obtain rfl : w = (r : ℂ) := S33P4.pt_inj (hw'.trans h5)
        have : 0 < ((r : ℂ)).im := S29N0.rest_subset _ _ hw
        simp at this
      · rw [hb.swept _ hv] at hw'
        obtain rfl := S33P4.pt_inj hw'
        refine (S29N0.rest_off R.drives _ hw).2 ⟨_, ⟨zero_le, ?_⟩, rfl⟩
        by_contra hlt
        have h6 := R.clock.1 (not_le.1 hlt)
        rw [R.clock.2.2.1] at h6
        exact h6.not_ge hv'
    · exact htn ⟨_, S33P4.pt_inj (hb'.1.root.symm.trans hpt)⟩

/-! ## The points of a wall -/

/-- The glued bank of one bead. -/
theorem bead_once (R : Ready γ x u) (R' : Ready γ x' u) (T : Triple γ x x' u) {d : CutData} (V : Visits γ x' e d) (hG : Sk33.GoodExt γ e d.out)
    {i : ℕ} (hi : (d.out i).isSome) :
    ∀ᵐ y ∂volume.restrict (Ioo (gluedEnd γ e d.out i - Sk33.bankA γ e (fieldAt d.out i)) (gluedEnd γ e d.out i)),
      OnceAt (capOf x.2) (Zip.qnt γ x (u + Lev.lineTime (forestOf γ x' e).path y)) := by
  obtain ⟨U', b', hb', hop, hcl, -, hl, hD⟩ := V.mat.bead i hi
  obtain ⟨-, g0, A, hA, hT, hy⟩ := V.ext _ b' hb' hop
  have hA0 : 0 ≤ A := hA.nonneg fun q => (V.ext _ _ q.2.1.choose_spec.1 q.2.1.choose_spec.2).2.1.le
  have hGe : A + gluedLen γ e x'.1 b' = gluedEnd γ e d.out i := by
    have p1 := (V.good.core.line_passage _ (add_nonneg hA0 g0.le)).2
    have p2 := (V.good.core.line_passage (gluedEnd γ e d.out i) ENNReal.toReal_nonneg).2
    have : Lev.lineTime (forestOf γ x' e).path (A + gluedLen γ e x'.1 b') = Lev.lineTime (forestOf γ x' e).path (gluedEnd γ e d.out i) :=
      hT.symm.trans hcl
    rw [this, p2] at p1
    linarith
  have hbA : Sk33.bankA γ e (fieldAt d.out i) = gluedLen γ e x'.1 b' := by
    unfold gluedLen; rw [hl, hD, S33J1.good_perim (hG.bead i hi)]; ring
  set o := openLen γ e x'.1 b' with ho
  have ho0 : 0 ≤ o := ENNReal.toReal_nonneg
  obtain ⟨U, b, hb, ht, hmk, -⟩ := T.disk e U' b' hb'
  obtain ⟨α, β, hα, hf⟩ := affine_of hmk
  have hN := R'.fine.nice e U' b' hb'
  let Q : ℝ → Prop := fun z => o < z → OnceAt (capOf x.2) (Zip.qnt γ x (u + Lev.lineTime (forestOf γ x' e).path (A + (z - o))))
  have h1 : ∀ᵐ y ∂rootLen γ (bubbleField γ x'.1 b'), Q (zCoord γ e (bubbleField γ x'.1 b') y) := by
    filter_upwards [pair_times R R' T hb hb' ht hα hf, hy] with y h2 h3 h4
    have h5 : b'.op < (along e y : ℝ) := by
      by_contra h6
      refine h4.not_ge (ENNReal.toReal_mono (ne_top_of_le_ne_top hN.fin.ne (measure_mono (subset_univ _))) (measure_mono fun v hv => ?_))
      exact (EReal.coe_le_coe_iff.2 hv).trans (not_lt.1 h6)
    rcases h2 with h2 | h2
    · rw [← (h3 h5).2, ← h2.2.2.2, R.clock.2.2.2]; exact h2.2.2.1
    · exact absurd h5 h2.1.not_gt
  have h2 : ∀ᵐ z ∂volume.restrict (Ioo 0 (perim γ (bubbleField γ x'.1 b'))), Q z := by
    have hinj : Function.Injective (zCoord γ e (bubbleField γ x'.1 b')) := fun y y' h => by
      rcases lt_trichotomy (along e y) (along e y') with h3 | h3 | h3
      · exact absurd h (hN.z_lt h3).ne
      · exact along_inj h3
      · exact absurd h (hN.z_lt h3).ne'
    obtain ⟨m1, m2⟩ := hN.z_map (e := e)
    rw [← m2]
    exact (m1.measurableEmbedding hinj).ae_map_iff.2 h1
  rw [ae_restrict_iff' measurableSet_Ioo] at h2 ⊢
  filter_upwards [(measurePreserving_add_right volume (o - A)).quasiMeasurePreserving.ae h2] with y h3 h4
  rw [← hGe, hbA] at h4
  have h5 : perim γ (bubbleField γ x'.1 b') = gluedLen γ e x'.1 b' + o := by unfold gluedLen; ring
  have h6 := h3 ⟨by linarith [h4.1], by rw [h5]; linarith [h4.2]⟩ (by linarith [h4.1])
  rwa [show A + (y + (o - A) - o) = y by ring] at h6

/-- **Almost every point of a wall goes to a point which is visited once, after `u`.** -/
theorem wall_once (R : Ready γ x u) (R' : Ready γ x' u) (T : Triple γ x x' u) (e : Side) :
    ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), OnceAt (capOf x.2) (Zip.qnt γ x (u + Lev.lineTime (forestOf γ x' e).path y)) := by
  obtain ⟨d, V, hG⟩ := R'.vis e
  have h1 : ∀ i, (d.out i).isSome → ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Ioo (gluedEnd γ e d.out i - Sk33.bankA γ e (fieldAt d.out i))
      (gluedEnd γ e d.out i) → OnceAt (capOf x.2) (Zip.qnt γ x (u + Lev.lineTime (forestOf γ x' e).path y)) := fun i hi =>
    (ae_restrict_iff' measurableSet_Ioo).1 (bead_once R R' T V hG hi)
  have h2 : ∀ᵐ y ∂(volume : Measure ℝ), y ∉ Ioi (0 : ℝ) \ ⋃ i ∈ {i | (d.out i).isSome},
      Ioo (gluedEnd γ e d.out i - Sk33.bankA γ e (fieldAt d.out i)) (gluedEnd γ e d.out i) := measure_eq_zero_iff_ae_notMem.1 hG.null
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (h1 i), h2] with y h3 h4 h5
  have h6 : y ∈ ⋃ i ∈ {i | (d.out i).isSome}, Ioo (gluedEnd γ e d.out i - Sk33.bankA γ e (fieldAt d.out i)) (gluedEnd γ e d.out i) := by
    by_contra h; exact h4 ⟨h5, h⟩
  obtain ⟨i, hi, h7⟩ := mem_iUnion₂.1 h6
  exact h3 i hi h7

end MoT.S31B3
