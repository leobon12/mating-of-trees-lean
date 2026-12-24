import MoT.S29N3BF

/-!
# Piece 29.N3b, part G: the sweep of an exterior piece (deterministic)

`real_free`: the free bank of an exterior piece is not visited. `Smp.close`: the piece is disconnected at the supremum of the times of its glued bank.
`Smp.bubble`: so the chart of the piece with these times is a disk with sweep, whose opening mark is `0`. `Smp.time`: in contour time it is disconnected
at `τ_A`, where `A` is the end of the glued interval.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S29N3B

open MoT.For MoT.Zip MoT.Sk28 MoT.Sk33 MoT.S28C1 MoT.S29N0

variable {γ : ℝ} {e : Side} {x : HField × Curve} {t : ℝ≥0 → ℝ≥0} {d E : CutData} {φ : Side → Pos → Pos} {i j : ℕ}

/-- **The free bank of an exterior piece is not visited by the chord.** -/
theorem real_free {a : Stage} {c : Curve} {p : Piece} (hd : Drives a c) (h : S33P4.Ext c e p) {z : ℝ} (hz : 0 < z) :
    ∃ y ∈ e.ray, p.F (realPt (e.sign * z)) = realPt y ∧ (y : ℂ) ∉ range a.η := by
  obtain ⟨r, hr, h1⟩ := h.bank hz
  refine ⟨e.sign * r, by show 0 < e.sign * (e.sign * r); rw [S33P4.sign_cancel]; exact hr, h1, ?_⟩
  rintro ⟨q, hq⟩
  set y := e.sign * r
  have hw : realPt y ∉ (wall c e).trace := h1 ▸ ext_free h hz
  have hO : Outer (wall c e) e p.U := ((h.shape.isWall e).2.2.2 p.U).2 h.outer
  have hcl : realPt y ∈ closure p.U := by
    rw [← h1, ← (h.piece.2 e).1.1.1.2.2.1.image_eq]
    exact (h.piece.2 e).1.1.2.image_closure (mem_image_of_mem _ (N9_8.realPt_mem_closure_half _))
  obtain ⟨w, hwm, hU⟩ := id hO.1
  obtain ⟨δ, hδ, hb⟩ := near_real (N9_8.isClosed_trace (wall c e)) hw
  have hb := hb w hwm (hU ▸ hcl)
  have hnear : ∀ᶠ q' in 𝓝 q, a.η q' ∈ Metric.ball (y : ℂ) δ := (eta_cont hd).tendsto q (hq ▸ Metric.ball_mem_nhds _ hδ)
  obtain ⟨q₁, hq₁, hs⟩ := exists_Ico_subset_of_mem_nhds hnear ⟨q + 1, lt_add_one q⟩
  obtain ⟨v, hv, hv'⟩ := visit hd hq₁
  have h2 : pt (a.η v) ∈ p.U := by
    rw [hU]; exact hb (mem_image_of_mem _ ⟨hs ⟨hv.1.le, hv.2⟩, rest_subset _ _ hv'⟩)
  refine disjoint_left.1 (h.shape.outside e _ hO) h2 ?_
  have : a.η v ∈ c.finiteTrace := by rw [S33P4.finite_range hd]; exact mem_range_self v
  exact this

/-- The supremum of the times of the glued bank. -/
def lastT (γ : ℝ) (x : HField × Curve) (t : ℝ≥0 → ℝ≥0) (e : Side) (E : CutData) (i : ℕ) : ℝ≥0 := ⨆ n : ℕ, t (bankTime γ x e E i ((n : ℝ) + 1))

variable (S : Smp γ x t d φ e E)
include S

theorem Smp.time_lt (hi : (E.out i).isSome) {y₁ y₂ : ℝ} (h1 : 0 < y₁) (h12 : y₁ < y₂) : t (bankTime γ x e E i y₁) < t (bankTime γ x e E i y₂) :=
  S.glue.time.mono (line_strict (S31B4.forest_good γ x e) ENNReal.toReal_nonneg ENNReal.toReal_nonneg (S.pos_lt hi h1 (h1.trans h12) h12))

theorem Smp.pos_end (hi : (E.out i).isSome) (y : ℝ) : pos γ e E i y ≤ gluedEnd γ e E.out i := by
  refine ENNReal.toReal_mono ?_ (le_iSup (fun y : ℝ => bankPos γ E.out e.opp i y) y)
  rw [pos_sup]; exact (ENNReal.add_lt_top.2 ⟨S.before_fin hi, ((S.good.bead i hi).banks e.opp).2⟩).ne

theorem Smp.bdd (hi : (E.out i).isSome) : BddAbove (range fun n : ℕ => t (bankTime γ x e E i ((n : ℝ) + 1))) := by
  refine ⟨t (Lev.lineTime (forestOf γ x e).path (gluedEnd γ e E.out i)), ?_⟩
  rintro _ ⟨n, rfl⟩
  exact S.glue.time.mono.monotone ((line_strict (S31B4.forest_good γ x e)).monotoneOn ENNReal.toReal_nonneg ENNReal.toReal_nonneg (S.pos_end hi _))

theorem Smp.lt_last (hi : (E.out i).isSome) {y : ℝ} (hy : 0 < y) : t (bankTime γ x e E i y) < lastT γ x t e E i := by
  obtain ⟨n, hn⟩ := exists_nat_gt y
  exact (S.time_lt hi hy (hn.trans (lt_add_one _))).trans_le (le_ciSup (S.bdd hi) n)

theorem Smp.last_lim (hi : (E.out i).isSome) : Tendsto (fun n : ℕ => t (bankTime γ x e E i ((n : ℝ) + 1))) atTop (𝓝 (lastT γ x t e E i)) := by
  refine tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => (S.time_lt hi (by positivity) ?_).le) (S.bdd hi)
  push_cast; linarith

theorem Smp.lub (hi : (E.out i).isSome) : IsLUB (sweepT γ x t e E i '' {w : ℝ | 0 < along e w}) (lastT γ x t e E i) := by
  refine ⟨?_, fun b hb => ciSup_le fun n => ?_⟩
  · rintro _ ⟨w, hw, rfl⟩; exact (S.lt_last hi hw).le
  · obtain ⟨w, hw⟩ := S34J1.along_surj e ((n : ℝ) + 1)
    have := hb ⟨w, by show 0 < along e w; rw [hw]; positivity, rfl⟩
    rwa [sweepT, hw] at this

/-- The closing mark is the point of the chord at the last time. -/
theorem Smp.root (hi : (E.out i).isSome) : (E.piece i).F pole = pt ((capOf x.2).η (lastT γ x t e E i)) := by
  have h1 : Tendsto (fun n : ℕ => pt ((capOf x.2).η (t (bankTime γ x e E i ((n : ℝ) + 1))))) atTop (𝓝 (pt ((capOf x.2).η (lastT γ x t e E i)))) :=
    (OnePoint.continuous_coe.tendsto _).comp (((eta_cont S.glue.drives).tendsto _).comp (S.last_lim hi))
  have h2 : Tendsto (fun n : ℕ => realPt (e.opp.sign * ((n : ℝ) + 1))) atTop (𝓝 pole) := by
    refine (N9_3Fin.tendsto_realPt tendsto_comap).comp (tendsto_comap_iff.2 ?_)
    show Tendsto (fun n : ℕ => |e.opp.sign * ((n : ℝ) + 1)|) atTop atTop
    have h3 : (fun n : ℕ => |e.opp.sign * ((n : ℝ) + 1)|) = fun n : ℕ => (n : ℝ) + 1 := funext fun n => by
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      cases e <;> simp [Side.opp, Side.sign, abs_of_pos this]
      try rw [← abs_neg]; simp [abs_of_pos this]
    rw [h3]; exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h3 := (((S.entry hi).1.piece.2 e).1.1.2 _ N4_5.pole_mem_closure_half).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨h2, Eventually.of_forall fun _ => N9_8.realPt_mem_closure_half _⟩)
  exact tendsto_nhds_unique h3 (h1.congr fun n => S.point hi (by positivity))

/-- A boundary point of the piece in `ℍ` is visited by the last time. -/
theorem Smp.bdry (hi : (E.out i).isSome) {z : ℂ} (hz : z ∈ IGBlueprint.H) (h1 : pt z ∈ closure (E.piece i).U) (h2 : pt z ∉ (E.piece i).U) :
    z ∈ (capOf x.2).track (lastT γ x t e E i) := by
  have hE := (S.entry hi).1
  have hd := S.glue.drives
  set τ := lastT γ x t e E i
  have hsw : ∀ y : ℝ, 0 < y → (E.piece i).F (realPt (e.opp.sign * y)) ∈ pt '' (capOf x.2).track τ := fun y hy => by
    rw [← S.point hi hy]; exact mem_image_of_mem _ ⟨_, ⟨zero_le, (S.lt_last hi hy).le⟩, rfl⟩
  have hcl : IsClosed (pt '' (capOf x.2).track τ) := ((track_compact hd τ).image OnePoint.continuous_coe).isClosed
  suffices h : pt z ∈ pt '' (capOf x.2).track τ by
    obtain ⟨z', hz', e1⟩ := h; rwa [← S33P4.pt_inj e1]
  obtain ⟨w, hw, rfl | ⟨r, rfl⟩⟩ := N77_3Fin.over_real (hE.piece.2 e).1.1 ⟨h1, h2⟩
  · rw [← hw, S.root hi]; exact mem_image_of_mem _ ⟨_, ⟨zero_le, le_rfl⟩, rfl⟩
  · rcases lt_trichotomy (e.opp.sign * r) 0 with h3 | h3 | h3
    · exfalso
      have h4 : 0 < e.sign * r := by rw [S33P4.opp_sign] at h3; linarith
      obtain ⟨y, -, hy, -⟩ := real_free hd hE h4
      rw [S33P4.sign_cancel, hw] at hy
      rw [S33P4.pt_inj hy] at hz
      exact lt_irrefl _ (show (0 : ℝ) < ((y : ℝ) : ℂ).im from hz)
    · have h4 : r = 0 := by have := S33P4.sign_cancel e.opp r; rw [h3, mul_zero] at this; exact this.symm
      rw [← hw, h4]
      have h5 : Tendsto (fun y : ℝ => (E.piece i).F (realPt (e.opp.sign * y))) (𝓝[>] 0) (𝓝 ((E.piece i).F (realPt 0))) := by
        refine ((hE.piece.2 e).1.1.2 _ (N9_8.realPt_mem_closure_half _)).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun _ => N9_8.realPt_mem_closure_half _⟩)
        have := ((N8_1Fin.continuous_realPt.comp (continuous_const_mul e.opp.sign)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa [Function.comp_def] using this
      exact hcl.mem_of_tendsto h5 (eventually_nhdsWithin_of_forall fun y hy => hsw y hy)
    · have := hsw _ h3
      rwa [S33P4.sign_cancel, hw] at this

/-- **The time of disconnection.** -/
theorem Smp.close (hi : (E.out i).isSome) : closeCap (capOf x.2) (pt ⁻¹' (E.piece i).U) = lastT γ x t e E i := by
  have hE := (S.entry hi).1
  have hd := S.glue.drives
  obtain ⟨hU, hV⟩ := S33P4.comp_plane hd hE.outer.1
  set V := pt ⁻¹' (E.piece i).U with hVdef
  set τ := lastT γ x t e E i with hτ
  have hVo : IsOpen V := (hE.piece.2 e).1.1.1.2.1.1.preimage OnePoint.continuous_coe
  -- at the last time it is a component
  have h1 : IsComp (IGBlueprint.H \ (capOf x.2).track τ) V := by
    obtain ⟨hor, hnot⟩ := (closing hd hV).1 τ
    refine (hor.resolve_left fun hsub => ?_).1
    have hr := ((hulls hd).2.1 τ).2.1
    by_cases hsup : rest (capOf x.2) τ ⊆ V
    · exact hnot ⟨hsub, (Subset.antisymm hsup hsub) ▸ hr⟩
    · obtain ⟨z₀, hz₀, hz₀'⟩ := not_subset.1 hsup
      obtain ⟨w₀, hw₀⟩ : V.Nonempty := by obtain ⟨q, hq, e1⟩ := hV; exact ⟨q, e1 ▸ mem_connectedComponentIn hq⟩
      obtain ⟨z, hz, hz1, hz2⟩ : ∃ z ∈ rest (capOf x.2) τ, z ∈ closure V ∧ z ∉ V := by
        by_contra hno
        push Not at hno
        obtain ⟨z, -, hz, hz'⟩ := rest_conn hd τ V (closure V)ᶜ hVo isClosed_closure.isOpen_compl
          (fun z hz => by
            by_cases h : z ∈ closure V
            · exact .inl (hno z hz h)
            · exact .inr h) ⟨w₀, hsub hw₀, hw₀⟩ ⟨z₀, hz₀, fun h => hz₀' (hno z₀ hz₀ h)⟩
        exact hz' (subset_closure hz)
      refine (rest_off hd τ hz).2 (S.bdry hi (rest_subset _ _ hz) ?_ hz2)
      rw [← hU]; exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hz1)
  -- before it is not
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) h1) (le_csInf ⟨τ, h1⟩ fun q hq => ?_)
  by_contra hlt
  obtain ⟨n, hn⟩ := ((S.last_lim hi).eventually (lt_mem_nhds (not_le.1 hlt))).exists
  obtain ⟨w, hw, hin, honce⟩ := S.once_ex hi (y₁ := (n : ℝ) + 1) (by positivity) (lt_add_one _)
  have hw0 : 0 < along e w := lt_trans (by positivity) hw.1
  have h2 : q < sweepT γ x t e E i w := lt_trans hn (S.time_lt hi (by positivity) hw.1)
  set z := (capOf x.2).η (sweepT γ x t e E i w)
  have hzq : z ∉ (capOf x.2).track q := by
    rintro ⟨q', hq', e1⟩
    exact not_lt.2 (honce q' e1 ▸ hq'.2) h2
  have hzc : z ∈ closure V := S33P4.closure_plane (by
    rw [hU, ← S.swept hi hw0, N77_3Fin.closure_eq (hE.piece.2 e).1.1]; exact mem_image_of_mem _ (N9_8.realPt_mem_closure_half _))
  have hzV : z ∉ V := fun h => by
    obtain ⟨w', -, e1⟩ := hV
    rw [e1] at h; exact (connectedComponentIn_subset _ _ h).2 (mem_range_self _)
  obtain ⟨w', hw', e1⟩ : IsComp (IGBlueprint.H \ (capOf x.2).track q) V := hq
  have hc : IsPreconnected (insert z V) := by
    have hVc : IsPreconnected V := by rw [e1]; exact isPreconnected_connectedComponentIn
    exact hVc.subset_closure (subset_insert _ _) (insert_subset hzc subset_closure)
  have hsub : insert z V ⊆ IGBlueprint.H \ (capOf x.2).track q := insert_subset ⟨hin, hzq⟩ (by rw [e1]; exact connectedComponentIn_subset _ _)
  have h3 := hc.subset_connectedComponentIn (mem_insert_of_mem _ (by rw [e1]; exact mem_connectedComponentIn hw')) hsub (mem_insert _ _)
  rw [← e1] at h3; exact hzV h3

/-- The chart of the piece with its times. -/
def sweepOf (γ : ℝ) (x : HField × Curve) (t : ℝ≥0 → ℝ≥0) (e : Side) (E : CutData) (i : ℕ) : Sweep := ⟨(E.piece i).F, ((0 : ℝ) : EReal), sweepT γ x t e E i⟩

/-- **The piece is a disk with sweep.** -/
theorem Smp.bubble (hi : (E.out i).isSome) : IsBubble (capOf x.2) e (pt ⁻¹' (E.piece i).U) (sweepOf γ x t e E i) := by
  have hE := (S.entry hi).1
  have hd := S.glue.drives
  obtain ⟨hU, hV⟩ := S33P4.comp_plane hd hE.outer.1
  refine ⟨hV, hU.symm ▸ (hE.piece.2 e).1.1, EReal.coe_lt_top _, fun a b ha hab => ?_, fun w hw => ?_, fun w hw => ?_, ?_, ?_⟩
  · exact S.time_lt hi (EReal.coe_lt_coe_iff.1 ha) hab
  · exact S.swept hi (EReal.coe_lt_coe_iff.1 hw)
  · have h1 : -e.sign * w < 0 := EReal.coe_lt_coe_iff.1 hw
    obtain ⟨y, hy, h2, h3⟩ := real_free hd hE (z := e.sign * w) (by linarith)
    rw [S33P4.sign_cancel] at h2
    exact ⟨y, hy, h2, h3⟩
  · rw [S.close hi]; exact S.root hi
  · rw [S.close hi]
    have : {w : ℝ | (sweepOf γ x t e E i).op < (along e w : ℝ)} = {w | 0 < along e w} := by ext w; exact EReal.coe_lt_coe_iff
    rw [this]; exact S.lub hi

/-- **In contour time the piece is disconnected at `τ_A`.** -/
theorem Smp.time (hi : (E.out i).isSome) :
    closeCap (capOf x.2) (pt ⁻¹' (E.piece i).U) = t (Lev.lineTime (forestOf γ x e).path (gluedEnd γ e E.out i)) := by
  have hx := S31B4.forest_good γ x e
  rw [S.close hi]
  refine le_antisymm (ciSup_le fun n => S.glue.time.mono.monotone ((line_strict hx).monotoneOn ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (S.pos_end hi _))) (not_lt.1 fun hlt => ?_)
  obtain ⟨w, hw⟩ := S31B4.time_surj S.glue.time (lastT γ x t e E i)
  rw [← hw] at hlt
  obtain ⟨y, hy0, hy, hwy⟩ := S.limit i hi w (S.glue.time.mono.lt_iff_lt.1 hlt)
  have hfin : (⨆ y : ℝ, bankPos γ E.out e.opp i y) ≠ ⊤ := by
    rw [pos_sup]; exact (ENNReal.add_lt_top.2 ⟨S.before_fin hi, ((S.good.bead i hi).banks e.opp).2⟩).ne
  obtain ⟨r, hr⟩ := lt_iSup_iff.1 ((ENNReal.ofReal_lt_iff_lt_toReal hy0 hfin).2 hy)
  have hr0 : 0 < max r 1 := lt_max_of_lt_right one_pos
  have h1 : y < pos γ e E i (max r 1) :=
    (ENNReal.ofReal_lt_iff_lt_toReal hy0 (S.matched.1 i _ hi hr0).ne).1 (hr.trans_le (S31B4.bankPos_mono _ _ _ (le_max_left _ _)))
  have h2 := S.glue.time.mono (hwy.trans (line_strict hx hy0 ENNReal.toReal_nonneg h1))
  rw [hw] at h2
  exact lt_asymm h2 (S.lt_last hi hr0)

end MoT.S29N3B
