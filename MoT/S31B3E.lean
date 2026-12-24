import MoT.S31B3D
import MoT.S31B4A
import MoT.S31B4B
import MoT.S31B3DefDef

/-!
# Piece 31.B3, part E: the closed middle and the exterior beads of one sample

`near`: near a point of the closed half-plane which is not on the chord there is only one component. `trace_mid`: the chord lies in the closed middle.
`bead_mid`: an exterior bead does not meet the middle. `bead_edge`: a point of the closed bead in the closed middle is on the closed swept arc.
`cases`: a component lies in the middle and is a circle disk, or it is an exterior bead.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B3

open MoT.For MoT.Zip MoT.Sk31 MoT.S34J1

variable {γ : ℝ} {x : HField × Curve} {u : ℝ≥0} {e : Side} {U V : Set ℂ} {b : Sweep}

theorem closure_H : closure IGBlueprint.H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0

theorem range_closed (R : Ready γ x u) : IsClosed (range (capOf x.2).η) := by
  rw [← S33P4.finite_range R.drives]; exact N9_8.isClosed_finiteTrace _

theorem comp_meet {A : Set ℂ} {z : ℂ} (hU : IsComp A U) (hV : IsComp A V) (h1 : z ∈ U) (h2 : z ∈ V) : U = V := by
  obtain ⟨p, -, rfl⟩ := hU
  obtain ⟨q, -, rfl⟩ := hV
  rw [connectedComponentIn_eq h1, connectedComponentIn_eq h2]

theorem comp_open (R : Ready γ x u) (hU : IsComp (IGBlueprint.H \ range (capOf x.2).η) U) : IsOpen U := by
  obtain ⟨p, -, rfl⟩ := hU
  exact (S31B4.isOpen_H.sdiff (range_closed R)).connectedComponentIn

/-- **Near a point off the chord there is one component.** -/
theorem near (R : Ready γ x u) {z : ℂ} (hz : 0 ≤ z.im) (hn : z ∉ range (capOf x.2).η) :
    ∃ V, IsComp (IGBlueprint.H \ range (capOf x.2).η) V ∧ z ∈ closure V ∧ (∃ ρ > 0, Metric.ball z ρ ∩ IGBlueprint.H ⊆ V ∧
      Metric.ball z ρ ∩ {w | 0 ≤ w.im} ⊆ closure V ∧ Metric.ball z ρ ⊆ (range (capOf x.2).η)ᶜ) ∧
      ∀ U, IsComp (IGBlueprint.H \ range (capOf x.2).η) U → z ∈ closure U → U = V := by
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 (range_closed R).isOpen_compl z hn
  have hzc : z ∈ closure IGBlueprint.H := by rw [closure_H]; exact hz
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hzc _ Metric.isOpen_ball (Metric.mem_ball_self hρ)
  have hc : IsPreconnected (Metric.ball z ρ ∩ IGBlueprint.H) := ((convex_ball z ρ).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hs : Metric.ball z ρ ∩ IGBlueprint.H ⊆ connectedComponentIn (IGBlueprint.H \ range (capOf x.2).η) w :=
    hc.subset_connectedComponentIn ⟨hw1, hw2⟩ fun y hy => ⟨hy.2, hb hy.1⟩
  have hcl : Metric.ball z ρ ∩ {w | 0 ≤ w.im} ⊆ closure (connectedComponentIn (IGBlueprint.H \ range (capOf x.2).η) w) := by
    rw [← closure_H]
    exact Metric.isOpen_ball.inter_closure.trans (closure_mono hs)
  have hV : IsComp (IGBlueprint.H \ range (capOf x.2).η) (connectedComponentIn (IGBlueprint.H \ range (capOf x.2).η) w) := ⟨w, ⟨hw2, hb hw1⟩, rfl⟩
  refine ⟨_, hV, hcl ⟨Metric.mem_ball_self hρ, hz⟩, ⟨ρ, hρ, hs, hcl, hb⟩, fun U hU hzU => ?_⟩
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hzU _ Metric.isOpen_ball (Metric.mem_ball_self hρ)
  exact comp_meet hU hV hy2 (hs ⟨hy1, (S29N0.comp_sub hU hy2).1⟩)

/-- The chord lies in the closed middle. -/
theorem trace_mid (R : Ready γ x u) : range (capOf x.2).η ⊆ closure (midOpen x.2) := by
  rw [← S33P4.finite_range R.drives]
  intro z hz
  obtain ⟨t, ht, e⟩ : ∃ t ∈ unitInterval, x.2.run t = pt z := hz
  have hrun := N17_2Window.continuous_run x.2
  refine S33P4.closure_plane (mem_closure_iff.2 fun N hN hzN => ?_)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hN.preimage hrun) t (show x.2.run t ∈ N by rw [e]; exact hzN)
  obtain ⟨p, hp, s, hs, hs'⟩ := R.shape.dense (max 0 (t - δ)) (min 1 (t + δ)) (le_max_left _ _)
    (max_lt (lt_min one_pos (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith))) (min_le_left _ _)
  have hsN : x.2.run s ∈ N := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [(max_lt_iff.1 hs.1).2, (lt_min_iff.1 hs.2).2])
  have hscl : x.2.run s ∈ closure p.U := by
    refine (R.shape.through p hp).2.2.2 ?_
    rw [Curve.inBlock, S31B4.part_trace]
    have h0 : 0 < x.2.lastIn p.U - x.2.firstIn p.U := sub_pos.2 (hs'.1.trans hs'.2)
    refine ⟨(s - x.2.firstIn p.U) / (x.2.lastIn p.U - x.2.firstIn p.U), ⟨div_nonneg (sub_nonneg.2 hs'.1.le) h0.le, ?_⟩, ?_⟩
    · rw [div_le_one h0]; linarith [hs'.2]
    · show x.2.run _ = x.2.run s
      congr 1; field_simp; ring
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hscl N hN hsN
  have hyh : y ∈ half := by
    obtain ⟨r, -, hr⟩ := hp.1
    rw [hr] at hy2; exact (connectedComponentIn_subset _ _ hy2).1
  obtain ⟨w, -, rfl⟩ := hyh
  exact ⟨pt w, hy1, w, mem_iUnion₂.2 ⟨p, hp, hy2⟩, rfl⟩

/-- A component which meets a piece lies in it. -/
theorem comp_piece (R : Ready γ x u) {p : Piece} (hp : IsPiece half (wall x.2) p) (hU : IsComp (IGBlueprint.H \ range (capOf x.2).η) U) {z : ℂ}
    (h1 : z ∈ U) (h2 : pt z ∈ p.U) : pt '' U ⊆ p.U := by
  have hc := S33P4.comp_sphere R.drives hU
  obtain ⟨q, hq, e⟩ := id hc
  obtain ⟨r, -, hr⟩ := id hp.1
  have hz : pt z ∈ pt '' U := mem_image_of_mem _ h1
  rw [hr] at h2 ⊢
  rw [connectedComponentIn_eq h2]
  refine IsPreconnected.subset_connectedComponentIn (e ▸ isPreconnected_connectedComponentIn) hz fun y hy => ?_
  rw [e] at hy
  have := connectedComponentIn_subset _ _ hy
  exact ⟨this.1, fun hn => this.2 (S28C3.walls_sub R.shape hn)⟩

/-- **An exterior bead does not meet the middle.** -/
theorem bead_mid (R : Ready γ x u) (hb : Bead x e U b) : Disjoint U (midOpen x.2) := by
  refine disjoint_left.2 fun z hz hm => ?_
  obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hm
  exact S28C3.not_outer R.shape hp (comp_piece R hp hb.1.comp hz hzp) (S33J1.open_outer R.drives hb.1 hb.2)

/-- **Off the two walls the chord does not meet the real line**, except at `0`. So its real trace is a null set. -/
theorem real_null (R : Ready γ x u) : volume x.2.realTrace = 0 := by
  have key : ∀ (s : Side) (y : ℝ), y ∈ s.ray → y ∈ x.2.realTrace → y ∈ (wall x.2 s).realTrace := fun s y hy hyt => by
    by_contra hn
    have hn' : realPt y ∉ (wall x.2 s).trace := hn
    obtain ⟨U, hU, hyU⟩ := S33P4.exists_outer hy hn'
    obtain ⟨p₀, hp₀, e₀⟩ := id hU.1
    obtain ⟨δ, hδ, hb⟩ := S28C1.near_real (N9_8.isClosed_trace (wall x.2 s)) hn'
    have h1 := hb p₀ hp₀ (e₀ ▸ hyU)
    rw [← e₀] at h1
    obtain ⟨w, hw, hwm⟩ := mem_closure_iff.1 (trace_mid R ((S33P4.real_trace R.drives).1 hyt)) _ Metric.isOpen_ball (Metric.mem_ball_self hδ)
    obtain ⟨p, hp, hwp⟩ := mem_iUnion₂.1 hwm
    have hwp' : pt w ∈ p.U := hwp
    have hwU : pt w ∈ U := h1 (mem_image_of_mem _ ⟨hw, by
      obtain ⟨r, -, hr⟩ := hp.1
      rw [hr] at hwp'
      obtain ⟨w', hw', e'⟩ := (connectedComponentIn_subset _ _ hwp').1
      exact S33P4.pt_inj e' ▸ hw'⟩)
    refine S28C3.not_outer R.shape hp (V := U) ?_ (((R.shape.isWall s).2.2.2 U).1 hU)
    obtain ⟨r, -, hr⟩ := id hp.1
    rw [hr] at hwp' ⊢
    rw [connectedComponentIn_eq hwp']
    refine IsPreconnected.subset_connectedComponentIn (e₀ ▸ isPreconnected_connectedComponentIn) hwU fun z hz => ?_
    refine ⟨?_, fun h => disjoint_left.1 (R.shape.outside s U hU) hz (S28C3.walls_sub R.shape h)⟩
    rw [e₀] at hz; exact (connectedComponentIn_subset _ _ hz).1
  refine measure_mono_null (t := {(0 : ℝ)} ∪ ((wall x.2 .left).realTrace ∪ (wall x.2 .right).realTrace)) (fun y hy => ?_)
    (measure_union_null (Real.volume_singleton) (measure_union_null (R.null _) (R.null _)))
  rcases eq_or_ne y 0 with rfl | h0
  · exact Or.inl rfl
  · obtain ⟨s, hs⟩ := N9_3Fin.sign_pos_or h0
    have := key s y hs hy
    cases s
    · exact Or.inr (Or.inl this)
    · exact Or.inr (Or.inr this)

/-- **The two kinds of components.** -/
theorem kinds (R : Ready γ x u) (hU : IsComp (IGBlueprint.H \ range (capOf x.2).η) U) :
    (∃ e b, IsBubble (capOf x.2) e U b ∧ b.op = ⊥ ∧ U ⊆ midOpen x.2) ∨ ∃ e b, Bead x e U b := by
  obtain ⟨e, b, hb⟩ := R.fine.side U hU
  by_cases ho : b.op = ⊥
  · refine Or.inl ⟨e, b, hb, ho, ?_⟩
    have hO := S33J1.circle_inner R.drives hb ho
    rcases (S28C3.kinds R.shape (S33P4.comp_sphere R.drives hU)).1 with h | h | ⟨p, hp, hs⟩
    · exact absurd h (hO _)
    · exact absurd h (hO _)
    · exact fun z hz => mem_iUnion₂.2 ⟨p, hp, hs (mem_image_of_mem _ hz)⟩
  · exact Or.inr ⟨e, b, hb, ho⟩

theorem mid_H : midOpen x.2 ⊆ IGBlueprint.H := fun z hz => by
  obtain ⟨p, hp, h⟩ := mem_iUnion₂.1 hz
  obtain ⟨r, -, hr⟩ := hp.1
  rw [hr] at h
  obtain ⟨w, hw, e⟩ := (connectedComponentIn_subset _ _ h).1
  exact S33P4.pt_inj e ▸ hw

theorem mid_open : IsOpen (midOpen x.2) := by
  refine isOpen_iUnion fun p => isOpen_iUnion fun hp => ?_
  obtain ⟨⟨⟨-, hreg, -⟩, -⟩, -, -⟩ := (hp.2 .left).1
  exact hreg.1.preimage OnePoint.continuous_coe

/-- A point of the closed half-plane is in the closed middle or in a closed exterior bead. -/
theorem cover (R : Ready γ x u) {z : ℂ} (hz : 0 ≤ z.im) : z ∈ closure (midOpen x.2) ∨ ∃ e U b, Bead x e U b ∧ z ∈ closure U := by
  by_cases hn : z ∈ range (capOf x.2).η
  · exact Or.inl (trace_mid R hn)
  · obtain ⟨V, hV, hzV, -⟩ := near R hz hn
    rcases kinds R hV with ⟨-, -, -, -, hs⟩ | ⟨e, b, hb⟩
    · exact Or.inl (closure_mono hs hzV)
    · exact Or.inr ⟨e, V, b, hb, hzV⟩

theorem shut_im (hU : U ⊆ IGBlueprint.H) {z : ℂ} (hz : z ∈ closure U) : 0 ≤ z.im := by
  have := closure_mono hU hz
  rwa [closure_H] at this

/-! ## The boundary of a disk -/

/-- A property of almost every boundary point holds somewhere in every open set. -/
theorem ae_meets (R : Ready γ x u) (hb : IsBubble (capOf x.2) e U b) {G : ℝ → Prop} (hG : ∀ᵐ y ∂rootLen γ (bubbleField γ x.1 b), G y) {B : Set ℝ}
    (hB : IsOpen B) (hn : B.Nonempty) : ∃ y ∈ B, G y := by
  by_contra hcon
  push Not at hcon
  exact ((R.fine.nice e U b hb).diffuse.2 B (subset_univ _) hB hn).ne' (measure_mono_null (fun y hy => hcon y hy) hG)

/-- The closed swept arc is the closure of almost all of its points. -/
theorem arc_dense (R : Ready γ x u) (hb : IsBubble (capOf x.2) e U b) {G : ℝ → Prop} (hG : ∀ᵐ y ∂rootLen γ (bubbleField γ x.1 b), G y) {p : Sph}
    (hp : p = pole ∨ ∃ y : ℝ, p = realPt y ∧ b.op ≤ (along e y : ℝ)) : p ∈ closure (realPt '' {y | b.op < (along e y : ℝ) ∧ G y}) := by
  have hs : e.sign * e.sign = 1 := S29N0.sign_sq e
  have hop : IsOpen {y : ℝ | b.op < (along e y : ℝ)} :=
    isOpen_Ioi.preimage (continuous_coe_real_ereal.comp (along_cont e))
  refine mem_closure_iff.2 fun N hN hpN => ?_
  suffices ∃ y, b.op < (along e y : ℝ) ∧ realPt y ∈ N by
    obtain ⟨y, h1, h2⟩ := this
    obtain ⟨y', ⟨h3, h4⟩, h5⟩ := ae_meets R hb hG (hop.inter (hN.preimage N8_1Fin.continuous_realPt)) ⟨y, h1, h2⟩
    exact ⟨_, h4, y', ⟨h3, h5⟩, rfl⟩
  have hval : ∀ r, along e (-e.sign * r) = r := fun r => by unfold along; linear_combination r * hs
  rcases hp with rfl | ⟨y, rfl, hy⟩
  · have h1 : Tendsto (fun r : ℝ => realPt (-e.sign * r)) atTop (𝓝 pole) := by
      have h0 : (fun r : ℝ => |-e.sign * r|) = fun r => |r| := funext fun r => by cases e <;> simp [Side.sign]
      have h2 : Tendsto (fun r : ℝ => |r|) (map (fun r : ℝ => -e.sign * r) atTop) atTop := tendsto_map'_iff.2 (by
        show Tendsto (fun r : ℝ => |-e.sign * r|) atTop atTop
        rw [h0]; exact tendsto_abs_atTop_atTop)
      exact tendsto_map'_iff.1 (N9_3Fin.tendsto_realPt h2)
    obtain ⟨o, ho, -⟩ := EReal.lt_iff_exists_real_btwn.1 hb.op_lt
    obtain ⟨r, hr, hr'⟩ := ((h1.eventually (hN.mem_nhds hpN)).and (eventually_gt_atTop o)).exists
    exact ⟨_, by rw [hval]; exact ho.trans (EReal.coe_lt_coe_iff.2 hr'), hr⟩
  · have h1 : Tendsto (fun r : ℝ => realPt (-e.sign * r)) (𝓝[>] (along e y)) (𝓝 (realPt y)) := by
      have h2 : -e.sign * along e y = y := along_inj (hval _)
      have h3 : Continuous fun r : ℝ => realPt (-e.sign * r) := N8_1Fin.continuous_realPt.comp (by fun_prop)
      have h4 := h3.tendsto (along e y)
      rw [h2] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    obtain ⟨r, hr, hr'⟩ := ((h1.eventually (hN.mem_nhds hpN)).and self_mem_nhdsWithin).exists
    exact ⟨_, by rw [hval]; exact hy.trans_lt (EReal.coe_lt_coe_iff.2 hr'), hr⟩

/-- **A point of the closed bead in the closed middle is on the closed swept arc.** -/
theorem bead_edge (R : Ready γ x u) (hb : Bead x e U b) {z : ℂ} (hzU : z ∈ closure U) (hzK : z ∈ closure (midOpen x.2)) :
    ∃ p ∈ closure half, pt z = b.F p ∧ (p = pole ∨ ∃ y : ℝ, p = realPt y ∧ b.op ≤ (along e y : ℝ)) := by
  have hUo := comp_open R hb.1.comp
  have hd := bead_mid R hb
  have h1 : pt z ∈ closure (pt '' U) := image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hzU)
  rw [N77_3Fin.closure_eq hb.1.chart] at h1
  obtain ⟨p, hp, hpz⟩ := h1
  refine ⟨p, hp, hpz.symm, ?_⟩
  rcases S35S4B.closed_cases hp with ⟨w, hw, rfl⟩ | ⟨y, rfl⟩ | rfl
  · obtain ⟨w', hw', e'⟩ : b.F (pt w) ∈ pt '' U := hb.1.chart.1.2.2.1.mapsTo (mem_image_of_mem _ hw)
    obtain rfl := S33P4.pt_inj (e'.trans hpz)
    obtain ⟨r, h2, h3⟩ := mem_closure_iff.1 hzK U hUo hw'
    exact absurd h3 (disjoint_left.1 hd h2)
  · refine Or.inr ⟨y, rfl, not_lt.1 fun hlt => ?_⟩
    obtain ⟨r, -, h2, h3⟩ := hb.1.bank y hlt
    obtain rfl : z = (r : ℂ) := S33P4.pt_inj (hpz.symm.trans h2)
    obtain ⟨V, hV, -, ⟨ρ, hρ, h4, -, -⟩, h5⟩ := near R (by simp) h3
    obtain rfl := h5 U hb.1.comp hzU
    obtain ⟨s, h6, h7⟩ := mem_closure_iff.1 hzK _ Metric.isOpen_ball (Metric.mem_ball_self hρ)
    exact disjoint_left.1 hd (h4 ⟨h6, mid_H h7⟩) h7
  · exact Or.inl rfl

end MoT.S31B3
