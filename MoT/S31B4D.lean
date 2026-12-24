import MoT.S31B4A
import MoT.S31B4B
import MoT.S31B4C
import MoT.Sk31Def
import MoT.Anc12Def
import MoT.S29N0
import MoT.Sk28Def

/-!
# Piece 31.B4, part D: the deterministic theorem

`Reg` collects what is almost surely true of the second sample `x'`: the walls have the shape of 28.C1, are locally removable (12.R3), the
lengths between them are finite (28.C4), and there is a contour time (29.N1). For such a sample every map `Π` is conformal and onto.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B4

open MoT.For MoT.S28C1 MoT.Sk28

variable {γ : ℝ} {x x' : HField × Curve} {u : ℝ≥0} {q : ℂ → ℂ}

/-- The clock of one sample: a chord in capacity time, whose quantum natural time is its contour time. -/
structure Clock (γ : ℝ) (x : HField × Curve) : Prop where
  drives : Zip.Drives (Zip.capOf x.2) x.2
  time : ContourTime γ x (cTime γ x)
  qnt : Zip.qnt γ x = cTime γ x

/-- What is used of the second sample. -/
structure Reg (γ : ℝ) (x' : HField × Curve) : Prop extends Clock γ x' where
  shape : WallShape x'.2
  rem : ∀ s, Anc.LocRem IGBlueprint.H (wall x'.2 s).finiteTrace
  fin : ∀ d : CutData, d.Of γ half midWalls (Zip.one x') → ∀ s n y, (d.out n).isSome → 0 < y → bankPos γ d.out s n y < ⊤

theorem time_surj {t : ℝ≥0 → ℝ≥0} (h : ContourTime γ x t) : Function.Surjective t := fun y => by
  obtain ⟨b, hb⟩ := (h.top.eventually_ge_atTop y).exists
  obtain ⟨z, -, hz⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ b) h.cont.continuousOn ⟨by rw [h.zero]; exact zero_le, hb⟩
  exact ⟨z, hz⟩

theorem offWalls_eq (c : Curve) :
    Sk31.offWalls c = IGBlueprint.H \ ((wall c .left).finiteTrace ∪ (wall c .right).finiteTrace) := by
  unfold Sk31.offWalls
  congr 1
  ext z
  simp only [mem_iUnion, mem_union]
  exact ⟨fun ⟨s, hs⟩ => by cases s; exacts [.inl hs, .inr hs], fun h => h.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩⟩

/-- **Step (a).** Both walls are removable, so `Π` is conformal on `ℍ`. -/
theorem conformal (R : Reg γ x') (G : Sk31.GlueMap γ x x' u q) : DifferentiableOn ℂ q IGBlueprint.H ∧ InjOn q IGBlueprint.H := by
  have h1 := (R.rem .left).union (R.rem .right) (Lib.N9_8.isClosed_finiteTrace _)
  have h2 := G.conf.diff
  have h3 := G.conf.inj
  rw [offWalls_eq] at h2 h3
  exact h1 _ Subset.rfl isOpen_H q (G.cont.mono fun z (hz : 0 < z.im) => hz.le) h2 h3

/-- **Step (b).** `D_s ⊆ Π(ℍ)`. -/
theorem covers (C : Clock γ x) (C' : Clock γ x') (G : Sk31.GlueMap γ x x' u q) :
    Sk31.remains γ x u ⊆ q '' IGBlueprint.H := by
  intro z hz
  set a := Zip.capOf x.2 with ha
  have hzH : z ∈ IGBlueprint.H := S29N0.rest_subset _ _ hz
  by_cases hr : z ∈ range a.η
  · obtain ⟨t, rfl⟩ := hr
    have ht : Zip.qnt γ x u < t := by
      by_contra h
      exact (S29N0.rest_off C.drives _ hz).2 ⟨t, ⟨zero_le, not_lt.1 h⟩, rfl⟩
    obtain ⟨w, rfl⟩ := time_surj C.time t
    rw [C.qnt] at ht
    have huw : u ≤ w := (C.time.mono.lt_iff_lt.1 ht).le
    have h1 := G.follows (w - u)
    rw [add_tsub_cancel_of_le huw, C.qnt] at h1
    set p := (Zip.capOf x'.2).η (Zip.qnt γ x' (w - u)) with hp
    have hp0 : 0 ≤ p.im := S29N0.eta_im C'.drives _
    rcases hp0.lt_or_eq with h | h
    · exact ⟨p, h, h1⟩
    · have h2 : p = ((p.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
      refine absurd hz (h1 ▸ ?_)
      rw [h2]; exact G.real _
  · set V := connectedComponentIn (IGBlueprint.H \ range a.η) z with hV
    have hzV : z ∈ V := mem_connectedComponentIn ⟨hzH, hr⟩
    have hc : IsComp (IGBlueprint.H \ range a.η) V := ⟨z, ⟨hzH, hr⟩, rfl⟩
    have hsub : V ⊆ Sk31.remains γ x u := by
      have h1 : V ⊆ IGBlueprint.H \ a.track (Zip.qnt γ x u) :=
        (connectedComponentIn_subset _ _).trans (sdiff_subset_sdiff_right (image_subset_range _ _))
      have h2 : IsPreconnected V := isPreconnected_connectedComponentIn
      exact S29N0.conn_subset C.drives h2 h1 hzV hz
    obtain ⟨V', ⟨z', hz', rfl⟩, h2⟩ := G.onto V hc hsub
    rw [← h2] at hzV
    exact image_mono ((connectedComponentIn_subset _ _).trans sdiff_subset) hzV

/-- The line of each forest of a sample is a good path (also of the default forest). -/
theorem forest_good (γ : ℝ) (x : HField × Curve) (e : Side) : Lev.IsGoodPath (Zip.forestOf γ x e).path := by
  show Lev.IsGoodPath (forestsOf γ (middle γ half midWalls (Zip.one x)) e).path
  unfold forestsOf
  split_ifs with h
  · exact (h.choose_spec.1 e).1
  · exact Lev.isGoodPath_neg

/-- **A point of the walls which goes into `D_s`.** In each open connected set `N` near a point of the walls in `ℍ` there is a point of the
walls which `Π` sends into `D_s`: a point of a bank at a length at which the chord of `x` passes once. -/
theorem good_point (C : Clock γ x) (R : Reg γ x') (G : Sk31.GlueMap γ x x' u q) {N : Set ℂ} (hN : IsOpen N) (hNc : IsPreconnected N)
    {z : ℂ} (hz : z ∈ N) (hzw : pt z ∈ (wall x'.2 .left).trace ∪ (wall x'.2 .right).trace) :
    ∃ w ∈ N, pt w ∈ (wall x'.2 .left).trace ∪ (wall x'.2 .right).trace ∧ q w ∈ Sk31.remains γ x u := by
  have hop : Topology.IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
  have hNo : IsOpen (pt '' N) := hop.isOpenMap _ hN
  obtain ⟨p, hp, hbank⟩ := bank_near R.shape hzw hNo (hNc.image _ hop.continuous.continuousOn) (mem_image_of_mem pt hz)
  obtain ⟨d, φ, hd, hm, hW, hrun⟩ := R.time.run
  obtain ⟨n, hn, -, hnU⟩ := hd.2.2.1 0 0 x'.1 (fun _ => x'.2) rfl p hp
  have hpiece : IsPiece half (wall x'.2) (d.piece n) := by
    obtain ⟨⟨l, g⟩, hlg⟩ := Option.isSome_iff_exists.1 hn
    obtain ⟨l', h', c', h1, h2, -⟩ := hd.1 n l g hlg
    unfold Zip.one RawChain.single at h1
    split_ifs at h1 with h0
    · obtain ⟨-, rfl, rfl⟩ : 0 = l' ∧ x'.1 = h' ∧ (fun _ => x'.2) = c' := by simpa using h1
      exact h2
  obtain ⟨e, x₀, hx₀, hx₀N⟩ := hbank _ hpiece hnU
  -- an interval of the bank
  have hcl : ∀ r, realPt r ∈ closure half := Lib.N9_8.realPt_mem_closure_half
  have hcont : Continuous fun r : ℝ => (d.piece n).F (realPt (e.sign * r)) :=
    (hpiece.2 .left).1.1.2.comp_continuous (Lib.N8_1Fin.continuous_realPt.comp (by fun_prop)) fun r => hcl _
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ((hNo.preimage hcont).inter isOpen_Ioi) x₀ ⟨hx₀N, hx₀⟩
  have hint : ∀ r ∈ Ioo x₀ (x₀ + δ), (d.piece n).F (realPt (e.sign * r)) ∈ pt '' N ∧ 0 < r := fun r hr =>
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  -- a good position on it
  obtain ⟨hbc, hbv⟩ := welded_bank (forest_good γ x') hW e n
  obtain ⟨y, hy, honce, r, hr, hyr⟩ := bank_hit (r := forget (mid γ (Zip.one x'))) (t := e) (n := n) (by rw [hm]; exact hn)
    (fun r hr => by rw [hm]; exact R.fin d hd e n r hn hr) hbc hx₀ (lt_add_of_pos_right x₀ hδ) (G.once e)
  obtain ⟨hrN, hr0⟩ := hint r hr
  set v := Lev.lineTime (Zip.forestOf γ x' e).path y with hv
  have hv0 : 0 < v := (line_time (forest_good γ x' e) hy.le).2.2 hy
  have hmn : (mid γ (Zip.one x') n).isSome := by
    have h1 : (forget (mid γ (Zip.one x')) n).isSome := by rw [hm]; exact hn
    simpa [forget, RawChain.map] using h1
  obtain ⟨⟨l, g, b⟩, hlgb⟩ := Option.isSome_iff_exists.1 hmn
  have hval := (hrun n l g b hlgb).2 v
  simp only at hval
  rw [hbv y hy.le, hyr] at hval
  have hne : e.sign * r ≠ 0 := mul_ne_zero (by cases e <;> simp [Side.sign]) hr0.ne'
  have hval := hval (fun h => hne (by
    have h1 := OnePoint.coe_injective (show ((((e.sign * r : ℝ) : ℂ) : Sph)) = ((0 : ℂ) : Sph) from h)
    exact_mod_cast h1)) (OnePoint.coe_ne_infty _)
  obtain ⟨w, hwN, hw⟩ := hrN
  rw [← hw] at hval
  have hval' : (Zip.capOf x'.2).η (cTime γ x' v) = w := OnePoint.coe_injective hval
  refine ⟨w, hwN, ?_, ?_⟩
  · obtain ⟨-, a0, a1, a2, -, -, a3, a4⟩ := hpiece.2 e
    have h5 : (d.piece n).u e r ∈ Ioo ((d.piece n).a e) ((d.piece n).b e) := a3 ▸ mem_image_of_mem _ hr0
    have h6 : pt w ∈ (wall x'.2 e).trace :=
      ⟨(d.piece n).u e r, ⟨a0.trans h5.1.le, h5.2.le.trans a2⟩, by rw [← a4 r hr0, hw]⟩
    cases e
    · exact .inl h6
    · exact .inr h6
  · have h1 := G.follows v
    rw [R.qnt, hval'] at h1
    rw [h1]
    obtain ⟨h2, h3⟩ := honce
    refine ((S29N0.hulls C.drives).2.2.2 (Zip.qnt γ x u) (Zip.qnt γ x (u + v)) ?_).2 h2 |>.resolve_right ?_
    · rw [C.qnt]; exact C.time.mono.monotone le_self_add
    · rintro ⟨t, ht, e'⟩
      have h4 : Zip.qnt γ x (u + v) ≤ Zip.qnt γ x u := h3 t e' ▸ ht.2
      rw [C.qnt] at h4
      exact not_lt.2 h4 (C.time.mono (lt_add_of_pos_right u hv0))

/-- **Step (c).** `Π(ℍ) ⊆ D_s`. -/
theorem inside (C : Clock γ x) (R : Reg γ x') (G : Sk31.GlueMap γ x x' u q) : MapsTo q IGBlueprint.H (Sk31.remains γ x u) := by
  obtain ⟨hd, hi⟩ := conformal R G
  have hop : Topology.IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
  set D := Sk31.remains γ x u with hD
  have hDo : IsOpen D := S29N0.rest_open C.drives _
  have hDc : IsPreconnected Dᶜ := rest_compl C.drives _
  have hDH : D ⊆ IGBlueprint.H := S29N0.rest_subset _ _
  -- a bad point is on a wall
  have hbad : ∀ z ∈ IGBlueprint.H, q z ∉ D → pt z ∈ (wall x'.2 .left).trace ∪ (wall x'.2 .right).trace := fun z hz hq => by
    by_contra h
    refine hq (G.conf.maps ?_)
    rw [offWalls_eq]; exact ⟨hz, h⟩
  have hsimple : ∀ s, (wall x'.2 s).Simple := fun s => (R.shape.isWall s).2.1
  by_contra hne
  obtain ⟨z₀, hz₀, hq₀⟩ : ∃ z ∈ IGBlueprint.H, q z ∉ D := by
    by_contra h; push Not at h; exact hne h
  -- a connected set of bad points in one wall
  have key : ∃ (s : Side) (E : Set ℂ), E ⊆ IGBlueprint.H ∧ IsPreconnected E ∧ E.Nontrivial ∧ (∀ z ∈ E, q z ∉ D) ∧
      pt '' E ⊆ (wall x'.2 s).trace := by
    by_cases hR : ∃ z ∈ IGBlueprint.H, q z ∉ D ∧ pt z ∉ (wall x'.2 .right).trace
    · obtain ⟨z, hz, hq, hzr⟩ := hR
      have ho : IsOpen (IGBlueprint.H \ (wall x'.2 .right).finiteTrace) := isOpen_H.sdiff (Lib.N9_8.isClosed_finiteTrace _)
      obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (ho.mem_nhds ⟨hz, hzr⟩)
      obtain ⟨E, h1, h2, h3, h4⟩ := continuum hd hi hDo hDc hDH hr (hb.trans sdiff_subset) hq
      refine ⟨.left, E, h1.trans (hb.trans sdiff_subset), h2, h3, h4, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact (hbad w (hb (h1 hw)).1 (h4 w hw)).resolve_right (hb (h1 hw)).2
    · push Not at hR
      obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_H.mem_nhds hz₀)
      obtain ⟨E, h1, h2, h3, h4⟩ := continuum hd hi hDo hDc hDH hr hb hq₀
      refine ⟨.right, E, h1.trans hb, h2, h3, h4, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact hR w (hb (h1 hw)) (h4 w hw)
  obtain ⟨s, E, hEH, hEc, hEn, hEq, hEs⟩ := key
  obtain ⟨_, ⟨z, hz, rfl⟩, hnear⟩ := two_walls (hsimple s) (hsimple s.opp) (hEc.image _ hop.continuous.continuousOn)
    (hEn.image hop.injective) hEs
  have hU : (wall x'.2 s).trace ∪ (wall x'.2 s.opp).trace = (wall x'.2 .left).trace ∪ (wall x'.2 .right).trace := by
    cases s
    · rfl
    · exact union_comm _ _
  rw [hU] at hnear
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 (hop.continuous.continuousAt.preimage_mem_nhds hnear)
  obtain ⟨w, hw, hw1, hw2⟩ := good_point C R G Metric.isOpen_ball (convex_ball z r).isPreconnected (Metric.mem_ball_self hr)
    (hbad z (hEH hz) (hEq z hz))
  obtain ⟨w', hw', e⟩ := hb hw hw1
  exact hEq w' hw' (hop.injective e ▸ hw2)

/-- **31.B4 for one sample.** -/
theorem glue_onto (C : Clock γ x) (R : Reg γ x') (G : Sk31.GlueMap γ x x' u q) :
    DifferentiableOn ℂ q IGBlueprint.H ∧ BijOn q IGBlueprint.H (Sk31.remains γ x u) :=
  ⟨(conformal R G).1, inside C R G, (conformal R G).2, covers C R.toClock G⟩

end MoT.S31B4
