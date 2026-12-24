import MoT.S28C3B

/-!
# Piece 31.B4, part B: simple curves and the pieces between the walls

* `arc_sub`: a connected subset with two points of a simple curve contains an open arc of it, which is relatively open in the curve.
* `two_walls`: a connected set with two points in the union of two simple curves has a point near which both curves stay in the set.
* `bank_near`: near every point of `ℍ` which lies on a wall there is a point of the bank of a piece between the walls.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint
open scoped NNReal Real Classical

namespace MoT.S31B4

open MoT.For MoT.S28C1

theorem part_trace (c : Curve) (a b : ℝ) : (c.part a b).trace = (fun s => c.run (a + (b - a) * s)) '' unitInterval :=
  Lib.N5_2.trace_ofFun ((Lib.N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn

/-- An open arc of a simple curve is relatively open in it. -/
theorem arc_open {w : Curve} (hw : w.Simple) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) {z : Sph} (hz : z ∈ w.run '' Ioo a b) :
    ∀ᶠ y in 𝓝 z, y ∈ w.trace → y ∈ w.run '' Ioo a b := by
  obtain ⟨t, ht, rfl⟩ := hz
  have hsub : Ioo a b ⊆ unitInterval := fun s hs => ⟨ha.trans hs.1.le, hs.2.le.trans hb⟩
  have hc : IsClosed (w.run '' (unitInterval \ Ioo a b)) :=
    (((isCompact_Icc : IsCompact unitInterval).diff isOpen_Ioo).image (Lib.N17_2Window.continuous_run w)).isClosed
  have hn : w.run t ∉ w.run '' (unitInterval \ Ioo a b) := by
    rintro ⟨s, hs, e⟩
    exact hs.2 (hw hs.1 (hsub ht) e ▸ ht)
  filter_upwards [hc.isOpen_compl.mem_nhds hn] with y hy
  rintro ⟨s, hs, rfl⟩
  by_contra h
  exact hy ⟨s, ⟨hs, fun h' => h ⟨s, h', rfl⟩⟩, rfl⟩

/-- A connected subset of a simple curve which has two points contains an open arc. -/
theorem arc_sub {w : Curve} (hw : w.Simple) {C : Set Sph} (hC : IsPreconnected C) (hn : C.Nontrivial) (hs : C ⊆ w.trace) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ w.run '' Ioo a b ⊆ C := by
  -- the inverse of `w.run` on the trace is continuous
  let g : unitInterval → Sph := fun t => w.run t
  have hg : Topology.IsClosedEmbedding g := by
    refine Continuous.isClosedEmbedding ((Lib.N17_2Window.continuous_run w).comp continuous_subtype_val) fun x y e => ?_
    exact Subtype.ext (hw x.2 y.2 e)
  have hr : C ⊆ range g := fun y hy => by
    obtain ⟨t, ht, rfl⟩ := hs hy; exact ⟨⟨t, ht⟩, rfl⟩
  have hpre : IsPreconnected (g ⁻¹' C) := by
    rw [← hg.isInducing.isPreconnected_image, image_preimage_eq_of_subset hr]; exact hC
  have hpre' : IsPreconnected ((↑) '' (g ⁻¹' C) : Set ℝ) := hpre.image _ continuous_subtype_val.continuousOn
  obtain ⟨x, hx, y, hy, hxy⟩ := hn
  obtain ⟨s, rfl⟩ := hr hx
  obtain ⟨t, rfl⟩ := hr hy
  have key : ∀ s t : unitInterval, g s ∈ C → g t ∈ C → s < t → ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ w.run '' Ioo a b ⊆ C := by
    intro s t hs ht hst
    refine ⟨s, t, s.2.1, hst, t.2.2, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨r', hr', e⟩ := hpre'.Icc_subset ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ (Ioo_subset_Icc_self hr)
    rw [← e]; exact hr'
  rcases lt_trichotomy s t with h | h | h
  · exact key s t hx hy h
  · exact absurd (congrArg g h) hxy
  · exact key t s hy hx h

theorem arc_facts {w : Curve} (hw : w.Simple) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    IsPreconnected (w.run '' Ioo a b) ∧ (w.run '' Ioo a b).Nontrivial ∧ w.run '' Ioo a b ⊆ w.trace := by
  have hsub : Ioo a b ⊆ unitInterval := fun s hs => ⟨ha.trans hs.1.le, hs.2.le.trans hb⟩
  refine ⟨isPreconnected_Ioo.image _ (Lib.N17_2Window.continuous_run w).continuousOn, ?_, image_mono hsub⟩
  exact (Ioo_infinite hab).nontrivial.image_of_injOn (hw.mono hsub)

/-- A connected set with two points in one simple curve `w`; the other one, `w'`, is arbitrary or also simple. Somewhere in `C` both
curves stay in `C`. -/
theorem two_walls {w w' : Curve} (hw : w.Simple) (hw' : w'.Simple) {C : Set Sph} (hC : IsPreconnected C) (hn : C.Nontrivial)
    (hs : C ⊆ w.trace) : ∃ z ∈ C, ∀ᶠ y in 𝓝 z, y ∈ w.trace ∪ w'.trace → y ∈ C := by
  obtain ⟨a, b, ha, hab, hb, hJ⟩ := arc_sub hw hC hn hs
  obtain ⟨f1, f2, f3⟩ := arc_facts hw ha hab hb
  by_cases h : w.run '' Ioo a b ⊆ w'.trace
  · obtain ⟨a', b', ha', hab', hb', hJ'⟩ := arc_sub hw' f1 f2 h
    obtain ⟨z, hz⟩ := (arc_facts hw' ha' hab' hb').2.1.nonempty
    refine ⟨z, hJ (hJ' hz), ?_⟩
    filter_upwards [arc_open hw ha hb (hJ' hz), arc_open hw' ha' hb' hz] with y h1 h2 h3
    exact h3.elim (fun h => hJ (h1 h)) fun h => hJ (hJ' (h2 h))
  · obtain ⟨z, hz, hz'⟩ := not_subset.1 h
    refine ⟨z, hJ hz, ?_⟩
    filter_upwards [arc_open hw ha hb hz, (Lib.N9_8.isClosed_trace w').isOpen_compl.mem_nhds hz'] with y h1 h2 h3
    exact h3.elim (fun h => hJ (h1 h)) fun h => absurd h h2

/-- **Near a point of a wall in `ℍ` there is a point of a bank of a piece between the walls.** -/
theorem bank_near {c : Curve} (h : WallShape c) {z : Sph} (hzw : z ∈ (wall c .left).trace ∪ (wall c .right).trace)
    {N : Set Sph} (hN : IsOpen N) (hNc : IsPreconnected N) (hzN : z ∈ N) :
    ∃ p, IsPiece half (wall c) p ∧ ∀ p', IsPiece half (wall c) p' → p'.U = p.U → ∃ (e : Side) (x : ℝ), 0 < x ∧
      p'.F (realPt (e.sign * x)) ∈ N := by
  have hrun := Lib.N17_2Window.continuous_run c
  -- a time in the neighbourhood, inside a piece
  obtain ⟨t, ht, rfl⟩ := S28C3.walls_sub h hzw
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hN.preimage hrun) t hzN
  obtain ⟨p, hp, s, hs, hs'⟩ := h.dense (max 0 (t - δ)) (min 1 (t + δ)) (le_max_left _ _)
    (max_lt (lt_min one_pos (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith))) (min_le_left _ _)
  have hsN : c.run s ∈ N := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [(max_lt_iff.1 hs.1).2, (lt_min_iff.1 hs.2).2])
  have hscl : c.run s ∈ closure p.U := by
    refine (h.through p hp).2.2.2 ?_
    rw [Curve.inBlock, part_trace]
    have h0 : 0 < c.lastIn p.U - c.firstIn p.U := sub_pos.2 (hs'.1.trans hs'.2)
    refine ⟨(s - c.firstIn p.U) / (c.lastIn p.U - c.firstIn p.U), ⟨div_nonneg (sub_nonneg.2 hs'.1.le) h0.le, ?_⟩, ?_⟩
    · rw [div_le_one h0]; linarith [hs'.2]
    · show c.run _ = c.run s
      congr 1; field_simp; ring
  refine ⟨p, hp, fun p' hp' hU => ?_⟩
  obtain ⟨⟨⟨-, hreg, -⟩, hcont⟩, -, -⟩ := id (hp'.2 .left).1
  have hzU : c.run t ∉ p'.U := fun hm => by
    obtain ⟨⟨z₀, -, e⟩, -⟩ := hp'
    rw [e] at hm
    exact (connectedComponentIn_subset _ _ hm).2 hzw
  have hmeet : (N ∩ p'.U).Nonempty := mem_closure_iff.1 (hU ▸ hscl) N hN hsN
  -- a boundary point of the piece in the neighbourhood
  obtain ⟨y, hyN, hy⟩ : ∃ y ∈ N, y ∈ closure p'.U \ p'.U := by
    by_contra hne
    push Not at hne
    obtain ⟨y, -, hy, hy'⟩ := hNc p'.U (closure p'.U)ᶜ hreg.1 isClosed_closure.isOpen_compl
      (fun y hy => by
        by_cases h1 : y ∈ p'.U
        · exact Or.inl h1
        · exact Or.inr fun h2 => hne y hy ⟨h2, h1⟩) hmeet
      ⟨c.run t, hzN, fun h2 => hne _ hzN ⟨h2, hzU⟩⟩
    exact hy' (subset_closure hy)
  obtain ⟨w, hw, hw'⟩ := Lib.N77_3Fin.over_real (hp'.2 .left).1.1 hy
  -- the ends of the bank are limits of its points
  have lim : ∀ (L : Filter ℝ) [L.NeBot], w ∈ closure half → Tendsto (fun x : ℝ => realPt (Side.right.sign * x)) L (𝓝 w) →
      (∀ᶠ x in L, 0 < x) → ∃ (e : Side) (x : ℝ), 0 < x ∧ p'.F (realPt (e.sign * x)) ∈ N := fun L _ hwc hL hpos => by
    have h1 : Tendsto (fun x : ℝ => p'.F (realPt (Side.right.sign * x))) L (𝓝 y) := by
      rw [← hw]
      exact (hcont w hwc).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hL, Eventually.of_forall fun x => Lib.N9_8.realPt_mem_closure_half _⟩)
    obtain ⟨x, hx, hx'⟩ := ((h1.eventually (hN.mem_nhds hyN)).and hpos).exists
    exact ⟨.right, x, hx', hx⟩
  have hsg : Side.right.sign = 1 := rfl
  rcases hw' with rfl | ⟨r, rfl⟩
  · refine lim atTop Lib.N17_2Chart.pole_mem ?_ (eventually_gt_atTop 0)
    simp only [hsg, one_mul]
    exact Lib.N9_3Fin.tendsto_realPt (tendsto_abs_atTop_atTop)
  · rcases eq_or_ne r 0 with rfl | hr
    · refine lim (𝓝[>] 0) (Lib.N9_8.realPt_mem_closure_half _) ?_ self_mem_nhdsWithin
      simp only [hsg, one_mul]
      exact (Lib.N8_1Fin.continuous_realPt.tendsto 0).mono_left nhdsWithin_le_nhds
    · obtain ⟨e, he⟩ := Lib.N9_3Fin.sign_pos_or hr
      obtain ⟨x, hx, rfl⟩ := Lib.N47_2Fin.ray_sign he
      exact ⟨e, x, hx, hw ▸ hyN⟩

end MoT.S31B4
