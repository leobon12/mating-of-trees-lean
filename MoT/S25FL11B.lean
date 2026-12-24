import MoT.Sk25Def
import MoT.S25FL11A
import MoT.S35J3C

/-!
# Piece 25.Fl11, part B: components of the critical chord under a dilation

* `born_dl`, `goes_dl`: birth and turning are carried along by a dilation.
* `swallowed_dl`: a component as in `IsBeadComp`, dilated, is a component as in `IsSwallowed`.
* `ae_comp`: almost surely each component of the critical chord is of this kind, with the turning of 25.Fl11.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S25FL11

open MoT.Sec25Comp MoT.Sk25 MoT.S35J3

variable {s : ℝ≥0} {Γ A c : Curve} {V : Region} {f : SphereMap} {d : Fusion}

/-! ### Faces and births -/

theorem faces_dl (hs : 0 < s) (h : V ∈ Γ.faces) : dilation s '' V ∈ (Γ.map (dilation s)).faces := by
  have := comp_dlS hs h
  rwa [off_trace hs] at this

/-- The components of the dilated chord are the dilated components. -/
theorem faces_dl_inv (hs : 0 < s) (h : V ∈ (Γ.map (dilation s)).faces) : ∃ V₀ ∈ Γ.faces, V = dilation s '' V₀ := by
  have h1 := faces_dl (inv_pos.2 hs) h
  rw [map_back hs] at h1
  refine ⟨_, h1, ?_⟩
  have := dil_sc (inv_pos.2 hs) V
  rw [inv_inv] at this
  exact this.symm

theorem active_dl (hs : 0 < s) (P : Region) : dilation s '' activeRegion half pole P ⊆ activeRegion half pole (dilation s '' P) := by
  have hp : pole ∈ dilation s '' P ↔ pole ∈ P :=
    ⟨fun ⟨x, hx, e⟩ => (dinj hs (e.trans (show pole = dilation s pole from rfl))) ▸ hx, fun h => ⟨pole, h, rfl⟩⟩
  unfold activeRegion
  by_cases h : pole ∈ P
  · rw [ite_eq_left h, image_empty]; exact empty_subset _
  · rw [ite_eq_right h, ite_eq_right fun h' => h (hp.1 h')]
    rintro _ ⟨z, ⟨hz, hc⟩, rfl⟩
    have e : dilation s '' (half \ P) = half \ dilation s '' P := by rw [image_sdiff (dinj hs), dil_halfS hs]
    refine ⟨e ▸ mem_image_of_mem _ hz, ?_⟩
    have h1 := (Lib.N14_2.dilationHomeo (NNReal.coe_pos.2 hs)).image_connectedComponentIn hz
    have h2 := (Lib.N14_2.dilationHomeo (NNReal.coe_pos.2 hs)).image_closure (connectedComponentIn (half \ P) z)
    change dilation s '' _ = connectedComponentIn (dilation s '' _) (dilation s z) at h1
    change dilation s '' _ = closure (dilation s '' _) at h2
    rw [← e, ← h1, ← h2]
    exact ⟨pole, hc, rfl⟩

theorem born_dl (hs : 0 < s) {φ : ℝ → ℝ} (h : Ck s Γ φ) {t : ℝ} (hb : Γ.born V t) :
    (Γ.map (dilation s)).born (dilation s '' V) (φ t) := by
  obtain ⟨ht, h1, h2, h3, h4, h5⟩ := hb
  have ht' := Ioo_subset_Icc_self ht
  have part0 : ∀ r ∈ Icc (0 : ℝ) 1, (Γ.map (dilation s)).part 0 (φ r) = (Γ.part 0 r).map (dilation s) := fun r hr => by
    have := h.part 0 r le_rfl hr.1 hr.2
    rwa [h.clk.zero] at this
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let D := Lib.N14_2.dilationHomeo (NNReal.coe_pos.2 hs)
  refine ⟨⟨?_, ?_⟩, faces_dl hs h1, ?_, ?_, ?_, fun r hr => ?_⟩
  · have := h.mono m0 ht' ht.1; rwa [h.clk.zero] at this
  · have := h.mono ht' m1 ht.2; rwa [h.clk.one] at this
  · rw [part0 t ht']; exact faces_dl hs h2
  · have e : dilation s '' closure V = closure (dilation s '' V) := D.image_closure V
    rw [← e]
    rintro ⟨x, hx, e'⟩
    exact h3 ((dinj hs (e'.trans (show pole = dilation s pole from rfl))) ▸ hx)
  · have e : dilation s '' frontier V = frontier (dilation s '' V) := D.image_frontier V
    rw [part0 t ht', trace_dl hs, ← e]; exact image_mono h4
  · have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.le.trans (h.clk.maps ht').2⟩
    obtain ⟨q, hq, rfl⟩ := h.clk.surj hr1
    have hqt : q < t := by
      by_contra hn
      exact absurd (h.clk.mono ht' hq (not_lt.1 hn)) (not_le.2 hr.2)
    unfold Curve.survivor
    rw [part0 q hq, trace_dl hs]
    exact (image_mono (h5 q ⟨hq.1, hqt⟩)).trans (active_dl hs _)

/-! ### Turning -/

theorem unique_map {X : Curve} {G : SphereMap} (hG : Continuous G) (hi : Function.Injective G) {x : Sph} (h : ∃! t, t ∈ X.times x) :
    ∃! t, t ∈ (X.map G).times (G x) := by
  obtain ⟨φ, hφ, hr⟩ := map_clocked (X := X) hG.continuousOn
  obtain ⟨t, ht, hu⟩ := h
  refine ⟨φ t, ⟨hφ.maps ht.1, by rw [hr t ht.1, ht.2]⟩, fun r hr' => ?_⟩
  obtain ⟨q, hq, rfl⟩ := hφ.surj hr'.1
  rw [hu q ⟨hq, hi ((hr q hq).symm.trans hr'.2)⟩]

theorem unique_dl (hs : 0 < s) {x : Sph} (h : ∃! t, t ∈ (c.map (dilation s)).times (dilation s x)) : ∃! t, t ∈ c.times x := by
  have := unique_map (dcont (inv_pos.2 hs)) (dinj (inv_pos.2 hs)) h
  rwa [map_back hs, dil_dil hs] at this

theorem goesCcw_dl (hs : 0 < s) (h : GoesCcw c f) : GoesCcw (c.map (dilation s)) (dilation s ∘ f) := fun x y hxy hx hy =>
  precedes_map (dcont hs).continuousOn (h x y hxy (unique_dl hs hx) (unique_dl hs hy)) hx hy

theorem goesCw_dl (hs : 0 < s) (h : GoesCw c f) : GoesCw (c.map (dilation s)) (dilation s ∘ f) := fun x y hxy hx hy =>
  precedes_map (dcont hs).continuousOn (h x y hxy (unique_dl hs hx) (unique_dl hs hy)) hy hx

theorem goes_dl (hs : 0 < s) {e : Side} (h : e.select (GoesCw c f) (GoesCcw c f)) :
    e.select (GoesCw (c.map (dilation s)) (dilation s ∘ f)) (GoesCcw (c.map (dilation s)) (dilation s ∘ f)) := by
  cases e
  · exact goesCw_dl hs h
  · exact goesCcw_dl hs h

/-! ### One component -/

theorem jordan_of_chart (h : Extended f half V) (hi : InjOn f (closure half)) : JordanDisk V := by
  refine ⟨f ∘ Lib.HydroBdry.T.symm, Lib.N46_2Fin.disc_ext h, fun p hp q hq e => ?_⟩
  have h : ∀ {p : Sph}, p ∈ closure disc → Lib.HydroBdry.T.symm p ∈ closure half := fun {p} hp => by
    rw [← Lib.HydroBdry.T_image_half, ← Lib.HydroBdry.T.image_closure] at hp
    obtain ⟨w, hw, rfl⟩ := hp
    rw [Lib.HydroBdry.T.symm_apply_apply]; exact hw
  exact Lib.HydroBdry.T.symm.injective (hi (h hp) (h hq) e)

theorem singleBlock_dl (hs : 0 < s) (hA : A.start ≠ A.finish) (h : A.singleBlock V) :
    (A.map (dilation s)).singleBlock (dilation s '' V) := by
  obtain ⟨φ, hφ⟩ := exists_ck hs hA
  obtain ⟨hne, hcl, htr⟩ := h
  have hsub : A.inRegion V ⊆ Icc 0 1 := fun _ ht => ht.1
  have hb : BddBelow (A.inRegion V) := ⟨0, fun _ ht => (hsub ht).1⟩
  have ha : BddAbove (A.inRegion V) := ⟨1, fun _ ht => (hsub ht).2⟩
  have hc1 : closure (A.inRegion V) ⊆ Icc 0 1 := closure_minimal hsub isClosed_Icc
  have hle : A.firstIn V ≤ A.lastIn V := csInf_le_csSup hne hb ha
  have mi : A.firstIn V ∈ Icc (0 : ℝ) 1 := hc1 (csInf_mem_closure hne hb)
  have ms : A.lastIn V ∈ Icc (0 : ℝ) 1 := hc1 (csSup_mem_closure hne ha)
  have hJ : Icc (A.firstIn V) (A.lastIn V) ⊆ Icc 0 1 := Icc_subset_Icc mi.1 ms.2
  have himg : φ '' Icc (A.firstIn V) (A.lastIn V) = Icc (φ (A.firstIn V)) (φ (A.lastIn V)) :=
    Subset.antisymm (image_subset_iff.2 fun t ht => ⟨hφ.clk.mono mi (hJ ht) ht.1, hφ.clk.mono (hJ ht) ms ht.2⟩)
      (intermediate_value_Icc hle (hφ.clk.cont.mono hJ))
  have hcl' : closure ((A.map (dilation s)).inRegion (dilation s '' V)) = Icc (φ (A.firstIn V)) (φ (A.lastIn V)) := by
    rw [inRegion_dl hs hφ, ← himg, ← hcl]
    have hcont : ContinuousOn φ (closure (A.inRegion V)) := hφ.clk.cont.mono hc1
    refine Subset.antisymm (closure_minimal (image_mono subset_closure) ?_) hcont.image_closure
    exact ((isCompact_Icc.of_isClosed_subset isClosed_closure hc1).image_of_continuousOn hcont).isClosed
  have hne' : ((A.map (dilation s)).inRegion (dilation s '' V)).Nonempty := by rw [inRegion_dl hs hφ]; exact hne.image _
  have hle' := hφ.clk.mono mi ms hle
  have e1 : (A.map (dilation s)).firstIn (dilation s '' V) = φ (A.firstIn V) :=
    ((isGLB_iff_of_subset_of_subset_closure subset_closure Subset.rfl).2 (hcl' ▸ isGLB_Icc hle')).csInf_eq hne'
  have e2 : (A.map (dilation s)).lastIn (dilation s '' V) = φ (A.lastIn V) :=
    ((isLUB_iff_of_subset_of_subset_closure subset_closure Subset.rfl).2 (hcl' ▸ isLUB_Icc hle')).csSup_eq hne'
  refine ⟨hne', by rw [hcl', e1, e2], ?_⟩
  rw [inBlock_dl hs hA, trace_dl hs, htr]
  exact (Lib.N14_2.dilationHomeo (NNReal.coe_pos.2 hs)).image_closure V

/-- **A component of the chord, dilated.** -/
theorem swallowed_dl (hs : 0 < s) (h : IsBeadComp Γ A d) (hΓ : Γ.start ≠ Γ.finish) (hA : A.start ≠ A.finish)
    (htr : (rootFill d.K d.side d.unsigned).trace = closure half) (hg : d.side.select (GoesCw d.past d.chart) (GoesCcw d.past d.chart)) :
    IsSwallowed d.K (Γ.map (dilation s)) (A.map (dilation s)) (dilation s '' d.cell) d.side (dilation s ∘ d.chart) d.unsigned ∧
      GoesAs d.side (Γ.map (dilation s)) (dilation s '' d.cell) (dilation s ∘ d.chart) := by
  obtain ⟨φ, hφ⟩ := exists_ck hs hΓ
  obtain ⟨t, hb, hp⟩ := h.born
  have hbd := born_dl hs hφ hb
  have ht := Ioo_subset_Icc_self hb.1
  have hroot : d.chart pole = Γ.run t := by rw [h.root, ← hp, Lib.N60_4Fin.part_finish]
  have hext := ext_post hs h.chart
  have hinj : InjOn (dilation s ∘ d.chart) (closure half) := (dinj hs).comp_injOn h.inj
  have hpart : (Γ.map (dilation s)).part 0 (φ t) = d.past.map (dilation s) := by
    have := hφ.part 0 t le_rfl ht.1 ht.2
    rwa [hφ.clk.zero, hp] at this
  refine ⟨⟨faces_dl hs h.face, ⟨φ t, hbd, ?_⟩, jordan_of_chart hext hinj, hext, hinj, singleBlock_dl hs hA h.block, ?_, ?_, ?_⟩,
    φ t, hbd, ?_⟩
  · rw [hφ.run t ht, Function.comp_apply, hroot]
  · rw [inBlock_dl hs hA, h.filled]
    exact Lib.N67_1Fin.map_map' (by rw [htr]; exact h.chart.2) (dcont hs).continuousOn
  · rw [inBlock_dl hs hA, start_dl hs, h.start, Function.comp_apply, h.root]
  · rw [inBlock_dl hs hA, finish_dl hs, h.finish, Function.comp_apply, h.root]
  · rw [hpart]; exact goes_dl hs hg

/-! ### Almost surely -/

/-- **Every component of the critical chord, in every scale**, is swallowed with a side and turned round as this side says. -/
theorem ae_comp (K : ℝ) (hK : narrow K) : ∀ᵐ g ∂(criticalPair K).field K, ∀ s : ℝ≥0, 0 < s →
    ∀ V ∈ ((graphPath K (criticalPair K) g).map (dilation s)).faces, ∃ e φ u,
      IsSwallowed K ((graphPath K (criticalPair K) g).map (dilation s)) ((pairedFill K g).map (dilation s)) V e φ u ∧
        GoesAs e ((graphPath K (criticalPair K) g).map (dilation s)) V φ := by
  obtain ⟨z, hz⟩ := Lib.N49_2Fin.exists_inHalf
  have hw := (MoT.Pf.S25_Fl1.profiles K hK).2.2.2
  have hzH : ∀ i, z i ∈ H := fun i => hz.1.1 (mem_range_self i)
  have h1 : ∀ᵐ g ∂(criticalPair K).field K, ∀ i, let d := fusedAt K (criticalPair K) g (z i)
      d.side.select (GoesCw d.past d.chart) (GoesCcw d.past d.chart) := ae_all_iff.2 fun i => ae_goes K _ (z i) hK hw (hzH i)
  have h2 : ∀ᵐ g ∂(criticalPair K).field K, ∀ i, (rootFill K (Fusion.side (fusedAt K (criticalPair K) g (z i)))
      (Fusion.unsigned (fusedAt K (criticalPair K) g (z i)))).trace = closure half :=
    ae_all_iff.2 fun i => Lib.N51_1Fin.cell_law n35_3 Lib.N51_1Fin.lawStep hK hw (hzH i) (p := fun s h => (rootFill K s h).trace = closure half)
      fun s => by filter_upwards [(n49_2 K s hK).2.1.2.2.2.2.1] with h hh using hh.2
  filter_upwards [ae_isBeadComp K hK z hz, h1, h2, (n48_3 K hK).1,
    Lib.N5_4.ae_graph_geom (by linarith [hK.1]) (Lib.N3_2.ordered_adj (crit K) (crit K)), MoT.Pf.S25_Fl1.chordInsertions_pairedFill K hK z hz]
    with g g1 g2 g3 g4 g5 g6 s hs V hV
  obtain ⟨V₀, hV₀, rfl⟩ := faces_dl_inv hs hV
  rw [g1.1] at hV₀
  obtain ⟨i, rfl⟩ := hV₀
  obtain ⟨-, -, -, -, T, hT, -⟩ := g6
  have hΓ : (graphPath K (criticalPair K) g).start ≠ (graphPath K (criticalPair K) g).finish := by
    rw [show (graphPath K (criticalPair K) g).start = pt 0 from g5.1, hT.2.2.1]; exact OnePoint.coe_ne_infty _
  have hA : (pairedFill K g).start ≠ (pairedFill K g).finish := by
    rw [hT.2.1]
    intro h
    have h3 : (0 : ℝ) ∈ (pairedFill K g).times pole := ⟨⟨le_rfl, zero_le_one⟩, h⟩
    rw [g4.2.1] at h3
    exact zero_ne_one h3
  exact ⟨_, _, _, swallowed_dl hs (g1.2 i) hΓ hA (g3 i) (g2 i)⟩

end MoT.S25FL11
