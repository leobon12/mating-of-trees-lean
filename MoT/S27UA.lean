import MoT.S27UAB
import MoT.S25FL9
import MoT.S25FL7
import MoT.Sk26Def

/-!
# 27.U1: near its end every gap is covered by one bead of the past, contained in the component of the gap

Text `41-unforest` 106-163. The deterministic parts are `S27UAA`
(the bead, the inclusion) and `S27UAB` (the component of a gap).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UA

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Sk25 MoT.Sec25Comp MoT.S25FL9

/-- Near `b` no time of `[s,t]` is a simultaneous minimum up to `q`: one coordinate returns at `b` to its value at `a`. -/
theorem no_record {Z : ℝ → ℝ × ℝ} (hZ : Continuous Z) {a b s t : ℝ} (hst : s < t) (hat : a < s) (htb : t < b) {f : ℝ × ℝ → ℝ}
    (hf : Continuous f) (hmono : ∀ x y : ℝ × ℝ, x.1 ≤ y.1 ∧ x.2 ≤ y.2 → f x ≤ f y) (hret : f (Z b) = f (Z a))
    (hin : ∀ u ∈ Ioo a b, f (Z a) < f (Z u)) :
    ∃ q₀ < b, t ≤ q₀ ∧ ∀ q, q₀ < q → q < b → ∀ p ∈ Icc s t, ¬ ∀ p' ∈ Icc p q, (Z p).1 ≤ (Z p').1 ∧ (Z p).2 ≤ (Z p').2 := by
  have hc : Continuous fun u => f (Z u) := hf.comp hZ
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hst.le) hc.continuousOn
  have h1 : f (Z b) < f (Z m) := hret ▸ hin m ⟨hat.trans_le hm.1, hm.2.trans_lt htb⟩
  obtain ⟨l, hl, hls⟩ := exists_Ioc_subset_of_mem_nhds ((hc.tendsto b).eventually_lt_const h1) ⟨t, htb⟩
  refine ⟨max l t, max_lt hl htb, le_max_right _ _, fun q hq hqb p hp hall => ?_⟩
  have h2 : f (Z q) < f (Z m) := hls ⟨(le_max_left _ _).trans_lt hq, hqb.le⟩
  have h3 : p ≤ q := hp.2.trans ((le_max_right _ _).trans hq.le)
  exact absurd ((hmono _ _ (hall q ⟨h3, le_rfl⟩)).trans_lt h2) (not_lt.2 (hmin hp))

/-- **27.U1, the remaining bead lies in the loop** (`41-unforest` 106-163). -/
theorem n27_U1 : ∀ {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ a b : ℝ≥0, IsGap (ancFree (futPath γ (h x) η)) a b → ∀ s t : ℝ, a < s → s < t → t < b → ∃ q₀ < (b : ℝ), ∀ q : ℚ, q₀ < q → (q : ℝ) < b →
        let D : Region := onSphere (win (η.interval a b))
        ∃ E, IsComp (SkB.openHalf η q .left) E ∧ (∀ u ∈ Icc s t, (q : ℝ) - u ∈ interior (SkB.beadTimes η q .left E)) ∧
          SkB.beadTimes η q .left E ⊆ Icc 0 (q - a) ∧ E ⊆ D ∧ IsComp (D \ (fun u => pt (η.η u)) '' Icc (q : ℝ) b) E ∧
          ∀ᵐ u ∂volume.restrict (Icc s t), pt (η.η u) ∈ E := by
  intro γ hγ Ω _ P h ξ hC
  have h0 : 0 < γ := (Real.sqrt_nonneg 2).trans_lt hγ.1
  have hγ' : γ ∈ Ioo 0 2 := ⟨h0, hγ.2⟩
  have hthin : 2 < γ ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [hγ.1, Real.sqrt_nonneg 2]
  have := hC.prob
  obtain ⟨σ, r, hσ, hr, hall⟩ := MoT.Pf.S19_N7.thm19_3 γ hγ'
  have hZ := (hall P h ξ hC).1
  have hB := S31B1.planar_of_pair hZ (abs_le.2 ⟨hr.1.le, hr.2.le⟩)
  filter_upwards [MoT.S25BRC.n25_Fl2_beads hγ P h ξ hC 0, S25J.n25_J2 hγ P h ξ hC 0, S25FL7.n25_Fl7 hγ P h ξ hC 0, S25FL9.n25_Fl9 hγ P h ξ hC 0,
    S25FL4.n25_Fl4 hγ P h ξ hC 0, S22C1.c22_1 γ hγ' hthin P h ξ hC, ae_single_dense hγ' hC, MoT.Pf.S17_N17_3.n17_3_area γ hγ' P h ξ hC,
    MoT.Pf.S17_N17_3.quantum_clock γ hγ' P h ξ hC, hZ.cont, hZ.zero, Pf.S02_C5.ae_gap_increment hσ hr hB,
    Pf.S02_C4.ae_no_gap_zero hσ hB] with x hF2 hJ2 hF7 hF9 hF4 h22 hs harea hq hcZ hz0 hinc hgap0
  intro η a b hg s t has hst htb
  set Z := lengthPair γ (h x) η with hZdef
  have hcont : Continuous η.η := hq.2.1.1
  have hc : ContourFacts η := harea.2.1
  have ez : incrZ Z 0 = futPath γ (h x) η := by
    funext u
    show Z (0 + u) - Z 0 = Z u
    rw [show Z 0 = 0 from hz0, sub_zero, zero_add]
  have hg' : IsGap (ancFree (incrZ Z 0)) a b := by rw [ez]; exact hg
  -- the component of the gap
  have hR : Rules γ (h x) η := by
    refine ⟨fun D p F o e β hb V hV => ?_, fun D p F o e β p' F' o' e' β' hb hb' => ?_⟩
    · obtain ⟨g1, s, φ, u, g2, -⟩ := (hF2.2.2 D p F o e β hb).2.2.2.2.2.2 V hV
      exact ⟨g2.chart.1.2.1.1, g1⟩
    · obtain ⟨c, k1, k2, -, -, k3⟩ := hJ2 D p F o e β p' F' o' e' β' hb hb'
      exact ⟨c, k1, k2, k3⟩
  obtain ⟨O, hO⟩ := exists_filled hR hF7 hF9 (fun D p F o e β hb V hV => (hF4 D p F o e β hb V hV).2.2.2.2) hg'
  -- one coordinate returns, both are above the opening inside the gap
  have ha0 : 0 < a := pos_iff_ne_zero.2 fun h => hgap0 b (h ▸ hg)
  have hfut : Continuous (futPath γ (h x) η) := hcZ.comp NNReal.continuous_coe
  have hanc : ∀ u ∈ Ioo (a : ℝ) b, (Z a).1 < (Z u).1 ∧ (Z a).2 < (Z u).2 := by
    intro u hu
    obtain ⟨u, rfl⟩ : ∃ u₀ : ℝ≥0, (u₀ : ℝ) = u := ⟨⟨u, a.2.trans hu.1.le⟩, rfl⟩
    have hu' : u ∈ Ioo a b := ⟨NNReal.coe_lt_coe.1 hu.1, NNReal.coe_lt_coe.1 hu.2⟩
    exact ((Pf.S02_C4.gap_isAnc hfut hg ha0).1 u hu').2 u ⟨hu'.1, le_rfl⟩
  obtain ⟨q₀, hq₀, htq₀, hno⟩ : ∃ q₀ < (b : ℝ), t ≤ q₀ ∧ ∀ q, q₀ < q → q < b → ∀ p ∈ Icc s t,
      ¬ ∀ p' ∈ Icc p q, (Z p).1 ≤ (Z p').1 ∧ (Z p).2 ≤ (Z p').2 := by
    rcases hinc a b hg with ⟨hret, -⟩ | ⟨hret, -⟩
    · exact no_record hcZ hst has htb continuous_fst (fun _ _ h => h.1) hret fun u hu => (hanc u hu).1
    · exact no_record hcZ hst has htb continuous_snd (fun _ _ h => h.2) hret fun u hu => (hanc u hu).2
  refine ⟨q₀, hq₀, fun q hq₀q hqb => ?_⟩
  have hPR : PastRead η Z q := by
    obtain ⟨g1, g2, g3, -⟩ := h22 q .left
    exact ⟨g1, fun V hV => (g2 V hV).1, g3⟩
  obtain ⟨E, hE, hEt, hEs⟩ := exists_bead hcont hc hs hPR hst.le (htq₀.trans_lt hq₀q) (hno q hq₀q hqb)
  obtain ⟨w, hw, hw1⟩ := hs s t hst
  obtain ⟨k1, k2, k3⟩ := bead_in hc hO hqb hE ⟨(has.trans hw.1).le, (hw.2.trans htb).le⟩ (hEs w (Ioo_subset_Icc_self hw) hw1)
  have hDO := region_eq hcont hq.2.2.1 hs hO
  -- almost every time is a single visit
  have hone : ∀ᵐ u ∂(volume : Measure ℝ), η.η ⁻¹' {η.η u} = {u} := by
    have h1 : volume (η.η ⁻¹' {z | (η.η ⁻¹' {z}).Nontrivial}) = 0 :=
      Measure.preimage_null_of_map_null hcont.aemeasurable (harea.1 ▸ harea.2.2.1)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with u hu
    exact (not_nontrivial_iff.1 hu).eq_singleton_of_mem rfl
  intro D
  have hD : D = O := hDO
  refine ⟨E, hE, hEt, k3, hD ▸ k1, hD ▸ k2, ?_⟩
  filter_upwards [ae_restrict_of_ae hone, ae_restrict_mem measurableSet_Icc] with u h1 h2 using hEs u h2 h1

end MoT.S27UA
