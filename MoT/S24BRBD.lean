import MoT.S24BRBC
import MoT.S09B2BA
import MoT.S15A4K
import MoT.JnH2

/-!
# 24.N8, part D: lengths and area of the tagged field

`ae_ok`: the bead has them (`JnH2.n8_bead`), a dilation keeps them (3.A4), and the formula of part C carries the null set over to the tagged
field, for every place `v` of the tag.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24BRB

open MoT.Anc MoT.For MoT.S03F1 MoT.Sk24t MoT.S24N9A

variable {γ a : ℝ}

/-! ## Lengths and area -/

/-- Second part of 24.N8 for one field. -/
def Ok (γ : ℝ) (h : HField) : Prop :=
  (∀ s, 0 < bankTotal γ h s ∧ bankTotal γ h s < ⊤) ∧ 0 < qArea γ h univ ∧ qArea γ h univ < ⊤ ∧
    diffuseSupport {0}ᶜ (qLen γ h) ∧ diffuseSupport (points hWin) (qArea γ h)

theorem measurableSet_ray (s : Side) : MeasurableSet s.ray := measurableSet_lt measurable_const (measurable_const_mul _)

theorem ray_open (s : Side) : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)

theorem ray_sub (s : Side) : s.ray ⊆ ({0}ᶜ : Set ℝ) := fun x hx h0 => by
  have h : 0 < s.sign * x := hx
  rw [show x = 0 from h0, mul_zero] at h; exact lt_irrefl _ h

theorem ray_ne (s : Side) : s.ray.Nonempty := by
  cases s
  · exact ⟨-1, by show 0 < Side.sign .left * (-1 : ℝ); simp [Side.sign]⟩
  · exact ⟨1, by show 0 < Side.sign .right * (1 : ℝ); simp [Side.sign]⟩

theorem ok_of_good {h : HField} (H : Sec24N8.Good γ h) : Ok γ h := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have d1 : diffuseSupport {0}ᶜ (qLen γ h) := by
    refine ⟨h3, fun B _ hB ⟨x, hx⟩ => ?_⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hB x hx
    refine (h5 (x - ε) (x + ε) (by linarith)).trans_le (measure_mono ?_)
    rw [← Real.ball_eq_Ioo]; exact hb
  have d2 : diffuseSupport (points hWin) (qArea γ h) := ⟨h4, fun B hs hB hn => h6 B hB hn hs⟩
  refine ⟨fun s => ⟨?_, h1 s⟩, ?_, h2, d1, d2⟩
  · rw [bankTotal_eq]; exact d1.2 _ (ray_sub s) (ray_open s) (ray_ne s)
  · exact (d2.2 _ subset_rfl hWin.isOpen ⟨Complex.I, by show 0 < Complex.I.im; simp⟩).trans_le (measure_mono (subset_univ _))

theorem ok_dl (hγ : γ ∈ Ioo 0 2) {h : HField} (H : Ok γ h) (H1 : Sk03.EdgeGood γ {0}ᶜ h) (H2 : Sk03.AreaGood γ h) {s : ℝ} (hs : 0 < s) :
    Ok γ (dl γ s h) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  obtain ⟨-, -, e1, e2⟩ := S03A4.edge_chart hγ S05M4.flat0 H1 (S05M4.chart_half hs)
  obtain ⟨a1, a2⟩ := S03A4.area_chart hγ H2 (conf_mul_half hs)
  have hb : ∀ t, bankTotal γ (dl γ s h) t = bankTotal γ h t := fun t => by
    rw [bankTotal_eq, bankTotal_eq]
    have := e2 t.ray (ray_sub t) (measurableSet_ray t)
    rw [S33P1.edgeLen_zero, S33P1.edgeLen_zero] at this
    refine this.trans (congrArg _ ?_)
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy : 0 < t.sign * y := hy
      show 0 < t.sign * (s * y)
      rw [mul_left_comm]; exact mul_pos hs hy
    · intro hx
      have hx : 0 < t.sign * x := hx
      refine ⟨s⁻¹ * x, ?_, mul_inv_cancel_left₀ hs.ne' x⟩
      show 0 < t.sign * (s⁻¹ * x)
      rw [mul_left_comm]; exact mul_pos (inv_pos.2 hs) hx
  have hA : qArea γ (dl γ s h) univ = qArea γ h univ := (S05M4.half_dil hγ H2 hs).2
  refine ⟨fun t => by rw [hb]; exact h1 t, by rw [hA]; exact h2, by rw [hA]; exact h3, ⟨fun x => ?_, fun B hB ho hn => ?_⟩,
    ⟨fun z => ?_, fun B hB ho hn => ?_⟩⟩
  · by_cases hx : x = 0
    · have := e1.lim.1
      rw [S33P1.edgeLen_zero, compl_compl] at this
      rw [hx]; exact this
    · have := e2 {x} (singleton_subset_iff.2 hx) (measurableSet_singleton x)
      rw [S33P1.edgeLen_zero, S33P1.edgeLen_zero, image_singleton] at this
      exact this.trans (h4.1 _)
  · have := e2 B hB ho.measurableSet
    rw [S33P1.edgeLen_zero, S33P1.edgeLen_zero] at this
    refine (h4.2 _ ?_ ?_ (hn.image _)).trans_le (le_of_eq this.symm)
    · rintro _ ⟨x, hx, rfl⟩; exact mul_ne_zero hs.ne' (hB hx)
    · exact (Homeomorph.mulLeft₀ s hs.ne').isOpenMap _ ho
  · by_cases hz : z ∈ points hWin
    · have := a2 {z} (singleton_subset_iff.2 hz) (measurableSet_singleton z)
      rw [image_singleton] at this
      exact this.trans (h5.1 _)
    · have e : qArea γ (dl γ s h) {z} = qArea γ (dl γ s h) ({z} ∩ points hWin) := S05M4.qArea_dom a1 _
      rw [e, singleton_inter_eq_empty.2 hz, measure_empty]
  · have := a2 B hB ho.measurableSet
    refine (h5.2 _ ?_ ?_ (hn.image _)).trans_le (le_of_eq this.symm)
    · exact ((conf_mul_half hs).maps.mono_left hB).image_subset
    · exact (Homeomorph.mulLeft₀ (s : ℂ) (Complex.ofReal_ne_zero.2 hs.ne')).isOpenMap _ ho

theorem ok_shift {h : HField} (H : Ok γ h) (u : ℝ) : Ok γ (shift h u) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  have p1 : ENNReal.ofReal (Real.exp (γ / 2 * u)) ≠ 0 := by simpa using Real.exp_pos _
  have p2 : ENNReal.ofReal (Real.exp (γ * u)) ≠ 0 := by simpa using Real.exp_pos _
  have hl : ∀ A, qLen γ (shift h u) A = ENNReal.ofReal (Real.exp (γ / 2 * u)) * qLen γ h A := S15A4.qLen_shift h u
  have hv : QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ h) (qArea γ h) := by
    by_contra hv
    have : qArea γ h = 0 := by
      unfold qArea
      exact dite_eq_right fun ⟨μ, hμ⟩ => hv (qArea_eq hμ)
    rw [this] at h2; simp at h2
  have ha : ∀ A, qArea γ (shift h u) A = ENNReal.ofReal (Real.exp (γ * u)) * qArea γ h A := fun A => by
    rw [(S09B2B.area_shift_any hv u).2, Measure.smul_apply, smul_eq_mul]
  refine ⟨fun s => ?_, ?_, ?_, ⟨fun x => ?_, fun B hB ho hn => ?_⟩, ⟨fun z => ?_, fun B hB ho hn => ?_⟩⟩
  · have h6 := h1 s
    rw [bankTotal_eq] at h6 ⊢
    rw [hl]
    exact ⟨ENNReal.mul_pos p1 h6.1.ne', ENNReal.mul_lt_top ENNReal.ofReal_lt_top h6.2⟩
  · rw [ha]; exact ENNReal.mul_pos p2 h2.ne'
  · rw [ha]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h3
  · rw [hl, h4.1, mul_zero]
  · rw [hl]; exact ENNReal.mul_pos p1 (h4.2 B hB ho hn).ne'
  · rw [ha, h5.1, mul_zero]
  · rw [ha]; exact ENNReal.mul_pos p2 (h5.2 B hB ho hn).ne'

theorem tag_shift (v : ℝ) (G : HField) (u w : ℝ) : shift (tagFld γ a v G u) w = tagFld γ a v G (u + w) := by
  unfold tagFld
  refine S03S2.fext fun φ => ?_
  simp only [shift_eval]; ring

/-- **The tagged field has its lengths and its area**, for every place of the tag. -/
theorem ae_ok (hγ : γ ∈ Ioo 0 2) (ha : 0 < a) (v : ℝ) : ∀ᵐ G ∂freeH, Ok γ (tagFld γ a v G 0) := by
  have hf := (S03S2.fields hγ).2.2.2.2.2.2.1 a ha
  have h1 : ∀ᵐ h ∂beadMeasure γ a, ∀ s : ℝ, 0 < s → Ok γ (dl γ s h) := by
    filter_upwards [MoT.JnH2.n8_bead γ hγ a ha, S08L.good_edge hγ S05M4.flat0 hf.2, S08L.good_area hγ hf.1] with h b1 b2 b3 s hs
    exact ok_dl hγ (ok_of_good b1) b2 b3 hs
  -- the bad set of the marked beads, in a Borel null set of fields
  have hd := S24N12.measurable_dilTag γ v
  -- the marked beads as an s-finite measure
  obtain ⟨κ, hκ1, hκ2⟩ := S33P3A.exists_ker (S33P1.measurable_qLen γ) S24N12.measurable_ringNo
  have hκ2 : ∀ k, κ k = qLen γ k := fun k => hκ2 k (S24N12.ring_fin γ k)
  set M : Measure (HField × ℝ) := ((beadMeasure γ a) ⊗ₘ κ).restrict {q | 0 < q.2} with hM
  have mpos : MeasurableSet {q : HField × ℝ | 0 < q.2} := measurableSet_lt measurable_const measurable_snd
  have h2 : ∀ᵐ q ∂M, Ok γ (S24N12.dilTag γ v q) := by
    refine ae_restrict_of_ae ?_
    have h3 : ∀ᵐ q ∂(beadMeasure γ a) ⊗ₘ κ, ∀ s : ℝ, 0 < s → Ok γ (dl γ s q.1) := by
      obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
      refine measure_mono_null (t := Prod.fst ⁻¹' N) (fun q hq => hN hq) ?_
      rw [Measure.compProd_apply (measurable_fst hNm)]
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with h hh
      rw [show Prod.mk h ⁻¹' (Prod.fst ⁻¹' N) = (∅ : Set ℝ) by ext x; simp [hh], measure_empty]
    exact h3.mono fun q hq => hq _ (Real.exp_pos _)
  -- a Borel null set of fields which contains the bad ones
  have h5 : ∀ᵐ k ∂M.map (S24N12.dilTag γ v), Ok γ k := by
    rcases eq_or_ne M 0 with h0 | h0
    · rw [h0, Measure.map_zero]; exact ae_zero.symm ▸ Filter.eventually_bot
    have : NeZero M := ⟨h0⟩
    have e1 : ∀ᵐ q ∂M.toFinite, Ok γ (S24N12.dilTag γ v q) := by rw [ae_toFinite]; exact h2
    have e2 := S03F2.ae_law hd e1
    exact ((absolutelyContinuous_toFinite M).map hd).ae_le e2
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h5)
  have mI : Measurable (N.indicator (1 : HField → ℝ≥0∞)) := measurable_one.indicator hNm
  have h6 : lhs γ a v (N.indicator 1) = 0 := by
    have h7 : lhs γ a v (N.indicator 1) = ∫⁻ q, N.indicator 1 (S24N12.dilTag γ v q) ∂M := by
      have m5 : Measurable ({q : HField × ℝ | 0 < q.2}.indicator fun q => N.indicator (1 : HField → ℝ≥0∞) (S24N12.dilTag γ v q)) :=
        Measurable.indicator (mI.comp hd) mpos
      rw [hM, ← lintegral_indicator mpos, Measure.lintegral_compProd m5]
      refine lintegral_congr fun h => ?_
      rw [hκ2, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun t => ?_
      by_cases ht : 0 < t
      · rw [indicator_of_mem (show t ∈ Ioi 0 from ht), indicator_of_mem (show (h, t) ∈ {q : HField × ℝ | 0 < q.2} from ht)]
        exact congrArg _ (S24N12.dilTag_eq v h ht).symm
      · rw [indicator_of_notMem (show t ∉ Ioi 0 from ht), indicator_of_notMem (show (h, t) ∉ {q : HField × ℝ | 0 < q.2} from ht)]
    rw [h7, ← lintegral_map mI hd, lintegral_indicator_one hNm, hN0]
  obtain ⟨C, c0, -, hC⟩ := formula hγ ha
  rw [hC v _ mI, mul_eq_zero, mul_eq_zero] at h6
  have h8 : rhs γ a v (N.indicator 1) = 0 := by
    rcases h6 with (h6 | h6) | h6
    · exact absurd h6 c0.ne'
    · exact absurd h6 (by simpa using Real.exp_pos _)
    · exact h6
  have mt := S24N12.measurable_tagFld γ a v
  have m2 : Measurable fun q : ℝ × HField => N.indicator (1 : HField → ℝ≥0∞) (tagFld γ a v q.2 q.1) := mI.comp (mt.comp measurable_swap)
  have m1 : Measurable fun u : ℝ => ENNReal.ofReal (Real.exp ((γ / 2 - a) * u)) * ∫⁻ G, N.indicator 1 (tagFld γ a v G u) ∂freeH :=
    (by fun_prop : Measurable fun u : ℝ => ENNReal.ofReal (Real.exp ((γ / 2 - a) * u))).mul m2.lintegral_prod_right'
  have h9 := (lintegral_eq_zero_iff m1).1 h8
  obtain ⟨u, hu⟩ := h9.exists
  have hu : ∫⁻ G, N.indicator (1 : HField → ℝ≥0∞) (tagFld γ a v G u) ∂freeH = 0 := by
    rcases mul_eq_zero.1 hu with h | h
    · exact absurd h (by simpa using Real.exp_pos _)
    · exact h
  filter_upwards [(lintegral_eq_zero_iff (m2.comp measurable_prodMk_left)).1 hu] with G hG
  have hG' : tagFld γ a v G u ∉ N := fun h => by
    have : N.indicator (1 : HField → ℝ≥0∞) (tagFld γ a v G u) = 0 := hG
    rw [indicator_of_mem h] at this
    exact one_ne_zero this
  have hO : Ok γ (tagFld γ a v G u) := by by_contra h; exact hG' (hN h)
  have := ok_shift hO (-u)
  rwa [tag_shift, add_neg_cancel] at this

theorem n8 : ∀ {γ a : ℝ} (hγ : γ ∈ Ioo 0 2) (ha : 0 < a),
    (∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧ ∀ (v : ℝ) (F : HField → ℝ≥0∞), Measurable F →
      ∫⁻ h, ∫⁻ t in Ioi (0 : ℝ), F (atTag γ v (h, t)) ∂qLen γ h ∂beadMeasure γ a =
        C * ENNReal.ofReal (Real.exp (γ / 2 * (γ / 2 - a) * |v|)) *
          ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp ((γ / 2 - a) * u)) * ∫⁻ G, F (tagFld γ a v G u) ∂freeH) ∧
    ∀ v : ℝ, ∀ᵐ G ∂freeH, (∀ s, 0 < bankTotal γ (tagFld γ a v G 0) s ∧ bankTotal γ (tagFld γ a v G 0) s < ⊤) ∧
      0 < qArea γ (tagFld γ a v G 0) univ ∧ qArea γ (tagFld γ a v G 0) univ < ⊤ ∧
      diffuseSupport {0}ᶜ (qLen γ (tagFld γ a v G 0)) ∧ diffuseSupport (points hWin) (qArea γ (tagFld γ a v G 0)) := fun {_ _} hγ ha => ⟨formula hγ ha, fun v => ae_ok hγ ha v⟩

end MoT.S24BRB
