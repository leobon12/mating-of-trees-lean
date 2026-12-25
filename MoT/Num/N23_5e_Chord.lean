import MoT.Num.N23_5e_Def
import MoT.Num.N23_image
import MoT.S29N0A
import MoT.S29N1B
import MoT.S35J3B
import MoT.S11S2

/-! # 23.5, step e: the chord in capacity time, and the cut as a change of chart

For a chord which touches the line only at its start: its capacity time is an increasing function of the time of the curve (`cap_time`),
and the domain left at a capacity time is `ℍ` without the arc drawn so far (`rest_eq`). So the cut at a time, followed by a dilation, is a
conformal map of `ℍ` onto the complement of an arc which carries the new chord to the rest of the old one (`cut_move`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.S29N0

namespace MoT.N23.ChordChaos

variable {γ : ℝ} {a : Stage} {c : Curve} {x : HField × Curve} {τ : ℝ → ℝ≥0}

/-- **Curve time and capacity time** of a chord which touches the line only at its start. -/
theorem cap_time (hd : Zip.Drives a c) (hn : S13K.Nice c) : ∃ T : ℝ → ℝ≥0, StrictMonoOn T (Ico 0 1) ∧ T '' Ico 0 1 = univ ∧ T 0 = 0 ∧
    (∀ r ∈ Ico (0 : ℝ) 1, c.run r = pt (a.η (T r))) ∧ Function.Injective a.η ∧ ∀ u : ℝ≥0, 0 < u → a.η u ∈ IGBlueprint.H := by
  obtain ⟨T, h1, h2, h3⟩ := S29N1.clock_time hd
  have h0 : T 0 = 0 := by
    obtain ⟨r, hr, e⟩ : (0 : ℝ≥0) ∈ T '' Ico 0 1 := h2 ▸ mem_univ _
    refine le_antisymm ?_ zero_le
    rw [← e]; exact h1.monotoneOn ⟨le_rfl, one_pos⟩ hr hr.1
  have hs := hn.good
  have hmem : ∀ {r : ℝ}, r ∈ Ico (0 : ℝ) 1 → r ∈ unitInterval := fun hr => ⟨hr.1, hr.2.le⟩
  refine ⟨T, h1, h2, h0, h3, fun u v huv => ?_, fun u hu => ?_⟩
  · obtain ⟨r, hr, rfl⟩ : u ∈ T '' Ico 0 1 := h2 ▸ mem_univ _
    obtain ⟨r', hr', rfl⟩ : v ∈ T '' Ico 0 1 := h2 ▸ mem_univ _
    rw [hs.1 (hmem hr) (hmem hr') (by rw [h3 r hr, h3 r' hr', huv])]
  · obtain ⟨r, hr, rfl⟩ : u ∈ T '' Ico 0 1 := h2 ▸ mem_univ _
    have hr0 : r ≠ 0 := fun e => by rw [e, h0] at hu; exact lt_irrefl _ hu
    have c0 : c.run 0 = pt 0 := hs.2.1
    have c1 : c.run 1 = pole := hs.2.2.1
    have h4 : c.run r ∈ half := by
      refine hn.mem_half ⟨r, hmem hr, rfl⟩ (fun e => hr0 ?_) (fun e => hr.2.ne ?_)
      · exact hs.1 (hmem hr) ⟨le_rfl, zero_le_one⟩ e
      · exact hs.1 (hmem hr) ⟨zero_le_one, le_rfl⟩ e
    rw [h3 r hr] at h4
    obtain ⟨z, hz, e⟩ := h4
    rw [← (OnePoint.coe_injective e : z = _)]; exact hz

/-- The chord in capacity time is a simple chord in the sense of the zipper library. -/
theorem simple_line (hd : Zip.Drives a c) (hn : S13K.Nice c) : QuantumZipper.IsSimpleChord (Sk11.etaLine a) := by
  obtain ⟨-, -, -, -, -, h4, h5⟩ := cap_time hd hn
  have hc : Continuous a.η := eta_cont hd
  refine ⟨?_, (hc.comp continuous_real_toNNReal).continuousOn, fun u hu v hv e => ?_, fun t ht => h5 _ (Real.toNNReal_pos.2 ht), ?_⟩
  · show a.η (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero]; exact hd.gen.1.1
  · exact (Real.toNNReal_eq_toNNReal_iff hu hv).1 (h4 e)
  · have hinf : Tendsto (fun u : ℝ≥0 => ‖a.η u‖) atTop atTop := by
      refine tendsto_norm_cobounded_atTop.comp ?_
      rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
      exact tendsto_comap_iff.2 (hd.gen.2.2.2 hd.life)
    exact hinf.comp tendsto_real_toNNReal_atTop

/-- What remains at the time `t` is `ℍ` without the chord up to `t`: nothing else is swallowed. -/
theorem rest_eq (hd : Zip.Drives a c) (hn : S13K.Nice c) (t : ℝ≥0) : rest a t = IGBlueprint.H \ a.η '' Icc 0 t := by
  have hch := simple_line hd hn
  have ht : InteractingSLE.IsLoewnerTrace a.toDrive.realDriver (Sk11.etaLine a) := by
    have h := hd.gen.1
    rw [hd.life] at h
    exact InteractingSLE.isLoewnerTrace_of_isGeneratingTrace h
  have harc : InteractingSLE.WangWu.IsProperArc (Sk11.etaLine a) := ⟨hch.2.1, hch.2.2.1, hch.1, hch.2.2.2.1, hch.2.2.2.2⟩
  have hK : a.toDrive.hull t = Sk11.etaLine a '' Ioc 0 (t : ℝ) := InteractingSLE.WangWu.fwdHull_eq_image_Ioc ht harc t.coe_nonneg
  unfold rest
  rw [hK]
  ext z
  refine and_congr_right fun hz => not_congr ⟨?_, ?_⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s.toNNReal, ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 hs.2⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    have h0 : 0 < s := pos_iff_ne_zero.2 fun e => by
      rw [e, eta_zero hd] at hz
      exact lt_irrefl (0 : ℝ) hz
    exact ⟨s, ⟨h0, hs.2⟩, by show a.η (s : ℝ).toNNReal = _; rw [Real.toNNReal_coe]⟩

/-- **The cut at any time followed by any dilation is a move** (at the time `0`: a dilation alone, by `Zip.cutAt_zero`). -/
theorem cut_move (hx : Fine γ x) (t : ℝ≥0) {k : ℝ≥0} (hk : 0 < k) :
    Move γ x (S35J3.dl γ k (Zip.cutAt γ x t)) (fun z => (Zip.capOf x.2).unzip t (((k : ℝ)⁻¹ : ℝ) * z)) t (k⁻¹ ^ 2) := by
  have hd := Zip.capOf_spec hx.drives
  have hi : 0 < (k : ℝ)⁻¹ := inv_pos.2 hk
  have hm : Conf (mulChart (((k : ℝ)⁻¹ : ℝ) : ℂ)) hWin hWin := conf_mul_half hi
  have hH := (cap_time hd hx.nice).choose_spec.2.2.2.2.2
  have hinj := (cap_time hd hx.nice).choose_spec.2.2.2.2.1
  have hu := unzip_conf hd t
  have hy := drives_tail hd t
  have hb := Zip.capOf_spec (S35J3.drives_dl hk hy)
  have hS := (S35J3.scaled hk hy hb).1
  have him : mulChart (((k : ℝ)⁻¹ : ℝ) : ℂ) '' IGBlueprint.H = IGBlueprint.H := by
    refine Subset.antisymm (image_subset_iff.2 hm.maps) fun z hz => ⟨((k : ℝ) : ℂ) * z, (S35J3.mul_H hk).2 hz, ?_⟩
    show (((k : ℝ)⁻¹ : ℝ) : ℂ) * (((k : ℝ) : ℂ) * z) = z
    rw [Complex.ofReal_inv, inv_mul_cancel_left₀ (S35J3.ne hk)]
  refine ⟨pow_pos (inv_pos.2 hk) 2, hu.comp hm, ?_, ?_, fun u hu0 => ?_⟩
  · show ((Zip.capOf x.2).unzip t ∘ mulChart (((k : ℝ)⁻¹ : ℝ) : ℂ)) '' IGBlueprint.H = _
    rw [image_comp, him]
    exact (conf hd t).2.image_eq.trans (rest_eq hd hx.nice t)
  · exact chg_comp γ hu hm x.1
  · obtain ⟨v, rfl⟩ : ∃ v, u = k ^ 2 * v := ⟨(k ^ 2)⁻¹ * u, by rw [mul_inv_cancel_left₀ (pow_ne_zero 2 hk.ne')]⟩
    have hv : 0 < v := pos_iff_ne_zero.2 fun e => by rw [e, mul_zero] at hu0; exact lt_irrefl _ hu0
    have e1 : tip (S35J3.dl γ k (Zip.cutAt γ x t)).2 (k ^ 2 * v) = ((k : ℝ) : ℂ) * (tail (Zip.capOf x.2) t).η v := hS.eta v
    have hr : gBar (Zip.capOf x.2) t ((tail (Zip.capOf x.2) t).η v) ∈ rest (Zip.capOf x.2) t := by
      rw [gBar_tail hd, rest_eq hd hx.nice]
      refine ⟨hH _ (add_pos_of_nonneg_of_pos zero_le hv), ?_⟩
      rintro ⟨s, hs, e⟩
      exact absurd (hinj e ▸ hs.2) (not_le.2 (lt_add_of_pos_right t hv))
    have hT := mem_H_of_gBar hd t (tail_eta_im hd t v) hr
    refine ⟨by rw [e1]; exact (S35J3.mul_H hk).2 hT, ?_⟩
    show (Zip.capOf x.2).unzip t ((((k : ℝ)⁻¹ : ℝ) : ℂ) * tip (S35J3.dl γ k (Zip.cutAt γ x t)).2 (k ^ 2 * v)) = _
    have e2 : k⁻¹ ^ 2 * (k ^ 2 * v) = v := by rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hk.ne', one_pow, one_mul]
    rw [e1, Complex.ofReal_inv, inv_mul_cancel_left₀ (S35J3.ne hk), ← gBar_eq hd t hT, gBar_tail hd, e2]

/-! ## The chord of a fine pair in capacity time and in length -/

theorem measurable_point (c : Curve) : Measurable (point c) := Piece.measurable_point_pair.comp measurable_prodMk_left

theorem cont_tip (hx : Fine γ x) : Continuous (tip x.2) := eta_cont (Zip.capOf_spec hx.drives)

theorem tip_facts (hx : Fine γ x) : Function.Injective (tip x.2) ∧ ∀ u : ℝ≥0, 0 < u → tip x.2 u ∈ IGBlueprint.H :=
  (cap_time (Zip.capOf_spec hx.drives) hx.nice).choose_spec.2.2.2.2

/-- The chord between its ends, in its own time and in capacity time. -/
theorem trace_eq (hx : Fine γ x) : point x.2 '' Ioo 0 1 = tip x.2 '' Ioi 0 := by
  obtain ⟨T, h1, h2, h0, h3, -, -⟩ := cap_time (Zip.capOf_spec hx.drives) hx.nice
  have hp : ∀ r ∈ Ioo (0 : ℝ) 1, point x.2 r = tip x.2 (T r) := fun r hr => by
    unfold point; rw [h3 r ⟨hr.1.le, hr.2⟩]; rfl
  ext z; constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨T r, ?_, (hp r hr).symm⟩
    have := h1 ⟨le_rfl, one_pos⟩ ⟨hr.1.le, hr.2⟩ hr.1
    rwa [h0] at this
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨r, hr, rfl⟩ : t ∈ T '' Ico 0 1 := h2 ▸ mem_univ _
    have hr0 : r ≠ 0 := fun e => by rw [e, h0] at ht; exact lt_irrefl (0 : ℝ≥0) ht
    have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hr.1 hr0.symm, hr.2⟩
    exact ⟨r, hr', hp r hr'⟩

theorem clock_mono (H : Clock γ x τ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : τ a ≤ τ b := H.mono.monotoneOn ha (ha.trans hab) hab

/-- The clock carries intervals to intervals. -/
theorem clock_image (H : Clock γ x τ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : τ '' Ioc a b = Ioc (τ a) (τ b) := by
  refine Subset.antisymm ?_ fun t ht => ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨H.mono ha (ha.trans hs.1.le) hs.1, clock_mono H (ha.trans hs.1.le) hs.2⟩
  · obtain ⟨s, hs, rfl⟩ : t ∈ τ '' Ici 0 := H.surj ▸ mem_univ _
    exact ⟨s, ⟨(H.mono.lt_iff_lt ha hs).1 ht.1, (H.mono.le_iff_le hs (ha.trans hab)).1 ht.2⟩, rfl⟩

/-- The arc between two lengths. -/
theorem clock_arc (H : Clock γ x τ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    tip x.2 '' Ioc (τ a) (τ b) = (fun s => tip x.2 (τ s)) '' Ioc a b := by rw [← clock_image H ha hab, image_image]

/-- All points of the chord after its start. -/
theorem clock_trace (hτ : Clock γ x τ) :
    (fun s => tip x.2 (τ s)) '' Ioi 0 = tip x.2 '' Ioi 0 := by
  rw [show (fun s => tip x.2 (τ s)) = tip x.2 ∘ τ from rfl, image_comp]
  congr 1
  ext t; constructor
  · rintro ⟨s, hs, rfl⟩
    have := hτ.mono (self_mem_Ici) (le_of_lt hs : (0 : ℝ) ≤ s) hs
    rwa [hτ.zero] at this
  · intro ht
    obtain ⟨s, hs, rfl⟩ : t ∈ τ '' Ici 0 := hτ.surj ▸ mem_univ _
    refine ⟨s, show (0 : ℝ) < s from lt_of_le_of_ne hs fun e => ?_, rfl⟩
    rw [← e, hτ.zero] at ht; exact lt_irrefl (0 : ℝ≥0) ht

end MoT.N23.ChordChaos
