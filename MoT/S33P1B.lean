import MoT.Sk24tJoin

/-!
# 33.P1, part B: given the root, the opening mark is uniform

From 24.5 (both marks are independent samples) and 3.A4 (the length in the charts `markChart a b`): for every measurable `G` which is
invariant under dilations, `E G(D; p, root) = l⁻¹ E ∫ G(D; c, root) len(dc)`. (Resample both marks, then the opening mark once more.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P1

open MoT.Anc MoT.S03A2 MoT.S03A1B For

variable {γ l : ℝ}

/-- The disk with the opening mark `a` and the closing mark `b`. -/
def mv (γ : ℝ) (h : HField) (a b : ℝ) : HField := chg γ hWin (markChart a b) h

/-- The disk with the opening mark `c`, in the chart in which `c` is `0`. -/
def at0 (γ : ℝ) (h : HField) (c : ℝ) : HField := chg γ hWin (affChart 1 c) h

theorem measurable_markReal (a b : ℝ) : Measurable (markReal a b) := by unfold markReal; fun_prop

theorem measurable_mv (γ : ℝ) : Measurable fun q : HField × (ℝ × ℝ) => mv γ q.1 q.2.1 q.2.2 := by
  refine S05M6.measurable_chg_family γ (F := fun ω : ℝ × ℝ => markChart ω.1 ω.2) (fun ω => conf_mark _ _) fun z _ => ?_
  unfold markChart
  fun_prop

theorem measurable_at0 (γ : ℝ) : Measurable fun q : HField × ℝ => at0 γ q.1 q.2 := by
  refine S05M6.measurable_chg_family γ (F := fun c : ℝ => affChart 1 c) (fun c => (S35S4B.confOnto_aff c one_pos).conf) fun z _ => ?_
  unfold affChart
  fun_prop

/-- Moving the opening mark of `(D; a, b)` to the point `c` of its chart. -/
theorem at0_mv (h : HField) (a b c : ℝ) : at0 γ (mv γ h a b) c = mv γ h (markReal a b c) b := by
  unfold at0 mv
  rw [chg_comp γ (conf_mark a b) (S35S4B.confOnto_aff c one_pos).conf]
  congr 1
  funext z
  rw [← markChart_shift]
  simp [affChart]

theorem at0_dil (h : HField) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    at0 γ (chg γ hWin (affChart a 0) h) c = chg γ hWin (affChart a 0) (at0 γ h (a * c)) := by
  unfold at0
  rw [chg_comp γ (S35S4B.confOnto_aff 0 ha).conf (S35S4B.confOnto_aff c one_pos).conf,
    chg_comp γ (S35S4B.confOnto_aff _ one_pos).conf (S35S4B.confOnto_aff 0 ha).conf]
  congr 1
  funext z
  simp only [affChart, Function.comp]; push_cast; ring

/-- **The length of `(D; a, b)` is the length of `D`**, read in the chart. -/
theorem mark_len (hγ : γ ∈ Ioo 0 2) {h : HField} (H : Sk03.EdgeGood γ {0}ᶜ h) (Hl : h ∈ Fin γ l) (h0 : ∀ x, qLen γ h {x} = 0) {a b : ℝ}
    (H' : mv γ h a b ∈ Fin γ l) : (qLen γ (mv γ h a b)).map (markReal a b) = qLen γ h := by
  set ν := qLen γ h with hν
  set ν' := qLen γ (mv γ h a b) with hν'
  set I : Set ℝ := markDom a b ∩ {0}ᶜ with hI
  have hIo : IsOpen I := (isOpen_markDom a b).inter open_zero
  have hchart : EdgeChart (markChart a b) hWin hWin I {0}ᶜ (markReal a b) :=
    ⟨conf_mark a b, flat_half hIo, fun x hx => ⟨hx.1.2, tendsto_mark hx.1.1⟩⟩
  obtain ⟨-, -, H1, H2⟩ := S03A4.edge_chart hγ (flat_half open_zero) H hchart
  have hr : edgeLen γ I (mv γ h a b) = ν'.restrict I := by
    have h1 : Vg I (edgeSeq γ (mv γ h a b)) ((edgeLen γ {0}ᶜ (mv γ h a b)).restrict I) := Vg.restrict H'.1.lim hIo inter_subset_right
    rw [edgeLen_zero] at h1
    exact Vg.unique hIo H1.lim h1
  have hinj : Function.Injective (markReal a b) := fun _ _ h => add_right_cancel (inv_injective (sub_right_injective h))
  have him : markReal a b '' I = {0, b, a}ᶜ := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
      have h1 : markReal a b x ∈ ({0, b}ᶜ : Set ℝ) := by rw [← image_markDom (a := a)]; exact ⟨x, hx, rfl⟩
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at h1 ⊢
      exact ⟨h1.1, h1.2, fun h => hx0 (hinj (h.trans markReal_zero.symm))⟩
    · intro hy
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hy
      have h1 : y ∈ markReal a b '' markDom a b := by rw [image_markDom]; simp [hy.1, hy.2.1]
      obtain ⟨x, hx, rfl⟩ := h1
      exact ⟨x, ⟨hx, fun h => hy.2.2 (by rw [show x = 0 from h, markReal_zero])⟩, rfl⟩
  have hna : NullSingletonClass ν := ⟨fun x => h0 x⟩
  have key : ∀ B, MeasurableSet B → ν' (markReal a b ⁻¹' B ∩ I) = ν B := fun B hB => by
    have hBm := (measurable_markReal a b hB).inter hIo.measurableSet
    have h1 : ν' (markReal a b ⁻¹' B ∩ I) = ν'.restrict I (markReal a b ⁻¹' B ∩ I) := by
      rw [Measure.restrict_apply hBm, inter_assoc, inter_self]
    rw [h1, ← hr]
    refine (H2 _ inter_subset_right hBm).trans ?_
    rw [edgeLen_zero, image_preimage_inter, him]
    refine measure_inter_conull ?_
    exact measure_mono_null (fun x hx => not_not.1 hx) ((Set.toFinite ({0, b, a} : Set ℝ)).measure_zero ν)
  have hI1 : ν' I = ENNReal.ofReal l := by
    have := key univ MeasurableSet.univ
    rwa [preimage_univ, univ_inter, Hl.2] at this
  have hI2 : ν' Iᶜ = 0 := by
    rw [measure_compl hIo.measurableSet (by rw [hI1]; exact ENNReal.ofReal_ne_top), hI1, H'.2, tsub_self]
  ext B hB
  rw [Measure.map_apply (measurable_markReal a b) hB, ← key B hB]
  exact (measure_inter_conull (measure_mono_null (fun x hx => hx) hI2)).symm

/-- The length, cut off outside the good set: a finite kernel. -/
def lenKer (γ l : ℝ) : Kernel HField ℝ where
  toFun h := if h ∈ Fin γ l then qLen γ h else 0
  measurable' := Measurable.ite measurable_fin (measurable_qLen γ) measurable_const

theorem lenKer_apply {h : HField} (H : h ∈ Fin γ l) : lenKer γ l h = qLen γ h := by
  show (if h ∈ Fin γ l then qLen γ h else 0) = _
  rw [ite_eq_left H]

instance : IsFiniteKernel (lenKer γ l) := ⟨ENNReal.ofReal l, ENNReal.ofReal_lt_top, fun h => by
  by_cases H : h ∈ Fin γ l
  · rw [lenKer_apply H, H.2]
  · have : lenKer γ l h = 0 := ite_eq_right H
    rw [this]; simp⟩

theorem meas_int {X : Type} [MeasurableSpace X] {G : HField × ℝ → ℝ≥0∞} (hG : Measurable G) {f : X → HField} (hf : Measurable f) {g : X → HField}
    (hg : Measurable g) : Measurable fun x => ∫⁻ c, G (f x, c) ∂lenKer γ l (g x) := by
  have h1 : Measurable fun q : (HField × HField) × ℝ => G (q.1.1, q.2) := hG.comp (measurable_fst.fst.prodMk measurable_snd)
  have h2 := Measurable.lintegral_kernel_prod_right' (κ := (lenKer γ l).comap Prod.snd measurable_snd) h1
  exact h2.comp (hf.prodMk hg)

/-- The function `D ↦ E G(D; c, root)`, `c` a sample. -/
def avgMark (γ l : ℝ) (G : HField → ℝ≥0∞) (h : HField) : ℝ≥0∞ := (ENNReal.ofReal l)⁻¹ * ∫⁻ c, G (at0 γ h c) ∂lenKer γ l h

theorem measurable_avgMark {G : HField → ℝ≥0∞} (hG : Measurable G) : Measurable (avgMark γ l G) :=
  (meas_int (hG.comp (measurable_at0 γ)) measurable_id measurable_id).const_mul _

theorem avgMark_dil (hγ : γ ∈ Ioo 0 2) {G : HField → ℝ≥0∞} (hG : Measurable G) (hinv : ∀ h, ∀ a : ℝ, 0 < a → G (chg γ hWin (affChart a 0) h) = G h)
    (h : HField) (a : ℝ) (ha : 0 < a) : avgMark γ l G (chg γ hWin (affChart a 0) h) = avgMark γ l G h := by
  unfold avgMark
  congr 1
  by_cases H : h ∈ Fin γ l
  · rw [lenKer_apply H, lenKer_apply ((fin_dil hγ h ha).2 H), (event_dil hγ H.1 ha).2]
    have hm : Measurable fun c => G (at0 γ (chg γ hWin (affChart a 0) h) c) := (hG.comp (measurable_at0 γ)).comp measurable_prodMk_left
    rw [lintegral_map hm (by fun_prop)]
    refine lintegral_congr fun x => ?_
    rw [at0_dil h ha, hinv _ a ha, mul_div_cancel₀ _ ha.ne']
  · have h1 : lenKer γ l h = 0 := ite_eq_right H
    have h2 : lenKer γ l (chg γ hWin (affChart a 0) h) = 0 := ite_eq_right fun h' => H ((fin_dil hγ h ha).1 h')
    rw [h1, h2]; simp

/-- 24.5 for functions of the field which are invariant under dilations. -/
theorem two_marks (hγ : Zip.Range γ) (hl : 0 < l) (hR : Reg γ l) {G : HField → ℝ≥0∞} (hG : Measurable G)
    (hinv : ∀ h, ∀ a : ℝ, 0 < a → G (chg γ hWin (affChart a 0) h) = G h) :
    ∫⁻ h, G h ∂diskAt γ 2 l =
      ∫⁻ h, (ENNReal.ofReal l)⁻¹ ^ 2 * ∫⁻ b, ∫⁻ a, G (mv γ h a b) ∂lenKer γ l h ∂lenKer γ l h ∂diskAt γ 2 l := by
  obtain ⟨F, hF, hFG⟩ := exists_lift hG hinv
  have h1 := MoT.Sk24t.thm24_5 hγ hl F hF
  simp only [hFG] at h1
  rw [h1]
  refine lintegral_congr_ae ?_
  filter_upwards [hR.good] with h hh
  rw [lenKer_apply hh.2.1]
  rfl

theorem range_mem (hγ : Zip.Range γ) : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩

/-- One off the good set, zero on it. -/
def bad (γ l : ℝ) : HField → ℝ≥0∞ := (Fin γ l)ᶜ.indicator fun _ => 1

theorem measurable_bad : Measurable (bad γ l) := measurable_const.indicator measurable_fin.compl

theorem bad_eq_zero {h : HField} : bad γ l h = 0 ↔ h ∈ Fin γ l := by
  by_cases H : h ∈ Fin γ l
  · simp [bad, H]
  · simp [bad, H]

theorem bad_dil (hγ : γ ∈ Ioo 0 2) (h : HField) (a : ℝ) (ha : 0 < a) : bad γ l (chg γ hWin (affChart a 0) h) = bad γ l h := by
  by_cases H : h ∈ Fin γ l
  · rw [bad_eq_zero.2 H, bad_eq_zero.2 ((fin_dil hγ h ha).2 H)]
  · have H' : chg γ hWin (affChart a 0) h ∉ Fin γ l := fun h' => H ((fin_dil hγ h ha).1 h')
    simp [bad, H, H']

theorem bad_int (hR : Reg γ l) : ∫⁻ h, bad γ l h ∂diskAt γ 2 l = 0 :=
  (lintegral_eq_zero_iff measurable_bad).2 (hR.good.mono fun _ hh => bad_eq_zero.2 hh.2.1)

/-- A double integral which vanishes. -/
theorem ae_double {X : Type} [MeasurableSpace X] {μ : Measure X} {κ : Kernel X ℝ} [IsFiniteKernel κ] {F : X × (ℝ × ℝ) → ℝ≥0∞} (hF : Measurable F)
    {c : ℝ≥0∞} (hc : c ≠ 0) (h : ∫⁻ x, c * ∫⁻ b, ∫⁻ a, F (x, (a, b)) ∂κ x ∂κ x ∂μ = 0) :
    ∀ᵐ x ∂μ, ∀ᵐ b ∂κ x, ∀ᵐ a ∂κ x, F (x, (a, b)) = 0 := by
  have m1 : Measurable fun q : (X × ℝ) × ℝ => F (q.1.1, (q.2, q.1.2)) :=
    hF.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
  have m2 : Measurable fun q : X × ℝ => ∫⁻ a, F (q.1, (a, q.2)) ∂κ q.1 :=
    Measurable.lintegral_kernel_prod_right' (κ := κ.comap Prod.fst measurable_fst) m1
  have m3 : Measurable fun x : X => ∫⁻ b, ∫⁻ a, F (x, (a, b)) ∂κ x ∂κ x := Measurable.lintegral_kernel_prod_right' (κ := κ) m2
  filter_upwards [(lintegral_eq_zero_iff (m3.const_mul c)).1 h] with x hx
  have h3 : ∫⁻ b, ∫⁻ a, F (x, (a, b)) ∂κ x ∂κ x = 0 := (mul_eq_zero.1 hx).resolve_left hc
  filter_upwards [(lintegral_eq_zero_iff (m2.comp measurable_prodMk_left)).1 h3] with b hb
  exact (lintegral_eq_zero_iff (m1.comp (measurable_prodMk_left (x := (x, b))))).1 hb

/-- After resampling both marks the disk is still in the good set. -/
theorem ae_mv (hγ : Zip.Range γ) (hl : 0 < l) (hR : Reg γ l) :
    ∀ᵐ h ∂diskAt γ 2 l, ∀ᵐ b ∂lenKer γ l h, ∀ᵐ a ∂lenKer γ l h, mv γ h a b ∈ Fin γ l := by
  have h1 := two_marks hγ hl hR (measurable_bad (γ := γ) (l := l)) (bad_dil (range_mem hγ))
  rw [bad_int hR] at h1
  have h2 := ae_double (κ := lenKer γ l) ((measurable_bad (γ := γ) (l := l)).comp (measurable_mv γ))
    (pow_ne_zero 2 (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)) h1.symm
  exact h2.mono fun h hh => hh.mono fun b hb => hb.mono fun a ha => bad_eq_zero.1 ha

/-- **Given the disk and its root, the opening mark is a sample from the normalized length** (24.5, first half). -/
theorem rooted (hγ : Zip.Range γ) (hl : 0 < l) (hR : Reg γ l) {G : HField → ℝ≥0∞} (hG : Measurable G)
    (hinv : ∀ h, ∀ a : ℝ, 0 < a → G (chg γ hWin (affChart a 0) h) = G h) :
    ∫⁻ h, G h ∂diskAt γ 2 l = ∫⁻ h, (ENNReal.ofReal l)⁻¹ * ∫⁻ c, G (at0 γ h c) ∂qLen γ h ∂diskAt γ 2 l := by
  have hγ' := range_mem hγ
  have e1 : ∫⁻ h, (ENNReal.ofReal l)⁻¹ * ∫⁻ c, G (at0 γ h c) ∂qLen γ h ∂diskAt γ 2 l = ∫⁻ h, avgMark γ l G h ∂diskAt γ 2 l := by
    refine lintegral_congr_ae ?_
    filter_upwards [hR.good] with h hh
    rw [avgMark, lenKer_apply hh.2.1]
  rw [e1, two_marks hγ hl hR hG hinv, two_marks hγ hl hR (measurable_avgMark hG) (avgMark_dil hγ' hG hinv)]
  refine lintegral_congr_ae ?_
  filter_upwards [hR.good, ae_mv hγ hl hR] with h hh hm
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hm] with b hb
  have mG : Measurable fun a => G (mv γ h a b) :=
    hG.comp ((measurable_mv γ).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const) : Measurable fun a : ℝ => (h, (a, b))))
  have h1 : ∀ᵐ a ∂lenKer γ l h, avgMark γ l G (mv γ h a b) = (ENNReal.ofReal l)⁻¹ * ∫⁻ c, G (mv γ h c b) ∂lenKer γ l h := by
    filter_upwards [hb] with a ha
    rw [avgMark, lenKer_apply ha, lenKer_apply hh.2.1, ← mark_len hγ' hh.1 hh.2.1 hh.2.2.1 ha, lintegral_map mG (measurable_markReal a b)]
    simp only [at0_mv]
  rw [lintegral_congr_ae h1, lintegral_const, lenKer_apply hh.2.1, hh.2.1.2, mul_right_comm,
    ENNReal.inv_mul_cancel (by simpa using hl) ENNReal.ofReal_ne_top, one_mul]

/-- For almost every disk and almost every point `c` the disk with opening mark `c` is in the good set. -/
theorem ae_at0 (hγ : Zip.Range γ) (hl : 0 < l) (hR : Reg γ l) : ∀ᵐ h ∂diskAt γ 2 l, ∀ᵐ c ∂qLen γ h, at0 γ h c ∈ Fin γ l := by
  have hγ' := range_mem hγ
  have h1 := rooted hγ hl hR (measurable_bad (γ := γ) (l := l)) (bad_dil hγ')
  have e1 : ∫⁻ h, (ENNReal.ofReal l)⁻¹ * ∫⁻ c, bad γ l (at0 γ h c) ∂qLen γ h ∂diskAt γ 2 l = ∫⁻ h, avgMark γ l (bad γ l) h ∂diskAt γ 2 l := by
    refine lintegral_congr_ae ?_
    filter_upwards [hR.good] with h hh
    rw [avgMark, lenKer_apply hh.2.1]
  rw [bad_int hR, e1] at h1
  filter_upwards [(lintegral_eq_zero_iff (measurable_avgMark measurable_bad)).1 h1.symm, hR.good] with h hh hg
  have h3 : ∫⁻ c, bad γ l (at0 γ h c) ∂lenKer γ l h = 0 := (mul_eq_zero.1 hh).resolve_left (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
  rw [lenKer_apply hg.2.1] at h3
  have m : Measurable fun c => bad γ l (at0 γ h c) := (measurable_bad.comp (measurable_at0 γ)).comp measurable_prodMk_left
  filter_upwards [(lintegral_eq_zero_iff m).1 h3] with c hc
  exact bad_eq_zero.1 hc

end MoT.S33P1
