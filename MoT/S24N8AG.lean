import MoT.S24N8AF
import MoT.S24N12A

/-!
# 24.N8, part G: the marked bead by the shift, and the insertion at the mark

`left_eq`: by Tonelli and the length in a dilated chart, the left side of 24.N8 is the integral over `Λ_a` and the lateral field of the mark in
`[1, e)`. `camp_eq`: the rooted formula 3.A12 at the mark `x = e^v` gives `h_v`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S24N8A

open MoT.Anc MoT.S04B2 MoT.Pf.S24_N7 MoT.Sec24N8

variable {γ : ℝ}

/-- The length as a kernel. -/
theorem exists_len (γ : ℝ) : ∃ κ : Kernel HField ℝ, IsSFiniteKernel κ ∧ ∀ h, κ h = qLen γ h := by
  obtain ⟨κ, h1, h2⟩ := S33P3A.exists_ker (S33P1.measurable_qLen γ) S24N12.measurable_ringNo
  exact ⟨κ, h1, fun h => h2 h (S24N12.ring_fin γ h)⟩

/-- `F` of the field seen from the mark `x ∈ [1, e)`. -/
def mk (γ : ℝ) (F : HField → ℝ≥0∞) (q : HField × ℝ) : ℝ≥0∞ :=
  (Ico 1 (Real.exp 1)).indicator (fun x => F (seen γ (Real.exp (Real.log x)) q.1)) q.2

theorem meas_mark (e : ℝ) : MeasurableSet {q : HField × ℝ | q.2 ∈ Ico 1 e} := measurableSet_Ico.preimage measurable_snd

theorem meas_log2 : Measurable fun q : HField × ℝ => (q.1, Real.log q.2) :=
  measurable_fst.prodMk (Real.measurable_log.comp measurable_snd)

theorem meas_seen_log (γ : ℝ) : Measurable fun q : HField × ℝ => seen γ (Real.exp (Real.log q.2)) q.1 := by
  have h := (measurable_seen γ).comp meas_log2
  exact h

theorem meas_ind {f : HField × ℝ → ℝ≥0∞} (hf : Measurable f) (S : Set ℝ) (h : MeasurableSet {q : HField × ℝ | q.2 ∈ S}) :
    Measurable fun q : HField × ℝ => S.indicator (fun x => f (q.1, x)) q.2 := by
  have h5 := hf.indicator h
  exact h5

theorem measurable_mk {F : HField → ℝ≥0∞} (hF : Measurable F) (γ : ℝ) : Measurable (mk γ F) :=
  meas_ind (f := fun q => F (seen γ (Real.exp (Real.log q.2)) q.1)) (hF.comp (meas_seen_log γ)) _ (meas_mark _)

/-- The integral over the mark in `[1, e)`. -/
def J (γ : ℝ) (F : HField → ℝ≥0∞) (h : HField) : ℝ≥0∞ := ∫⁻ x, mk γ F (h, x) ∂qLen γ h

theorem measurable_J {F : HField → ℝ≥0∞} (hF : Measurable F) (γ : ℝ) : Measurable (J γ F) := by
  obtain ⟨κ, h1, h2⟩ := exists_len γ
  have h : Measurable fun h => ∫⁻ x, mk γ F (h, x) ∂κ h := (measurable_mk hF γ).lintegral_kernel_prod_right'
  simp only [h2] at h
  exact h

/-- The length in a dilated chart. -/
theorem len_seen (hγ : γ ∈ Ioo 0 2) {h : HField} (H : Sk03.EdgeGood γ {0}ᶜ h) (s : ℝ) :
    qLen γ (seen γ (Real.exp s) h) = (qLen γ h).map fun x => Real.exp (-s) * x := by
  have he := Real.exp_pos s
  have hm : Measurable fun x : ℝ => Real.exp (-s) * x := measurable_const_mul _
  obtain ⟨-, -, H1, H2⟩ := S03A4.edge_chart hγ S05M4.flat0 H (S05M4.chart_half he)
  have z1 : qLen γ h {0} = 0 := by have := H.lim.1; rwa [S33P1.edgeLen_zero, compl_compl] at this
  have z2 : qLen γ (seen γ (Real.exp s) h) {0} = 0 := by have := H1.lim.1; rwa [S33P1.edgeLen_zero, compl_compl] at this
  have n1 : ∀ B, qLen γ h (B ∩ {0}ᶜ) = qLen γ h B := fun B => measure_inter_conull (by rw [compl_compl]; exact z1)
  have n2 : ∀ B, qLen γ (seen γ (Real.exp s) h) (B ∩ {0}ᶜ) = qLen γ (seen γ (Real.exp s) h) B :=
    fun B => measure_inter_conull (by rw [compl_compl]; exact z2)
  ext B hB
  rw [Measure.map_apply hm hB, ← n1, ← n2]
  have h3 := H2 (B ∩ {0}ᶜ) inter_subset_right (hB.inter (measurableSet_singleton 0).compl)
  rw [S33P1.edgeLen_zero, S33P1.edgeLen_zero] at h3
  refine h3.trans (congrArg _ ?_)
  have e1 : ∀ x : ℝ, Real.exp (-s) * (Real.exp s * x) = x := fun x => by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have e2 : ∀ x : ℝ, Real.exp s * (Real.exp (-s) * x) = x := fun x => by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    refine ⟨?_, mul_ne_zero he.ne' hx0⟩
    show Real.exp (-s) * (Real.exp s * x) ∈ B
    rwa [e1]
  · rintro ⟨hy, hy0⟩
    exact ⟨Real.exp (-s) * y, ⟨hy, mul_ne_zero (Real.exp_pos _).ne' hy0⟩, e2 y⟩

theorem seen_seen (γ s x : ℝ) (h : HField) : seen γ (Real.exp x) (seen γ (Real.exp s) h) = seen γ (Real.exp (s + x)) h := by
  rw [Real.exp_add]
  have := S05M4.chg_mul_mul γ (conf_e s) (conf_e x) h
  rw [← Complex.ofReal_mul] at this
  exact this

/-- All dilations of one good field. -/
theorem all_shifts (hγ : γ ∈ Ioo 0 2) {F : HField → ℝ≥0∞} (hF : Measurable F) {h : HField} (H : Sk03.EdgeGood γ {0}ᶜ h) :
    ∫⁻ s, J γ F (seen γ (Real.exp s) h) = ∫⁻ t in Ioi (0 : ℝ), F (seen γ t h) ∂qLen γ h := by
  obtain ⟨κ, k1, k2⟩ := exists_len γ
  have hκ : SFinite (qLen γ h) := by rw [← k2]; infer_instance
  have mk1 := measurable_mk hF γ
  have e1 : ∀ s, J γ F (seen γ (Real.exp s) h) = ∫⁻ t, mk γ F (seen γ (Real.exp s) h, Real.exp (-s) * t) ∂qLen γ h := fun s => by
    unfold J
    rw [len_seen hγ H s]
    exact lintegral_map (mk1.comp measurable_prodMk_left) (measurable_const_mul _)
  have m2 : Measurable fun q : ℝ × ℝ => mk γ F (seen γ (Real.exp q.1) h, Real.exp (-q.1) * q.2) := by
    refine mk1.comp (((measurable_seen γ).comp (measurable_const.prodMk measurable_fst)).prodMk ?_)
    have h : Continuous fun q : ℝ × ℝ => Real.exp (-q.1) * q.2 := by fun_prop
    exact h.measurable
  simp only [e1]
  rw [lintegral_lintegral_swap m2.aemeasurable, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun t => ?_
  by_cases ht : 0 < t
  · rw [indicator_of_mem (mem_Ioi.2 ht)]
    have e2 : ∀ s, mk γ F (seen γ (Real.exp s) h, Real.exp (-s) * t) = (Ioc (Real.log t - 1) (Real.log t)).indicator (fun _ => F (seen γ t h)) s :=
      fun s => by
      have hl : Real.log (Real.exp (-s) * t) = -s + Real.log t := by rw [Real.log_mul (Real.exp_pos _).ne' ht.ne', Real.log_exp]
      have hp : 0 < Real.exp (-s) * t := mul_pos (Real.exp_pos _) ht
      have hi : Real.exp (-s) * t ∈ Ico 1 (Real.exp 1) ↔ s ∈ Ioc (Real.log t - 1) (Real.log t) := by
        rw [mem_Ico, mem_Ioc, ← Real.log_nonneg_iff hp, ← Real.log_lt_iff_lt_exp hp, hl]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      unfold mk
      by_cases h1 : s ∈ Ioc (Real.log t - 1) (Real.log t)
      · rw [indicator_of_mem h1, indicator_of_mem (hi.2 h1)]
        show F (seen γ (Real.exp (Real.log (Real.exp (-s) * t))) (seen γ (Real.exp s) h)) = _
        rw [seen_seen, hl, show s + (-s + Real.log t) = Real.log t by ring, Real.exp_log ht]
      · rw [indicator_of_notMem h1, indicator_of_notMem fun h2 => h1 (hi.1 h2)]
    simp only [e2]
    rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc]
    simp
  · rw [indicator_of_notMem (by simpa using ht)]
    refine (lintegral_congr fun s => indicator_of_notMem (fun h1 => ?_) _).trans lintegral_zero
    have h2 : (1 : ℝ) ≤ Real.exp (-s) * t := h1.1
    have h3 : Real.exp (-s) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (not_lt.1 ht)
    linarith

/-- **The left side of 24.N8** by `Λ_a`, with the mark in `[1, e)`. -/
theorem left_eq (hγ : γ ∈ Ioo 0 2) {a : ℝ} (ha : 0 < a) {F : HField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, ∫⁻ t in Ioi (0 : ℝ), F (seen γ t h) ∂qLen γ h ∂beadMeasure γ a = ∫⁻ X, ∫⁻ Y, J γ F (fl γ (X, Y)) ∂Lt ∂liftLaw a := by
  rw [← bead_shift ha (measurable_J hF γ)]
  refine lintegral_congr_ae ?_
  have h1 := ((S03S2.fields hγ).2.2.2.2.2.2.1 a ha).2
  filter_upwards [S08L.good_edge hγ S05M4.flat0 h1] with h H using (all_shifts hγ hF H).symm

/-! ## The insertion -/

/-- The free field pinned on the unit semicircle. -/
abbrev fr : Measure HField := gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi)

/-- The free field from the path on the line and the lateral field. -/
def frl (q : C(ℝ, ℝ) × HField) : HField := q.2 + regular hWin fun z => √2 * q.1 (Real.log ‖z‖)

theorem law_frl {Φ : HField → ℝ≥0∞} (hΦ : Measurable Φ) : ∫⁻ G, Φ G ∂fr = ∫⁻ q, Φ (frl q) ∂muW.prod Lt := by
  have h := S04L4.pinned_law .strip (Or.inr ⟨rfl, rfl, rfl⟩)
  let sc : C(ℝ, ℝ) → C(ℝ, ℝ) := fun w => chi 0 (0, w)
  have msc : Measurable sc := (meas_chi 0).comp measurable_prodMk_left
  have hr : S03F3.radLaw 2 = muW.map sc := by
    unfold S03F3.radLaw
    rw [← mp_ln.map_eq, Measure.map_map msc mp_ln.measurable]
    refine Measure.map_congr ?_
    have h0 : ∀ᵐ b ∂twoSided, (prj b).1 0 = 0 ∧ (prj b).2 0 = 0 := mp_prj.quasiMeasurePreserving.ae W2_zero
    filter_upwards [ae_ln, h0] with b hb h1
    ext x
    show √2 * (b.1 x.toNNReal - b.1 0 + (b.2.1 0 (-x).toNNReal - b.2.1 0 0)) = 0 + √2 * ln b x + 0
    have h2 : b.1 0 = 0 := h1.1
    have h3 : b.2.1 0 0 = 0 := h1.2
    rw [← hb x]
    unfold twoBM
    rw [h2, h3]
    split_ifs with h
    · rw [Real.toNNReal_of_nonpos (by linarith : -x ≤ 0), h3]; ring
    · rw [Real.toNNReal_of_nonpos (not_le.1 h).le, h2]; ring
  have hp : MeasurePreserving (Prod.map sc id) (muW.prod Lt) ((S03F3.radLaw 2).prod Lt) :=
    (⟨msc, hr.symm⟩ : MeasurePreserving sc muW _).prod (MeasurePreserving.id _)
  have h1 := lintegral_map' (g := fun q : C(ℝ, ℝ) × HField => q.2 + S03F3.radFld hWin q.1) (f := Φ) hΦ.aemeasurable h.1
  rw [h.2] at h1
  rw [h1, ← hp.map_eq]
  have h2 : AEMeasurable (fun q : C(ℝ, ℝ) × HField => Φ (q.2 + S03F3.radFld hWin q.1)) ((muW.prod Lt).map (Prod.map sc id)) := by
    rw [hp.map_eq]; exact hΦ.comp_aemeasurable h.1
  rw [lintegral_map' h2 hp.measurable.aemeasurable]
  refine lintegral_congr fun q => congrArg Φ ?_
  show q.2 + regular hWin _ = q.2 + regular hWin _
  congr 2
  funext z
  show 0 + √2 * q.1 (Real.log ‖z‖) + 0 = _
  ring

/-- The mean of the field before the insertion. -/
def mu (γ a u : ℝ) (z : ℂ) : ℝ := u - a * |Real.log ‖z‖| - Q γ * Real.log ‖z‖

theorem cont_mu (γ a u : ℝ) : ContinuousOn (mu γ a u) ({0}ᶜ) := by
  have h : ContinuousOn (fun z : ℂ => Real.log ‖z‖) ({0}ᶜ) := continuous_norm.continuousOn.log fun _ hz => norm_ne_zero_iff.2 hz
  exact (continuousOn_const.sub (h.abs.const_mul _)).sub (h.const_mul _)

theorem dom_sub : points hWin ∪ onLine {0}ᶜ ⊆ ({0}ᶜ : Set ℂ) := by
  rintro z (hz | ⟨x, hx, rfl⟩)
  · exact hnz hz
  · exact Complex.ofReal_ne_zero.2 hx

theorem fl_frl (γ a u : ℝ) (w : C(ℝ, ℝ)) (Y : HField) : fl γ (chi (tri a) (u, w), Y) = frl (w, Y) + regular hWin (mu γ a u) := by
  have c1 : ContinuousOn (fun z : ℂ => √2 * w (Real.log ‖z‖)) (points hWin) := (w.continuous.comp_continuousOn cont_log).const_mul _
  have c2 : ContinuousOn (mu γ a u) (points hWin) := (cont_mu γ a u).mono fun _ hz => hnz hz
  refine Eq.trans ?_ (add_assoc _ _ _).symm
  show Y + regular hWin _ = Y + (regular hWin _ + regular hWin _)
  rw [← S03S2.reg_add (S03S2.loc_cont c1) (S03S2.loc_cont c2)]
  congr 2
  funext z
  show u + √2 * w (Real.log ‖z‖) + -(a * |Real.log ‖z‖|) - Q γ * Real.log ‖z‖ = _
  unfold mu; ring

def gp (z w : ℂ) : ℝ := 2 * (Real.posLog ‖z‖ + Real.posLog ‖w‖)

theorem ker_gp : edgeKer gp = S03F1.pinKer S03F1.kerH S03F1.semi := by
  funext z w; exact (S03F1.semi_pin.2 z w).symm

theorem ker_ins {v : ℝ} (hv : 0 ≤ v) (z : ℂ) : γ / 2 * edgeKer gp z ((Real.exp v : ℝ) : ℂ) = insert γ v z := by
  unfold edgeKer gp S03F1.kerH Sec24N8.insert
  rw [show star ((Real.exp v : ℝ) : ℂ) = ((Real.exp v : ℝ) : ℂ) from Complex.conj_ofReal _, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos v).le, Real.posLog_eq_log_max_one (norm_nonneg z), Real.posLog_eq_log_max_one (Real.exp_pos v).le,
    max_eq_right (Real.one_le_exp hv), Real.log_exp, max_comm 1]
  ring

/-- The exponent at the mark `e^v`. -/
theorem weight_eq (hγ : γ ∈ Ioo 0 2) (a u : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    γ / 2 * mu γ a u ((Real.exp v : ℝ) : ℂ) + (γ / 2) ^ 2 * gp ((Real.exp v : ℝ) : ℂ) ((Real.exp v : ℝ) : ℂ) / 2 =
      γ / 2 * u + (γ / 2 * (γ / 2 - a) * v - v) := by
  have h0 : γ ≠ 0 := hγ.1.ne'
  have hQ : γ / 2 * Q γ = 1 + (γ / 2) ^ 2 := by unfold Q QuantumZipper.Qc; field_simp
  unfold mu gp
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos v).le, Real.log_exp, Real.posLog_eq_log_max_one (Real.exp_pos v).le,
    max_eq_right (Real.one_le_exp hv), Real.log_exp, abs_of_nonneg hv]
  linear_combination (-v) * hQ

/-- The rooted formula, for one constant `u`. -/
theorem camp_one (hγ : γ ∈ Ioo 0 2) (a u : ℝ) {F : HField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ G, J γ F (G + regular hWin (mu γ a u)) ∂fr = ∫⁻ x in Ico 1 (Real.exp 1),
      ENNReal.ofReal (Real.exp (γ / 2 * u + (γ / 2 * (γ / 2 - a) * Real.log x - Real.log x))) *
        ∫⁻ p, F (seen γ (Real.exp (Real.log x)) (rooted γ a (Real.log x) u p)) ∂fieldSample hWin latH := by
  have hs : Cont2 gp (points hWin ∪ onLine {0}ᶜ) := by
    have h := Real.continuous_posLog
    unfold Cont2 gp; fun_prop
  have hg : IsGaussField hWin (edgeKer gp) fr := by rw [ker_gp]; exact S03F1.isGaussField_pin .half S03F1.semi_pin.1
  have hl : LocGFFEdge hWin {0}ᶜ fr := by
    obtain ⟨x, r, h1, h2, h3⟩ := (S03S2.fields hγ).2.1 _ S03F1.semi_pin.1
    exact ⟨x, r, h1, (subset_univ _).trans h2, h3⟩
  have H := (S03A12.campbell hγ).2 hWin {0}ᶜ gp (mu γ a u) fr S05M4.flat0 hs (fun z _ w _ => by unfold gp; ring) ((cont_mu γ a u).mono dom_sub)
    hg hl (mk γ F) (measurable_mk hF γ)
  simp only [S33P1.edgeLen_zero] at H
  refine Eq.trans H ?_
  have hsub : Ico 1 (Real.exp 1) ⊆ ({0}ᶜ : Set ℝ) := fun x hx h0 => by
    have h1 : (1 : ℝ) ≤ x := hx.1
    rw [show x = 0 from h0] at h1; linarith
  rw [← lintegral_indicator (measurableSet_singleton (0 : ℝ)).compl, ← lintegral_indicator measurableSet_Ico]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ Ico 1 (Real.exp 1)
  · rw [indicator_of_mem hx, indicator_of_mem (hsub hx)]
    have hx0 : 0 < x := lt_of_lt_of_le one_pos hx.1
    obtain ⟨v, hv, rfl⟩ : ∃ v, 0 ≤ v ∧ Real.exp v = x := ⟨Real.log x, Real.log_nonneg hx.1, Real.exp_log hx0⟩
    rw [weight_eq hγ a u hv, Real.log_exp]
    congr 1
    have e1 : ∀ h : HField, mk γ F (h, Real.exp v) = F (seen γ (Real.exp v) h) := fun h => by
      unfold mk; rw [indicator_of_mem hx, Real.log_exp]
    simp only [e1, ker_ins hv]
    have mΦ : Measurable fun G : HField => F (seen γ (Real.exp v) (G + regular hWin fun w => mu γ a u w + insert γ v w)) :=
      hF.comp ((measurable_chg γ (conf_e v)).comp (Lib.N25_2.measurable_add_fld _))
    have hp : MeasurePreserving (Prod.map ln id) (fieldSample hWin latH) (muW.prod Lt) := mp_ln.prod (MeasurePreserving.id _)
    have mfr : Measurable fun q : C(ℝ, ℝ) × HField => fl γ (chi (tri a) (u, q.1), q.2) :=
      (measurable_fl γ).comp (((meas_chi _).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
    have e2 : ∀ q : C(ℝ, ℝ) × HField, frl q + regular hWin (fun w => mu γ a u w + insert γ v w) =
        fl γ (chi (tri a) (u, q.1), q.2) + regular hWin (insert γ v) := fun q => by
      rw [S03S2.reg_add (S03S2.loc_cont ((cont_mu γ a u).mono fun _ hz => hnz hz)) (S03S2.loc_cont (cont_insert γ v)), ← add_assoc,
        fl_frl]
    rw [law_frl mΦ]
    simp only [e2]
    have mK : Measurable fun q : C(ℝ, ℝ) × HField => F (seen γ (Real.exp v) (fl γ (chi (tri a) (u, q.1), q.2) + regular hWin (insert γ v))) :=
      hF.comp ((measurable_chg γ (conf_e v)).comp ((Lib.N25_2.measurable_add_fld _).comp mfr))
    rw [← hp.lintegral_comp mK]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_ln] with p h
    rw [rooted_ln γ a v u h]; rfl
  · rw [indicator_of_notMem hx]
    refine indicator_apply_eq_zero.2 fun _ => ?_
    have e1 : ∀ h : HField, mk γ F (h, x) = 0 := fun h => indicator_of_notMem hx _
    simp only [e1, lintegral_zero, mul_zero]

end MoT.S24N8A
