import MoT.S24N9BA
import MoT.S24N9A

/-!
# 24.N9b, part B: the identity for the measure `n_{(d)}`

`step`: from the invariance under one exchange (24.N9a) with the weight `1/tot`, one mark is replaced by a sample from the normalized length.
`two`: both marks, with an arbitrary function of the total length.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N9B

open MoT.S33P1 For

variable {γ : ℝ}

/-- A measurable function of the field which is invariant under dilations. -/
structure Inv (γ : ℝ) (G : HField → ℝ≥0∞) : Prop where
  meas : Measurable G
  dil : ∀ h, ∀ a : ℝ, 0 < a → G (chg γ hWin (affChart a 0) h) = G h

theorem tot_pos {h : HField} (H : Ok γ h) : tot γ h ≠ 0 := by rw [tot_on H.evt]; exact H.evt.2.1.ne'
theorem tot_fin {h : HField} (H : Ok γ h) : tot γ h ≠ ⊤ := by rw [tot_on H.evt]; exact H.evt.2.2.ne

theorem lint_nor {h : HField} (H : Ok γ h) (f : ℝ → ℝ≥0∞) : ∫⁻ x, f x ∂nor γ h = (tot γ h)⁻¹ * ∫⁻ x, f x ∂qLen γ h := by
  rw [nor_on H.evt, tot_on H.evt, lintegral_smul_measure, smul_eq_mul]

theorem lint_len {h : HField} (H : Ok γ h) (f : ℝ → ℝ≥0∞) : ∫⁻ x, f x ∂qLen γ h = tot γ h * ∫⁻ x, f x ∂nor γ h := by
  rw [lint_nor H, ← mul_assoc, ENNReal.mul_inv_cancel (tot_pos H) (tot_fin H), one_mul]

theorem to_nor (hγ : γ ∈ Ioo 0 2) (f : HField × ℝ → ℝ≥0∞) :
    ∫⁻ h, ∫⁻ x, f (h, x) ∂qLen γ h ∂diskField γ 2 = ∫⁻ h, tot γ h * ∫⁻ x, f (h, x) ∂nor γ h ∂diskField γ 2 :=
  lintegral_congr_ae ((ae_ok hγ).mono fun _ hh => lint_len hh _)

theorem meas_nor {f : HField × ℝ → ℝ≥0∞} (hf : Measurable f) : Measurable fun h => ∫⁻ x, f (h, x) ∂nor γ h :=
  Measurable.lintegral_kernel_prod_right' (κ := nor γ) hf

theorem ae_zero (hγ : γ ∈ Ioo 0 2) {f : HField × ℝ → ℝ≥0∞} (hf : Measurable f) (h0 : ∫⁻ h, ∫⁻ x, f (h, x) ∂qLen γ h ∂diskField γ 2 = 0) :
    ∀ᵐ h ∂diskField γ 2, ∀ᵐ x ∂nor γ h, f (h, x) = 0 := by
  have hm : Measurable fun h => tot γ h * ∫⁻ x, f (h, x) ∂nor γ h := measurable_tot.mul (meas_nor hf)
  rw [to_nor hγ, lintegral_eq_zero_iff hm] at h0
  filter_upwards [h0, ae_ok hγ] with h h1 h2
  exact (lintegral_eq_zero_iff (hf.comp measurable_prodMk_left)).1 ((mul_eq_zero.1 h1).resolve_left (tot_pos h2))

/-- Zero if the field is in `Evt` and the point has no mass. -/
def bad (γ : ℝ) (q : HField × ℝ) : ℝ≥0∞ := (Evt γ)ᶜ.indicator (fun _ => 1) q.1 + nor γ q.1 {q.2}

theorem measurable_bad : Measurable (bad γ) := by
  refine ((measurable_const.indicator measurable_evt.compl).comp measurable_fst).add ?_
  have hs : MeasurableSet {p : (HField × ℝ) × ℝ | p.2 = p.1.2} := measurableSet_eq_fun measurable_snd measurable_fst.snd
  exact Kernel.measurable_kernel_prodMk_left (κ := (nor γ).comap Prod.fst measurable_fst) hs

theorem bad_free (hγ : γ ∈ Ioo 0 2) : Sk24t.ChartFree γ (bad γ) := by
  intro h t s hs
  rw [← aff_zero]
  unfold bad
  simp only
  rw [nor_dil hγ h hs, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  congr 1
  · simp only [indicator_apply, mem_compl_iff, evt_dil hγ h hs]
  · congr 1
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    exact div_left_inj' hs.ne'

theorem bad_int (hγ : γ ∈ Ioo 0 2) : ∫⁻ h, ∫⁻ x, bad γ (h, x) ∂qLen γ h ∂diskField γ 2 = 0 := by
  rw [← lintegral_zero (μ := diskField γ 2)]
  refine lintegral_congr_ae ((ae_ok hγ).mono fun h hh => ?_)
  have e : ∀ x, bad γ (h, x) = 0 := fun x => by
    show (Evt γ)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) h + nor γ h {x} = 0
    rw [indicator_of_notMem (fun h' : h ∈ (Evt γ)ᶜ => h' hh.evt), nor_on hh.evt, Measure.smul_apply, hh.atom]
    simp
  simp only [e, lintegral_zero]

/-- **One mark is replaced.** `Θ (h, x)` is the disk `h` with one mark moved to `x`, and `s x` the old mark in the new chart. -/
theorem step (hγ : γ ∈ Ioo 0 2) {Θ : HField × ℝ → HField} (hΘ : Measurable Θ) {s : ℝ → ℝ} (hs : Measurable s) {r : ℝ → ℝ → ℝ}
    (hsym : ∀ F : HField × ℝ → ℝ≥0∞, Measurable F → Sk24t.ChartFree γ F →
      ∫⁻ h, ∫⁻ x, F (h, x) ∂qLen γ h ∂diskField γ 2 = ∫⁻ h, ∫⁻ x, F (Θ (h, x), s x) ∂qLen γ h ∂diskField γ 2)
    (hmove : ∀ h x, Ok γ h → Θ (h, x) ∈ Evt γ → nor γ (Θ (h, x)) {s x} = 0 → tot γ (Θ (h, x)) = tot γ h ∧ (nor γ (Θ (h, x))).map (r x) = nor γ h) :
    (∀ᵐ h ∂diskField γ 2, ∀ᵐ x ∂nor γ h, tot γ (Θ (h, x)) = tot γ h ∧ (nor γ (Θ (h, x))).map (r x) = nor γ h) ∧
    ∀ G, Inv γ G → ∫⁻ h, G h ∂diskField γ 2 = ∫⁻ h, ∫⁻ x, G (Θ (h, x)) ∂nor γ h ∂diskField γ 2 := by
  have hp : Measurable fun q : HField × ℝ => (Θ q, s q.2) := hΘ.prodMk (hs.comp measurable_snd)
  have A : ∀ᵐ h ∂diskField γ 2, ∀ᵐ x ∂nor γ h, tot γ (Θ (h, x)) = tot γ h ∧ (nor γ (Θ (h, x))).map (r x) = nor γ h := by
    have h1 := (hsym _ measurable_bad (bad_free hγ)).symm.trans (bad_int hγ)
    filter_upwards [ae_zero hγ (measurable_bad.comp hp) h1, ae_ok hγ] with h h2 h3
    filter_upwards [h2] with x hx
    obtain ⟨h4, h5⟩ := add_eq_zero.1 (show (Evt γ)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (Θ (h, x)) + nor γ (Θ (h, x)) {s x} = 0 from hx)
    refine hmove h x h3 (by_contra fun h6 => ?_) h5
    rw [indicator_of_mem h6] at h4
    exact one_ne_zero h4
  refine ⟨A, fun G hG => ?_⟩
  have hF : Measurable fun q : HField × ℝ => G q.1 * (tot γ q.1)⁻¹ := (hG.meas.comp measurable_fst).mul (measurable_tot.comp measurable_fst).inv
  have h1 := hsym (fun q => G q.1 * (tot γ q.1)⁻¹) hF fun h t a ha => by
    simp only
    rw [← aff_zero, hG.dil h a ha, tot_dil hγ h ha]
  have e1 : ∫⁻ h, G h ∂diskField γ 2 = ∫⁻ h, ∫⁻ _, G h * (tot γ h)⁻¹ ∂qLen γ h ∂diskField γ 2 := by
    refine lintegral_congr_ae ((ae_ok hγ).mono fun h hh => ?_)
    simp only
    rw [lintegral_const, ← tot_on hh.evt, mul_assoc, ENNReal.inv_mul_cancel (tot_pos hh) (tot_fin hh), mul_one]
  rw [e1, h1, to_nor hγ fun q => G (Θ q) * (tot γ (Θ q))⁻¹]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_ok hγ, A] with h hh hA
  have e2 : ∫⁻ x, G (Θ (h, x)) * (tot γ (Θ (h, x)))⁻¹ ∂nor γ h = ∫⁻ x, G (Θ (h, x)) * (tot γ h)⁻¹ ∂nor γ h :=
    lintegral_congr_ae (hA.mono fun x hx => by simp only; rw [hx.1])
  rw [e2, lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (tot_pos hh)), mul_comm (lintegral _ _), ← mul_assoc,
    ENNReal.mul_inv_cancel (tot_pos hh) (tot_fin hh), one_mul]

theorem step_close (hγ : γ ∈ Ioo 0 2) :
    (∀ᵐ h ∂diskField γ 2, ∀ᵐ x ∂nor γ h, tot γ (mv γ h 0 x) = tot γ h ∧ (nor γ (mv γ h 0 x)).map (markReal 0 x) = nor γ h) ∧
    ∀ G, Inv γ G → ∫⁻ h, G h ∂diskField γ 2 = ∫⁻ h, ∫⁻ x, G (mv γ h 0 x) ∂nor γ h ∂diskField γ 2 :=
  step hγ (Θ := fun q => mv γ q.1 0 q.2) ((measurable_mv γ).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
    (s := fun x => -x⁻¹) (by fun_prop) (r := fun x => markReal 0 x) (fun F hF hF' => (MoT.S24N9A.n9a hγ F hF hF').1)
    fun _ _ H h1 h2 => move_close hγ H.good H.evt H.atom h1 h2

theorem step_open (hγ : γ ∈ Ioo 0 2) :
    (∀ᵐ h ∂diskField γ 2, ∀ᵐ x ∂nor γ h, tot γ (at0 γ h x) = tot γ h ∧ (nor γ (at0 γ h x)).map (fun y => y + x) = nor γ h) ∧
    ∀ G, Inv γ G → ∫⁻ h, G h ∂diskField γ 2 = ∫⁻ h, ∫⁻ x, G (at0 γ h x) ∂nor γ h ∂diskField γ 2 :=
  step hγ (Θ := fun q => at0 γ q.1 q.2) (measurable_at0 γ) (s := fun x => -x) (by fun_prop) (r := fun x y => y + x)
    (fun F hF hF' => (MoT.S24N9A.n9a hγ F hF hF').2.2) fun _ _ H h1 h2 => move_open hγ H.good H.evt H.atom h1 h2

theorem chg_shift {f : ℂ → ℂ} (hf : Conf f hWin hWin) (h : HField) (c : ℝ) : chg γ hWin f (shift h c) = shift (chg γ hWin f h) c :=
  S03S2.chg_add γ hf h continuousOn_const

/-- **Both marks are replaced**; `W t` may depend on the total length `t`. -/
theorem two (hγ : γ ∈ Ioo 0 2) {W : ℝ≥0∞ → HField → ℝ≥0∞} (hW : Measurable fun p : ℝ≥0∞ × HField => W p.1 p.2)
    (hd : ∀ t h, ∀ a : ℝ, 0 < a → W t (chg γ hWin (affChart a 0) h) = W t h) :
    ∫⁻ h, W (tot γ h) h ∂diskField γ 2 = ∫⁻ h, ∫⁻ q, ∫⁻ p, W (tot γ h) (mv γ h p q) ∂nor γ h ∂nor γ h ∂diskField γ 2 := by
  obtain ⟨A1, A2⟩ := step_close hγ
  obtain ⟨B1, B2⟩ := step_open hγ
  have m1 : Measurable fun q : HField × ℝ => W (tot γ q.1) (at0 γ q.1 q.2) := hW.comp ((measurable_tot.comp measurable_fst).prodMk (measurable_at0 γ))
  have i1 : Inv γ fun h => W (tot γ h) h := ⟨hW.comp (measurable_tot.prodMk measurable_id), fun h a ha => by rw [tot_dil hγ h ha, hd _ _ a ha]⟩
  have i2 : Inv γ fun h => ∫⁻ x, W (tot γ h) (at0 γ h x) ∂nor γ h := by
    refine ⟨meas_nor m1, fun h a ha => ?_⟩
    have m2 : Measurable fun x => W (tot γ (chg γ hWin (affChart a 0) h)) (at0 γ (chg γ hWin (affChart a 0) h) x) :=
      m1.comp (measurable_prodMk_left (x := chg γ hWin (affChart a 0) h))
    rw [nor_dil hγ h ha, lintegral_map m2 (by fun_prop)]
    refine lintegral_congr fun x => ?_
    rw [tot_dil hγ h ha, at0_dil h ha, hd _ _ a ha, mul_div_cancel₀ _ ha.ne']
  rw [B2 _ i1]
  have e1 : ∫⁻ h, ∫⁻ x, W (tot γ (at0 γ h x)) (at0 γ h x) ∂nor γ h ∂diskField γ 2 = ∫⁻ h, ∫⁻ x, W (tot γ h) (at0 γ h x) ∂nor γ h ∂diskField γ 2 :=
    lintegral_congr_ae (B1.mono fun h hh => lintegral_congr_ae (hh.mono fun x hx => by simp only; rw [hx.1]))
  rw [e1, A2 _ i2]
  refine lintegral_congr_ae (A1.mono fun h hh => lintegral_congr_ae (hh.mono fun q hq => ?_))
  simp only
  have m3 : Measurable fun p : ℝ => W (tot γ h) (mv γ h p q) :=
    hW.comp (measurable_const.prodMk ((measurable_mv γ).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const) : Measurable fun p : ℝ => (h, (p, q)))))
  conv_rhs => rw [← hq.2]
  rw [lintegral_map m3 (measurable_real 0 q), hq.1]
  simp only [at0_mv]

end MoT.S24N9B
