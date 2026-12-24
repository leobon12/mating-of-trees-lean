import MoT.S24BRBE
import MoT.S24N15AB
import MoT.S24BRBB

/-!
# 24.N14 (a), part F: the average about the tag and the field pinned there

`mv γ G` is `G` in the coordinate `z = ζ - e`. For fixed smooth averages `ρ_k` near the unit semicircle `av ρ g` is the limit of `(g, ρ_k)`, a Borel function
of `g`, and `pn ρ g = g - av ρ g`. For the free field `G` pinned on `{|ζ| = 1}` the field `pn ρ (mv γ G)` is the free field pinned on `{|z| = 1}`
(`exists_mean`); `av ρ (mv γ G)` has all exponential moments; and the same averages of `G` tend to `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24BRB

open MoT.Anc MoT.For MoT.S03F1 MoT.Sk24t MoT.S24N9A

variable {γ : ℝ}

/-- The field in the coordinate `z = ζ - e`. -/
def mv (γ : ℝ) (G : HField) : HField := chg γ hWin (affChart 1 (Real.exp 1)) G

/-- The way back. -/
def bk (γ : ℝ) (G : HField) : HField := chg γ hWin (affChart 1 (-Real.exp 1)) G

theorem conf1 (b : ℝ) : Conf (affChart 1 b) hWin hWin := S24N15A.conf_aff 1 b one_pos

theorem bk_mv (G : HField) : bk γ (mv γ G) = G := by
  unfold bk mv
  rw [chg_comp γ (conf1 _) (conf1 _), show affChart 1 (Real.exp 1) ∘ affChart 1 (-Real.exp 1) = id by
    funext z; simp [affChart]]
  exact chg_id γ G

theorem corr1 (b : ℝ) (z : ℂ) : corr γ (affChart 1 b) z = 0 := by
  have : deriv (affChart 1 b) z = 1 := by
    unfold affChart
    simp
  unfold corr
  rw [this]; simp

theorem mv_comp (G : HField) : mv γ G = comp hWin (affChart 1 (Real.exp 1)) G := by
  unfold mv
  rw [S03S2.chg_eq γ (conf1 _), show corr γ (affChart 1 (Real.exp 1)) = fun _ => 0 from funext fun z => corr1 _ z,
    show regular hWin (fun _ => (0 : ℝ)) = 0 from Lib.N25_2.regular_zero hWin, add_zero]

theorem measurable_mv (γ : ℝ) : Measurable (mv γ) := by
  have : mv γ = comp hWin (affChart 1 (Real.exp 1)) := funext mv_comp
  rw [this]; exact measurable_comp (conf1 _)

theorem mv_shift (G : HField) (u : ℝ) : mv γ (shift G u) = shift (mv γ G) u := chg_shift (conf1 _) G u

theorem bk_shift (G : HField) (u : ℝ) : bk γ (shift G u) = shift (bk γ G) u := chg_shift (conf1 _) G u

theorem shift_shift (h : HField) (a b : ℝ) : shift (shift h a) b = shift h (a + b) := by
  ext φ; rw [shift_eval, shift_eval, shift_eval]; ring

/-- The limit of the averages. -/
def av (ρ : ℕ → HTest) (g : HField) : ℝ := limUnder atTop fun k => g (ρ k)

/-- The field pinned by the averages. -/
def pn (ρ : ℕ → HTest) (g : HField) : HField := shift g (-av ρ g)

/-- The averages converge. -/
def Cv (ρ : ℕ → HTest) (g : HField) : Prop := ∃ a, Tendsto (fun k => g (ρ k)) atTop (𝓝 a)

variable {ρ : ℕ → HTest}

theorem Cv.lim {g : HField} (h : Cv ρ g) : Tendsto (fun k => g (ρ k)) atTop (𝓝 (av ρ g)) := tendsto_nhds_limUnder h

theorem av_eq {g : HField} {a : ℝ} (h : Tendsto (fun k => g (ρ k)) atTop (𝓝 a)) : av ρ g = a := h.limUnder_eq

theorem shift_tendsto (hm : ∀ k, ∫ z, ρ k z = 1) {g : HField} {a : ℝ} (h : Tendsto (fun k => g (ρ k)) atTop (𝓝 a)) (u : ℝ) :
    Tendsto (fun k => shift g u (ρ k)) atTop (𝓝 (a + u)) := by
  simp only [shift_eval, hm, mul_one]; exact h.add_const u

theorem av_shift (hm : ∀ k, ∫ z, ρ k z = 1) {g : HField} (h : Cv ρ g) (u : ℝ) : av ρ (shift g u) = av ρ g + u :=
  av_eq (shift_tendsto hm h.lim u)

theorem pn_shift (hm : ∀ k, ∫ z, ρ k z = 1) {g : HField} (h : Cv ρ g) (u : ℝ) : pn ρ (shift g u) = pn ρ g := by
  unfold pn
  rw [av_shift hm h, shift_shift]; congr 1; ring

theorem measurable_av (ρ : ℕ → HTest) : Measurable (av ρ) := measurable_limUnder fun k => LQGMetric.measurable_distOn_apply (ρ k)

theorem measurable_pn (ρ : ℕ → HTest) : Measurable (pn ρ) := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  unfold pn
  simp only [shift_eval]
  exact (LQGMetric.measurable_distOn_apply φ).add ((measurable_av ρ).neg.mul_const _)

instance : IsProbabilityMeasure freeH := by unfold freeH; infer_instance

theorem gauss_id : IsGauss hWin kerS freeH id := isGauss_id.2 gauss_freeH

/-- In the coordinate at the tag the field is free. -/
theorem mv_free (γ : ℝ) : IsFree hWin kerH freeH (mv γ) := by
  have h1 : IsFree hWin kerH freeH (id : HField → HField) := (S03S2.free_pinned .half semi_pin.1).2
  have h2 := free_half_half (a := 1) (b := Real.exp 1) (c := 0) (d := 1) (by norm_num) h1
  have e : (fun z : ℂ => (((1 : ℝ) : ℂ) * z + (Real.exp 1 : ℝ)) / (((0 : ℝ) : ℂ) * z + ((1 : ℝ) : ℂ))) = affChart 1 (Real.exp 1) := by
    funext z; simp [affChart]
  rw [e] at h2
  have e2 : (mv γ) = fun ω => comp hWin (affChart 1 (Real.exp 1)) (id ω) := funext fun G => mv_comp G
  rw [e2]; exact h2

/-- The average of the pinned field over its circle is `0`. -/
theorem mean_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} (H : IsGauss hWin kerS P h) :
    IsMean kerH P h semi fun _ => 0 := by
  obtain ⟨-, X, hX, hG⟩ := free_pin .half semi_pin.1 (H.free (ker_kerH hWin) (good_of_pin .half semi_pin.1))
  obtain ⟨R, -, hR⟩ := S03F3.radial_half
  obtain ⟨⟨h1, h2⟩, h3⟩ := hR H
  have h4 : ∀ᵐ ω ∂P, R (h ω) 0 = 0 := by
    have : IsProbabilityMeasure (S03F3.radLaw 2) := (S03F3.radLaw_spec zero_le_two).1
    have h5 : ∀ᵐ q ∂(S03F3.radLaw 2).prod (gaussField hWin latH), q.1 0 = 0 :=
      Measure.quasiMeasurePreserving_fst.ae (S03F3.radLaw_zero 2)
    rw [← h2] at h5
    exact ae_of_ae_map h1 h5
  have h6 := h3 0
  rw [show S03F3.semiAt 0 = semi by unfold S03F3.semiAt semi; rw [Real.exp_zero]] at h6
  refine ⟨aemeasurable_const, fun ρ hρ => ?_⟩
  refine (h6.lim ρ hρ).congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [h4] with ω h; rw [h]

/-- From `L²` to almost everywhere along a subsequence. -/
theorem sub_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f : ℕ → Ω → ℝ} {X : Ω → ℝ} (hf : ∀ n, AEMeasurable (f n) P) (hX : AEMeasurable X P)
    (h : Tendsto (fun n => eLpNorm (fun ω => f n ω - X ω) 2 P) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, Tendsto (fun k => f (ns k) ω) atTop (𝓝 (X ω)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun n => (hf n).aestronglyMeasurable) hX.aestronglyMeasurable h).exists_seq_tendsto_ae

theorem aem_eval {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} (hh : AEMeasurable h P) (φ : HTest) :
    AEMeasurable (fun ω => h ω φ) P := (LQGMetric.measurable_distOn_apply φ).comp_aemeasurable hh

/-- One pairing of the field at the tag is one of `G`. -/
theorem mv_eval (φ : HTest) : ∃ ψ : HTest, ∀ G, mv γ G φ = G ψ := by
  have hf := conf1 (Real.exp 1)
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push hf.diff hf.inj hf.maps φ
  refine ⟨ψ, fun G => ?_⟩
  rw [mv_comp]
  unfold comp
  rw [hψ.apply hf.diff hf.inj hf.maps continuousOn_const]
  simp

theorem ker_kerS' : Ker hWin kerS := by
  refine ⟨fun z w => ?_, fun φ ψ => (ker_kerS.int φ ψ).congr (Eventually.of_forall fun p => ?_)⟩
  · rw [kerS_eq, kerS_eq, (ker_kerH hWin).symm z w]; unfold plusS; ring
  · simp only
    by_cases h1 : p.1 ∈ points hWin
    · by_cases h2 : p.2 ∈ points hWin
      · rw [kerS_eq, S03A12.cutK, ite_eq_left ⟨h1, h2⟩]
      · rw [test_off ψ h2, mul_zero, mul_zero]
    · rw [test_off φ h1]; ring

/-- **Exponential moments** of an `L²` limit of pairings: Fatou. -/
theorem exp_lim {φ : ℕ → HTest} {X a : HField → ℝ} (h : Tendsto (fun n => eLpNorm (fun G => mv γ G (φ n) - X G) 2 freeH) atTop (𝓝 0))
    (hX : AEMeasurable X freeH) (ha : ∀ᵐ G ∂freeH, Tendsto (fun n => mv γ G (φ n)) atTop (𝓝 (a G))) (s : ℝ) :
    ∫⁻ G, ENNReal.ofReal (Real.exp (s * a G)) ∂freeH < ⊤ := by
  have hK : Ker hWin kerS := ker_kerS'
  have hG := isGauss_iff_gau.1 gauss_id
  choose ψ hψ using fun n => mv_eval (γ := γ) (φ n)
  simp only [hψ] at h ha
  have hL : ∀ n, MemLp (fun G : HField => G (ψ n)) 2 freeH := fun n => hG.memLp hK trivial
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds one_pos))
  have hXL : eLpNorm X 2 freeH < ⊤ := by
    have h1 : X = (fun G : HField => G (ψ N)) - fun G => G (ψ N) - X G := by funext G; simp
    rw [h1]
    exact (eLpNorm_sub_le (hL N).1 (((hL N).1.aemeasurable.sub hX).aestronglyMeasurable) one_le_two).trans_lt
      (ENNReal.add_lt_top.2 ⟨(hL N).2, (hN N le_rfl).trans ENNReal.one_lt_top⟩)
  set M : ℝ≥0∞ := 1 + eLpNorm X 2 freeH
  have hM : M < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hXL⟩
  have hb : ∀ n, N ≤ n → pair kerS (ψ n) (ψ n) ≤ (M ^ 2).toReal := fun n hn => by
    have h1 : eLpNorm (fun G : HField => G (ψ n)) 2 freeH ≤ M := by
      have h2 : (fun G : HField => G (ψ n)) = (fun G => G (ψ n) - X G) + X := by funext G; simp
      rw [h2]
      exact (eLpNorm_add_le (((hL n).1.aemeasurable.sub hX).aestronglyMeasurable) hX.aestronglyMeasurable one_le_two).trans
        (add_le_add (hN n hn).le le_rfl)
    have h3 : ENNReal.ofReal (∫ G : HField, G (ψ n) ^ 2 ∂freeH) = eLpNorm (fun G : HField => G (ψ n)) 2 freeH ^ 2 := by
      rw [ofReal_integral_eq_lintegral_ofReal (hL n).integrable_sq (Eventually.of_forall fun _ => sq_nonneg _), S03A10A.sq_eLpNorm]
    have h4 : ∫ G : HField, G (ψ n) ^ 2 ∂freeH = pair kerS (ψ n) (ψ n) := hG.sq hK trivial
    rw [← h4]
    exact (ENNReal.ofReal_le_iff_le_toReal (ENNReal.pow_lt_top hM).ne).1 (h3.le.trans (by gcongr))
  have hE : ∀ n, N ≤ n → ∫⁻ G : HField, ENNReal.ofReal (Real.exp (s * G (ψ n))) ∂freeH ≤ ENNReal.ofReal (Real.exp (s ^ 2 / 2 * (M ^ 2).toReal)) :=
    fun n hn => by
      have h1 := S04L6.exp_pair gauss_freeH (ψ n) s
      refine (le_of_eq h1).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hb n hn) (by positivity))))
  have m1 : ∀ n, Measurable fun G : HField => ENNReal.ofReal (Real.exp (s * G (ψ n))) := fun n =>
    ((LQGMetric.measurable_distOn_apply (ψ n)).const_mul s).exp.ennreal_ofReal
  have h5 : ∫⁻ G, ENNReal.ofReal (Real.exp (s * a G)) ∂freeH = ∫⁻ G, liminf (fun n => ENNReal.ofReal (Real.exp (s * G (ψ n)))) atTop ∂freeH := by
    refine lintegral_congr_ae ?_
    filter_upwards [ha] with G hG
    refine (Tendsto.liminf_eq ?_).symm
    exact (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp (hG.const_mul s))
  rw [h5]
  refine (lintegral_liminf_le m1).trans_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := Real.exp (s ^ 2 / 2 * (M ^ 2).toReal))))
  refine (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans (limsup_le_of_le (by isBoundedDefault) ?_)
  filter_upwards [eventually_ge_atTop N] with n hn using hE n hn

/-- **The averages about the tag.** -/
theorem exists_mean (γ : ℝ) : ∃ ρ : ℕ → HTest, (∀ k, ∫ z, ρ k z = 1) ∧ (∀ k, tsupport (ρ k) ⊆ ring 1 (3 / 8)) ∧
    (∀ᵐ G ∂freeH, Tendsto (fun k => G (ρ k)) atTop (𝓝 0)) ∧ (∀ᵐ G ∂freeH, Cv ρ (mv γ G)) ∧
    freeH.map (fun G => pn ρ (mv γ G)) = freeH ∧ ∀ s : ℝ, ∫⁻ G, ENNReal.ofReal (Real.exp (s * av ρ (mv γ G))) ∂freeH < ⊤ := by
  obtain ⟨ρ, hρ, hs, -⟩ := exists_avg semi_pin.1 semi_norm
  obtain ⟨-, X, hX, hG⟩ := free_pin .half semi_pin.1 (mv_free γ)
  have hid : AEMeasurable (id : HField → HField) freeH := aemeasurable_id
  have mmv : AEMeasurable (mv γ) freeH := (measurable_mv γ).aemeasurable
  obtain ⟨ms, hms, h1⟩ := sub_ae (fun n => aem_eval hid (ρ n)) aemeasurable_const ((mean_zero gauss_id).lim ρ hρ)
  obtain ⟨ls, hls, h2⟩ := sub_ae (fun n => aem_eval mmv (ρ (ms n))) hX.meas ((hX.lim ρ hρ).comp hms.tendsto_atTop)
  set ns : ℕ → ℕ := fun k => ms (ls (k + 3)) with hns
  have hge : ∀ k, 3 ≤ ns k := fun k => by
    have := (hms.comp hls).id_le (k + 3)
    exact le_trans (Nat.le_add_left 3 k) this
  have t3 : Tendsto (fun k : ℕ => k + 3) atTop atTop := tendsto_add_atTop_nat 3
  have h2' : ∀ᵐ G ∂freeH, Tendsto (fun k => mv γ G (ρ (ns k))) atTop (𝓝 (X G)) := h2.mono fun G h => h.comp t3
  have hav : ∀ᵐ G ∂freeH, av (fun k => ρ (ns k)) (mv γ G) = X G := h2'.mono fun G h => av_eq h
  refine ⟨fun k => ρ (ns k), fun k => hρ.mass _, fun k => (hs _).trans fun z hz => ?_, h1.mono fun G h => h.comp (hls.tendsto_atTop.comp t3),
    h2'.mono fun G h => ⟨_, h⟩, ?_, fun s => ?_⟩
  · refine le_trans (show |‖z‖ - 1| ≤ 3 * (2 : ℝ)⁻¹ ^ ns k from hz) ?_
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) (hge k)
    calc 3 * (2 : ℝ)⁻¹ ^ ns k ≤ 3 * (2 : ℝ)⁻¹ ^ 3 := by gcongr
      _ = 3 / 8 := by norm_num
  · refine Eq.trans (Measure.map_congr ?_) hG.map_eq
    filter_upwards [hav] with G h
    unfold pn; rw [h]
  · exact exp_lim ((hX.lim ρ hρ).comp (show Tendsto ns atTop atTop from hms.tendsto_atTop.comp (hls.tendsto_atTop.comp t3))) hX.meas
      (h2'.mono fun G h => tendsto_nhds_limUnder ⟨_, h⟩) s

end MoT.S24BRB
