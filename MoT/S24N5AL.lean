import MoT.S24N5AJ
import MoT.S24N5AK
import MoT.S24N17

/-!
# 24.N5a, part L: convergence of the densities and of their masses

`tendsto_side`: `R φ(A(x/R,l)) → (x/σ) lim φ/dist`. `tendsto_Fn`: the densities converge almost everywhere to `k Gn`. `tendsto_mass`: so do the masses,
with 24.N4a for the domination.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sk24
open scoped NNReal ENNReal Real

namespace MoT.S24N5A

open MoT.S02C10B MoT.Pf.S02_C3 MoT.Pf.S02_C2i MoT.Pf.S02_C0

variable {σ ρ : ℝ} {u v : ℝ≥0}

/-- The end point `A(0,l)` is on the side `arg = θ`. -/
lemma end_side (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {l : ℝ} (hl : 0 < l) : whiten σ ρ (0, l) ≠ 0 ∧ (whiten σ ρ (0, l)).arg = angle ρ := by
  have hθ := angle_mem hρ
  obtain ⟨hr, hξ⟩ := S24J.whiten_ray hσ hρ hl
  refine ⟨norm_pos_iff.1 hr, ?_⟩
  rw [hξ, Complex.exp_mul_I]
  exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩

lemma mem_sec (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {a l : ℝ} (ha : 0 < a) (hl : 0 < l) : whiten σ ρ (a, l) ∈ Lev.sector (angle ρ) :=
  whiten_mem hσ hρ (show (a, l) ∈ quadrant from ⟨ha, hl⟩)

/-- `R φ(A(x/R,l)) → (x/σ) lim φ/dist`. -/
lemma tendsto_side (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {x l a : ℝ} (hx : 0 < x) (hl : 0 < l) {φ : ℂ → ℝ}
    (h : Tendsto (fun z => φ z / Dz (angle ρ) z) (𝓝[Lev.sector (angle ρ)] (whiten σ ρ (0, l))) (𝓝 a)) :
    Tendsto (fun R : ℝ≥0 => (R : ℝ) * φ (whiten σ ρ (x / R, l))) atTop (𝓝 (x / σ * a)) := by
  have hθ := angle_mem hρ
  obtain ⟨hξ, ha⟩ := end_side hσ hρ hl
  have h0 : Tendsto (fun R : ℝ≥0 => x / (R : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
  have hz : Tendsto (fun R : ℝ≥0 => whiten σ ρ (x / R, l)) atTop (𝓝[Lev.sector (angle ρ)] (whiten σ ρ (0, l))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_whiten σ ρ).tendsto (0, l)).comp (h0.prodMk_nhds tendsto_const_nhds), ?_⟩
    filter_upwards [eventually_gt_atTop 0] with R hR
    exact mem_sec hσ hρ (div_pos hx hR) hl
  refine ((h.comp hz).const_mul (x / σ)).congr' ?_
  filter_upwards [eventually_gt_atTop 0, hz.eventually (ev_dist hθ hξ ha)] with R hR hD
  have hR' : (0 : ℝ) < R := hR
  have e : Dz (angle ρ) (whiten σ ρ (x / R, l)) = x / R / σ := by
    rw [hD, refl_im, ← Pf.S02_C1.side_polar]
    exact S24N17.side_whiten hσ hρ _
  simp only [Function.comp_apply]
  rw [e]
  field_simp

/-- The limit of the mass density in `(x,l)`. -/
def Hi (σ ρ : ℝ) (x : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-x.1) * x.2) * ENNReal.ofReal (x.1 / σ * (2 * exitVertex (expo ρ) ‖whiten σ ρ (0, x.2)‖))

lemma vertex_pos (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {l : ℝ} (hl : 0 < l) : 0 < exitVertex (expo ρ) ‖whiten σ ρ (0, l)‖ := jf_pos hσ hρ false hl

/-- What holds almost everywhere on the reference space. -/
lemma ae_Mt (hρ : -1 < ρ ∧ ρ < 1) (hu : 0 < u) : ∀ᵐ m ∂Mt (angle ρ) u v, 0 < m.1 ∧ (v < m.1 → m.2 (v - u) ∈ Lev.sector (angle ρ)) := by
  have hθ := angle_mem hρ
  have := isFinite_pathM hθ hu (v - u)
  have h0 : ∀ᵐ t ∂leb, 0 < t := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Pf.S02_B3.leb_singleton 0)] with t ht using pos_iff_ne_zero.2 ht
  rw [Mt, ae_add_measure_iff]
  constructor
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae h0), Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Iic)]
      with m h1 h2
    exact ⟨h1, fun h => absurd h (not_lt.2 h2)⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae h0), Measure.quasiMeasurePreserving_snd.ae (ae_pathM hθ u (v - u))]
      with m h1 h2
    exact ⟨h1, fun _ => h2⟩

lemma ae_Mref (hρ : -1 < ρ ∧ ρ < 1) (hu : 0 < u) : ∀ᵐ q ∂Mref (angle ρ) u v, (0 < q.1.1 ∧ 1 < q.1.2) ∧ 0 < q.2.1 ∧
    (v < q.2.1 → q.2.2 (v - u) ∈ Lev.sector (angle ρ)) := by
  have := sFinite_Mt (angle_mem hρ) hu v
  have hQ : MeasurableSet Qr := measurableSet_Ioi.prod measurableSet_Ioi
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hQ), Measure.quasiMeasurePreserving_snd.ae (ae_Mt hρ hu)] with q h1 h2
  exact ⟨h1, h2⟩

/-- **The densities converge.** -/
theorem tendsto_Fn (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hu : 0 < u) :
    ∀ᵐ q ∂Mref (angle ρ) u v, Tendsto (fun R => Fn σ ρ u v R q) atTop (𝓝 (Hi σ ρ q.1 * Lt (angle ρ) u v (whiten σ ρ (0, q.1.2)) q.2)) := by
  have hθ := angle_mem hρ
  filter_upwards [ae_Mref hρ hu] with q hq
  obtain ⟨⟨hx, hl⟩, ht, hs⟩ := hq
  have hl0 : 0 < q.1.2 := one_pos.trans hl
  obtain ⟨hξ, ha⟩ := end_side hσ hρ hl0
  have hj := vertex_pos hσ hρ hl0
  have hc : 0 ≤ q.1.1 / σ * (2 * exitVertex (expo ρ) ‖whiten σ ρ (0, q.1.2)‖) := by positivity
  rw [Hi, mul_assoc]
  refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top)
  by_cases hv : v < q.2.1
  · have hd : (0 : ℝ) < (q.2.1 : ℝ) - v := sub_pos.2 (NNReal.coe_lt_coe.2 hv)
    have h := ENNReal.tendsto_ofReal (tendsto_side hσ hρ hx hl0 (lim_ker hθ hξ ha hd (hs hv)))
    have e : ENNReal.ofReal (q.1.1 / σ * (2 * exitVertex (expo ρ) ‖whiten σ ρ (0, q.1.2)‖)) * Lt (angle ρ) u v (whiten σ ρ (0, q.1.2)) q.2 =
        ENNReal.ofReal (q.1.1 / σ * sideDeriv (angle ρ) ((q.2.1 : ℝ) - v) (q.2.2 (v - u)) (whiten σ ρ (0, q.1.2))) := by
      rw [Lt, ite_eq_left hv, ← mul_assoc, ← ENNReal.ofReal_mul hc, ← div_eq_mul_inv]
      change _ / ENNReal.ofReal (exitVertex (expo ρ) ‖whiten σ ρ (0, q.1.2)‖) = _
      rw [← ENNReal.ofReal_div_of_pos hj]
      congr 1
      field_simp
    rw [e]
    refine h.congr fun R => ?_
    rw [Dn, ite_eq_left hv, ENNReal.ofReal_mul (NNReal.coe_nonneg R)]
  · have h := ENNReal.tendsto_ofReal (tendsto_side hσ hρ hx hl0 (lim_ent hθ hξ ha (NNReal.coe_pos.2 ht)))
    have e : ENNReal.ofReal (q.1.1 / σ * (2 * exitVertex (expo ρ) ‖whiten σ ρ (0, q.1.2)‖)) * Lt (angle ρ) u v (whiten σ ρ (0, q.1.2)) q.2 =
        ENNReal.ofReal (q.1.1 / σ * (2 * exitVertex (π / angle ρ) ‖whiten σ ρ (0, q.1.2)‖ *
          Sk24.lifeDens (π / angle ρ) ‖whiten σ ρ (0, q.1.2)‖ q.2.1)) := by
      rw [Lt, ite_eq_right hv, ← ENNReal.ofReal_mul hc, mul_assoc (q.1.1 / σ)]; rfl
    rw [e]
    refine h.congr fun R => ?_
    rw [Dn, ite_eq_right hv, ENNReal.ofReal_mul (NNReal.coe_nonneg R)]

/-- The mass density in `(x,l)` before the limit. -/
def Hn (σ ρ : ℝ) (R : ℝ≥0) (x : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-x.1) * x.2) * (ENNReal.ofReal (R : ℝ) * ENNReal.ofReal (potDens (expo ρ) (whiten σ ρ (x.1 / R, x.2))))

lemma mass_Fn (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hu : 0 < u) (huv : u < v) {R : ℝ≥0} (hR : 0 < R) :
    ∫⁻ q, Fn σ ρ u v R q ∂Mref (angle ρ) u v = ∫⁻ x in Qr, Hn σ ρ R x := by
  have := sFinite_Mt (angle_mem hρ) hu v
  rw [Mref, lintegral_prod _ (measurable_Fn σ ρ u v R).aemeasurable]
  refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun x hx => ?_
  have hz : whiten σ ρ (x.1 / R, x.2) ∈ Lev.sector (angle ρ) := mem_sec hσ hρ (div_pos hx.1 hR) (one_pos.trans (show 1 < x.2 from hx.2))
  simp only [Fn, Hn]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mass_Dn hρ hu huv hz]

lemma measurable_potDens (p : ℝ) : Measurable (potDens p) := by
  have := S02C10B.measurable_harm p
  unfold potDens; fun_prop

lemma measurable_Hn (σ ρ : ℝ) (R : ℝ≥0) : Measurable (Hn σ ρ R) := by
  have h1 : Measurable fun x : ℝ × ℝ => whiten σ ρ (x.1 / R, x.2) :=
    (continuous_whiten σ ρ).measurable.comp ((measurable_fst.div_const _).prodMk measurable_snd)
  exact (by fun_prop : Measurable fun x : ℝ × ℝ => ENNReal.ofReal (Real.exp (-x.1) * x.2)).mul
    ((((measurable_potDens _).comp h1).ennreal_ofReal).const_mul _)

/-- **The masses converge.** -/
theorem tendsto_mass (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hu : 0 < u) (huv : u < v) :
    Tendsto (fun R : ℝ≥0 => ∫⁻ q, Fn σ ρ u v R q ∂Mref (angle ρ) u v) atTop (𝓝 (∫⁻ x in Qr, Hi σ ρ x)) := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have hθ := angle_mem hρ'
  have hQ : MeasurableSet Qr := measurableSet_Ioi.prod measurableSet_Ioi
  have hp : 1 < expo ρ := S02C9.expo_gt hρ'
  obtain ⟨⟨c, C, -, hC, hbd⟩, -⟩ := MoT.S24BRA.n24_N4a hσ hρ
  refine Tendsto.congr' ((eventually_gt_atTop 0).mono fun R hR => (mass_Fn hσ hρ' hu huv hR).symm) ?_
  let f1 : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x * Real.exp (-x))
  let f2 : ℝ → ℝ≥0∞ := fun l => ENNReal.ofReal ((expo ρ - 1) * l ^ (-expo ρ))
  have hf1 : ∫⁻ x in Ioi 0, f1 x < ⊤ := by
    have := S24N17.gammaTwo_lt_top
    rwa [gammaTwo, withDensity_apply _ .univ, Measure.restrict_univ] at this
  have hf2 : ∫⁻ l in Ioi 1, f2 l = 1 := by
    have := S24J.size_mass hp
    rwa [sizeLaw, withDensity_apply _ .univ, Measure.restrict_univ] at this
  refine tendsto_lintegral_filter_of_dominated_convergence (fun x => ENNReal.ofReal (C / (expo ρ - 1)) * (f1 x.1 * f2 x.2))
    (Eventually.of_forall fun R => measurable_Hn σ ρ R) ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with R hR
    filter_upwards [ae_restrict_mem hQ] with x hx
    have hR' : (0 : ℝ) < R := hR
    have hx1 : 0 < x.1 := hx.1
    have hx2 : 1 < x.2 := hx.2
    have hx0 : 0 < x.2 := one_pos.trans hx2
    have hp1 : 0 < expo ρ - 1 := by linarith
    have h1 : potDens (expo ρ) (whiten σ ρ (x.1 / R, x.2)) ≤ C * (x.1 / R * x.2 ^ (-expo ρ - 1)) := by
      refine (hbd (x.1 / R) x.2 (by positivity) hx0).2.trans ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul (min_le_left _ _) ?_ (by positivity) (by positivity)) hC.le
      exact Real.rpow_le_rpow_of_nonpos hx0 (by linarith [div_pos hx1 hR']) (by linarith)
    simp only [Hn, f1, f2]
    rw [← ENNReal.ofReal_mul hR'.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.exp (-x.1) * x.2 * (R * potDens (expo ρ) (whiten σ ρ (x.1 / R, x.2)))
        ≤ Real.exp (-x.1) * x.2 * (R * (C * (x.1 / R * x.2 ^ (-expo ρ - 1)))) := by gcongr
      _ = _ := by
        rw [Real.rpow_sub_one hx0.ne']
        field_simp
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    rw [lintegral_prod_mul (by fun_prop) (by fun_prop), hf2, mul_one]
    exact hf1.ne
  · filter_upwards [ae_restrict_mem hQ] with x hx
    have hx0 : 0 < x.2 := one_pos.trans (show 1 < x.2 from hx.2)
    obtain ⟨hξ, ha⟩ := end_side hσ hρ' hx0
    have h := ENNReal.tendsto_ofReal (tendsto_side hσ hρ' hx.1 hx0 (lim_pot hθ hξ ha))
    refine ENNReal.Tendsto.const_mul (h.congr fun R => ?_) (Or.inr ENNReal.ofReal_ne_top)
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg R)]; rfl

/-- The constant between the two limits. -/
def kc (σ ρ : ℝ) : ℝ := 2 * (expo ρ / π) / σ * ‖whiten σ ρ (0, 1)‖ ^ (-expo ρ - 1) / (expo ρ - 1)

lemma Hi_eq (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) {x : ℝ × ℝ} (hx : 0 < x.1) (hl : 0 < x.2) :
    0 < kc σ ρ ∧ Hi σ ρ x = ENNReal.ofReal (kc σ ρ) * (ENNReal.ofReal (x.1 * Real.exp (-x.1)) * ENNReal.ofReal ((expo ρ - 1) * x.2 ^ (-expo ρ))) := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have hp : 1 < expo ρ := S02C9.expo_gt hρ'
  have hp1 : 0 < expo ρ - 1 := by linarith
  have hr : 0 < ‖whiten σ ρ (0, 1)‖ := (S24J.whiten_ray hσ hρ' one_pos).1
  have hk : 0 < kc σ ρ := by unfold kc; positivity
  refine ⟨hk, ?_⟩
  have e : ‖whiten σ ρ (0, x.2)‖ = x.2 * ‖whiten σ ρ (0, 1)‖ := by
    rw [whiten_l, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
  rw [Hi, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hk.le]
  congr 1
  rw [exitVertex, e, Real.mul_rpow hl.le hr.le, Real.rpow_sub_one hl.ne', kc]
  field_simp

end MoT.S24N5A
