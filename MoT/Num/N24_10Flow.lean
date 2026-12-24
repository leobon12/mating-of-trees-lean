import MoT.Num.N24_10Def
import IGBlueprint.Lib.N20_2ColD
import IGBlueprint.Lib.N21_3LoewCoef
import IGBlueprint.Lib.N21_1DiskCovariance

/-!
# 24.10: a short radial Loewner evolution is near to the identity away from the tip

`Short.near_id`: if the driver moves by little up to the time `T` and `T` is small, every point of the disk at distance at least `s` from the first tip is
still there at the time `T` and has moved by at most `8 T / s`. `Short.inv_near`: the same for the inverse map, up to the circle. `Short.ball_inv`: the
image of a disk under the inverse map contains a disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric ODE IGBlueprint IGBlueprint.Lib
open scoped Real NNReal ComplexConjugate

namespace MoT.Num.N24_10

open IGBlueprint.Lib.N20_2

variable {W : Angle} {T : ℝ≥0} {s : ℝ} {z : ℂ}

/-- The evolution with the driver `W` up to the time `T` is short, for the distance `s` from the first tip: `T` is small and the driver moves by at most `s / 4`. -/
structure Short (W : Angle) (T : ℝ≥0) (s : ℝ) : Prop where
  cont : Continuous W
  pos : 0 < s
  le : s ≤ 1
  time : (T : ℝ) ≤ s ^ 2 / 32
  osc : ∀ r ≤ T, ‖cis (W r) - cis (W 0)‖ ≤ s / 4

/-- A point near to a point `z` away from the first tip is away from all later tips. -/
theorem Short.far (h : Short W T s) (hd : s ≤ ‖z - cis (W 0)‖) {r : ℝ} (hr : r ∈ Icc 0 (T : ℝ)) {ζ : ℂ} (hζ : ‖ζ - z‖ ≤ s / 4) :
    s / 2 ≤ ‖1 - ζ * cis (-W r.toNNReal)‖ := by
  have e : 1 - ζ * cis (-W r.toNNReal) = (cis (W r.toNNReal) - ζ) * cis (-W r.toNNReal) := by
    rw [sub_mul, cis_mul_cis, add_neg_cancel]; unfold cis; simp
  rw [e, norm_mul, norm_cis, mul_one]
  have h1 := h.osc r.toNNReal (Real.toNNReal_le_iff_le_coe.2 hr.2)
  have h2 : ‖z - cis (W 0)‖ ≤ ‖ζ - z‖ + ‖cis (W r.toNNReal) - ζ‖ + ‖cis (W r.toNNReal) - cis (W 0)‖ := by
    have : z - cis (W 0) = -(ζ - z) - (cis (W r.toNNReal) - ζ) + (cis (W r.toNNReal) - cis (W 0)) := by ring
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) le_rfl)
    rw [norm_neg]
  linarith

/-- The flow from `z` exists up to the time `T` and stays near to `z` (Picard and Lindelöf). -/
theorem Short.exists_flow (h : Short W T s) (hz : ‖z‖ < 1) (hd : s ≤ ‖z - cis (W 0)‖) :
    ∃ α : ℝ → ℂ, α 0 = z ∧ (∀ t, ‖α t - z‖ ≤ 8 * T / s) ∧ ∀ t ∈ Icc 0 (T : ℝ), HasDerivWithinAt α (IGBlueprint.Lib.radField W t (α t)) (Icc 0 (T : ℝ)) t := by
  have hs := h.pos
  have ha0 : 0 ≤ 8 * (T : ℝ) / s := by positivity
  have ha : 8 * (T : ℝ) / s ≤ s / 4 := by rw [div_le_iff₀ hs]; nlinarith [h.time]
  have hfar : ∀ r ∈ Icc 0 (T : ℝ), ∀ ζ ∈ closedBall z (8 * T / s), s / 2 ≤ ‖1 - ζ * cis (-W r.toNNReal)‖ := fun r hr ζ hζ =>
    h.far hd hr ((mem_closedBall_iff_norm.1 hζ).trans ha)
  have hpl : IsPicardLindelof (IGBlueprint.Lib.radField W) (⟨0, ⟨le_rfl, T.2⟩⟩ : Icc (0 : ℝ) T) z ⟨8 * T / s, ha0⟩ 0 ⟨8 / s, by positivity⟩
      (Real.toNNReal (1 + 2 / ((s / 2) * (s / 2)))) := by
    refine ⟨fun r hr => ?_, fun ζ hζ => ?_, fun r hr ζ hζ => ?_, ?_⟩
    · exact (radQ_field_lipschitz_far (cis (-W r.toNNReal)) (by positivity : 0 < s / 2)).mono fun ζ hζ => hfar r hr ζ hζ
    · have hc : ContinuousOn (fun r : ℝ => cis (-W r.toNNReal)) (Icc 0 (T : ℝ)) := by
        unfold cis
        exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (h.cont.comp continuous_real_toNNReal).neg).mul continuous_const)).continuousOn
      unfold IGBlueprint.Lib.radField radQ
      refine continuousOn_const.mul ((continuousOn_const.add (continuousOn_const.mul hc)).div (continuousOn_const.sub (continuousOn_const.mul hc))
        fun r hr h0 => ?_)
      have := hfar r hr ζ hζ
      rw [h0, norm_zero] at this
      linarith
    · have h1 := hfar r hr ζ hζ
      have h2 : ‖ζ‖ ≤ 3 / 2 := by
        have h3 := (mem_closedBall_iff_norm.1 hζ).trans ha
        have h4 := norm_le_norm_add_norm_sub' ζ z
        linarith [h.le]
      show ‖ζ * ((1 + ζ * _) / (1 - ζ * _))‖ ≤ 8 / s
      rw [norm_mul, norm_div]
      have h3 : ‖1 + ζ * cis (-W r.toNNReal)‖ ≤ 5 / 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, norm_mul, norm_cis, mul_one]; linarith
      calc _ ≤ 3 / 2 * (5 / 2 / (s / 2)) := by gcongr
        _ ≤ 8 / s := by rw [show 3 / 2 * (5 / 2 / (s / 2)) = 7.5 / s by field_simp; norm_num]; gcongr; norm_num
    · show 8 / s * max ((T : ℝ) - 0) (0 - 0) ≤ 8 * T / s - 0
      rw [sub_zero, sub_zero, sub_zero, max_eq_left T.coe_nonneg]
      exact le_of_eq (by ring)
  obtain ⟨α, h1, h2, h3⟩ := pl_exists_mem hpl (mem_closedBall_self (by simp))
  exact ⟨α, h1, fun t => mem_closedBall_iff_norm.1 (h2 t), h3⟩

/-- The disk is kept. -/
theorem Short.stays (h : Short W T s) (hz : ‖z‖ < 1) (hd : s ≤ ‖z - cis (W 0)‖) {α : ℝ → ℂ} (h0 : α 0 = z) (hb : ∀ t, ‖α t - z‖ ≤ 8 * T / s)
    (hder : ∀ t ∈ Icc 0 (T : ℝ), HasDerivWithinAt α (IGBlueprint.Lib.radField W t (α t)) (Icc 0 (T : ℝ)) t) : ∀ r ∈ Icc 0 (T : ℝ), ‖α r‖ < 1 := by
  have hs := h.pos
  have ha : 8 * (T : ℝ) / s ≤ s / 4 := by rw [div_le_iff₀ hs]; nlinarith [h.time]
  have hfar : ∀ r ∈ Icc 0 (T : ℝ), s / 2 ≤ ‖1 - α r * cis (-W r.toNNReal)‖ := fun r hr => h.far hd hr ((hb r).trans ha)
  have hαc : ContinuousOn α (Icc 0 (T : ℝ)) := fun r hr => (hder r hr).continuousWithinAt
  have hcw : Continuous (fun r : ℝ => cis (-W r.toNNReal)) := by
    unfold cis
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (h.cont.comp continuous_real_toNNReal).neg).mul continuous_const)
  set k : ℝ → ℝ := fun r => 2 * ‖α r‖ ^ 2 / ‖1 - α r * cis (-W r.toNNReal)‖ ^ 2 with hkdef
  have hkc : ContinuousOn k (Icc 0 (T : ℝ)) := by
    refine ((hαc.norm.pow 2).const_smul (2 : ℝ)).div ((continuousOn_const.sub (hαc.mul hcw.continuousOn)).norm.pow 2) fun r hr => ?_
    exact pow_ne_zero 2 (ne_of_gt ((by positivity : 0 < s / 2).trans_le (hfar r hr)))
  have hT : (0 : ℝ) ≤ T := T.2
  have hke : Continuous (k ∘ fun r => (projIcc 0 (T : ℝ) hT r : ℝ)) :=
    hkc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) (fun r => (projIcc 0 (T : ℝ) hT r).2)
  set B : ℝ → ℝ := fun r => ∫ u in (0 : ℝ)..r, (k ∘ fun r => (projIcc 0 (T : ℝ) hT r : ℝ)) u with hB
  have hBd : ∀ r ∈ Icc 0 (T : ℝ), HasDerivAt B (k r) r := fun r hr => by
    have := intervalIntegral.integral_hasDerivAt_right (hke.intervalIntegrable 0 r) (hke.stronglyMeasurableAtFilter _ _) hke.continuousAt
    simp only [Function.comp, projIcc_of_mem hT hr] at this
    exact this
  have hBc : ContinuousOn B (Icc 0 (T : ℝ)) := fun r hr => (hBd r hr).continuousAt.continuousWithinAt
  set ψ : ℝ → ℝ := fun r => (1 - ‖α r‖ ^ 2) * Real.exp (B r) with hψ
  have hψd : ∀ r ∈ Ioo 0 (T : ℝ), HasDerivWithinAt ψ 0 (Ioo 0 (T : ℝ)) r := fun r hr => by
    have hrT := Ioo_subset_Icc_self hr
    have h := ((((hder r hrT).norm_sq).const_sub 1).mul ((hBd r hrT).hasDerivWithinAt.exp)).mono (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := T))
    refine h.congr_deriv ?_
    rw [Complex.inner]
    unfold IGBlueprint.Lib.radField
    rw [mul_right_comm, Complex.mul_conj, Complex.re_ofReal_mul, re_radQ, norm_mul, norm_cis, mul_one, Complex.normSq_eq_norm_sq]
    have hd : 0 < ‖1 - α r * cis (-W r.toNNReal)‖ ^ 2 := pow_pos ((by positivity : 0 < s / 2).trans_le (hfar r hrT)) 2
    simp only [hkdef]
    field_simp
    ring
  have hψc : ContinuousOn ψ (Icc 0 (T : ℝ)) := (continuousOn_const.sub (hαc.norm.pow 2)).mul hBc.rexp
  intro r hr
  have he := eq_of_deriv_zero hψc hψd hr
  have hψ0 : 0 < ψ 0 := by
    simp only [hψ, h0]
    exact mul_pos (by nlinarith [norm_nonneg z]) (Real.exp_pos _)
  rw [← he] at hψ0
  have hpos : 0 < 1 - ‖α r‖ ^ 2 := pos_of_mul_pos_left hψ0 (Real.exp_pos _).le
  nlinarith [norm_nonneg (α r)]

/-- **The flow is near to the identity away from the tip.** -/
theorem Short.near_id (h : Short W T s) (hz : z ∈ D) (hd : s ≤ ‖z - cis (W 0)‖) : z ∈ radialDomain W T ∧ ‖radialMap W T z - z‖ ≤ 8 * T / s := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  obtain ⟨α, h0, hb, hder⟩ := h.exists_flow hz1 hd
  have hsol : DiskSol W T z α := ⟨h0, fun r hr => mem_ball_zero_iff.2 (h.stays hz1 hd h0 hb hder r hr), hder⟩
  exact ⟨⟨α, hsol⟩, by rw [radialMap_eq hsol]; exact hb T⟩

/-- The inverse map is near to the identity, up to the circle. -/
theorem Short.inv_near (h : Short W T s) (hg : diskGenerated W T) {p : ℂ} (hp : p ∈ closure D) (hd : s < ‖radialInv W T p - cis (W 0)‖) :
    ‖radialInv W T p - p‖ ≤ 8 * T / s := by
  have key : ∀ q ∈ D, s < ‖radialInv W T q - cis (W 0)‖ → ‖radialInv W T q - q‖ ≤ 8 * T / s := fun q hq hq' => by
    have h1 := radialInv_mem hg hq
    have h2 := (h.near_id (mem_D_of_mem h1) hq'.le).2
    rwa [radialMap_radialInv hg hq, norm_sub_rev] at h2
  have hc : ContinuousWithinAt (radialInv W T) D p := (hg.1 p hp).mono subset_closure
  have : (𝓝[D] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp
  have h1 : Tendsto (fun q => ‖radialInv W T q - q‖) (𝓝[D] p) (𝓝 ‖radialInv W T p - p‖) := (hc.sub continuousWithinAt_id).norm
  have h2 : ∀ᶠ q in 𝓝[D] p, s < ‖radialInv W T q - cis (W 0)‖ := (hc.sub continuousWithinAt_const).norm.eventually (lt_mem_nhds hd)
  refine le_of_tendsto h1 ?_
  filter_upwards [h2, self_mem_nhdsWithin] with q hq hqD
  exact key q hqD hq

/-- **A disk stays a disk** (Schwarz). -/
theorem Short.ball_inv (h : Short W T s) (hg : diskGenerated W T) {p : ℂ} {r : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (hpr : ‖p‖ ≤ 1 - r) (hd : 2 * s ≤ ‖radialInv W T p - cis (W 0)‖) :
    closedBall (radialInv W T p) (r ^ 2 / 3) ⊆ radialInv W T '' closedBall p r := by
  have hpD : p ∈ D := mem_ball_zero_iff.2 (by linarith)
  set w := radialInv W T p with hw
  have hwd : w ∈ radialDomain W T := radialInv_mem hg hpD
  have hgw : radialMap W T w = p := radialMap_radialInv hg hpD
  have hwn : ‖w‖ ≤ 1 - r := by
    obtain ⟨y, hy⟩ := hwd
    have h1 := (N21_3.diskSol_solOn hy).norm_mono ⟨le_rfl, T.2⟩ ⟨T.2, le_rfl⟩ T.2
    simp only [hy.1] at h1
    rw [radialMap_eq hy] at hgw
    exact h1.trans ((congrArg norm hgw).le.trans hpr)
  have hsub : ball w r ⊆ radialDomain W T := fun ζ hζ => by
    rw [mem_ball_iff_norm] at hζ
    refine (h.near_id (mem_ball_zero_iff.2 ?_) ?_).1
    · have := norm_le_norm_add_norm_sub' ζ w
      linarith
    · have : ‖w - cis (W 0)‖ ≤ ‖ζ - w‖ + ‖ζ - cis (W 0)‖ := by
        rw [show w - cis (W 0) = -(ζ - w) + (ζ - cis (W 0)) by ring]
        exact (norm_add_le _ _).trans (by rw [norm_neg])
      linarith
  have hconf := N21_1Pair.radialMap_conformal (W := W) (T := T) (h.cont.comp continuous_real_toNNReal).continuousOn
  intro ζ hζ
  rw [mem_closedBall, dist_eq_norm] at hζ
  have hr1 : r ≤ 1 := hrs.trans h.le
  have hζb : ζ ∈ ball w r := by rw [mem_ball_iff_norm]; nlinarith
  refine ⟨radialMap W T ζ, ?_, radialInv_radialMap (hsub hζb)⟩
  have hmaps : MapsTo (radialMap W T) (ball w r) (closedBall (radialMap W T w) 2) := fun x hx => by
    have h1 : ‖radialMap W T x‖ < 1 := mem_ball_zero_iff.1 (radialMap_mem (hsub hx))
    rw [mem_closedBall, dist_eq_norm, hgw]
    refine (norm_sub_le _ _).trans ?_
    linarith [mem_ball_zero_iff.1 hpD]
  have h2 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hconf.1.mono hsub) hmaps hζb
  rw [hgw, dist_eq_norm ζ w] at h2
  rw [mem_closedBall]
  refine h2.trans ?_
  calc 2 / r * ‖ζ - w‖ ≤ 2 / r * (r ^ 2 / 3) := by gcongr
    _ ≤ r := by rw [show 2 / r * (r ^ 2 / 3) = 2 / 3 * r by field_simp]; linarith

end MoT.Num.N24_10
