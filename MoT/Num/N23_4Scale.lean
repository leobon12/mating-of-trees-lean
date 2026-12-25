import MoT.Pf.S23_P1
import MoT.Num.N23_4Pieces

/-!
# Proposition 23.4: the space-filling contour under dilations

For every `a > 0`, almost surely the contour of the field `H(· / a)` (modulo the period) is `t ↦ a η(t / a²)`. The dyadic chart
change `dyadicField` is `H ↦ H(2 ·)`, so it scales the contour by `1/2`, and its inverse by `2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace MoT.N23

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin IGBlueprint.Lib.N32_2Fin IGBlueprint.Lib.N29_11Fin
open MoT.Pf.S23_P1

/-- The contour of `H(z₀ + eᵈ ·)`; with it, the contour of `H` is centred and goes through `z₀`. -/
theorem planeContour_affine {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (z₀ : ℂ) (d : ℝ) :
    ∀ᵐ H ∂wpField (period (γ ^ 2)),
      planeContour (γ ^ 2) (H.inChart ⊤ (fun w => z₀ + (Real.exp d : ℂ) * w) (fun _ => 0)) =
        MoT.Sfc.retime (MoT.Sfc.dilate (Real.exp d : ℂ)⁻¹
            (MoT.Sfc.reroot (planeContour (γ ^ 2) H) ((planeContour (γ ^ 2) H).through z₀)))
          (fun t => Real.exp d ^ 2 * t) ∧
      (planeContour (γ ^ 2) H).centered ∧
      (planeContour (γ ^ 2) H).η ((planeContour (γ ^ 2) H).through z₀) = z₀ := by
  have hk : flowing (γ ^ 2) := MoT.Sfc.flowing_sq hγ
  set k := γ ^ 2 with hkdef
  set a : ℂ := (Real.exp d : ℂ) with ha0
  have ha : a ≠ 0 := exp_ne d
  have hr := N21_2.seed_r_pos (good hk)
  have hper : (sd k).r = period k := N29_11Fin.sd_r hk
  have key : ContourVersion k (planeContour k) := (IGBlueprint.n32_2 k hk).1
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  -- the seeds `q` and their images `w`
  obtain ⟨q, hqi, hq⟩ := N31_7Fin.exists_enum_inj
  obtain ⟨i₀, hi₀⟩ : (0 : ℂ) ∈ range q := by rw [hq]; exact N31_2Fin.zero_mem_dy
  set w : ℕ → ℂ := fun i => a * q i + z₀ with hw
  have hwi : Function.Injective w := fun i j h => hqi (mul_right_injective₀ ha (add_right_cancel h))
  have hw0 : w i₀ = z₀ := by rw [hw]; simp [hi₀]
  have hqd : Dense (range q) := by rw [hq]; exact N32_1Fin.dense_dy
  have hwd : Dense (range w) := by
    have hsur : Function.Surjective fun u => a * u + z₀ := fun y =>
      ⟨a⁻¹ * (y - z₀), show a * (a⁻¹ * (y - z₀)) + z₀ = y by rw [mul_inv_cancel_left₀ ha, sub_add_cancel]⟩
    exact DenseRange.comp hsur.denseRange hqd (by fun_prop)
  -- two families of rays over one field, from each list of seeds
  have trees : ∀ z : ℕ → ℂ, Function.Injective z → Dense (range z) → ∃ L R : PlaneField → Tree,
      WholeTrees k (plaw (sd k)) z id L R ∧
      (∀ᵐ h ∂plaw (sd k), ∀ i, ∃ j : ℤ, L h i = ((ray F (π / 2) (z i) h).addIndex j).sequence) := by
    intro z hzi hzd
    choose L _ hL hL' using fun i => exists_ray_sample hk hF (π / 2) (z i)
    choose R _ hR _ using fun i => exists_ray_sample hk hF (-π / 2) (z i)
    have fam : ∀ (θ : ℝ) (A : ℕ → PlaneField → Ray),
        (∀ i, RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) (z i) θ id (A i)) →
        planeSamples k θ (plaw (sd k)) z id fun h i => A i h := fun θ A hA => by
      have : SameField (.plane (sd k).r) k (plaw (sd k)) z (fun _ => θ) id fun h i => A i h :=
        ⟨hk, fits_plane hk, isProb_plaw (good hk), ⟨aemeasurable_id, Measure.map_id⟩, hA⟩
      rw [hper] at this
      exact this
    exact ⟨fun h i => L i h, fun h i => R i h, ⟨⟨hzd, hzi⟩, fam _ L hL, fam _ R hR⟩, ae_all_iff.2 hL'⟩
  obtain ⟨L, R, ht, hL⟩ := trees q hqi hqd
  obtain ⟨Lw, Rw, htw, hLw⟩ := trees w hwi hwd
  have hmove := (affP_law hk d z₀).quasiMeasurePreserving
  have W0 := worldStep hk hF (range w) (countable_range w)
  have W1 := worldStep hk hF (range q) (countable_range q)
  have main : ∀ᵐ h ∂plaw (sd k),
      planeContour k ((reduceField (period k) h).inChart ⊤ (fun w => z₀ + a * w) (fun _ => 0)) =
        MoT.Sfc.retime (MoT.Sfc.dilate a⁻¹ (MoT.Sfc.reroot (planeContour k (reduceField (period k) h))
          ((planeContour k (reduceField (period k) h)).through z₀))) (fun t => Real.exp d ^ 2 * t) ∧
      (planeContour k (reduceField (period k) h)).centered ∧
      (planeContour k (reduceField (period k) h)).η
        ((planeContour k (reduceField (period k) h)).through z₀) = z₀ := by
    filter_upwards [key.2 (plaw (sd k)) w id Lw Rw htw, hmove.ae (key.2 (plaw (sd k)) q id L R ht), W0, hmove.ae W1,
      hLw, hmove.ae hL,
      (ae_ball_iff (countable_range q)).2 fun u _ => ln_aff hk hF (π / 2) d z₀ u,
      (ae_ball_iff (countable_range q)).2 fun u _ => ln_aff hk hF (-π / 2) d z₀ u] with h R0 R1 W W' jw jq e1 e2
    have hz : reduceField (period k) (affP k d z₀ h) =
        (reduceField (period k) h).inChart ⊤ (fun w => z₀ + a * w) (fun _ => 0) := by
      have h1 := reduce_affP (d := d) (z₀ := z₀) hk h
      unfold affH at h1
      rw [hper] at h1
      rw [h1]
    rw [id_eq] at R0 R1
    rw [hz] at R1
    set c := planeContour k (reduceField (period k) h) with hc
    set c' := planeContour k ((reduceField (period k) h).inChart ⊤ (fun w => z₀ + a * w) (fun _ => 0)) with hc'
    set t₀ := c.through z₀ with ht₀
    set cc := MoT.Sfc.retime (MoT.Sfc.dilate a⁻¹ (MoT.Sfc.reroot c t₀)) (fun t => Real.exp d ^ 2 * t)
      with hcc
    -- the orders agree
    have horder : leftOrder k q (L (affP k d z₀ h)) = leftOrder k w (Lw h) := by
      choose J hJ using jw
      choose J' hJ' using jq
      rw [leftOrder_eq shiftStep W' hqi Subset.rfl hJ', leftOrder_eq shiftStep W hwi Subset.rfl hJ]
      funext i j
      exact propext (lt_aff W W' (d := d) (z₀ := z₀) (fun u hu => by
        obtain ⟨m, rfl⟩ := hu
        exact mem_range_self m) (mem_range_self i) (mem_range_self j)
        (e1 _ (mem_range_self j)) (e2 _ (mem_range_self j)))
    obtain ⟨⟨-, -, hcarea⟩, hcen, hu, hmark, -⟩ := R0
    obtain ⟨-, hzero', hu', hmark', -⟩ := R1
    have h0 : c.η t₀ = z₀ := by
      have h1 := hmark i₀
      rw [hw0] at h1
      have : t₀ ∈ c.η ⁻¹' {z₀} := by rw [h1]; rfl
      exact this
    have hcc_eta : ∀ t, cc.η t = a⁻¹ * (c.η (t₀ + Real.exp d ^ 2 * t) - c.η t₀) := fun t => rfl
    have h4 : Real.exp d ^ 2 = ‖a‖ ^ 2 := by
      rw [ha0, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos d).le]
    have h4p : (0 : ℝ) < Real.exp d ^ 2 := pow_pos (Real.exp_pos d) 2
    have hccarea : cc.areaTime := by
      exact areaTime_moved (l := Real.exp d ^ 2) hcarea ha h4 h0
    have hccord : cc.ordered q (leftOrder k q (L (affP k d z₀ h))) := by
      obtain ⟨hcont, T, hTd, hTi, hTr, hTv⟩ := hu.1
      refine ⟨?_, fun i => (T i - t₀) / Real.exp d ^ 2, ?_, fun i j hij => ?_, fun i j => ?_, fun i => ?_⟩
      · exact continuous_const.mul ((hcont.comp (continuous_const.add continuous_id)).sub continuous_const) |>.comp
          (continuous_const.mul continuous_id)
      · have hsur : Function.Surjective fun x : ℝ => (x - t₀) / Real.exp d ^ 2 := fun y =>
          ⟨Real.exp d ^ 2 * y + t₀,
            show (Real.exp d ^ 2 * y + t₀ - t₀) / Real.exp d ^ 2 = y by rw [add_sub_cancel_right]; field_simp⟩
        exact DenseRange.comp hsur.denseRange hTd (by fun_prop)
      · exact hTi (sub_left_injective ((div_left_inj' h4p.ne').1 hij))
      · rw [horder, hTr, div_lt_div_iff_of_pos_right h4p, sub_lt_sub_iff_right]
      · rw [hcc_eta, mul_div_cancel₀ _ h4p.ne', add_sub_cancel, hTv, h0]
        show a⁻¹ * (a * q i + z₀ - z₀) = q i
        rw [add_sub_cancel_right, inv_mul_cancel_left₀ ha]
    obtain ⟨u, hu0⟩ := (hu'.2.2 cc hccord).2 hccarea
    have hu00 : u = 0 := by
      have h1 := hmark' i₀
      rw [hi₀] at h1
      have h2 : u ∈ c'.η ⁻¹' {0} := by
        have h3 := hu0 0
        rw [zero_add, hcc_eta, mul_zero, add_zero, sub_self, mul_zero] at h3
        exact h3.symm
      rw [h1, hzero'] at h2
      exact h2
    have : c'.η = cc.η := funext fun t => by rw [hu0 t, hu00, add_zero]
    refine ⟨?_, hcen, h0⟩
    calc c' = ⟨c'.η⟩ := rfl
      _ = ⟨cc.η⟩ := by rw [this]
      _ = cc := rfl
  -- from the plane fields to the fields modulo the period
  have hlaw : plaw (sd k) = (wpField (sd k).r).map ModField.rep := N28_3.plane_background_law (good hk)
  rw [hlaw] at main
  have h2 := ae_of_ae_map (N21_2.measurable_rep hr).aemeasurable main
  have h3 : ∀ H : WPField (sd k).r, reduceField (sd k).r H.rep = H := fun H => N21_2.reduce_rep hr H
  rw [hper] at h2 h3
  filter_upwards [h2] with H hH
  rwa [h3 H] at hH

/-- **The contour of the scaled field is the scaled contour.** -/
theorem planeContour_scale {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (a : ℝ) (ha : 0 < a) :
    ∀ᵐ H ∂wpField (period (γ ^ 2)),
      planeContour (γ ^ 2) (H.inChart ⊤ (fun w => ((a⁻¹ : ℝ) : ℂ) * w) (fun _ => 0)) =
        scale a (planeContour (γ ^ 2) H) := by
  have hd : Real.exp (-Real.log a) = a⁻¹ := by rw [Real.exp_neg, Real.exp_log ha]
  have h := planeContour_affine hγ 0 (-Real.log a)
  rw [hd] at h
  filter_upwards [h] with H hH
  obtain ⟨h1, h2, h3⟩ := hH
  have h2' : (planeContour (γ ^ 2) H).through 0 = 0 := h2
  rw [h2'] at h1 h3
  have e : (fun w : ℂ => ((a⁻¹ : ℝ) : ℂ) * w) = fun w => 0 + ((a⁻¹ : ℝ) : ℂ) * w := by simp only [zero_add]
  rw [e, h1]
  refine congrArg Contour.mk (funext fun t => ?_)
  show (((a⁻¹ : ℝ) : ℂ))⁻¹ * ((planeContour (γ ^ 2) H).η (0 + a⁻¹ ^ 2 * t) - (planeContour (γ ^ 2) H).η 0) =
    (a : ℂ) * (planeContour (γ ^ 2) H).η (t / a ^ 2)
  rw [h3, sub_zero, zero_add, Complex.ofReal_inv, inv_inv, inv_pow, inv_mul_eq_div]

/-- The dyadic chart change scales the contour by `1/2`. -/
theorem planeContour_dyadicField {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (hr : (sd (γ ^ 2)).r = period (γ ^ 2)) :
    ∀ᵐ H ∂wpField (sd (γ ^ 2)).r,
      planeContour (γ ^ 2) (hr ▸ dyadicField (sd (γ ^ 2)) H) = scale (1 / 2) (planeContour (γ ^ 2) (hr ▸ H)) := by
  have main : ∀ (s : ℝ) (hs : s = period (γ ^ 2)) (b : ℝ), b = 0 → ∀ᵐ H ∂wpField s,
      planeContour (γ ^ 2) (hs ▸ H.inChart ⊤ (fun z => 2 * z) (fun _ => -b * Real.log 2)) =
        scale (1 / 2) (planeContour (γ ^ 2) (hs ▸ H)) := by
    intro s hs b hb
    subst hs hb
    filter_upwards [planeContour_scale hγ (1 / 2) (by norm_num)] with H hH
    have e1 : (fun w : ℂ => (((1 / 2 : ℝ)⁻¹ : ℝ) : ℂ) * w) = fun z => 2 * z := by
      funext w; norm_num
    have e2 : (fun _ : ℂ => -(0 : ℝ) * Real.log 2) = fun _ => 0 := by
      funext; simp
    rw [e1] at hH
    rw [e2]
    exact hH
  exact main _ hr _ rfl

end MoT.N23
