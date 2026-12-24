/-
19.N19.5: the length of a walk `B` up to a time `M` is the length `Lam` of the arc `α` which is that part of `B` seen in
the chart `f`.  In every chart of the arc the length read through `f` is the length of the walk: the chart, pushed by `f`,
is up to a map of the half plane a chart of a shore of `B`, and the rule of the length in that chart applies.
-/
import MoT.Pf.S19_N5ld

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex IGBlueprint
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace MoT.Pf.S19_N5le

open MoT MoT.Sfc MoT.Anc MoT.Pf.S19_N5la MoT.Pf.S19_N5lb MoT.Pf.S19_N5ld
open IGBlueprint.Lib.HydroBdry (T mulH mulH_pt T_pt T_image_half mem_H_ne isRegion_half' extended_comp)

local notation "I₀" => unitInterval

/-- The Cayley map of the disk onto the half plane, turned by `c`. -/
theorem turnb {G₀ : SphereMap} {W : Region} (hG₀ : Extended G₀ disc W) {c : ℂ} (hc : ‖c‖ = 1) (hc0 : c ≠ 0) :
    Extended (G₀ ∘ (T.trans (mulH c hc0))) half W ∧
      ∀ w : ℂ, w + I ≠ 0 → (G₀ ∘ (T.trans (mulH c hc0))) (pt w) = G₀ (pt (c * QuantumZipper.CA.cayley w)) := by
  have hS : ∀ w : ℂ, w + I ≠ 0 → (T.trans (mulH c hc0)) (pt w) = pt (c * QuantumZipper.CA.cayley w) := fun w hw => by
    rw [Homeomorph.trans_apply, T_pt hw, mulH_pt]
  refine ⟨extended_comp hG₀ ?_ isRegion_half' fun z hz => ?_, fun w hw => by
    rw [Function.comp_apply, hS w hw]⟩
  · have h1 : (mulH c hc0) '' disc = disc := by
      have h2 : (fun z => c * z) '' D = D := by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          simpa [D, hc] using hw
        · intro hz
          refine ⟨c⁻¹ * z, ?_, ?_⟩
          · simpa [D, hc] using hz
          · show c * (c⁻¹ * z) = z
            rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
      conv_rhs => rw [disc, ← h2]
      rw [disc, image_image, image_image]
      rfl
    rw [show (T.trans (mulH c hc0) : Sph → Sph) = (mulH c hc0) ∘ T from rfl, image_comp, T_image_half, h1]
  · obtain ⟨z', hz', he⟩ := hz
    have hzz : z' = z := OnePoint.coe_injective he
    subst hzz
    have hne := mem_H_ne hz'
    refine ⟨_, hS z' hne, ?_⟩
    have ho : IsOpen {w : ℂ | w + I ≠ 0} := isOpen_ne_fun (continuous_id.add continuous_const) continuous_const
    refine ((QuantumZipper.CA.differentiableAt_cayley hne).const_mul c).congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds hne] with w hw
    show value ((T.trans (mulH c hc0)) (pt w)) = c * QuantumZipper.CA.cayley w
    rw [hS w hw]
    rfl

theorem cayleyInv_realb {w : ℂ} (hw : ‖w‖ = 1) : ((QuantumZipper.CA.cayleyInv w).re : ℂ) = QuantumZipper.CA.cayleyInv w := by
  refine Complex.ext (by simp) ?_
  have h1 : w.re * w.re + w.im * w.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw, one_pow]
  have h2 : (QuantumZipper.CA.cayleyInv w).im = 0 := by
    unfold QuantumZipper.CA.cayleyInv
    rw [Complex.div_im, ← sub_div]
    have : (I * (1 + w)).im * (1 - w).re - (I * (1 + w)).re * (1 - w).im = 0 := by
      simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, Complex.sub_re, Complex.sub_im]
      linear_combination -h1
    rw [this, zero_div]
  rw [ofReal_im, h2]

theorem agree {γ : ℝ} {h : PlaneField} {f : SphereMap} {V : Region} (hf : Extended f half V) (hpole : pole ∉ V)
    {B α : Curve} {M : ℝ} (hM : M ∈ Ioo (0 : ℝ) 1) (hα : α.trace ⊆ closure half) (hpB : pole ∈ B.trace)
    (hne : ∃ s ∈ Icc (0 : ℝ) M, B.run s ≠ B.run 0) (hout : ∀ s ∈ Icc M 1, B.run s ∉ V)
    {Ψ σ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ) (hΨr : ∀ t, Ψ t ∈ Icc 0 M) (hσm : Monotone σ)
    (hfα : ∀ t ∈ I₀, f (α.run t) = B.run (Ψ t)) (hσΨ : ∀ t ∈ I₀, B.run (Ψ t) ∈ V → σ (Ψ t) = t)
    (hΨσ : ∀ s ∈ Icc 0 M, Ψ (σ s) = s) (hσI : ∀ s, σ s ∈ I₀)
    {ν : Measure ℝ} (hν : IsCommonLength γ h B ν)
    (hedge : ∀ j G K v, ShoreChart B j G K v → EdgeRule γ hWin K (chg γ hWin (localCoord G) h))
    (i : Side) (y r : ℝ) (F : ℂ → ℂ) (u : ℝ → ℝ) (hch : Chart α i y r F u) (x : ℝ) (hx : x ∈ Ioo (y - r) (y + r)) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      ((ν.restrict (Ioo 0 M)).map σ).restrict (u '' Ioo (x - δ) (x + δ)) =
        ((edgeLen γ (Ioo (x - δ) (x + δ))
          (chg γ (win x δ) F (chg γ hWin (localCoord f) h))).restrict (Ioo (x - δ) (x + δ))).map u := by
  have hr : 0 < r := by linarith [hx.1, hx.2]
  set J := Ioo (y - r) (y + r) with hJdef
  have hJo : IsOpen J := isOpen_Ioo
  set F'' : ℂ → ℂ := fun z => localCoord f (F z) with hF''
  have hFH : ∀ z ∈ hda y r, 0 < (F z).im := fun z hz => hch.conf.maps hz
  have hF''p : ∀ z ∈ hda y r, pt (F'' z) = f (pt (F z)) ∧ f (pt (F z)) ∈ V := fun z hz =>
    pt_coordb hf hpole (hFH z hz)
  -- the image of the chart does not meet the walk
  have hoff : ∀ z ∈ hda y r, pt (F'' z) ∉ B.trace := by
    rintro z hz ⟨s, hs, hse⟩
    have hsV : B.run s ∈ V := by rw [hse, (hF''p z hz).1]; exact (hF''p z hz).2
    rcases le_or_gt M s with hMs | hsM
    · exact hout s ⟨hMs, hs.2⟩ hsV
    · have h1 : f (α.run (σ s)) = B.run s := by rw [hfα _ (hσI s), hΨσ s ⟨hs.1, hsM.le⟩]
      have h2 : α.run (σ s) ∈ half := MoT.Pf.S19_N5rb.mem_half_of_mem hpole hf (hα ⟨_, hσI s, rfl⟩) (h1 ▸ hsV)
      have h3 : α.run (σ s) = pt (F z) :=
        hf.1.2.2.1.injOn h2 ⟨F z, hFH z hz, rfl⟩ (by rw [h1, hse, (hF''p z hz).1])
      exact hch.off z hz (h3 ▸ ⟨σ s, hσI s, rfl⟩)
  have hF''d : DifferentiableOn ℂ F'' (hda y r) :=
    (coord_diffb hf hpole).comp hch.conf.diff fun z hz => hFH z hz
  have hF''i : InjOn F'' (hda y r) := fun a ha b hb he =>
    hch.conf.inj ha hb (coord_injb hf hpole (hFH a ha) (hFH b hb) he)
  -- the component of the complement of the walk which contains the image
  set z0 : ℂ := (y : ℂ) + ((r / 2 : ℝ) : ℂ) * I with hz0
  have hz0m : z0 ∈ hda y r := up_mema (half_pos hr) (by rw [sub_self, abs_zero]; linarith)
  set W : Region := connectedComponentIn B.traceᶜ (pt (F'' z0)) with hW
  have hWc : IsComp B.traceᶜ W := ⟨_, hoff z0 hz0m, rfl⟩
  have hWm : ∀ z ∈ hda y r, pt (F'' z) ∈ W := by
    intro z hz
    refine ((convex_hda y r).isPreconnected.image (fun w => pt (F'' w))
      (OnePoint.continuous_coe.comp_continuousOn hF''d.continuousOn)).subset_connectedComponentIn
      (mem_image_of_mem _ hz0m) ?_ (mem_image_of_mem _ hz)
    rintro _ ⟨w, hw, rfl⟩
    exact hoff w hw
  have hWp : pole ∉ W := fun hp => connectedComponentIn_subset _ _ hp hpB
  have htr : B.trace = range (fun t : I₀ => B.run t) := image_eq_range _ _
  have hBc : Continuous (fun t : I₀ => B.run t) :=
    (IGBlueprint.Lib.N17_2Window.continuous_run B).comp continuous_subtype_val
  obtain ⟨G₀, hG₀⟩ : ∃ g, Extended g disc W := by
    refine IGBlueprint.Lib.SphereRiemann.exists_extended (F := B.trace) ?_ ?_ ?_ ?_ hWc
    · exact isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run B)
    · exact ⟨⟨_, ⟨0, unitInterval.zero_mem, rfl⟩⟩,
        isPreconnected_Icc.image _ (IGBlueprint.Lib.N17_2Window.continuous_run B).continuousOn⟩
    · obtain ⟨s, hs, hsn⟩ := hne
      exact ⟨_, ⟨s, ⟨hs.1, hs.2.trans hM.2.le⟩, rfl⟩, _, ⟨0, unitInterval.zero_mem, rfl⟩, hsn⟩
    · rw [htr]; exact IGBlueprint.Lib.N23_1.locallyConnected_range_interval hBc
  set Φ : ℂ → ℂ := fun z => value (Function.invFunOn G₀ disc (pt (F'' z))) with hΦ
  have hΦp : ∀ z ∈ hda y r, ‖Φ z‖ < 1 ∧ G₀ (pt (Φ z)) = pt (F'' z) := by
    intro z hz
    have hv : pt (F'' z) ∈ G₀ '' disc := by rw [hG₀.1.2.2.1.image_eq]; exact hWm z hz
    obtain ⟨w, hw, hwe⟩ := Function.invFunOn_mem hv
    have he := Function.invFunOn_eq hv
    have : Φ z = w := by simp only [hΦ]; rw [← hwe]; rfl
    rw [this]
    exact ⟨by simpa [D] using hw, by rw [hwe]; exact he⟩
  have hGd : DifferentiableOn ℂ (localCoord G₀) D := fun z hz =>
    (hG₀.1.2.2.2.2 z ⟨z, hz, rfl⟩ fun he =>
      hWp (he ▸ hG₀.1.2.2.1.mapsTo ⟨z, hz, rfl⟩)).differentiableWithinAt
  have hGi : InjOn (localCoord G₀) D := by
    intro a ha b hb he
    have hm : ∀ w ∈ D, pt (localCoord G₀ w) = G₀ (pt w) := fun w hw =>
      IGBlueprint.Lib.N14_2Fin.pt_value_eq fun h => hWp (h ▸ hG₀.1.2.2.1.mapsTo ⟨w, hw, rfl⟩)
    have h1 : G₀ (pt a) = G₀ (pt b) := by rw [← hm a ha, ← hm b hb, he]
    exact OnePoint.coe_injective (hG₀.1.2.2.1.injOn ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ h1)
  have hΦd : DifferentiableOn ℂ Φ (hda y r) := by
    refine invholob isOpen_ball hGd hGi (isOpen_hda y r) hF''d fun z hz => ?_
    refine ⟨by simpa [D] using (hΦp z hz).1, ?_⟩
    show value (G₀ (pt (Φ z))) = F'' z
    rw [(hΦp z hz).2]
    rfl
  -- the walk seen along the diameter
  set τ : ℝ → ℝ := fun t => Ψ (u t) with hτ
  have huI : ∀ t ∈ J, u t ∈ I₀ := fun t ht => Ioo_subset_Icc_self (hch.maps ht)
  have hτI : ∀ t, τ t ∈ I₀ := fun t => ⟨(hΨr _).1, (hΨr _).2.trans hM.2.le⟩
  have hbd : ∀ t ∈ J, B.run (τ t) ∈ V ∧ Tendsto (fun z => G₀ (pt (Φ z))) (𝓝[hda y r] (t : ℂ)) (𝓝 (B.run (τ t))) := by
    intro t ht
    obtain ⟨w, hw, hwe, hwl⟩ := hch.bdry t ht
    have h1 : f (pt w) = B.run (τ t) := by rw [hwe]; exact hfα _ (huI t ht)
    have hwV : f (pt w) ∈ V := hf.1.2.2.1.mapsTo ⟨w, hw, rfl⟩
    refine ⟨h1 ▸ hwV, ?_⟩
    have h2 : Tendsto (fun z => f (pt (F z))) (𝓝[hda y r] (t : ℂ)) (𝓝 (f (pt w))) := by
      refine (hf.2 (pt w) (subset_closure ⟨w, hw, rfl⟩)).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨(OnePoint.continuous_coe.tendsto w).comp hwl, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact subset_closure ⟨F z, hFH z hz, rfl⟩
    rw [h1] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [(hΦp z hz).2, (hF''p z hz).1]
  have hστ : ∀ t ∈ J, σ (τ t) = u t := fun t ht => hσΨ _ (huI t ht) (hbd t ht).1
  have hτm : i.select (StrictMonoOn τ J) (StrictAntiOn τ J) := by
    have hum := hch.mono
    cases i
    · have hum : StrictMonoOn u J := by simpa [Side.select] using hum
      have : StrictMonoOn τ J := by
        intro a ha b hb hab
        have h1 := hum ha hb hab
        refine lt_of_le_of_ne (hΨm h1.le) fun he => h1.ne ?_
        rw [← hστ a ha, ← hστ b hb, he]
      simpa [Side.select] using this
    · have hum : StrictAntiOn u J := by simpa [Side.select] using hum
      have : StrictAntiOn τ J := by
        intro a ha b hb hab
        have h1 := hum ha hb hab
        refine lt_of_le_of_ne (hΨm h1.le) fun he => h1.ne ?_
        rw [← hστ a ha, ← hστ b hb, he]
      simpa [Side.select] using this
  have hτM : ∀ t ∈ J, τ t ∈ Ioo 0 M := by
    intro t ht
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hJo t ht
    have hm : ∀ s : ℝ, |s - t| < ε → s ∈ J := fun s hs => hb (by rwa [Metric.mem_ball, Real.dist_eq])
    have ha : t - ε / 2 ∈ J := hm _ (by rw [abs_lt]; constructor <;> linarith)
    have hc : t + ε / 2 ∈ J := hm _ (by rw [abs_lt]; constructor <;> linarith)
    have r1 : τ (t - ε / 2) ∈ Icc 0 M := hΨr _
    have r2 : τ (t + ε / 2) ∈ Icc 0 M := hΨr _
    cases i
    · have h' : StrictMonoOn τ J := by simpa [Side.select] using hτm
      have a1 := h' ha ht (by linarith)
      have a2 := h' ht hc (by linarith)
      exact ⟨r1.1.trans_lt a1, a2.trans_le r2.2⟩
    · have h' : StrictAntiOn τ J := by simpa [Side.select] using hτm
      have a1 := h' ha ht (by linarith)
      have a2 := h' ht hc (by linarith)
      exact ⟨r2.1.trans_lt a2, a1.trans_le r1.2⟩
  have hlim : ∀ t ∈ J, ∃ θ : ℂ, ‖θ‖ = 1 ∧ Tendsto Φ (𝓝[hda y r] (t : ℂ)) (𝓝 θ) ∧ G₀ (pt θ) = B.run (τ t) :=
    fun t ht => bdry_lima hG₀ hΦd.continuousOn (fun z hz => (hΦp z hz).1) ht
      (fun hp => connectedComponentIn_subset _ _ hp ⟨_, hτI t, rfl⟩) (hbd t ht).2
  choose! θ hθ1 hθ2 hθ3 using hlim
  -- turn the disk so that the arc near `x` is sent to a segment of the line
  set c : ℂ := -θ x with hc
  have hc1 : ‖c‖ = 1 := by rw [hc, norm_neg, hθ1 x hx]
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc1]; exact one_ne_zero)
  obtain ⟨ε, hε, Hε⟩ := Metric.tendsto_nhdsWithin_nhds.1 (hθ2 x hx) 1 one_pos
  obtain ⟨δ1, hδ1, H1⟩ := small_sub hx
  refine ⟨min ε δ1, lt_min hε hδ1, fun δ hδ hlt => ?_⟩
  have hδε : δ < ε := hlt.trans_le (min_le_left _ _)
  set J' := Ioo (x - δ) (x + δ) with hJ'
  have hJJ : J' ⊆ J := H1 δ (hlt.trans_le (min_le_right _ _))
  have hxy : y - r ≤ x - δ ∧ x + δ ≤ y + r := (Ioo_subset_Ioo_iff (by linarith)).1 hJJ
  have hsub : hda x δ ⊆ hda y r := by
    rintro z ⟨hz, hzi⟩
    refine ⟨?_, hzi⟩
    rw [mem_ball] at hz ⊢
    have h1 : dist (x : ℂ) (y : ℂ) ≤ r - δ := by
      rw [dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hxy.1, hxy.2]
    linarith [dist_triangle z (x : ℂ) (y : ℂ)]
  have hmono : ∀ t : ℝ, 𝓝[hda x δ] (t : ℂ) ≤ 𝓝[hda y r] (t : ℂ) := fun t => nhdsWithin_mono _ hsub
  have hθc : ∀ t ∈ J', θ t ≠ c := by
    intro t ht he
    have := neBot_hda (x := x) (r := δ) ht
    have htx : ‖(t : ℂ) - x‖ < δ := by
      rw [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    have h1 : ∀ᶠ z in 𝓝[hda x δ] (t : ℂ), ‖Φ z - θ x‖ ≤ 1 := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have h2 : dist z (x : ℂ) < ε := (mem_ball.1 hz.1).trans hδε
      rw [← dist_eq_norm]
      exact (Hε (hsub hz) h2).le
    have h3 := le_of_tendsto ((((hθ2 t (hJJ ht)).mono_left (hmono t)).sub_const (θ x)).norm) h1
    rw [he, hc] at h3
    have h4 : -θ x - θ x = -(2 * θ x) := by ring
    rw [h4, norm_neg, norm_mul, hθ1 x hx] at h3
    norm_num at h3
  have hΦ1 : ∀ z ∈ hda x δ, c⁻¹ * Φ z ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff, norm_mul, norm_inv, hc1, inv_one, one_mul]
    exact (hΦp z (hsub hz)).1
  have hne1 : ∀ w : ℂ, w ∈ ball (0 : ℂ) 1 → 1 - w ≠ 0 := fun w hw h0 => by
    rw [mem_ball_zero_iff, ← sub_eq_zero.1 h0, norm_one] at hw
    exact lt_irrefl _ hw
  set ψ : ℂ → ℂ := fun z => QuantumZipper.CA.cayleyInv (c⁻¹ * Φ z) with hψ
  set g : ℝ → ℝ := fun t => (QuantumZipper.CA.cayleyInv (c⁻¹ * θ t)).re with hg
  have hθ' : ∀ t ∈ J', ‖c⁻¹ * θ t‖ = 1 ∧ 1 - c⁻¹ * θ t ≠ 0 := by
    intro t ht
    refine ⟨by rw [norm_mul, norm_inv, hc1, inv_one, one_mul, hθ1 t (hJJ ht)], fun h0 => hθc t ht ?_⟩
    have h1 := sub_eq_zero.1 h0
    calc θ t = c * (c⁻¹ * θ t) := by rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
      _ = c := by rw [← h1, mul_one]
  have hψd : DifferentiableOn ℂ ψ (hda x δ) := by
    have h1 : DifferentiableOn ℂ (fun z => c⁻¹ * Φ z) (hda x δ) := (hΦd.mono hsub).const_mul _
    exact ((h1.const_add 1).const_mul I).div (h1.const_sub 1) fun z hz => hne1 _ (hΦ1 z hz)
  have hψH : ∀ z ∈ hda x δ, 0 < (ψ z).im := fun z hz => QuantumZipper.CA.cayleyInv_mem_H (hΦ1 z hz)
  have hψl : ∀ t ∈ J', Tendsto ψ (𝓝[hda x δ] (t : ℂ)) (𝓝 (g t : ℂ)) := by
    intro t ht
    have h1 : Tendsto (fun z => c⁻¹ * Φ z) (𝓝[hda x δ] (t : ℂ)) (𝓝 (c⁻¹ * θ t)) :=
      ((hθ2 t (hJJ ht)).mono_left (hmono t)).const_mul _
    have h2 := ((h1.const_add 1).const_mul I).div (h1.const_sub 1) (hθ' t ht).2
    have e : ((g t : ℝ) : ℂ) = QuantumZipper.CA.cayleyInv (c⁻¹ * θ t) := cayleyInv_realb (hθ' t ht).1
    rw [e]
    exact h2
  obtain ⟨hgm, hgc⟩ := refl_monoa hψd hψH hψl
  -- the chart of the shore of the walk
  set G : SphereMap := G₀ ∘ (T.trans (mulH c hc0)) with hG
  obtain ⟨hGe, hGv⟩ := turnb hG₀ hc1 hc0
  have hGψ : ∀ z ∈ hda x δ, G (pt (ψ z)) = pt (F'' z) := by
    intro z hz
    have h1 : ψ z + I ≠ 0 := mem_H_ne (QuantumZipper.CA.cayleyInv_mem_H (hΦ1 z hz))
    rw [hG, hGv _ h1]
    have h2 : c⁻¹ * Φ z ≠ 1 := fun h => hne1 _ (hΦ1 z hz) (sub_eq_zero.2 h.symm)
    simp only [hψ]
    rw [QuantumZipper.CA.cayley_cayleyInv h2, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul, (hΦp z (hsub hz)).2]
  have hGg : ∀ t ∈ J', G (realPt (g t)) = B.run (τ t) := by
    intro t ht
    have e : ((g t : ℝ) : ℂ) = QuantumZipper.CA.cayleyInv (c⁻¹ * θ t) := cayleyInv_realb (hθ' t ht).1
    have h1 : ((g t : ℝ) : ℂ) + I ≠ 0 := QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simp)
    show G (pt (g t : ℂ)) = _
    rw [hG, hGv _ h1, e]
    have h2 : c⁻¹ * θ t ≠ 1 := fun h => (hθ' t ht).2 (sub_eq_zero.2 h.symm)
    rw [QuantumZipper.CA.cayley_cayleyInv h2, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
    exact hθ3 t (hJJ ht)
  set K : Set ℝ := g '' J' with hK
  set gi : ℝ → ℝ := Function.invFunOn g J' with hgi
  have hgil : ∀ t ∈ J', gi (g t) = t := fun t ht => hgm.injOn.leftInvOn_invFunOn ht
  set v : ℝ → ℝ := fun s => τ (gi s) with hv
  have hvg : ∀ t ∈ J', v (g t) = τ t := fun t ht => by simp only [hv, hgil t ht]
  have hKo : IsOpen K := isOpen_imageb (u := g) Side.left isOpen_Ioo hgc (by simpa [Side.select] using hgm)
  have hgic : ContinuousOn gi K := invcontb isOpen_Ioo hgm hgc hgil
  have hgimaps : MapsTo gi K J' := by
    rintro _ ⟨t, ht, rfl⟩
    rw [hgil t ht]; exact ht
  have hτc : ContinuousOn τ J := hΨc.comp_continuousOn hch.cont
  have hgim : StrictMonoOn gi K := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [hgil a ha, hgil b hb]
    exact (hgm.lt_iff_lt ha hb).1 hab
  have hsc : ShoreChart B i G K v := by
    refine ⟨⟨W, hWc, hGe⟩, hKo, ?_, ?_, ?_, ?_, ?_⟩
    · exact (isPreconnected_Ioo.image g hgc).ordConnected
    · exact hτc.comp hgic fun s hs => hJJ (hgimaps hs)
    · have hm := side_monob i hτm hJJ
      cases i
      · have hm : StrictMonoOn τ J' := by simpa [Side.select] using hm
        simpa [Side.select, Function.comp_def, hv] using hm.comp hgim hgimaps
      · have hm : StrictAntiOn τ J' := by simpa [Side.select] using hm
        simpa [Side.select, Function.comp_def, hv] using hm.comp_strictMonoOn hgim hgimaps
    · intro s hs
      have h1 := hτM _ (hJJ (hgimaps hs))
      exact ⟨h1.1, h1.2.trans hM.2⟩
    · rintro _ ⟨t, ht, rfl⟩
      rw [hGg t ht, hvg t ht]
  -- the rule of the length in this chart
  set hG' : HField := chg γ hWin (localCoord G) h with hhG
  have hGpole : ∀ z : ℂ, 0 < z.im → G (pt z) ∈ W := fun z hz => hGe.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  have hψconf : Conf ψ (win x δ) hWin := by
    refine ⟨hψd, fun a ha b hb he => ?_, fun z hz => hψH z hz⟩
    have h1 : pt (F'' a) = pt (F'' b) := by rw [← hGψ a ha, ← hGψ b hb, he]
    exact hF''i (hsub ha) (hsub hb) (OnePoint.coe_injective h1)
  have hEC : EdgeChart ψ (win x δ) hWin J' K g := by
    refine ⟨hψconf, ⟨isOpen_Ioo, fun t ht => ?_⟩, fun t ht => ⟨mem_image_of_mem _ ht, hψl t ht⟩⟩
    have hρ : 0 < δ - |t - x| := by
      have : |t - x| < δ := by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
      linarith
    refine ⟨δ - |t - x|, hρ, ?_⟩
    show hda x δ ∩ ball (t : ℂ) (δ - |t - x|) = _
    refine Set.Subset.antisymm (fun z hz => ⟨hz.2, hz.1.2⟩) fun z hz => ⟨⟨?_, hz.2⟩, hz.1⟩
    have h1 : dist (t : ℂ) (x : ℂ) = |t - x| := by
      rw [dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h2 := mem_ball.1 hz.1
    rw [mem_ball]
    linarith [dist_triangle z (t : ℂ) (x : ℂ)]
  have hrule := (hedge i G K v hsc (fun _ => 0) continuousOn_const (win x δ) ψ J' g hEC).2.2
  rw [MoT.Anc.regular_zero, add_zero] at hrule
  have hrule' : ∀ A ⊆ J', MeasurableSet A → edgeLen γ J' (chg γ (win x δ) ψ hG') A = qLenOn γ K hG' (g '' A) := by
    intro A hA hAm
    rw [hrule A hA hAm, ← MoT.Anc.edgeLen_half]
    simp [hhG]
  have hGW : pole ∉ W := hWp
  have hfield : chg γ (win x δ) F (chg γ hWin (localCoord f) h) = chg γ (win x δ) ψ hG' := by
    have c1 : Conf F (win x δ) hWin := ⟨hch.conf.diff.mono hsub, hch.conf.inj.mono hsub,
      hch.conf.maps.mono_left hsub⟩
    rw [hhG, MoT.chg_comp γ (coord_confb hf hpole) c1, MoT.chg_comp γ (coord_confb hGe hGW) hψconf]
    refine chg_eqb γ _ h fun z hz => ?_
    show F'' z = value (G (pt (ψ z)))
    rw [hGψ z hz]
    rfl
  rw [hfield]
  -- the two images of one measure
  set νK : Measure ℝ := qLenOn γ K hG' with hνK
  have hsh := (hν i).2 G K v hsc
  rw [← hhG, ← hνK] at hsh
  have hvK : v '' K = τ '' J' := by
    rw [hK, image_image]
    exact image_congr hvg
  have huJ : σ '' (τ '' J') = u '' J' := by
    rw [image_image]
    exact image_congr fun t ht => hστ t (hJJ ht)
  have hou : IsOpen (u '' J') := isOpen_imageb i isOpen_Ioo (hch.cont.mono hJJ) (side_monob i hch.mono hJJ)
  have hpre : σ ⁻¹' (u '' J') ∩ Ioo 0 M = τ '' J' := by
    ext s
    constructor
    · rintro ⟨⟨t, ht, hts⟩, hs⟩
      refine ⟨t, ht, ?_⟩
      show Ψ (u t) = s
      rw [hts, hΨσ s (Ioo_subset_Icc_self hs)]
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht, (hστ t (hJJ ht)).symm⟩, hτM t (hJJ ht)⟩
  have hvae : AEMeasurable v (νK.restrict K) :=
    (hτc.comp hgic fun s hs => hJJ (hgimaps hs)).aemeasurable hKo.measurableSet
  have hgiae : AEMeasurable gi (νK.restrict K) := hgic.aemeasurable hKo.measurableSet
  have hedgeq : (edgeLen γ J' (chg γ (win x δ) ψ hG')).restrict J' = (νK.restrict K).map gi := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.restrict_apply hA, Measure.map_apply_of_aemeasurable hgiae hA,
      hrule' _ inter_subset_right (hA.inter measurableSet_Ioo), Measure.restrict_apply₀' hKo.measurableSet.nullMeasurableSet]
    congr 1
    ext s
    constructor
    · rintro ⟨t, ⟨htA, ht⟩, rfl⟩
      exact ⟨by rw [mem_preimage, hgil t ht]; exact htA, mem_image_of_mem _ ht⟩
    · rintro ⟨hs, t, ht, rfl⟩
      rw [mem_preimage, hgil t ht] at hs
      exact ⟨t, ⟨hs, ht⟩, rfl⟩
  have huae : AEMeasurable u ((νK.restrict K).map gi) := by
    rw [← hedgeq]
    exact (hch.cont.mono hJJ).aemeasurable measurableSet_Ioo
  rw [hedgeq, Measure.restrict_map hσm.measurable hou.measurableSet,
    Measure.restrict_restrict (hσm.measurable hou.measurableSet), hpre, ← hvK, hsh,
    AEMeasurable.map_map_of_aemeasurable hσm.measurable.aemeasurable hvae,
    AEMeasurable.map_map_of_aemeasurable huae hgiae]
  refine Measure.map_congr (ae_restrict_of_forall_mem hKo.measurableSet fun s hs => ?_)
  obtain ⟨t, ht, rfl⟩ := hs
  show σ (v (g t)) = u (gi (g t))
  rw [hvg t ht, hgil t ht, hστ t (hJJ ht)]

/-- **The length of the walk up to the time `M` is the length of the arc read in the chart.** -/
theorem keyb (γ : ℝ) (h : PlaneField) (f : SphereMap) (V : Region) (hf : Extended f half V) (hpole : pole ∉ V)
    (B α : Curve) (M : ℝ) (hM : M ∈ Ioo (0 : ℝ) 1) (hα : α.trace ⊆ closure half) (hmap : α.map f = B.part 0 M)
    (hpB : pole ∈ B.trace) (hne : ∃ s ∈ Icc (0 : ℝ) M, B.run s ≠ B.run 0) (hout : ∀ s ∈ Icc M 1, B.run s ∉ V)
    (ν : Measure ℝ) (hν : IsCommonLength γ h B ν) (hatom : ∀ s, ν {s} = 0)
    (hbad : ν {s | s ∈ Ioo 0 M ∧ B.run s ∉ V} = 0)
    (hedge : ∀ j G K v, ShoreChart B j G K v → EdgeRule γ hWin K (chg γ hWin (localCoord G) h)) :
    ν (Icc 0 M) = Lam γ (chg γ hWin (localCoord f) h) α := by
  obtain ⟨Ψ, σ, hΨc, hΨm, hΨr, hσm, hσs, hσm1, hfα, hσΨ, hΨσ, hσc, hσI⟩ :=
    MoT.Pf.S19_N5lc.reparc f V hf hpole B α M hM hα hmap hne
  have hLL : LocalLen γ (chg γ hWin (localCoord f) h) α ((ν.restrict (Ioo 0 M)).map σ) := by
    intro i
    refine ⟨?_, fun y r F u hch x hx =>
      agree hf hpole hM hα hpB hne hout hΨc hΨm hΨr hσm hfα hσΨ hΨσ hσI hν hedge i y r F u hch x hx⟩
    have ho := (isOpen_seenCb α i).measurableSet
    rw [Measure.map_apply hσm.measurable ho.compl, Measure.restrict_apply (hσm.measurable ho.compl)]
    refine measure_mono_null (t := (seen B i)ᶜ ∪ {s | s ∈ Ioo 0 M ∧ B.run s ∉ V}) ?_
      (measure_union_null (hν i).1 hbad)
    rintro s ⟨hs, hsM⟩
    by_cases h1 : s ∈ seen B i
    · refine Or.inr ⟨hsM, fun hV => hs ?_⟩
      exact seen_arcb hf hpole hM hα hΨr hσs hσm1 hfα hΨσ hσc i hsM hV h1
    · exact Or.inl h1
  rw [lam_eqb hLL, Measure.map_apply hσm.measurable MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  exact (measure_congr (Ioo_ae_eq_Icc' (hatom 0) (hatom M))).symm

end MoT.Pf.S19_N5le
