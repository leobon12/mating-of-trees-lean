import MoT.S25LK
import InteractingSLE.Spec.Sec2.T2426Cert
import InteractingSLE.Foundations.Complex.Kernel
import Mathlib.Analysis.Complex.Schwarz

/-!
# 25.3: the ancestor-free set and the domains `U_t`, in one sample

The flats of `U_t` are the closed gaps of the ancestor-free set `F` (`MoT.S25LK.ae_sample`). From this: `t ∈ F` implies `η(t) ∈ ∂U_t`
(`boundary_of_mem`), and `t ∈ F` if and only if the conformal radius of `U` at the root is not constant near `t` (`mem_iff_radius`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N25_3

open MoT.Sfc MoT.Lev MoT.Sk25 MoT.Sec25Comp MoT.S25LK MoT.Sec25Fl8
open InteractingSLE (IsConformalRadius)

/-! ## Conformal radii -/

/-- **Strict domain monotonicity**: nested domains with the same conformal radius at one point are equal. -/
theorem radius_strict {U V : Set ℂ} {z : ℂ} {r : ℝ} (hUV : U ⊆ V) (hU : IsConformalRadius U z r) (hV : IsConformalRadius V z r) : U = V := by
  obtain ⟨φ, hφ, hφb, hφ0, hφr⟩ := hU
  obtain ⟨ψ, hψ, hψb, hψ0, hψr⟩ := hV
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hB : IsOpen (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball
  set e := QuantumZipper.CA.univalentOPH hB hψ hψb.injOn with he
  have hed : DifferentiableOn ℂ e.symm V := by
    rw [← hψb.image_eq]; exact QuantumZipper.CA.differentiableOn_univalentOPH_symm hB hψ hψb.injOn
  have hes : ∀ w ∈ Metric.ball (0 : ℂ) 1, e.symm (ψ w) = w := fun w hw => QuantumZipper.CA.univalentOPH_symm_apply_apply hB hψ hψb.injOn hw
  have hsv : ∀ v ∈ V, e.symm v ∈ Metric.ball (0 : ℂ) 1 ∧ ψ (e.symm v) = v := fun v hv => by
    obtain ⟨w, hw, rfl⟩ := hψb.surjOn hv
    rw [hes w hw]; exact ⟨hw, rfl⟩
  set g : ℂ → ℂ := fun w => e.symm (φ w) with hg
  have hφV : MapsTo φ (Metric.ball 0 1) V := fun w hw => hUV (hφb.mapsTo hw)
  have hgd : DifferentiableOn ℂ g (Metric.ball 0 1) := hed.comp hφ hφV
  have hgm : MapsTo g (Metric.ball 0 1) (Metric.ball 0 1) := fun w hw => (hsv _ (hφV hw)).1
  have hg0 : g 0 = 0 := by rw [hg]; simp only; rw [hφ0, ← hψ0]; exact hes 0 h0
  have hφg : ∀ w ∈ Metric.ball (0 : ℂ) 1, φ w = ψ (g w) := fun w hw => (hsv _ (hφV hw)).2.symm
  have hr : deriv ψ 0 ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn hB hψ hψb.injOn h0
  have hd : deriv φ 0 = deriv ψ 0 * deriv g 0 := by
    have h1 : φ =ᶠ[𝓝 0] ψ ∘ g := (hB.mem_nhds h0 |> eventually_of_mem) fun w hw => hφg w hw
    rw [h1.deriv_eq, deriv_comp (0 : ℂ) (by rw [hg0]; exact (hψ.differentiableAt (hB.mem_nhds h0))) (hgd.differentiableAt (hB.mem_nhds h0)), hg0]
  have hn : ‖deriv g 0‖ = 1 := by
    have h1 : ‖deriv ψ 0‖ * ‖deriv g 0‖ = ‖deriv ψ 0‖ * 1 := by rw [← norm_mul, ← hd, hφr, hψr, mul_one]
    exact mul_left_cancel₀ (norm_ne_zero_iff.2 hr) h1
  have hrot := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div (f := g) (c := 0) (R₁ := 1) (R₂ := 1) (z₀ := 0) hgd
    (fun w hw => by rw [hg0]; exact Metric.ball_subset_closedBall (hgm hw)) h0 (by rw [dslope_same, hn, div_one])
  simp only [hg0, dslope_same, sub_zero, zero_add, smul_eq_mul] at hrot
  refine hUV.antisymm fun v hv => ?_
  obtain ⟨w, hw, rfl⟩ := hψb.surjOn hv
  have hg1 : deriv g 0 ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)
  have hw' : w / deriv g 0 ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, hn, div_one]; exact mem_ball_zero_iff.1 hw
  have h2 : g (w / deriv g 0) = w := by rw [hrot hw']; field_simp
  rw [← h2, ← hφg _ hw']
  exact hφb.mapsTo hw'

/-! ## One sample -/

variable {γ : ℝ} {h : PlaneField} {c : Contour} {a : ℝ} {Z : ℝ → ℝ × ℝ}

theorem isOpen_rootComp (hc : ContourFacts c) (t : ℝ) : IsOpen (rootComp c a t) := (isClosed_future hc _).isOpen_compl.connectedComponentIn

/-- **`U_t` is simply connected and is not the plane.** -/
theorem rootComp_simply (hc : ContourFacts c) (hcont : Continuous c.η) (hinf : Tendsto (pt ∘ c.η) atTop (𝓝 pole)) (h1 : c.η ⁻¹' {c.η a} = {a}) {t : ℝ}
    (ht : 0 < t) : IsSimplyConnected (rootComp c a t) := by
  set V : Set ℂ := (future c (a + t))ᶜ with hV
  have hVo : IsOpen V := (isClosed_future hc _).isOpen_compl
  have hx : c.η a ∈ V := root_mem h1 ht
  have hE : IsPreconnected (future c (a + t)) := isPreconnected_Ici.image _ hcont.continuousOn
  set F : Set Sph := insert pole (pt '' future c (a + t)) with hF
  have hFV : Fᶜ = pt '' V := by
    ext w
    induction w using OnePoint.rec with
    | infty =>
      refine iff_of_false (fun h => h (mem_insert _ _)) ?_
      rintro ⟨z, -, hz⟩
      exact OnePoint.coe_ne_infty z hz
    | coe z =>
      have hmem : ∀ s : Set ℂ, ((z : OnePoint ℂ) ∈ pt '' s ↔ z ∈ s) := fun s => OnePoint.coe_injective.mem_set_image
      rw [hmem, hF, mem_compl_iff, mem_insert_iff, hmem, hV, mem_compl_iff]
      exact ⟨fun h h' => h (Or.inr h'), fun h h' => h'.elim (OnePoint.coe_ne_infty z) h⟩
  have hFcl : IsClosed F := by
    have : IsOpen Fᶜ := by rw [hFV]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hVo
    exact isOpen_compl_iff.1 this
  have hFc : IsConnected F := by
    refine ⟨⟨pole, mem_insert _ _⟩, ?_⟩
    refine (hE.image _ OnePoint.continuous_coe.continuousOn).subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
    exact mem_closure_of_tendsto hinf ((eventually_ge_atTop (a + t)).mono fun u hu => mem_image_of_mem _ ⟨u, hu, rfl⟩)
  have hxF : pt (c.η a) ∈ Fᶜ := hFV ▸ mem_image_of_mem _ hx
  obtain ⟨-, hWc, hWs⟩ := IGBlueprint.Lib.SphereTopology.isSimplyConnected_preimage_pt hFcl hFc (mem_insert _ _)
    (U := connectedComponentIn Fᶜ (pt (c.η a))) ⟨_, hxF, rfl⟩
  have hWU : pt ⁻¹' connectedComponentIn Fᶜ (pt (c.η a)) = connectedComponentIn V (c.η a) := by
    refine Subset.antisymm (hWc.isPreconnected.subset_connectedComponentIn (mem_connectedComponentIn hxF) fun z hz => ?_) ?_
    · have := connectedComponentIn_subset _ _ hz
      rw [hFV] at this
      exact OnePoint.coe_injective.mem_set_image.1 this
    · rw [← image_subset_iff]
      refine (isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_connectedComponentIn hx)) ?_
      rw [hFV]; exact image_mono (connectedComponentIn_subset _ _)
  rw [hWU] at hWs
  exact hWs

/-- `U_t` has a conformal radius at the root. -/
theorem rootComp_radius (hc : ContourFacts c) (hcont : Continuous c.η) (hinf : Tendsto (pt ∘ c.η) atTop (𝓝 pole)) (h1 : c.η ⁻¹' {c.η a} = {a}) {t : ℝ}
    (ht : 0 < t) : ∃ r, IsConformalRadius (rootComp c a t) (c.η a) r := by
  have hm : c.η a ∈ rootComp c a t := mem_connectedComponentIn (root_mem h1 ht)
  have hne : rootComp c a t ≠ univ := fun h2 => by
    have h3 : c.η (a + t) ∈ rootComp c a t := h2 ▸ mem_univ _
    exact connectedComponentIn_subset _ _ h3 ⟨a + t, self_mem_Ici, rfl⟩
  obtain ⟨f, hf, hf0, -⟩ := InteractingSLE.exists_isConformalBijection_ball_onto (isOpen_rootComp hc t)
    (isConnected_connectedComponentIn_iff.2 (root_mem h1 ht)) (rootComp_simply hc hcont hinf h1 ht) hne hm
  exact ⟨_, f, hf.1, hf.2, hf0, rfl⟩

/-- During a gap `U` stays, and the two ends of the gap are visits of one point. -/
theorem gap_facts (S : Sample γ h c a Z (ancFree (incrZ Z a))) {l r : ℝ≥0} (hg : IsGap (ancFree (incrZ Z a)) l r) :
    0 < l ∧ (∀ s ∈ Icc (l : ℝ) r, rootComp c a s = rootComp c a r) ∧ c.η (a + l) = c.η (a + r) := by
  have hl : 0 < l := pos_iff_ne_zero.2 fun h => S.noGap r (h ▸ hg)
  have hR : RGap (ancFree (incrZ Z a)) l r := ⟨l, r, rfl, rfl, hg⟩
  have hsub : Icc (l : ℝ) r ⊆ Ioi 0 := fun u hu => (NNReal.coe_pos.2 hl).trans_le hu.1
  have hF := (plane_flats S (Icc (l : ℝ) r)).2 ⟨l, r, hR, hsub, rfl⟩
  have hlr : (l : ℝ) ≤ r := NNReal.coe_le_coe.2 hg.lt.le
  refine ⟨hl, fun s hs => hF.const s hs r ⟨hlr, le_rfl⟩, ?_⟩
  obtain ⟨D, p, F, o, e, β, hb, V, hV, e1, e2⟩ := (S.gaps l r).1 hg
  have hB := (S.beads D p F o e β hb).2 V hV
  obtain ⟨k1, k2⟩ := S25FL10.fill_inside hb hV hB.lt
  have h2 := hb.lift l ⟨by rw [e1]; exact k1, by rw [e1]; exact hB.lt.le.trans k2⟩
  have h3 := hb.lift r ⟨by rw [e2]; exact k1.trans hB.lt.le, by rw [e2]; exact k2⟩
  rw [e1, hB.ends, ← e2, h3] at h2
  rw [e1]; exact (OnePoint.coe_injective h2).symm

/-- No time of `F` is strictly between two times at which `U` has one value. -/
theorem no_time (S : Sample γ h c a Z (ancFree (incrZ Z a))) {s t : ℝ≥0} (hs : 0 < s) (he : rootComp c a s = rootComp c a t) : ∀ w ∈ Ioo s t, w ∉ ancFree (incrZ Z a) := by
  intro w hw hwA
  obtain ⟨g, hg, hgood⟩ := mem_closure_iff.1 (S.dense hwA) _ isOpen_Ioo hw
  obtain ⟨v, hv⟩ := weakAnc_of_const S.cont S.facts S.past S.once (NNReal.coe_pos.2 hs) he (g := g) (NNReal.coe_lt_coe.2 hg.1) (NNReal.coe_lt_coe.2 hg.2)
  exact S.good g hgood v hv

/-- `t ∈ F`, no gap of `F` ends at `t`: then `η(t) ∈ ∂U_t`. -/
theorem boundary_of_good (S : Sample γ h c a Z (ancFree (incrZ Z a))) {t : ℝ≥0} (ht : 0 < t) (htA : t ∈ ancFree (incrZ Z a)) (hng : ∀ l, ¬ IsGap (ancFree (incrZ Z a)) l t) :
    c.η (a + t) ∈ frontier (rootComp c a t) := by
  have hout : c.η (a + t) ∉ rootComp c a t := fun h2 => connectedComponentIn_subset _ _ h2 ⟨a + t, self_mem_Ici, rfl⟩
  rw [(isOpen_rootComp S.facts t).frontier_eq]
  refine ⟨by_contra fun hcl => ?_, hout⟩
  -- the curve avoids `U_t` on a short interval before `t`
  have hcont : Continuous fun u : ℝ≥0 => c.η (a + u) := S.cont.comp (continuous_const.add NNReal.continuous_coe)
  have hN : {u : ℝ≥0 | c.η (a + u) ∉ closure (rootComp c a t)} ∈ 𝓝 t := (isClosed_closure.isOpen_compl.preimage hcont).mem_nhds hcl
  obtain ⟨s', hs', hsub⟩ := exists_Ioc_subset_of_mem_nhds hN ⟨0, ht⟩
  obtain ⟨s, hs1, hst⟩ := exists_between hs'
  have hs0 : 0 < s := zero_le.trans_lt hs1
  have hm := mem_connectedComponentIn (root_mem S.once (a := a) (NNReal.coe_pos.2 ht))
  have he : rootComp c a s = rootComp c a t := by
    refine (rootComp_mono c a (NNReal.coe_le_coe.2 hst.le)).antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn hm fun z hz => ?_)
    rintro ⟨v, hv, rfl⟩
    have hv : a + s ≤ v := hv
    rcases le_or_gt (a + t) v with h2 | h2
    · exact connectedComponentIn_subset _ _ hz ⟨v, h2, rfl⟩
    · have h3 : (s : ℝ) ≤ v - a := by linarith
      obtain ⟨u, hu⟩ : ∃ u : ℝ≥0, (u : ℝ) = v - a := ⟨⟨v - a, s.2.trans h3⟩, rfl⟩
      have h4 : c.η (a + u) ∉ closure (rootComp c a t) :=
        hsub ⟨hs1.trans_le (NNReal.coe_le_coe.1 (by rw [hu]; exact h3)), NNReal.coe_le_coe.1 (by rw [hu]; linarith)⟩
      refine h4 (subset_closure ?_)
      rw [hu, add_sub_cancel]; exact hz
  obtain ⟨m, hm, hmt⟩ := not_bddAbove_iff.1 S.unbdd t
  obtain ⟨l, r, hg, k1, k2⟩ := S25FL10.exists_gap S.closed S.zero hm zero_le hst hmt.le (no_time S hs0 he)
  have : r = t := (k2.eq_or_lt.resolve_right fun h2 => hg.empty t ⟨k1.trans_lt hst, h2⟩ htA).symm
  exact hng l (this ▸ hg)

/-- **First clause, one sample.** -/
theorem boundary_of_mem (S : Sample γ h c a Z (ancFree (incrZ Z a))) {t : ℝ≥0} (ht : 0 < t) (htA : t ∈ ancFree (incrZ Z a)) : c.η (a + t) ∈ frontier (rootComp c a t) := by
  by_cases hng : ∀ l, ¬ IsGap (ancFree (incrZ Z a)) l t
  · exact boundary_of_good S ht htA hng
  push Not at hng
  obtain ⟨l, hg⟩ := hng
  obtain ⟨hl, hU, he⟩ := gap_facts S hg
  rw [← hU l ⟨le_rfl, NNReal.coe_le_coe.2 hg.lt.le⟩, ← he]
  refine boundary_of_good S hl hg.left fun b hb => ?_
  -- `F` has no isolated points
  obtain ⟨g, hg1, hg2⟩ := mem_closure_iff.1 (S.dense hg.left) _ isOpen_Ioo (show l ∈ Ioo b t from ⟨hb.lt, hg.lt⟩)
  rcases lt_trichotomy g l with h2 | h2 | h2
  · exact hb.empty g ⟨hg1.1, h2⟩ hg2.1
  · exact hg2.2.2 b (h2.symm ▸ hb)
  · exact hg.empty g ⟨h2, hg1.2⟩ hg2.1

/-- **Third clause, one sample.** -/
theorem mem_iff_radius (S : Sample γ h c a Z (ancFree (incrZ Z a))) {ρ : ℝ → ℝ} (hρ : ∀ t, 0 < t → IsConformalRadius (rootComp c a t) (c.η a) (ρ t)) {t : ℝ≥0}
    (ht : 0 < t) : t ∈ ancFree (incrZ Z a) ↔ ∀ N ∈ 𝓝 (t : ℝ), ∃ s ∈ N, ∃ s' ∈ N, 0 < s ∧ 0 < s' ∧ ρ s ≠ ρ s' := by
  constructor
  · intro htA N hN
    by_contra hc
    push Not at hc
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem hN (Ioi_mem_nhds (NNReal.coe_pos.2 ht)))
    have hm : ∀ u : ℝ, |u - t| < ε → u ∈ N ∧ 0 < u := fun u hu => hb (by rwa [Metric.mem_ball, Real.dist_eq])
    obtain ⟨h1, h2⟩ := hm (t - ε / 2) (by rw [abs_lt]; constructor <;> linarith)
    obtain ⟨h3, h4⟩ := hm (t + ε / 2) (by rw [abs_lt]; constructor <;> linarith)
    have h5 := hc _ h1 _ h3 h2 h4
    have h6 := radius_strict (rootComp_mono c a (by linarith : (t : ℝ) - ε / 2 ≤ t + ε / 2)) (hρ _ h2) (h5 ▸ hρ _ h4)
    exact no_time S (s := ⟨_, h2.le⟩) (t := ⟨_, h4.le⟩) h2 h6 t
      ⟨NNReal.coe_lt_coe.1 (show (t : ℝ) - ε / 2 < t by linarith), NNReal.coe_lt_coe.1 (show (t : ℝ) < t + ε / 2 by linarith)⟩ htA
  · intro H
    by_contra htA
    have ho := S.closed.isOpen_compl
    obtain ⟨s, hs, hsub⟩ := exists_Ioc_subset_of_mem_nhds (ho.mem_nhds htA) ⟨0, ht⟩
    obtain ⟨m, hm, hmt⟩ := not_bddAbove_iff.1 S.unbdd t
    obtain ⟨u, hu, hut⟩ := exists_between hs
    obtain ⟨l, r, hg, k1, k2⟩ := S25FL10.exists_gap S.closed S.zero hm zero_le hut hmt.le fun w hw => hsub ⟨hu.trans hw.1, hw.2.le⟩
    have k3 : t < r := k2.lt_of_ne fun h2 => htA (h2 ▸ hg.right)
    have hU := (gap_facts S hg).2.1
    obtain ⟨v, hv, v', hv', h1, h2, h3⟩ := H (Ioo (l : ℝ) r) (Ioo_mem_nhds (NNReal.coe_lt_coe.2 (k1.trans_lt hut)) (NNReal.coe_lt_coe.2 k3))
    have e1 := hρ v h1
    have e2 := hρ v' h2
    rw [hU v (Ioo_subset_Icc_self hv)] at e1
    rw [hU v' (Ioo_subset_Icc_self hv')] at e2
    exact h3 (InteractingSLE.Certify2426.isConformalRadius_unique e1 e2)

end MoT.Num.N25_3
