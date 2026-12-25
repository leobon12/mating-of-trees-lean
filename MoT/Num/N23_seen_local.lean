import MoT.Pf.S19_N5le

/-! # 23.6, a shore chart near one point of the shore

`pull_chart`: a holomorphic map of a half disc into a component is read in a chart of the component on the disc.
`shore_of_local`: if the boundary values of the map run along the curve in the right direction, the component has a shore
chart there. `seen_of_bank`: a shore chart of an arc of the curve gives one of the whole curve near a point which the rest
of the curve does not meet. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex IGBlueprint
open scoped Real Classical

namespace MoT.N23.Seen

open MoT MoT.Sfc MoT.Pf.S19_N5la MoT.Pf.S19_N5lb MoT.Pf.S19_N5le
open IGBlueprint.Lib.HydroBdry (T mulH mem_H_ne)

theorem pull_chart {U : Region} {G₀ : SphereMap} (hG₀ : Extended G₀ disc U) (hUp : pole ∉ U) {q : ℂ → ℂ} {y r : ℝ}
    (hqd : DifferentiableOn ℂ q (hda y r)) (hqU : ∀ z ∈ hda y r, pt (q z) ∈ U) :
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (hda y r) ∧ ∀ z ∈ hda y r, ‖Φ z‖ < 1 ∧ G₀ (pt (Φ z)) = pt (q z) := by
  set Φ : ℂ → ℂ := fun z => value (Function.invFunOn G₀ disc (pt (q z))) with hΦ
  have hΦp : ∀ z ∈ hda y r, ‖Φ z‖ < 1 ∧ G₀ (pt (Φ z)) = pt (q z) := by
    intro z hz
    have hv : pt (q z) ∈ G₀ '' disc := by rw [hG₀.1.2.2.1.image_eq]; exact hqU z hz
    obtain ⟨w, hw, hwe⟩ := Function.invFunOn_mem hv
    have he := Function.invFunOn_eq hv
    have : Φ z = w := by simp only [hΦ]; rw [← hwe]; rfl
    rw [this]
    exact ⟨by simpa [D] using hw, by rw [hwe]; exact he⟩
  have hGd : DifferentiableOn ℂ (localCoord G₀) D := fun z hz =>
    (hG₀.1.2.2.2.2 z ⟨z, hz, rfl⟩ fun he =>
      hUp (he ▸ hG₀.1.2.2.1.mapsTo ⟨z, hz, rfl⟩)).differentiableWithinAt
  have hGi : InjOn (localCoord G₀) D := by
    intro a ha b hb he
    have hm : ∀ w ∈ D, pt (localCoord G₀ w) = G₀ (pt w) := fun w hw =>
      IGBlueprint.Lib.N14_2Fin.pt_value_eq fun h => hUp (h ▸ hG₀.1.2.2.1.mapsTo ⟨w, hw, rfl⟩)
    have h1 : G₀ (pt a) = G₀ (pt b) := by rw [← hm a ha, ← hm b hb, he]
    exact OnePoint.coe_injective (hG₀.1.2.2.1.injOn ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ h1)
  refine ⟨Φ, invholob isOpen_ball hGd hGi (isOpen_hda y r) hqd fun z hz => ?_, hΦp⟩
  refine ⟨by simpa [D] using (hΦp z hz).1, ?_⟩
  show value (G₀ (pt (Φ z))) = q z
  rw [(hΦp z hz).2]
  rfl

/-- The boundary values in the disc, turned to the line near `y`: a strictly increasing function. -/
theorem turn_line {G₀ : SphereMap} {U : Region} (hG₀ : Extended G₀ disc U) {Φ : ℂ → ℂ} {y r : ℝ} (hr : 0 < r)
    (hΦd : DifferentiableOn ℂ Φ (hda y r)) (hΦ1 : ∀ z ∈ hda y r, ‖Φ z‖ < 1) {P : ℝ → Sph}
    (hlim : ∀ t ∈ Ioo (y - r) (y + r), ∃ θ : ℂ, ‖θ‖ = 1 ∧ Tendsto Φ (𝓝[hda y r] (t : ℂ)) (𝓝 θ) ∧ G₀ (pt θ) = P t) :
    ∃ (G : SphereMap) (δ : ℝ) (g : ℝ → ℝ), Extended G half U ∧ 0 < δ ∧ δ ≤ r ∧
      StrictMonoOn g (Ioo (y - δ) (y + δ)) ∧ ContinuousOn g (Ioo (y - δ) (y + δ)) ∧
      ∀ t ∈ Ioo (y - δ) (y + δ), G (realPt (g t)) = P t := by
  choose! θ hθ1 hθ2 hθ3 using hlim
  have hy : y ∈ Ioo (y - r) (y + r) := ⟨by linarith, by linarith⟩
  set c : ℂ := -θ y with hc
  have hc1 : ‖c‖ = 1 := by rw [hc, norm_neg, hθ1 y hy]
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc1]; exact one_ne_zero)
  obtain ⟨ε, hε, Hε⟩ := Metric.tendsto_nhdsWithin_nhds.1 (hθ2 y hy) 1 one_pos
  set δ := min ε r with hδd
  have hδ : 0 < δ := lt_min hε hr
  have hδε : δ ≤ ε := min_le_left _ _
  have hδr : δ ≤ r := min_le_right _ _
  have hJJ : Ioo (y - δ) (y + δ) ⊆ Ioo (y - r) (y + r) := Ioo_subset_Ioo (by linarith) (by linarith)
  have hsub : hda y δ ⊆ hda y r := fun z hz => ⟨ball_subset_ball hδr hz.1, hz.2⟩
  have hmono : ∀ t : ℝ, 𝓝[hda y δ] (t : ℂ) ≤ 𝓝[hda y r] (t : ℂ) := fun t => nhdsWithin_mono _ hsub
  have hθc : ∀ t ∈ Ioo (y - δ) (y + δ), θ t ≠ c := by
    intro t ht he
    have := neBot_hda (x := y) (r := δ) ht
    have h1 : ∀ᶠ z in 𝓝[hda y δ] (t : ℂ), ‖Φ z - θ y‖ ≤ 1 := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have h2 : dist z (y : ℂ) < ε := (mem_ball.1 hz.1).trans_le hδε
      rw [← dist_eq_norm]
      exact (Hε (hsub hz) h2).le
    have h3 := le_of_tendsto ((((hθ2 t (hJJ ht)).mono_left (hmono t)).sub_const (θ y)).norm) h1
    rw [he, hc] at h3
    have h4 : -θ y - θ y = -(2 * θ y) := by ring
    rw [h4, norm_neg, norm_mul, hθ1 y hy] at h3
    norm_num at h3
  have hb1 : ∀ z ∈ hda y δ, c⁻¹ * Φ z ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff, norm_mul, norm_inv, hc1, inv_one, one_mul]
    exact hΦ1 z (hsub hz)
  have hne1 : ∀ w : ℂ, w ∈ ball (0 : ℂ) 1 → 1 - w ≠ 0 := fun w hw h0 => by
    rw [mem_ball_zero_iff, ← sub_eq_zero.1 h0, norm_one] at hw
    exact lt_irrefl _ hw
  set ψ : ℂ → ℂ := fun z => QuantumZipper.CA.cayleyInv (c⁻¹ * Φ z) with hψ
  set g : ℝ → ℝ := fun t => (QuantumZipper.CA.cayleyInv (c⁻¹ * θ t)).re with hg
  have hθ' : ∀ t ∈ Ioo (y - δ) (y + δ), ‖c⁻¹ * θ t‖ = 1 ∧ 1 - c⁻¹ * θ t ≠ 0 := by
    intro t ht
    refine ⟨by rw [norm_mul, norm_inv, hc1, inv_one, one_mul, hθ1 t (hJJ ht)], fun h0 => hθc t ht ?_⟩
    have h1 := sub_eq_zero.1 h0
    calc θ t = c * (c⁻¹ * θ t) := by rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
      _ = c := by rw [← h1, mul_one]
  have hψd : DifferentiableOn ℂ ψ (hda y δ) := by
    have h1 : DifferentiableOn ℂ (fun z => c⁻¹ * Φ z) (hda y δ) := (hΦd.mono hsub).const_mul _
    exact ((h1.const_add 1).const_mul I).div (h1.const_sub 1) fun z hz => hne1 _ (hb1 z hz)
  have hψH : ∀ z ∈ hda y δ, 0 < (ψ z).im := fun z hz => QuantumZipper.CA.cayleyInv_mem_H (hb1 z hz)
  have hψl : ∀ t ∈ Ioo (y - δ) (y + δ), Tendsto ψ (𝓝[hda y δ] (t : ℂ)) (𝓝 (g t : ℂ)) := by
    intro t ht
    have h1 : Tendsto (fun z => c⁻¹ * Φ z) (𝓝[hda y δ] (t : ℂ)) (𝓝 (c⁻¹ * θ t)) :=
      ((hθ2 t (hJJ ht)).mono_left (hmono t)).const_mul _
    have h2 := ((h1.const_add 1).const_mul I).div (h1.const_sub 1) (hθ' t ht).2
    have e : ((g t : ℝ) : ℂ) = QuantumZipper.CA.cayleyInv (c⁻¹ * θ t) := cayleyInv_realb (hθ' t ht).1
    rw [e]
    exact h2
  obtain ⟨hgm, hgc⟩ := refl_monoa hψd hψH hψl
  obtain ⟨hGe, hGv⟩ := turnb hG₀ hc1 hc0
  refine ⟨_, δ, g, hGe, hδ, hδr, hgm, hgc, fun t ht => ?_⟩
  have e : ((g t : ℝ) : ℂ) = QuantumZipper.CA.cayleyInv (c⁻¹ * θ t) := cayleyInv_realb (hθ' t ht).1
  have h1 : ((g t : ℝ) : ℂ) + I ≠ 0 := QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simp)
  have h2 : c⁻¹ * θ t ≠ 1 := fun h => (hθ' t ht).2 (sub_eq_zero.2 h.symm)
  refine (hGv (g t : ℂ) h1).trans ?_
  rw [e, QuantumZipper.CA.cayley_cayleyInv h2, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  exact hθ3 t (hJJ ht)

/-- A chart of the component whose real values along an interval run through the curve in the right direction. -/
theorem shore_of_values {A : Curve} {U : Region} (hU : IsComp A.traceᶜ U) {G : SphereMap} (hG : Extended G half U)
    (i : Side) {a b y : ℝ} (hy : y ∈ Ioo a b) {g u : ℝ → ℝ} (hgm : StrictMonoOn g (Ioo a b)) (hgc : ContinuousOn g (Ioo a b))
    (huc : ContinuousOn u (Ioo a b)) (hum : i.select (StrictMonoOn u (Ioo a b)) (StrictAntiOn u (Ioo a b)))
    (hu1 : MapsTo u (Ioo a b) (Ioo 0 1)) (hv : ∀ t ∈ Ioo a b, G (realPt (g t)) = A.run (u t)) : u y ∈ seen A i := by
  set J := Ioo a b with hJ
  set gi : ℝ → ℝ := Function.invFunOn g J with hgi
  have hgil : ∀ t ∈ J, gi (g t) = t := fun t ht => hgm.injOn.leftInvOn_invFunOn ht
  have hKo : IsOpen (g '' J) := isOpen_imageb (u := g) Side.left isOpen_Ioo hgc (by simpa [Side.select] using hgm)
  have hgic : ContinuousOn gi (g '' J) := invcontb isOpen_Ioo hgm hgc hgil
  have hgimaps : MapsTo gi (g '' J) J := by
    rintro _ ⟨t, ht, rfl⟩
    rw [hgil t ht]; exact ht
  have hgim : StrictMonoOn gi (g '' J) := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hst
    rw [hgil s hs, hgil t ht]
    exact (hgm.lt_iff_lt hs ht).1 hst
  refine ⟨G, g '' J, u ∘ gi, ⟨⟨U, hU, hG⟩, hKo, ?_, ?_, ?_, ?_, ?_⟩, g y, mem_image_of_mem _ hy, ?_⟩
  · exact (isPreconnected_Ioo.image g hgc).ordConnected
  · exact huc.comp hgic hgimaps
  · cases i
    · have hm : StrictMonoOn u J := by simpa [Side.select] using hum
      simpa [Side.select] using hm.comp hgim hgimaps
    · have hm : StrictAntiOn u J := by simpa [Side.select] using hum
      simpa [Side.select] using hm.comp_strictMonoOn hgim hgimaps
  · exact fun s hs => hu1 (hgimaps hs)
  · rintro _ ⟨t, ht, rfl⟩
    rw [hv t ht, Function.comp_apply, hgil t ht]
  · rw [Function.comp_apply, hgil y hy]

theorem disc_chart {A : Curve} (hne : ∃ s ∈ Icc (0 : ℝ) 1, A.run s ≠ A.run 1) {U : Region}
    (hU : IsComp A.traceᶜ U) : ∃ g, Extended g disc U := by
  have htr : A.trace = range (fun t : unitInterval => A.run t) := image_eq_range _ _
  have hAc := IGBlueprint.Lib.N17_2Window.continuous_run A
  refine IGBlueprint.Lib.SphereRiemann.exists_extended (F := A.trace) (isCompact_Icc.image hAc)
    ⟨⟨_, ⟨0, unitInterval.zero_mem, rfl⟩⟩, isPreconnected_Icc.image _ hAc.continuousOn⟩ ?_ ?_ hU
  · obtain ⟨s, hs, h⟩ := hne
    exact ⟨_, ⟨s, hs, rfl⟩, _, ⟨1, unitInterval.one_mem, rfl⟩, h⟩
  · rw [htr]
    exact IGBlueprint.Lib.N23_1.locallyConnected_range_interval (hAc.comp continuous_subtype_val)

/-- A holomorphic half disc off the curve whose boundary values run along the curve in the right direction. -/
theorem shore_of_local {A : Curve} (hA : A.finish = pole) (i : Side) {q : ℂ → ℂ} {y r : ℝ} (hr : 0 < r)
    (hqd : DifferentiableOn ℂ q (hda y r)) (hoff : ∀ z ∈ hda y r, pt (q z) ∉ A.trace) {u : ℝ → ℝ}
    (huc : ContinuousOn u (Ioo (y - r) (y + r)))
    (hum : i.select (StrictMonoOn u (Ioo (y - r) (y + r))) (StrictAntiOn u (Ioo (y - r) (y + r))))
    (hu1 : MapsTo u (Ioo (y - r) (y + r)) (Ioo 0 1)) (hfin : A.run (u y) ≠ pole)
    (hbd : ∀ t ∈ Ioo (y - r) (y + r), Tendsto (fun z => pt (q z)) (𝓝[hda y r] (t : ℂ)) (𝓝 (A.run (u t)))) :
    u y ∈ seen A i := by
  have hy : y ∈ Ioo (y - r) (y + r) := ⟨by linarith, by linarith⟩
  have hpA : pole ∈ A.trace := ⟨1, unitInterval.one_mem, hA⟩
  set z0 : ℂ := (y : ℂ) + ((r / 2 : ℝ) : ℂ) * I with hz0
  have hz0m : z0 ∈ hda y r := up_mema (half_pos hr) (by rw [sub_self, abs_zero]; linarith)
  set U : Region := connectedComponentIn A.traceᶜ (pt (q z0)) with hUd
  have hU : IsComp A.traceᶜ U := ⟨_, hoff z0 hz0m, rfl⟩
  have hqU : ∀ z ∈ hda y r, pt (q z) ∈ U := by
    intro z hz
    refine ((convex_hda y r).isPreconnected.image (fun w => pt (q w))
      (OnePoint.continuous_coe.comp_continuousOn hqd.continuousOn)).subset_connectedComponentIn
      (mem_image_of_mem _ hz0m) ?_ (mem_image_of_mem _ hz)
    rintro _ ⟨w, hw, rfl⟩
    exact hoff w hw
  have hUp : pole ∉ U := fun hp => connectedComponentIn_subset _ _ hp hpA
  have hA1 : A.run 1 = pole := hA
  obtain ⟨G₀, hG₀⟩ := disc_chart (A := A) ⟨u y, Ioo_subset_Icc_self (hu1 hy), by rw [hA1]; exact hfin⟩ hU
  obtain ⟨Φ, hΦd, hΦ⟩ := pull_chart hG₀ hUp hqd hqU
  have hlim : ∀ t ∈ Ioo (y - r) (y + r), ∃ θ : ℂ, ‖θ‖ = 1 ∧ Tendsto Φ (𝓝[hda y r] (t : ℂ)) (𝓝 θ) ∧
      G₀ (pt θ) = A.run (u t) := fun t ht =>
    bdry_lima hG₀ hΦd.continuousOn (fun z hz => (hΦ z hz).1) ht
      (fun hp => connectedComponentIn_subset _ _ hp ⟨_, Ioo_subset_Icc_self (hu1 ht), rfl⟩)
      ((hbd t ht).congr' (by filter_upwards [self_mem_nhdsWithin] with z hz using (hΦ z hz).2.symm))
  obtain ⟨G, δ, g, hG, hδ, hδr, hgm, hgc, hv⟩ :=
    turn_line (P := fun t => A.run (u t)) hG₀ hr hΦd (fun z hz => (hΦ z hz).1) hlim
  have hJJ : Ioo (y - δ) (y + δ) ⊆ Ioo (y - r) (y + r) := Ioo_subset_Ioo (by linarith) (by linarith)
  exact shore_of_values hU hG i ⟨by linarith, by linarith⟩ hgm hgc (huc.mono hJJ) (side_monob i hum hJJ)
    (hu1.mono_left hJJ) hv

/-- A half disc about `y` which a chart of the half plane sends off a closed set. -/
theorem half_off {F : SphereMap} (hF : ContinuousOn F (closure half)) {S : Set Sph} (hS : IsClosed S) {J : Set ℝ}
    (hJ : IsOpen J) {y : ℝ} (hy : y ∈ J) (hyS : F (realPt y) ∉ S) :
    ∃ r > 0, Ioo (y - r) (y + r) ⊆ J ∧ ∀ z ∈ hda y r, F (pt z) ∉ S := by
  have h1 : ∀ᶠ p in 𝓝[closure half] (realPt y), F p ∈ Sᶜ :=
    (hF _ (IGBlueprint.Lib.N9_8.realPt_mem_closure_half y)).eventually (hS.isOpen_compl.mem_nhds hyS)
  have h2 : ∀ᶠ z in 𝓝 (y : ℂ), pt z ∈ closure half → F (pt z) ∈ Sᶜ :=
    (OnePoint.continuous_coe.tendsto (y : ℂ)).eventually (eventually_nhdsWithin_iff.1 h1)
  obtain ⟨r1, hr1, H1⟩ := Metric.eventually_nhds_iff_ball.1 h2
  obtain ⟨r2, hr2, H2⟩ := Metric.isOpen_iff.1 hJ y hy
  refine ⟨min r1 r2, lt_min hr1 hr2, fun t ht => H2 ?_, fun z hz => ?_⟩
  · have := min_le_right r1 r2
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  · exact H1 z (ball_subset_ball (min_le_left _ _) hz.1) (subset_closure ⟨z, hz.2, rfl⟩)

/-- A shore chart of an arc of the curve gives one of the whole curve near a point off the rest of the curve. -/
theorem seen_of_bank {A : Curve} (hA : A.finish = pole) {K S : Set Sph} (hKS : A.trace ⊆ K ∪ S) (hS : IsClosed S)
    (hSp : pole ∈ S) (i : Side) {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ} (hF : Extended F half Kᶜ) (hJ : IsOpen J)
    (huc : ContinuousOn u J) (hum : i.select (StrictMonoOn u J) (StrictAntiOn u J)) (hu1 : MapsTo u J (Ioo 0 1))
    (hv : ∀ x ∈ J, F (realPt x) = A.run (u x)) {y : ℝ} (hy : y ∈ J) (hyS : A.run (u y) ∉ S) : u y ∈ seen A i := by
  obtain ⟨r, hr, hrJ, hoff⟩ := half_off hF.2 hS hJ hy (by rw [hv y hy]; exact hyS)
  have hm : ∀ z ∈ hda y r, pt z ∈ half := fun z hz => ⟨z, hz.2, rfl⟩
  have hnp : ∀ z ∈ hda y r, F (pt z) ≠ pole := fun z hz h => hoff z hz (h ▸ hSp)
  have hq : ∀ z ∈ hda y r, pt (localCoord F z) = F (pt z) := fun z hz =>
    IGBlueprint.Lib.N14_2Fin.pt_value_eq (hnp z hz)
  refine shore_of_local hA i hr (q := localCoord F)
    (fun z hz => (hF.1.2.2.2.2 z (hm z hz) (hnp z hz)).differentiableWithinAt) (fun z hz hp => ?_) (huc.mono hrJ)
    (side_monob i hum hrJ) (hu1.mono_left hrJ) (fun h => hyS (h ▸ hSp)) fun t ht => ?_
  · rw [hq z hz] at hp
    rcases hKS hp with h | h
    · exact hF.1.2.2.1.mapsTo (hm z hz) h
    · exact hoff z hz h
  · have h1 : Tendsto (fun z => F (pt z)) (𝓝[hda y r] (t : ℂ)) (𝓝 (F (realPt t))) := by
      refine (hF.2 _ (IGBlueprint.Lib.N9_8.realPt_mem_closure_half t)).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨(OnePoint.continuous_coe.tendsto (t : ℂ)).mono_left nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact subset_closure (hm z hz)
    rw [hv t (hrJ ht)] at h1
    exact h1.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz using (hq z hz).symm)

end MoT.N23.Seen
