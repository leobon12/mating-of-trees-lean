import MoT.Pf.S18_N6t

/-!
# 23.5, a lemma for the constant: the quantum length of a common initial piece of two simple chords

If two simple curves to the pole run through the same initial piece, at two speeds which differ by a constant factor,
then the quantum length of the first curve on that piece is carried to the quantum length of the second one. Each curve
is assumed to have a length common to its two banks and to satisfy the edge rule of its shore charts.

The local step is the argument of `MoT.Pf.S18_N6t.local_length` for two merged walks, here for a common initial piece.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace MoT.N23.ConstantWall

open IGBlueprint IGBlueprint.Lib MoT MoT.Sfc MoT.Anc MoT.Pf.S18_N5 MoT.Pf.S18_N6t
open InteractingSLE.R16 QuantumZipper.CA

/-- What is used of one curve. -/
structure Good (γ : ℝ) (h : PlaneField) (A : Curve) : Prop where
  finish : A.finish = pole
  simple : A.Simple
  len : IsCommonLength γ h A (wallLen γ h A)
  edge : MoT.Pf.S18_N4.Edge γ h A

/-- Near a time of the common piece seen from the left bank of `A`, the two lengths agree. -/
lemma local_length {γ : ℝ} {h : PlaneField} {A B : Curve} (hA : Good γ h A) (hB : Good γ h B) {κ τ : ℝ}
    (hκ : 0 < κ) (hτ1 : τ ≤ 1) (hκτ : κ * τ ≤ 1) (her : ∀ v ∈ Icc (0 : ℝ) τ, A.run v = B.run (κ * v))
    {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ} (c : ShoreChart A .left F J u) {x : ℝ} (hx : x ∈ J)
    (hux : u x ∈ Ioo 0 τ) :
    ∃ W : Set ℝ, IsOpen W ∧ u x ∈ W ∧ W ⊆ Ioo 0 τ ∧
      ∀ T ⊆ W, MeasurableSet T → wallLen γ h A T = wallLen γ h B ((fun v => κ * v) '' T) := by
  obtain ⟨U, hU, hF⟩ := c.comp
  have hBc : Continuous B.run := MoT.Pf.S18_N4.continuous_run B
  have hτ0 : 0 < τ := hux.1.trans hux.2
  have hτ'0 : 0 < κ * τ := mul_pos hκ hτ0
  have hK : IsCompact (B.run '' Icc (κ * τ) 1) := isCompact_Icc.image hBc
  -- the image of `x` does not lie on the part of `B` after the common piece
  have hgood : A.run (u x) ∉ B.run '' Icc (κ * τ) 1 := by
    rintro ⟨w, hw, hwe⟩
    rw [her _ ⟨hux.1.le, hux.2.le⟩] at hwe
    have h1 : κ * u x < κ * τ := mul_lt_mul_of_pos_left hux.2 hκ
    have h2 : w = κ * u x :=
      hB.simple ⟨hτ'0.le.trans hw.1, hw.2⟩ ⟨(mul_pos hκ hux.1).le, h1.le.trans hκτ⟩ hwe
    exact (h1.trans_le hw.1).ne' h2
  -- the half-disc about `x`
  have hxcl : realPt x ∈ closure half := by
    have h1 : (x : ℂ) ∈ closure {z : ℂ | 0 < z.im} := by
      rw [Complex.closure_setOfPred_lt_im]; simp
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, h1, rfl⟩
  have hmap : MapsTo pt {z : ℂ | 0 ≤ z.im} (closure half) := by
    intro z hz
    have h1 : z ∈ closure {z : ℂ | 0 < z.im} := by rwa [Complex.closure_setOfPred_lt_im]
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, h1, rfl⟩
  have hFpt : ContinuousOn (fun z : ℂ => F (pt z)) {z : ℂ | 0 ≤ z.im} :=
    hF.2.comp OnePoint.continuous_coe.continuousOn hmap
  have h1 : ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] (x : ℂ), F (pt z) ∉ B.run '' Icc (κ * τ) 1 := by
    refine (hFpt (x : ℂ) (by simp)).tendsto.eventually (hK.isClosed.isOpen_compl.mem_nhds ?_)
    rw [show pt (x : ℂ) = realPt x from rfl, c.value x hx]
    exact hgood
  obtain ⟨r1, hr1, h1'⟩ := Metric.mem_nhdsWithin_iff.1 h1
  obtain ⟨r2, hr2, h2'⟩ := Metric.isOpen_iff.1 c.isOpen x hx
  have h3 : ∀ᶠ y in 𝓝 x, u y ∈ Ioo 0 τ :=
    (c.cont.continuousAt (c.isOpen.mem_nhds hx)).eventually (isOpen_Ioo.mem_nhds hux)
  obtain ⟨r3, hr3, h3'⟩ := Metric.eventually_nhds_iff.1 h3
  set r : ℝ := min r1 (min r2 r3) with hrdef
  have hr : 0 < r := lt_min hr1 (lt_min hr2 hr3)
  have hrr1 : r ≤ r1 := min_le_left _ _
  have hrr2 : r ≤ r2 := (min_le_right _ _).trans (min_le_left _ _)
  have hrr3 : r ≤ r3 := (min_le_right _ _).trans (min_le_right _ _)
  set H0 : Set ℂ := {z : ℂ | 0 < z.im} with hH0
  set D0 : Set ℂ := H0 ∩ Metric.ball (x : ℂ) r with hD0
  have hH0o : IsOpen H0 := isOpen_lt continuous_const Complex.continuous_im
  have hD0o : IsOpen D0 := hH0o.inter Metric.isOpen_ball
  have hD0c : Convex ℝ D0 := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
  have hreal : ∀ y : ℝ, (y : ℂ) ∈ Metric.ball (x : ℂ) r → dist y x < r := by
    intro y hy
    rwa [Metric.mem_ball, Complex.isometry_ofReal.dist_eq] at hy
  have hballJ : ∀ y : ℝ, (y : ℂ) ∈ Metric.ball (x : ℂ) r → y ∈ J ∧ u y ∈ Ioo 0 τ := by
    intro y hy
    have := hreal y hy
    exact ⟨h2' (this.trans_le hrr2), h3' (this.trans_le hrr3)⟩
  -- the image of the half-disc avoids `B`
  have hptD : ∀ z ∈ D0, pt z ∈ half := fun z hz => ⟨z, hz.1, rfl⟩
  have hFU : ∀ z ∈ D0, F (pt z) ∈ U := fun z hz => hF.1.2.2.1.mapsTo (hptD z hz)
  have hUc : U ⊆ A.traceᶜ := by
    obtain ⟨z, -, rfl⟩ := hU
    exact connectedComponentIn_subset _ _
  have hFB : ∀ z ∈ D0, F (pt z) ∉ B.trace := by
    rintro z hz ⟨w, hw, hwz⟩
    have hzr : F (pt z) ∉ B.run '' Icc (κ * τ) 1 :=
      h1' ⟨Metric.ball_subset_ball hrr1 hz.2, show 0 ≤ z.im from (show 0 < z.im from hz.1).le⟩
    have hw2 : w < κ * τ := by
      by_contra hle
      exact hzr ⟨w, ⟨not_lt.1 hle, hw.2⟩, hwz⟩
    have hv : w / κ ∈ Icc 0 τ := ⟨div_nonneg hw.1 hκ.le, (div_le_iff₀ hκ).2 (by linarith [mul_comm τ κ])⟩
    refine hUc (hFU z hz) ⟨w / κ, ⟨hv.1, hv.2.trans hτ1⟩, ?_⟩
    rw [her _ hv, mul_div_cancel₀ _ hκ.ne', hwz]
  have hpoleA : pole ∈ A.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, hA.finish⟩
  have hpoleB : pole ∈ B.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, hB.finish⟩
  have hFne : ∀ z ∈ D0, F (pt z) ≠ pole := fun z hz h => hUc (hFU z hz) (h ▸ hpoleA)
  -- the component of the complement of `B`
  set z0 : ℂ := (x : ℂ) + (r / 2 : ℝ) * Complex.I with hz0
  have hz0D : z0 ∈ D0 := by
    refine ⟨show 0 < z0.im by simp [hz0]; linarith, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, hz0, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_of_nonneg (by linarith)]
    linarith
  set V : Set Sph := connectedComponentIn B.traceᶜ (F (pt z0)) with hVdef
  have hVcomp : IsComp B.traceᶜ V := ⟨_, hFB z0 hz0D, rfl⟩
  have hFV : ∀ z ∈ D0, F (pt z) ∈ V := by
    intro z hz
    have hcon : IsPreconnected ((fun w => F (pt w)) '' D0) :=
      hD0c.isPreconnected.image _ (hFpt.mono fun w hw => show 0 ≤ w.im from (show 0 < w.im from hw.1).le)
    refine hcon.subset_connectedComponentIn (mem_image_of_mem _ hz0D) ?_ (mem_image_of_mem _ hz)
    rintro _ ⟨w, hw, rfl⟩
    exact hFB w hw
  have hVB : V ⊆ B.traceᶜ := connectedComponentIn_subset _ _
  -- the Riemann map of `V`
  have hBtc : IsCompact B.trace := isCompact_Icc.image hBc
  have hBlc : LocallyConnectedSpace B.trace := by
    let g : unitInterval → B.trace := fun t => ⟨B.run t, mem_image_of_mem _ t.2⟩
    have hg : Continuous g := (hBc.comp continuous_subtype_val).subtype_mk _
    have hgs : Function.Surjective g := by
      rintro ⟨_, t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
    have := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
    exact (hg.isClosedMap.isQuotientMap hg hgs).isCoinducing.locallyConnectedSpace
  have hB0 : B.run 0 ≠ pole := by
    intro h0
    have h1 : B.run 0 = B.run 1 := h0.trans hB.finish.symm
    exact zero_ne_one (hB.simple ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h1)
  have hBnt : B.trace.Nontrivial :=
    ⟨B.run 0, mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩, pole, hpoleB, hB0⟩
  obtain ⟨f, hf⟩ := SphereRiemann.exists_extended hBtc
    ((isConnected_Icc (zero_le_one' ℝ)).image _ hBc.continuousOn) hBnt hBlc hVcomp
  have hdisc : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, pt ζ ∈ disc := fun ζ hζ => ⟨ζ, hζ, rfl⟩
  have hfV : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, f (pt ζ) ∈ V := fun ζ hζ => hf.1.2.2.1.mapsTo (hdisc ζ hζ)
  have hfne : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, f (pt ζ) ≠ pole := fun ζ hζ h => hVB (hfV ζ hζ) (h ▸ hpoleB)
  have hpt : ∀ p : Sph, p ≠ pole → pt (value p) = p := by
    intro p hp
    obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
    rfl
  have hfl : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, pt (localCoord f ζ) = f (pt ζ) := fun ζ hζ => hpt _ (hfne ζ hζ)
  have hFl : ∀ z ∈ D0, pt (localCoord F z) = F (pt z) := fun z hz => hpt _ (hFne z hz)
  have hfd : DifferentiableOn ℂ (localCoord f) (Metric.ball (0 : ℂ) 1) := fun ζ hζ =>
    (hf.1.2.2.2.2 ζ (hdisc ζ hζ) (hfne ζ hζ)).differentiableWithinAt
  have hfi : InjOn (localCoord f) (Metric.ball (0 : ℂ) 1) := by
    intro a ha b hb hab
    have h1 : f (pt a) = f (pt b) := by rw [← hfl a ha, ← hfl b hb, hab]
    exact OnePoint.coe_injective (hf.1.2.2.1.injOn (hdisc a ha) (hdisc b hb) h1)
  -- the change of chart
  set inv : ℂ → ℂ := Function.invFunOn (localCoord f) (Metric.ball (0 : ℂ) 1) with hinv
  have hinvd : DifferentiableOn ℂ inv (localCoord f '' Metric.ball (0 : ℂ) 1) :=
    SmallGammaGeodesics.CC.differentiableOn_leftInv Metric.isOpen_ball hfd hfi fun z hz => hfi.leftInvOn_invFunOn hz
  have hFim : ∀ z ∈ D0, ∃ ζ ∈ Metric.ball (0 : ℂ) 1, f (pt ζ) = F (pt z) := by
    intro z hz
    obtain ⟨p, ⟨ζ, hζ, rfl⟩, hp⟩ := hf.1.2.2.1.surjOn (hFV z hz)
    exact ⟨ζ, hζ, hp⟩
  have hFim' : MapsTo (localCoord F) D0 (localCoord f '' Metric.ball (0 : ℂ) 1) := by
    intro z hz
    obtain ⟨ζ, hζ, h⟩ := hFim z hz
    exact ⟨ζ, hζ, OnePoint.coe_injective (show pt (localCoord f ζ) = pt (localCoord F z) by
      rw [hfl ζ hζ, hFl z hz, h])⟩
  set ψ0 : ℂ → ℂ := inv ∘ localCoord F with hψ0
  have hψ0b : ∀ z ∈ D0, ψ0 z ∈ Metric.ball (0 : ℂ) 1 := fun z hz => Function.invFunOn_mem (hFim' hz)
  have hψ0e : ∀ z ∈ D0, f (pt (ψ0 z)) = F (pt z) := by
    intro z hz
    rw [← hfl _ (hψ0b z hz), ← hFl z hz]
    exact congrArg pt (Function.invFunOn_eq (hFim' hz))
  have hFd : DifferentiableOn ℂ (localCoord F) D0 := fun z hz =>
    (hF.1.2.2.2.2 z (hptD z hz) (hFne z hz)).differentiableWithinAt
  have hψ0d : DifferentiableOn ℂ ψ0 D0 := hinvd.comp hFd hFim'
  have hψ0i : InjOn ψ0 D0 := by
    intro a ha b hb hab
    have h1 : F (pt a) = F (pt b) := by rw [← hψ0e a ha, ← hψ0e b hb, hab]
    exact OnePoint.coe_injective (hF.1.2.2.1.injOn (hptD a ha) (hptD b hb) h1)
  -- boundary values
  set X : Set ℂ := {z : ℂ | 0 ≤ z.im} ∩ Metric.ball (x : ℂ) r with hX
  have hXD : X ⊆ closure D0 := by
    intro z hz
    have h1 : z ∈ closure H0 := by rw [hH0, Complex.closure_setOfPred_lt_im]; exact hz.1
    rw [hD0, inter_comm]
    exact Metric.isOpen_ball.inter_closure ⟨hz.2, h1⟩
  have hD0X : D0 ⊆ X := fun z hz => ⟨show 0 ≤ z.im from (show 0 < z.im from hz.1).le, hz.2⟩
  have hfc : ContinuousOn (fun ζ : ℂ => f (pt ζ)) (Metric.closedBall (0 : ℂ) 1) :=
    hf.2.comp OnePoint.continuous_coe.continuousOn fun ζ hζ =>
      ArcNonconstancy.image_closedBall_subset ⟨ζ, hζ, rfl⟩
  have hcl : ∀ y : ℂ, y ∈ X → ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, MapClusterPt ζ (𝓝[D0] y) ψ0 →
      f (pt ζ) = F (pt y) := by
    intro y hy ζ hζ hc
    have hne : (𝓝[D0] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hXD hy)
    have h1 : MapClusterPt (f (pt ζ)) (𝓝[D0] y) ((fun w => f (pt w)) ∘ ψ0) := by
      refine hc.tendsto_comp' ?_
      refine (hfc ζ hζ).tendsto.mono_left (le_inf inf_le_left ?_)
      refine inf_le_right.trans (le_principal_iff.2 (mem_map.2 ?_))
      exact mem_of_superset self_mem_nhdsWithin fun w hw => Metric.ball_subset_closedBall (hψ0b w hw)
    have h2 : Tendsto ((fun w => f (pt w)) ∘ ψ0) (𝓝[D0] y) (𝓝 (F (pt y))) := by
      have h3 : Tendsto (fun w => F (pt w)) (𝓝[D0] y) (𝓝 (F (pt y))) :=
        (hFpt y hy.1).mono_left (nhdsWithin_mono _ (hD0X.trans inter_subset_left))
      exact h3.congr' (eventually_mem_nhdsWithin.mono fun w hw => (hψ0e w hw).symm)
    exact eq_of_nhds_neBot (ClusterPt.mono h1 h2)
  have hreal0 : ∀ y : ℝ, (y : ℂ) ∈ Metric.ball (x : ℂ) r → F (pt y) ∈ B.trace := by
    intro y hy
    obtain ⟨hyJ, huy⟩ := hballJ y hy
    rw [show pt (y : ℂ) = realPt y from rfl, c.value y hyJ, her _ (Ioo_subset_Icc_self huy)]
    exact mem_image_of_mem _
      ⟨(mul_pos hκ huy.1).le, (mul_le_mul_of_nonneg_left huy.2.le hκ.le).trans hκτ⟩
  have hlim : ∀ y ∈ X, ∃ w, Tendsto ψ0 (𝓝[D0] y) (𝓝 w) := by
    intro y hy
    rcases (show 0 ≤ y.im from hy.1).eq_or_lt with h0 | h0
    swap
    · exact ⟨ψ0 y, (hψ0d.continuousOn y ⟨h0, hy.2⟩).tendsto⟩
    have hyr : ((y.re : ℝ) : ℂ) = y := Complex.ext rfl (by simpa using h0)
    refine limit_exists hψ0d.continuousOn (fun δ _ => (hD0c.inter (convex_ball _ _)).isPreconnected)
      (mem_closure_iff_nhdsWithin_neBot.1 (hXD hy))
      (fun w hw => Metric.ball_subset_closedBall (hψ0b w hw)) hf (q := F (pt y)) fun ζ hζ hc => ?_
    have h1 := hcl y hy ζ hζ hc
    refine ⟨le_antisymm (mem_closedBall_zero_iff.1 hζ) (not_lt.1 fun hlt => ?_), h1⟩
    refine hVB (hfV ζ (mem_ball_zero_iff.2 hlt)) ?_
    rw [h1, ← hyr]
    exact hreal0 y.re (by rw [hyr]; exact hy.2)
  set Ψ : ℂ → ℂ := extendFrom D0 ψ0 with hΨ
  have hΨc : ContinuousOn Ψ X := continuousOn_extendFrom hXD hlim
  have hΨD : ∀ z ∈ D0, Ψ z = ψ0 z := fun z hz =>
    extendFrom_eq (subset_closure hz) (hψ0d.continuousOn z hz)
  have hΨt : ∀ y ∈ X, Tendsto ψ0 (𝓝[D0] y) (𝓝 (Ψ y)) := fun y hy => tendsto_extendFrom (hlim y hy)
  have hΨb : ∀ y ∈ X, Ψ y ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro y hy
    have hne : (𝓝[D0] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hXD hy)
    exact Metric.isClosed_closedBall.mem_of_tendsto (hΨt y hy)
      (eventually_mem_nhdsWithin.mono fun w hw => Metric.ball_subset_closedBall (hψ0b w hw))
  have hΨf : ∀ y ∈ X, f (pt (Ψ y)) = F (pt y) := by
    intro y hy
    have hne : (𝓝[D0] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hXD hy)
    exact hcl y hy _ (hΨb y hy) (hΨt y hy).mapClusterPt
  have hΨ1 : ∀ y : ℝ, (y : ℂ) ∈ Metric.ball (x : ℂ) r → ‖Ψ y‖ = 1 := by
    intro y hy
    have hyX : (y : ℂ) ∈ X := ⟨by simp, hy⟩
    refine le_antisymm (mem_closedBall_zero_iff.1 (hΨb _ hyX)) (not_lt.1 fun hlt => ?_)
    refine hVB (hfV _ (mem_ball_zero_iff.2 hlt)) ?_
    rw [hΨf _ hyX]
    exact hreal0 y hy
  -- rotate and shrink
  have hxX : (x : ℂ) ∈ X := ⟨by simp, Metric.mem_ball_self hr⟩
  obtain ⟨ζ0, hζ0n, hζ0⟩ : ∃ ζ0 : ℂ, ‖ζ0‖ = 1 ∧ Ψ x ≠ ζ0 := by
    by_cases h : Ψ x = 1
    · exact ⟨-1, by simp, by rw [h]; norm_num⟩
    · exact ⟨1, by simp, h⟩
  have h4 : ∀ᶠ z in 𝓝[X] (x : ℂ), Ψ z ≠ ζ0 :=
    (hΨc x hxX).tendsto.eventually (isOpen_compl_singleton.mem_nhds hζ0)
  obtain ⟨r4, hr4, h4'⟩ := Metric.mem_nhdsWithin_iff.1 h4
  set s : ℝ := min r4 r with hsdef
  have hs : 0 < s := lt_min hr4 hr
  have hsr : s ≤ r := min_le_right _ _
  set D1 : Set ℂ := H0 ∩ Metric.ball (x : ℂ) s with hD1
  set X1 : Set ℂ := {z : ℂ | 0 ≤ z.im} ∩ Metric.ball (x : ℂ) s with hX1
  have hD1o : IsOpen D1 := hH0o.inter Metric.isOpen_ball
  have hD10 : D1 ⊆ D0 := inter_subset_inter_right _ (Metric.ball_subset_ball hsr)
  have hX10 : X1 ⊆ X := inter_subset_inter_right _ (Metric.ball_subset_ball hsr)
  have hD1X : D1 ⊆ X1 := fun z hz => ⟨show 0 ≤ z.im from (show 0 < z.im from hz.1).le, hz.2⟩
  have hΨζ : ∀ z ∈ X1, Ψ z / ζ0 ≠ 1 := by
    intro z hz h
    have hζ00 : ζ0 ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hζ0n; exact one_ne_zero hζ0n.symm
    rw [div_eq_one_iff_eq hζ00] at h
    exact h4' ⟨Metric.ball_subset_ball (min_le_left _ _) hz.2, hX10 hz⟩ h
  have hζ00 : ζ0 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hζ0n; exact one_ne_zero hζ0n.symm
  set ψ : ℂ → ℂ := fun z => N7_4.cayleyℂ (Ψ z / ζ0) with hψdef
  have hψpt : ∀ z ∈ X1, ζ0 * N9_4Redraw.mC (pt (ψ z)) = Ψ z := by
    intro z hz
    have h1 : pt (ψ z) = N7_4.cayley (Ψ z / ζ0) := by
      rw [N7_4.cayley, if_neg (hΨζ z hz)]
    have h2 : Ψ z / ζ0 ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_div, hζ0n, div_one]
      exact mem_closedBall_zero_iff.1 (hΨb z (hX10 hz))
    rw [h1, N9_4Redraw.mC_cayley h2, mul_div_cancel₀ _ hζ00]
  have hψc : ContinuousOn ψ X1 := by
    intro z hz
    have h1 : ContinuousWithinAt (fun z => Ψ z / ζ0) X1 z := ((hΨc z (hX10 hz)).mono hX10).div_const _
    refine ((continuousWithinAt_const.mul (continuousWithinAt_const.add h1)).div
      (continuousWithinAt_const.sub h1) (sub_ne_zero.2 (hΨζ z hz).symm) :)
  have hψd : DifferentiableOn ℂ ψ D1 := by
    intro z hz
    have h1 : DifferentiableWithinAt ℂ (fun z => Ψ z / ζ0) D1 z := by
      refine ((hψ0d.mono hD10 z hz).div_const ζ0).congr (fun w hw => ?_) ?_
      · rw [hΨD w (hD10 hw)]
      · rw [hΨD z (hD10 hz)]
    exact (((differentiableWithinAt_const _).add h1).const_mul _).div ((differentiableWithinAt_const _).sub h1)
      (sub_ne_zero.2 (hΨζ z (hD1X hz)).symm)
  have him : ∀ w : ℂ, (N7_4.cayleyℂ w).im = (1 - Complex.normSq w) / Complex.normSq (1 - w) := by
    intro w
    unfold N7_4.cayleyℂ
    rw [Complex.div_im]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.normSq_apply]
    ring
  have hψH : MapsTo ψ D1 H0 := by
    intro z hz
    have h1 : ‖Ψ z / ζ0‖ < 1 := by
      rw [norm_div, hζ0n, div_one, hΨD z (hD10 hz)]
      exact mem_ball_zero_iff.1 (hψ0b z (hD10 hz))
    show 0 < (ψ z).im
    rw [hψdef]
    simp only [him]
    refine div_pos ?_ (Complex.normSq_pos.2 (sub_ne_zero.2 (hΨζ z (hD1X hz)).symm))
    rw [Complex.normSq_eq_norm_sq]
    have := norm_nonneg (Ψ z / ζ0)
    nlinarith
  have hψr : ∀ y : ℝ, (y : ℂ) ∈ Metric.ball (x : ℂ) s → (ψ y).im = 0 := by
    intro y hy
    rw [hψdef]
    simp only [him]
    rw [Complex.normSq_eq_norm_sq, norm_div, hζ0n, div_one, hΨ1 y (Metric.ball_subset_ball hsr hy)]
    norm_num
  have hψi : InjOn ψ D1 := by
    intro a ha b hb hab
    refine hψ0i (hD10 ha) (hD10 hb) ?_
    rw [← hΨD a (hD10 ha), ← hΨD b (hD10 hb), ← hψpt a (hD1X ha), ← hψpt b (hD1X hb), hab]
  -- the chart of `B`
  set G : SphereMap := fun p => f (pt (ζ0 * N9_4Redraw.mC p)) with hGdef
  have hGψ : ∀ z ∈ X1, G (pt (ψ z)) = F (pt z) := by
    intro z hz
    rw [hGdef]
    simp only
    rw [hψpt z hz, hΨf z (hX10 hz)]
  have hmb : ∀ w : ℂ, ‖ζ0 * w‖ = ‖w‖ := fun w => by rw [norm_mul, hζ0n, one_mul]
  have hmD : ∀ p ∈ half, ζ0 * N9_4Redraw.mC p ∈ Metric.ball (0 : ℂ) 1 := by
    intro p hp
    rw [mem_ball_zero_iff, hmb]
    exact N9_4Redraw.norm_mC_lt hp
  have hG : Extended G half V := by
    refine ⟨⟨N1_2.isRegion_half, hf.1.2.1, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro p hp
      exact hfV _ (hmD p hp)
    · intro p hp p' hp' h
      have h1 := hf.1.2.2.1.injOn (hdisc _ (hmD p hp)) (hdisc _ (hmD p' hp')) h
      have h2 := mul_left_cancel₀ hζ00 (OnePoint.coe_injective h1)
      exact N9_4Redraw.mC_injOn (subset_closure hp) (subset_closure hp') h2
    · intro q hq
      obtain ⟨_, ⟨ζ, hζ, rfl⟩, h⟩ := hf.1.2.2.1.surjOn hq
      have hw : ζ / ζ0 ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_div, hζ0n, div_one]; exact mem_ball_zero_iff.1 hζ
      have hw1 : ζ / ζ0 ≠ 1 := by
        intro h1
        rw [h1, mem_ball_zero_iff, norm_one] at hw
        exact lt_irrefl _ hw
      refine ⟨N7_4.cayley (ζ / ζ0), ?_, ?_⟩
      · rw [N7_4.cayley, if_neg hw1]
        refine ⟨_, show 0 < (N7_4.cayleyℂ (ζ / ζ0)).im from ?_, rfl⟩
        rw [him]
        refine div_pos ?_ (Complex.normSq_pos.2 (sub_ne_zero.2 hw1.symm))
        rw [Complex.normSq_eq_norm_sq]
        have h1 := mem_ball_zero_iff.1 hw
        have := norm_nonneg (ζ / ζ0)
        nlinarith
      · rw [hGdef]
        simp only
        rw [N9_4Redraw.mC_cayley (Metric.ball_subset_closedBall hw), mul_div_cancel₀ _ hζ00]
        exact h
    · have h1 : ContinuousOn (fun p => ζ0 * N9_4Redraw.mC p) half :=
        continuousOn_const.mul (N9_4Redraw.continuousOn_mC.mono subset_closure)
      exact hfc.comp h1 fun p hp => Metric.ball_subset_closedBall (hmD p hp)
    · intro z hz _
      have hz' : 0 < z.im := by
        obtain ⟨w, hw, hwz⟩ := hz
        rwa [OnePoint.coe_injective hwz] at hw
      have hzI : z + Complex.I ≠ 0 := by
        intro h
        have := congrArg Complex.im h
        simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at this
        linarith
      have e : localCoord G = fun w => localCoord f (ζ0 * N9_4Redraw.mC (pt w)) := rfl
      rw [e]
      have h1 : DifferentiableAt ℂ (fun w => ζ0 * N9_4Redraw.mC (pt w)) z := by
        have e1 : (fun w => ζ0 * N9_4Redraw.mC (pt w)) = fun w => ζ0 * ((w - Complex.I) / (w + Complex.I)) := by
          funext w
          rw [N9_4Redraw.mC_pt]
        rw [e1]
        exact ((by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w - Complex.I) z).div
          (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w + Complex.I) z) hzI).const_mul _
      have h2 := hmD (pt z) hz
      have h3 : DifferentiableAt ℂ (localCoord f) (ζ0 * N9_4Redraw.mC (pt z)) :=
        hfd.differentiableAt (Metric.isOpen_ball.mem_nhds h2)
      exact DifferentiableAt.comp (𝕜 := ℂ) (g := localCoord f) z h3 h1
    · have h1 : ContinuousOn (fun p => ζ0 * N9_4Redraw.mC p) (closure half) :=
        continuousOn_const.mul N9_4Redraw.continuousOn_mC
      refine hfc.comp h1 fun p hp => ?_
      rw [mem_closedBall_zero_iff, hmb]
      exact N9_4Redraw.norm_mC_le hp
  -- boundary values increase
  have hR : IsRealBoundaryConformal ψ x s := by
    refine ⟨hψd, hψc, fun z hz hz0 => ?_, hψH, hψi⟩
    have hzr : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simpa using hz0.symm)
    rw [← hzr]
    exact hψr z.re (by rwa [hzr])
  set g : ℝ → ℝ := fun y => (ψ y).re with hgdef
  set a : ℝ := x - s / 2 with ha
  set b : ℝ := x + s / 2 with hb
  have hIball : ∀ y ∈ Icc a b, (y : ℂ) ∈ Metric.ball (x : ℂ) s := by
    intro y hy
    rw [Metric.mem_ball, Complex.isometry_ofReal.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsw : ∀ y : ℝ, (schwarzReflect ψ y).re = g y := by
    intro y
    simp [schwarzReflect, hgdef]
  have hderiv : ∀ y ∈ Icc a b, HasDerivAt g (deriv (schwarzReflect ψ) y).re y := by
    intro y hy
    have h1 := (hR.differentiableOn_schwarzReflect.differentiableAt
      (Metric.isOpen_ball.mem_nhds (hIball y hy))).hasDerivAt
    have h2 := h1.real_of_complex
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun t => (hsw t).symm)
  have hgc : ContinuousOn g (Icc a b) := fun y hy => (hderiv y hy).continuousAt.continuousWithinAt
  have hgm : StrictMonoOn g (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hgc fun y hy => ?_
    have hy' : y ∈ Icc a b := interior_subset hy
    rw [(hderiv y hy').deriv]
    exact (hR.deriv_schwarzReflect_pos (hIball y hy')).2
  set I : Set ℝ := Ioo a b with hI
  have hIc : I ⊆ Icc a b := Ioo_subset_Icc_self
  have hIX : ∀ y ∈ I, (y : ℂ) ∈ X1 := fun y hy => ⟨by simp, hIball y (hIc hy)⟩
  have hIJ : I ⊆ J := fun y hy => (hballJ y (Metric.ball_subset_ball hsr (hIball y (hIc hy)))).1
  have huI : ∀ y ∈ I, u y ∈ Ioo 0 τ := fun y hy =>
    (hballJ y (Metric.ball_subset_ball hsr (hIball y (hIc hy)))).2
  have hgψ : ∀ y ∈ I, (g y : ℂ) = ψ y := by
    intro y hy
    exact Complex.ext (by simp [hgdef]) (by simpa using (hψr y (hIball y (hIc hy))).symm)
  set gi : ℝ → ℝ := Function.invFunOn g (Icc a b) with hgi
  have hab : a ≤ b := by linarith
  set J' : Set ℝ := g '' I with hJ'
  have hJ'e : J' = Ioo (g a) (g b) := by
    refine Subset.antisymm ?_ (intermediate_value_Ioo hab hgc)
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨hgm (left_mem_Icc.2 hab) (hIc hy) hy.1, hgm (hIc hy) (right_mem_Icc.2 hab) hy.2⟩
  have hgil : ∀ y ∈ Icc a b, gi (g y) = y := fun y hy => hgm.injOn.leftInvOn_invFunOn hy
  have hgiI : ∀ z ∈ J', gi z ∈ I ∧ g (gi z) = z := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hgil y (hIc hy)]
    exact ⟨hy, rfl⟩
  have hgic : ContinuousOn gi J' := by
    refine N9_4Redraw.continuousOn_leftInv (f := g) isCompact_Icc hgc (s := J') (g := gi)
      (fun z hz => hIc (hgiI z hz).1) (fun z hz => (hgiI z hz).2) hgil
  have hgim : StrictMonoOn gi J' := by
    intro z hz z' hz' hzz
    refine (hgm.lt_iff_lt (hIc (hgiI z hz).1) (hIc (hgiI z' hz').1)).1 ?_
    rwa [(hgiI z hz).2, (hgiI z' hz').2]
  have crA : ShoreChart A .left F I u := by
    have hm : StrictMonoOn u J := by simpa [Side.select] using c.mono
    exact ⟨⟨U, hU, hF⟩, isOpen_Ioo, ordConnected_Ioo, c.cont.mono hIJ,
      by simpa [Side.select] using hm.mono hIJ, c.maps.mono_left hIJ, fun y hy => c.value y (hIJ hy)⟩
  have humono : StrictMonoOn u I := by simpa [Side.select] using crA.mono
  set u' : ℝ → ℝ := (fun v => κ * v) ∘ u ∘ gi with hu'
  have huIcc : MapsTo u I (Icc 0 τ) := fun y hy => Ioo_subset_Icc_self (huI y hy)
  have crB : ShoreChart B .left G J' u' := by
    have h1 : MapsTo gi J' I := fun z hz => (hgiI z hz).1
    refine ⟨⟨V, hVcomp, hG⟩, hJ'e ▸ isOpen_Ioo, hJ'e ▸ ordConnected_Ioo, ?_, ?_, ?_, ?_⟩
    · exact continuousOn_const.mul (crA.cont.comp hgic h1)
    · have : StrictMonoOn u' J' := fun z hz z' hz' hzz =>
        mul_lt_mul_of_pos_left (humono (h1 hz) (h1 hz') (hgim hz hz' hzz)) hκ
      simpa [Side.select] using this
    · intro z hz
      have := huI _ (h1 hz)
      exact ⟨mul_pos hκ this.1, (mul_lt_mul_of_pos_left this.2 hκ).trans_le hκτ⟩
    · intro z hz
      have hy := h1 hz
      have h2 : realPt z = pt (ψ (gi z)) := by
        rw [← hgψ _ hy, (hgiI z hz).2]
        rfl
      rw [h2, hGψ _ (hIX _ hy), show pt ((gi z : ℝ) : ℂ) = realPt (gi z) from rfl, crA.value _ hy]
      exact her _ (huIcc hy)
  -- the edge rule, in the two charts, read in the half-disc
  set Wd : Window := ⟨D1, hD1o⟩ with hWd
  have hflat : FlatEdge Wd I := by
    refine ⟨isOpen_Ioo, fun y hy => ⟨s / 2, by linarith, ?_⟩⟩
    have hsub : Metric.ball (y : ℂ) (s / 2) ⊆ Metric.ball (x : ℂ) s := by
      refine Metric.ball_subset_ball' ?_
      rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq]
      have : |y - x| < s / 2 := abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
      linarith
    show D1 ∩ Metric.ball (y : ℂ) (s / 2) = Metric.ball (y : ℂ) (s / 2) ∩ H0
    ext z
    exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, hsub h.1⟩, h.1⟩⟩
  have hcψ : Conf ψ Wd hWin := ⟨hψd, hψi, hψH⟩
  have hcid : Conf id Wd hWin := ⟨differentiableOn_id, injOn_id _, fun z hz => hz.1⟩
  have hnW : ∀ y ∈ I, 𝓝[points Wd] (y : ℂ) ≤ 𝓝[X1] (y : ℂ) := fun y _ => nhdsWithin_mono _ hD1X
  have eψ : EdgeChart ψ Wd hWin I J' g := by
    refine ⟨hcψ, hflat, fun y hy => ⟨mem_image_of_mem _ hy, ?_⟩⟩
    rw [hgψ y hy]
    exact (hψc (y : ℂ) (hIX y hy)).mono_left (hnW y hy)
  have eid : EdgeChart id Wd hWin I I id :=
    ⟨hcid, hflat, fun y hy => ⟨hy, (continuous_id.tendsto (y : ℂ)).mono_left nhdsWithin_le_nhds⟩⟩
  set hfA := chg γ hWin (localCoord F) h with hhA
  set hfB := chg γ hWin (localCoord G) h with hhB
  have rB := (hB.edge .left G J' u' crB (fun _ => 0) continuousOn_const Wd ψ I g eψ).2.2
  have rA := (hA.edge .left F I u crA (fun _ => 0) continuousOn_const Wd id I id eid).2.2
  have hchg : chg γ Wd ψ hfB = chg γ Wd id hfA := by
    have hcfA := MoT.Pf.S18_N4.conf_chart hA.finish crA
    have hcfB := MoT.Pf.S18_N4.conf_chart hB.finish crB
    rw [hhA, hhB, MoT.chg_comp γ hcfB.1 hcψ, MoT.chg_comp γ hcfA.1 hcid]
    have heq : EqOn (localCoord G ∘ ψ) (localCoord F ∘ id) (points Wd) := by
      intro z hz
      show value (G (pt (ψ z))) = value (F (pt z))
      rw [hGψ z (hD1X hz)]
    refine IGBlueprint.Lib.N21_2Fin.pullAdd_congr_window h heq fun z hz => ?_
    have hd := heq.deriv Wd.isOpen hz
    simp only [corr, hd]
  have hlen : ∀ S ⊆ I, MeasurableSet S → qLenOn γ I hfA S = qLenOn γ J' hfB (g '' S) := by
    intro S hS hSm
    have h1 := rB S hS hSm
    have h2 := rA S hS hSm
    rw [regular_zero, add_zero] at h1 h2
    rw [hchg] at h1
    simp only [mul_zero, Real.exp_zero, ENNReal.ofReal_one, setLIntegral_one, image_id] at h1 h2
    rw [h2, edgeLen_half, edgeLen_half] at h1
    exact h1
  -- the two lengths
  have hmsub : ∀ S ⊆ I, MeasurableSet S → wallLen γ h A (u '' S) = qLenOn γ I hfA S := by
    intro S hS hSm
    have h1 := (hA.len .left).2 F I u crA
    have hum : MeasurableSet (u '' S) := hSm.image_of_continuousOn_injOn (crA.cont.mono hS) (crA.injOn.mono hS)
    have h2 := congrArg (fun μ : Measure ℝ => μ (u '' S)) h1
    rw [Measure.restrict_apply hum, inter_eq_left.2 (image_mono hS),
      Measure.map_apply_of_aemeasurable (crA.cont.aemeasurable isOpen_Ioo.measurableSet) hum,
      Measure.restrict_apply' isOpen_Ioo.measurableSet, crA.injOn.preimage_image_inter hS] at h2
    exact h2
  have key : ∀ S ⊆ I, MeasurableSet S →
      wallLen γ h A (u '' S) = wallLen γ h B ((fun v => κ * v) '' (u '' S)) := by
    intro S hS hSm
    have hgS : g '' S ⊆ J' := image_mono hS
    have hgSm : MeasurableSet (g '' S) :=
      hSm.image_of_continuousOn_injOn (hgc.mono (hS.trans hIc)) (hgm.injOn.mono (hS.trans hIc))
    have himg : u' '' (g '' S) = (fun v => κ * v) '' (u '' S) := by
      rw [image_image, image_image]
      refine image_congr fun y hy => ?_
      show κ * u (gi (g y)) = κ * u y
      rw [hgil y (hIc (hS hy))]
    have hBS : wallLen γ h B (u' '' (g '' S)) = qLenOn γ J' hfB (g '' S) := by
      have hJm : MeasurableSet J' := crB.isOpen.measurableSet
      have h1 := (hB.len .left).2 G J' u' crB
      have hum : MeasurableSet (u' '' (g '' S)) :=
        hgSm.image_of_continuousOn_injOn (crB.cont.mono hgS) (crB.injOn.mono hgS)
      have h2 := congrArg (fun μ : Measure ℝ => μ (u' '' (g '' S))) h1
      rw [Measure.restrict_apply hum, inter_eq_left.2 (image_mono hgS),
        Measure.map_apply_of_aemeasurable (crB.cont.aemeasurable hJm) hum,
        Measure.restrict_apply' hJm, crB.injOn.preimage_image_inter hgS] at h2
      exact h2
    rw [hmsub S hS hSm, hlen S hS hSm, ← hBS, himg]
  -- the image of the arc is an open interval
  have hIcJ : Icc a b ⊆ J := fun y hy => (hballJ y (Metric.ball_subset_ball hsr (hIball y hy))).1
  have huc : ContinuousOn u (Icc a b) := c.cont.mono hIcJ
  have hum' : StrictMonoOn u (Icc a b) := by
    have hm : StrictMonoOn u J := by simpa [Side.select] using c.mono
    exact hm.mono hIcJ
  have huIo : u '' I = Ioo (u a) (u b) := by
    refine Subset.antisymm ?_ (intermediate_value_Ioo hab huc)
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨hum' (left_mem_Icc.2 hab) (hIc hy) hy.1, hum' (hIc hy) (right_mem_Icc.2 hab) hy.2⟩
  refine ⟨u '' I, huIo ▸ isOpen_Ioo, ⟨x, ⟨by linarith, by linarith⟩, rfl⟩, ?_, fun T hT hTm => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact huI y hy
  have hIm : MeasurableSet I := measurableSet_Ioo
  set S : Set ℝ := I ∩ u ⁻¹' T with hSdef
  have hSm : MeasurableSet S := by
    have h1 : Measurable (I.piecewise u fun _ => (0 : ℝ)) :=
      (c.cont.mono hIJ).measurable_piecewise continuousOn_const hIm
    have h2 : S = I ∩ (I.piecewise u fun _ => (0 : ℝ)) ⁻¹' T := by
      ext y
      constructor
      · rintro ⟨hy, hyT⟩
        exact ⟨hy, by rw [mem_preimage, piecewise_eq_of_mem _ _ _ hy]; exact hyT⟩
      · rintro ⟨hy, hyT⟩
        rw [mem_preimage, piecewise_eq_of_mem _ _ _ hy] at hyT
        exact ⟨hy, hyT⟩
    rw [h2]
    exact hIm.inter (h1 hTm)
  have huS : u '' S = T := by
    rw [hSdef, image_inter_preimage]
    exact inter_eq_right.2 hT
  rw [← huS]
  exact key S inter_subset_left hSm

/-- **The lengths of a common initial piece agree.** -/
theorem wall_eq {γ : ℝ} {h : PlaneField} {A B : Curve} (hA : Good γ h A) (hB : Good γ h B) {κ τ : ℝ}
    (hκ : 0 < κ) (hτ1 : τ ≤ 1) (hκτ : κ * τ ≤ 1) (her : ∀ v ∈ Icc (0 : ℝ) τ, A.run v = B.run (κ * v)) :
    ((wallLen γ h A).restrict (Ioo 0 τ)).map (fun v => κ * v) = (wallLen γ h B).restrict (Ioo 0 (κ * τ)) := by
  set e : ℝ → ℝ := fun v => κ * v with he
  have hem : Measurable e := measurable_const_mul κ
  set ν := wallLen γ h A with hν
  set ν' := wallLen γ h B with hν'
  set μ1 : Measure ℝ := (ν.restrict (Ioo 0 τ)).map e with hμ1
  set μ2 : Measure ℝ := ν'.restrict (Ioo 0 (κ * τ)) with hμ2
  have hee : ∀ t : ℝ, e (κ⁻¹ * t) = t := fun t => by
    show κ * (κ⁻¹ * t) = t
    rw [← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]
  have hinv : ∀ T : Set ℝ, e ⁻¹' T = (fun v => κ⁻¹ * v) '' T := by
    intro T
    ext v
    constructor
    · intro hv
      exact ⟨e v, hv, show κ⁻¹ * (κ * v) = v by rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]⟩
    · rintro ⟨t, ht, rfl⟩
      rwa [mem_preimage, hee]
  have hemem : ∀ t ∈ Ioo 0 (κ * τ), κ⁻¹ * t ∈ Ioo 0 τ := by
    intro t ht
    refine ⟨mul_pos (inv_pos.2 hκ) ht.1, ?_⟩
    have := mul_lt_mul_of_pos_left ht.2 (inv_pos.2 hκ)
    rwa [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul] at this
  have hmem' : ∀ v ∈ Ioo 0 τ, e v ∈ Ioo 0 (κ * τ) := fun v hv =>
    ⟨mul_pos hκ hv.1, mul_lt_mul_of_pos_left hv.2 hκ⟩
  set 𝒱 : Set (Set ℝ) := {W | IsOpen W ∧ W ⊆ Ioo 0 (κ * τ) ∧ ∀ S ⊆ W, MeasurableSet S → μ1 S = μ2 S} with h𝒱
  have hval1 : ∀ S : Set ℝ, MeasurableSet S → e ⁻¹' S ⊆ Ioo 0 τ → μ1 S = ν (e ⁻¹' S) := by
    intro S hSm hS
    rw [hμ1, Measure.map_apply hem hSm, Measure.restrict_apply (hem hSm), inter_eq_left.2 hS]
  have hval2 : ∀ S : Set ℝ, MeasurableSet S → S ⊆ Ioo 0 (κ * τ) → μ2 S = ν' S := by
    intro S hSm hS
    rw [hμ2, Measure.restrict_apply hSm, inter_eq_left.2 hS]
  have hcovA : ∀ v ∈ Ioo 0 τ, v ∈ seen A .left → ∃ W ∈ 𝒱, e v ∈ W := by
    rintro v hv ⟨F, J, u, c, x, hx, rfl⟩
    obtain ⟨W, hWo, hxW, hWsub, hW⟩ := local_length hA hB hκ hτ1 hκτ her c hx hv
    have hWe : ∀ t ∈ e '' W, t ∈ Ioo 0 (κ * τ) := by
      rintro _ ⟨w, hw, rfl⟩
      exact hmem' w (hWsub hw)
    have hopen : IsOpen (e '' W) := (Homeomorph.mulLeft₀ κ hκ.ne').isOpenMap W hWo
    refine ⟨e '' W, ⟨hopen, hWe, fun S hS hSm => ?_⟩, mem_image_of_mem _ hxW⟩
    have hpre : e ⁻¹' S ⊆ W := by
      intro w hw
      obtain ⟨w', hw', hww⟩ := hS hw
      rwa [mul_left_cancel₀ hκ.ne' hww] at hw'
    have hsur : e '' (e ⁻¹' S) = S := image_preimage_eq S fun t => ⟨_, hee t⟩
    rw [hval1 S hSm (hpre.trans hWsub), hval2 S hSm (fun t ht => hWe t (hS ht)),
      hW (e ⁻¹' S) hpre (hem hSm), hsur]
  have hcovB : ∀ t ∈ Ioo 0 (κ * τ), t ∈ seen B .left → ∃ W ∈ 𝒱, t ∈ W := by
    rintro t ht ⟨F, J, u, c, x, hx, rfl⟩
    have hτ' : κ⁻¹ * (κ * τ) = τ := by rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]
    have her' : ∀ w ∈ Icc (0 : ℝ) (κ * τ), B.run w = A.run (κ⁻¹ * w) := by
      intro w hw
      have h1 : κ⁻¹ * w ∈ Icc 0 τ := by
        refine ⟨mul_nonneg (inv_nonneg.2 hκ.le) hw.1, ?_⟩
        have := mul_le_mul_of_nonneg_left hw.2 (inv_nonneg.2 hκ.le)
        rwa [hτ'] at this
      rw [her _ h1]
      exact congrArg B.run (hee w).symm
    obtain ⟨W, hWo, hxW, hWsub, hW⟩ :=
      local_length hB hA (inv_pos.2 hκ) hκτ (by rw [hτ']; exact hτ1) her' c hx ht
    refine ⟨W, ⟨hWo, hWsub, fun S hS hSm => ?_⟩, hxW⟩
    have h1 : e ⁻¹' S ⊆ Ioo 0 τ := by
      rw [hinv]
      rintro _ ⟨w, hw, rfl⟩
      exact hemem w (hWsub (hS hw))
    rw [hval1 S hSm h1, hval2 S hSm (hS.trans hWsub), hW S hS hSm, hinv]
  -- a countable subcover
  obtain ⟨𝒯, h𝒯c, h𝒯⟩ := TopologicalSpace.isOpen_iUnion_countable (fun W : 𝒱 => (W : Set ℝ)) fun W => W.2.1
  set R : Set ℝ := ⋃ W ∈ 𝒯, (W : Set ℝ) with hR
  have hRm : MeasurableSet R := MeasurableSet.biUnion h𝒯c fun W _ => W.2.1.measurableSet
  have hmemR : ∀ (t : ℝ) (W : Set ℝ), W ∈ 𝒱 → t ∈ W → t ∈ R := by
    intro t W hW ht
    rw [h𝒯]
    exact mem_iUnion.2 ⟨⟨W, hW⟩, ht⟩
  have heq : μ1.restrict R = μ2.restrict R := by
    rw [hR, Measure.restrict_biUnion_congr h𝒯c]
    intro W _
    refine Measure.ext fun S hSm => ?_
    rw [Measure.restrict_apply hSm, Measure.restrict_apply hSm]
    exact W.2.2.2 _ inter_subset_right (hSm.inter W.2.1.measurableSet)
  have h1 : μ1 Rᶜ = 0 := by
    rw [hμ1, Measure.map_apply hem hRm.compl, Measure.restrict_apply (hem hRm.compl)]
    refine measure_mono_null ?_ (hA.len .left).1
    intro v hv hseen
    obtain ⟨W, hW, hvW⟩ := hcovA v hv.2 hseen
    exact hv.1 (hmemR _ W hW hvW)
  have h2 : μ2 Rᶜ = 0 := by
    rw [hμ2, Measure.restrict_apply hRm.compl]
    refine measure_mono_null ?_ (hB.len .left).1
    intro t ht hseen
    obtain ⟨W, hW, htW⟩ := hcovB t ht.2 hseen
    exact ht.1 (hmemR _ W hW htW)
  calc μ1 = μ1.restrict R := (Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 h1)).symm
    _ = μ2.restrict R := heq
    _ = μ2 := Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 h2)

end MoT.N23.ConstantWall
