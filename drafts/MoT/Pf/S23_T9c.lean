import MoT.Sec23Words
import MoT.SfcInverse
import IGBlueprint.Lib.SphereRiemann

/-!
# 23.T9: the capacity of a normalized continuum

If the exterior map of a locally connected plane continuum `A` is `F w = a w + b + o(1)`, then `A` has
capacity `‖a‖`: the disc chart `z ↦ F(c / z)` with `c = ‖a‖ / a` sends `0` to `∞`, extends continuously to
the circle, and its reciprocal has derivative `‖a‖⁻¹` at `0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open MoT.Pf.S23_C1 (out mem_poleComp expansion exterior_unique)

namespace MoT.Pf.S23_T9c

lemma den_ne {p z : ℂ} (hp : ‖p‖ < 1) (hz : ‖z‖ ≤ 1) : 1 + (starRingEnd ℂ) p * z ≠ 0 := by
  intro h
  have h1 : ‖(starRingEnd ℂ) p * z‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt hp
  have h2 : (starRingEnd ℂ) p * z = -1 := by linear_combination h
  rw [h2, norm_neg, norm_one] at h1
  exact lt_irrefl _ h1

/-- The disc automorphism taking `0` to `p`. -/
def mob (p z : ℂ) : ℂ := (z + p) / (1 + (starRingEnd ℂ) p * z)

lemma mob_maps {p : ℂ} (hp : ‖p‖ < 1) : MapsTo (mob p) (ball 0 1) (ball 0 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz ⊢
  have hd := den_ne hp hz.le
  rw [mob, norm_div, div_lt_one (norm_pos_iff.2 hd)]
  refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have key : Complex.normSq (1 + (starRingEnd ℂ) p * z) - Complex.normSq (z + p)
      = (1 - Complex.normSq p) * (1 - Complex.normSq z) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
    ring
  have h1 : ∀ w : ℂ, ‖w‖ < 1 → 0 < 1 - Complex.normSq w := fun w hw => by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  have := mul_pos (h1 p hp) (h1 z hz)
  rw [← key, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at this
  linarith

lemma mob_inv {p z : ℂ} (hp : ‖p‖ < 1) (hz : ‖z‖ < 1) : mob (-p) (mob p z) = z := by
  have hd := den_ne hp hz.le
  have hm : ‖mob p z‖ < 1 := mem_ball_zero_iff.1 (mob_maps hp (mem_ball_zero_iff.2 hz))
  have hd' := den_ne (p := -p) (by rwa [norm_neg]) hm.le
  rw [mob, div_eq_iff hd']
  have key : mob p z * (1 + (starRingEnd ℂ) p * z) = z + p := div_mul_cancel₀ _ hd
  rw [map_neg]
  linear_combination key

lemma mob_diff {p z : ℂ} (hp : ‖p‖ < 1) (hz : ‖z‖ ≤ 1) : DifferentiableAt ℂ (mob p) z :=
  (differentiableAt_id.add_const p).div ((differentiableAt_id.const_mul _).const_add 1) (den_ne hp hz)

lemma mem_disc {z : ℂ} : pt z ∈ disc ↔ z ∈ ball (0 : ℂ) 1 :=
  OnePoint.coe_injective.mem_set_image

/-- A chart of the disc stays a chart after an automorphism of the disc. -/
lemma extended_comp {f : SphereMap} {U : Region} (hf : Extended f disc U) {s t : ℂ → ℂ}
    (hs : MapsTo s (ball 0 1) (ball 0 1)) (ht : MapsTo t (ball 0 1) (ball 0 1))
    (hst : ∀ z ∈ ball (0 : ℂ) 1, s (t z) = z) (hts : ∀ z ∈ ball (0 : ℂ) 1, t (s z) = z)
    (hd : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ s z) :
    Extended (f ∘ OnePoint.map s) disc U := by
  obtain ⟨⟨hD, hU, hbij, hcont, hdiff⟩, hcl⟩ := hf
  have hS : ∀ z : ℂ, OnePoint.map s (pt z) = pt (s z) := fun z => rfl
  have hmaps : MapsTo (OnePoint.map s) disc disc := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_disc.2 (hs hz)
  have hSbij : BijOn (OnePoint.map s) disc disc := by
    refine ⟨hmaps, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
      have h' : s z = s w := OnePoint.coe_injective h
      rw [← hts z hz, h', hts w hw]
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨pt (t z), mem_disc.2 (ht hz), by rw [hS, hst z hz]⟩
  have hsub : closure disc ⊆ pt '' closedBall (0 : ℂ) 1 := SphereRiemann.closure_disc_subset
  have hSc : ContinuousOn (OnePoint.map s) (closure disc) := by
    refine ContinuousOn.mono ?_ hsub
    rintro _ ⟨z, hz, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    refine (OnePoint.isOpenEmbedding_coe.continuousAt_iff).1 ?_
    exact OnePoint.continuous_coe.continuousAt.comp (hd z (mem_closedBall_zero_iff.1 hz)).continuousAt
  have hScl : MapsTo (OnePoint.map s) (closure disc) (closure disc) := fun x hx =>
    closure_mono hmaps.image_subset (hSc.image_closure (mem_image_of_mem _ hx))
  refine ⟨⟨hD, hU, hbij.comp hSbij, hcont.comp (hSc.mono subset_closure) hmaps, fun z hz hne => ?_⟩,
    hcl.comp hSc hScl⟩
  have hz' : z ∈ ball (0 : ℂ) 1 := mem_disc.1 hz
  exact (hdiff (s z) (mem_disc.2 (hs hz')) hne).comp z (hd z (mem_ball_zero_iff.1 hz').le)

/-- The chart of the unbounded component with `0 ↦ ∞` is `z ↦ F (u / z)` for a unit `u`. -/
lemma exists_chart {A : Set ℂ} (hA : IsCompact A) (hc : IsConnected A) (hl : LocallyConnectedSpace A)
    (hn : A.Nontrivial) {F : ℂ → ℂ} {a b : ℂ} (h : MoT.Sec23.IsExtMap A F a b) :
    ∃ f : SphereMap, ∃ u : ℂ, ‖u‖ = 1 ∧ Extended f disc (unboundedComp A) ∧ f (pt 0) = pole ∧
      ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → f (pt z) = pt (F (u * z⁻¹)) := by
  obtain ⟨ha, hFd, hFi, hFim, hFb⟩ := h
  have hpole : pole ∈ (pt '' A)ᶜ := OnePoint.infty_notMem_image_coe
  have hlc : LocallyConnectedSpace (pt '' A) :=
    (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage A).symm.isOpenEmbedding.locallyConnectedSpace
  obtain ⟨f0, hf0⟩ := SphereRiemann.exists_extended (F := pt '' A) (U := unboundedComp A)
    (hA.image OnePoint.continuous_coe) (hc.image _ OnePoint.continuous_coe.continuousOn)
    (hn.image OnePoint.coe_injective) hlc ⟨pole, hpole, rfl⟩
  -- move the preimage of `∞` to the centre
  obtain ⟨q, hq, hq0⟩ := hf0.1.2.2.1.surjOn (show pole ∈ unboundedComp A from mem_connectedComponentIn hpole)
  obtain ⟨p, hp, rfl⟩ := hq
  have hp1 : ‖p‖ < 1 := mem_ball_zero_iff.1 hp
  have hp2 : ‖-p‖ < 1 := by rwa [norm_neg]
  set f1 := f0 ∘ OnePoint.map (mob p) with hf1
  have hext : Extended f1 disc (unboundedComp A) :=
    extended_comp hf0 (mob_maps hp1) (mob_maps hp2)
      (fun z hz => by
        have := mob_inv hp2 (mem_ball_zero_iff.1 hz)
        rwa [neg_neg] at this)
      (fun z hz => mob_inv hp1 (mem_ball_zero_iff.1 hz))
      (fun z hz => mob_diff hp1 hz)
  have h10 : f1 (pt 0) = pole := by
    have : mob p 0 = p := by simp [mob]
    show f0 (pt (mob p 0)) = pole
    rw [this]; exact hq0
  have hext' := hext
  obtain ⟨⟨-, -, hbij, hcont, hdiff⟩, -⟩ := hext
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  -- away from the centre the chart is finite
  have hfin : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → f1 (pt z) = pt (value (f1 (pt z))) ∧ value (f1 (pt z)) ∈ out A := by
    intro z hz hz0
    have hne : f1 (pt z) ≠ pole := fun hh => hz0 <| OnePoint.coe_injective <|
      hbij.injOn (mem_disc.2 hz) (mem_disc.2 h00) (hh.trans h10.symm)
    obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 hne
    have hy' : f1 (pt z) = pt y := hy.symm
    have hU := hbij.mapsTo (mem_disc.2 hz)
    rw [hy'] at hU ⊢
    exact ⟨rfl, (mem_poleComp hA y).1 hU⟩
  have hld : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → DifferentiableAt ℂ (localCoord f1) z := by
    intro z hz hz0
    refine hdiff z (mem_disc.2 hz) ?_
    rw [(hfin z hz hz0).1]
    exact OnePoint.coe_ne_infty _
  set F1 : ℂ → ℂ := fun w => value (f1 (pt w⁻¹)) with hF1
  have hinv : ∀ w : ℂ, 1 < ‖w‖ → w⁻¹ ∈ ball (0 : ℂ) 1 ∧ w⁻¹ ≠ 0 := fun w hw => by
    refine ⟨?_, inv_ne_zero (norm_pos_iff.1 (one_pos.trans hw))⟩
    rw [mem_ball_zero_iff, norm_inv]
    exact inv_lt_one_of_one_lt₀ hw
  have hF1d : DifferentiableOn ℂ F1 {w | 1 < ‖w‖} := fun w hw =>
    ((hld _ (hinv w hw).1 (hinv w hw).2).comp w
      (differentiableAt_inv (norm_pos_iff.1 (one_pos.trans hw)))).differentiableWithinAt
  have hF1i : InjOn F1 {w | 1 < ‖w‖} := by
    intro w hw w' hw' hh
    have e : f1 (pt w⁻¹) = f1 (pt w'⁻¹) := by
      rw [(hfin _ (hinv w hw).1 (hinv w hw).2).1, (hfin _ (hinv w' hw').1 (hinv w' hw').2).1]
      exact congrArg pt hh
    exact inv_injective <| OnePoint.coe_injective <|
      hbij.injOn (mem_disc.2 (hinv w hw).1) (mem_disc.2 (hinv w' hw').1) e
  have hF1im : F1 '' {w | 1 < ‖w‖} = {w | w ∈ Aᶜ ∧ ¬ Bornology.IsBounded (connectedComponentIn Aᶜ w)} := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact (hfin _ (hinv w hw).1 (hinv w hw).2).2
    · obtain ⟨q, ⟨z, hz, rfl⟩, hq⟩ := hbij.surjOn
        (show pt y ∈ unboundedComp A from (mem_poleComp hA y).2 hy)
      have hz0 : z ≠ 0 := by
        rintro rfl
        rw [h10] at hq
        exact OnePoint.infty_ne_coe y hq
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
      refine ⟨z⁻¹, ?_, ?_⟩
      · show 1 < ‖z⁻¹‖
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.2 hz0)).2 hz1
      · simp only [hF1, inv_inv, hq]
        rfl
  -- the expansion at `∞` of the new exterior map
  obtain ⟨v, hv⟩ := hc.nonempty
  set g : ℂ → ℂ := fun z => if z = 0 then 0 else (localCoord f1 z - v)⁻¹ with hg
  have hg0 : g 0 = 0 := ite_eq_left rfl
  have hgz : ∀ z : ℂ, z ≠ 0 → g z = (localCoord f1 z - v)⁻¹ := fun z hz => ite_eq_right hz
  have hsubv : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → localCoord f1 z - v ≠ 0 := fun z hz hz0 =>
    sub_ne_zero.2 fun hh => (hfin z hz hz0).2.1 (by have e : value (f1 (pt z)) = v := hh; rw [e]; exact hv)
  have hgne : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → g z ≠ 0 := fun z hz hz0 => by
    rw [hgz z hz0]; exact inv_ne_zero (hsubv z hz hz0)
  have hgd : DifferentiableOn ℂ g (ball 0 1) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (isOpen_ball.mem_nhds h00)).1 ⟨fun z hz => ?_, ?_⟩
    · have hz0 : z ≠ 0 := hz.2
      have h1 : DifferentiableAt ℂ (fun y => (localCoord f1 y - v)⁻¹) z :=
        ((hld z hz.1 hz0).sub_const v).inv (hsubv z hz.1 hz0)
      refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [isOpen_ne.mem_nhds hz0] with y hy using hgz y hy
    · rw [← continuousWithinAt_compl_self, ContinuousWithinAt, hg0]
      have hat : ContinuousAt (fun z => f1 (pt z)) 0 :=
        (hcont.continuousAt (SphereRiemann.isRegion_disc.1.mem_nhds (mem_disc.2 h00))).comp
          OnePoint.continuous_coe.continuousAt
      have h1 : Tendsto (fun z => f1 (pt z)) (𝓝[≠] 0) (𝓝 pole) :=
        h10 ▸ hat.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun z => pt (localCoord f1 z)) (𝓝[≠] 0) (𝓝 pole) := by
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h00)]
          with z hz0 hz using (hfin z hz hz0).1
      have h3 : Tendsto (localCoord f1) (𝓝[≠] 0) (Bornology.cobounded ℂ) := by
        rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
        exact tendsto_comap_iff.2 h2
      have h4 : Tendsto (fun z => ‖localCoord f1 z - v‖) (𝓝[≠] 0) atTop := by
        refine tendsto_atTop_mono (fun z => norm_sub_norm_le _ _) ?_
        exact tendsto_atTop_add_const_right _ _ (tendsto_norm_cobounded_atTop.comp h3)
      have h5 : Tendsto (fun z => (localCoord f1 z - v)⁻¹) (𝓝[≠] 0) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp only [norm_inv]
        exact tendsto_inv_atTop_zero.comp h4
      refine h5.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz using (hgz z hz).symm
  have hgi : InjOn g (ball 0 1) := by
    intro z hz w hw hh
    by_cases hz0 : z = 0
    · by_contra hzw
      have hw0 : w ≠ 0 := fun h => hzw (hz0.trans h.symm)
      rw [hz0, hg0] at hh
      exact hgne w hw hw0 hh.symm
    by_cases hw0 : w = 0
    · rw [hw0, hg0] at hh
      exact absurd hh (hgne z hz hz0)
    rw [hgz z hz0, hgz w hw0, inv_inj, sub_left_inj] at hh
    have e : f1 (pt z) = f1 (pt w) := by
      rw [(hfin z hz hz0).1, (hfin w hw hw0).1]; exact congrArg pt hh
    exact OnePoint.coe_injective (hbij.injOn (mem_disc.2 hz) (mem_disc.2 hw) e)
  have hgc : deriv g 0 ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hgd hgi h00
  obtain ⟨b1, hb1⟩ := expansion hgd hg0 hgne hgc v
  have hF1b : Tendsto (fun w => F1 w - (deriv g 0)⁻¹ * w) (Bornology.cobounded ℂ) (𝓝 b1) := by
    refine hb1.congr' ?_
    filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop 1] with w hw
    rw [hgz _ (hinv w hw).2, inv_inv, add_sub_cancel]
    rfl
  obtain ⟨u, hu, heq⟩ := exterior_unique hA hc hn ha (inv_ne_zero hgc) hFd hF1d hFi hF1i hFim hF1im hFb hF1b
  refine ⟨f1, u, hu, hext', h10, fun z hz hz0 => ?_⟩
  have hw : 1 < ‖z⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.2 hz0)).2 (mem_ball_zero_iff.1 hz)
  have e := heq hw
  simp only [hF1, inv_inv] at e
  rw [(hfin z hz hz0).1, e]

theorem hasCap_of_isNormalizer {A : Set ℂ} (hA : IsCompact A) (hc : IsConnected A)
    (hl : LocallyConnectedSpace A) (hn : A.Nontrivial) {z a b : ℂ}
    (h : MoT.Sec23.IsNormalizer A z a b) : MoT.Sfc.HasCap A ‖a‖ := by
  obtain ⟨F, hF, -⟩ := h
  have ha : a ≠ 0 := hF.1
  have hb := hF.2.2.2.2
  have han : 0 < ‖a‖ := norm_pos_iff.2 ha
  have han' : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 han.ne'
  obtain ⟨f1, u, hu, hext, h10, hf1⟩ := exists_chart hA hc hl hn hF
  have hu0 : u ≠ 0 := norm_pos_iff.1 (by rw [hu]; exact one_pos)
  -- the turn which makes the derivative positive
  set c : ℂ := (‖a‖ : ℂ) / a with hcdef
  have hc1 : ‖c‖ = 1 := by
    rw [hcdef, norm_div, Complex.norm_real, Real.norm_of_nonneg han.le, div_self han.ne']
  have hc0 : c ≠ 0 := div_ne_zero han' ha
  set ν : ℂ := u / c with hν
  have hν1 : ‖ν‖ = 1 := by rw [hν, norm_div, hu, hc1, div_one]
  have hν0 : ν ≠ 0 := div_ne_zero hu0 hc0
  have hrot : ∀ μ : ℂ, ‖μ‖ = 1 → MapsTo (fun z => μ * z) (ball (0 : ℂ) 1) (ball 0 1) := by
    intro μ hμ z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rwa [norm_mul, hμ, one_mul]
  set f := f1 ∘ OnePoint.map (fun z => ν * z) with hfdef
  have hfext : Extended f disc (unboundedComp A) :=
    extended_comp hext (hrot ν hν1) (hrot ν⁻¹ (by rw [norm_inv, hν1, inv_one]))
      (fun z _ => mul_inv_cancel_left₀ hν0 z) (fun z _ => inv_mul_cancel_left₀ hν0 z)
      (fun z _ => differentiableAt_id.const_mul _)
  have hf0 : f (pt 0) = pole := by
    show f1 (pt (ν * 0)) = pole
    rw [mul_zero]; exact h10
  have hfz : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → f (pt z) = pt (F (c * z⁻¹)) := by
    intro z hz hz0
    show f1 (pt (ν * z)) = pt (F (c * z⁻¹))
    rw [hf1 _ (hrot ν hν1 hz) (mul_ne_zero hν0 hz0)]
    congr 2
    rw [hν]
    field_simp
  set g : ℂ → ℂ := localCoord (invert ∘ f) with hg
  have hg0 : g 0 = 0 := by
    show value (invert (f (pt 0))) = 0
    rw [hf0]; rfl
  have hinv : ∀ w : ℂ, value (invert (pt w)) = w⁻¹ := by
    intro w
    show value (if w = 0 then pole else pt w⁻¹) = w⁻¹
    split
    · next h => rw [h, inv_zero]; rfl
    · rfl
  have hgz : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → g z = (F (c * z⁻¹))⁻¹ := by
    intro z hz hz0
    show value (invert (f (pt z))) = _
    rw [hfz z hz hz0, hinv]
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hw : Tendsto (fun z : ℂ => c * z⁻¹) (𝓝[≠] 0) (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simp only [norm_mul, hc1, one_mul]
    exact tendsto_norm_cobounded_atTop.comp tendsto_inv₀_nhdsNE_zero
  have hlim : Tendsto (fun z : ℂ => F (c * z⁻¹) * z) (𝓝[≠] 0) (𝓝 (‖a‖ : ℂ)) := by
    have h1 : Tendsto (fun z : ℂ => (F (c * z⁻¹) - a * (c * z⁻¹)) * z + a * c) (𝓝[≠] 0)
        (𝓝 (b * 0 + a * c)) :=
      ((hb.comp hw).mul (tendsto_id.mono_left nhdsWithin_le_nhds)).add tendsto_const_nhds
    have e : b * 0 + a * c = (‖a‖ : ℂ) := by rw [mul_zero, zero_add, hcdef, mul_div_cancel₀ _ ha]
    rw [e] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz
    field_simp
    ring
  have hder : HasDerivAt g (‖a‖ : ℂ)⁻¹ 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine (hlim.inv₀ han').congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h00)]
      with z hz0 hz
    rw [slope_def_field, sub_zero, hg0, sub_zero, hgz z hz hz0, mul_inv, div_eq_mul_inv]
  refine ⟨han, f, hfext, hf0, ?_⟩
  rw [hder.deriv, Real.exp_neg, Real.exp_log han, Complex.ofReal_inv]

end MoT.Pf.S23_T9c
