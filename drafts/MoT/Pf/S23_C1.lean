import IGBlueprint.Lib.SphereTopology
import InteractingSLE.Foundations.Complex.RiemannMap
import QuantumZipper.Proofs.Complex.KoebeBasic

/-!
# 23.C1: the exterior map of a plane continuum exists and is unique up to rotation

Existence: after `w ↦ 1/(w - v)` with `v ∈ A`, the unbounded component together with `∞` is a simply connected
domain containing `0`; take its Riemann map and invert. Uniqueness: two such maps differ, in the same
coordinates, by an automorphism of the disc fixing `0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric IGBlueprint IGBlueprint.Lib.SphereTopology InteractingSLE

namespace MoT.Pf.S23_C1

/-- The points of the unbounded part of the complement. -/
def out (A : Set ℂ) : Set ℂ := {w | w ∈ Aᶜ ∧ ¬ Bornology.IsBounded (connectedComponentIn Aᶜ w)}

/-- The unbounded part is the planar trace of the sphere component of `∞`. -/
lemma mem_poleComp {K : Set ℂ} (hK : IsCompact K) (w : ℂ) :
    pt w ∈ connectedComponentIn (pt '' K)ᶜ pole ↔ w ∈ out K := by
  have hinj : Function.Injective pt := OnePoint.coe_injective
  have hpole : pole ∈ (pt '' K)ᶜ := OnePoint.infty_notMem_image_coe
  have hsub : ∀ c ∈ connectedComponentIn Kᶜ w, pt c ∈ (pt '' K)ᶜ := fun c hc h =>
    connectedComponentIn_subset _ _ hc (hinj.mem_set_image.1 h)
  constructor
  · intro h
    have hw : w ∈ Kᶜ := fun hk => connectedComponentIn_subset _ _ h (mem_image_of_mem _ hk)
    refine ⟨hw, fun hb => ?_⟩
    set C := connectedComponentIn Kᶜ w with hC
    have hO : IsOpen (pt '' C) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ hK.isClosed.isOpen_compl.connectedComponentIn
    have hcl : closure (pt '' C) ⊆ pt '' closure C :=
      closure_minimal (image_mono subset_closure) (hb.isCompact_closure.image OnePoint.continuous_coe).isClosed
    have h1 : connectedComponentIn (pt '' K)ᶜ pole ⊆ pt '' C := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hO
        isClosed_closure.isOpen_compl (disjoint_compl_right_iff_subset.2 subset_closure) (fun x hx => ?_)
        ⟨pt w, h, mem_image_of_mem _ (mem_connectedComponentIn hw)⟩
      by_cases hxc : x ∈ closure (pt '' C)
      · obtain ⟨y, hy, rfl⟩ := hcl hxc
        have hyK : y ∈ Kᶜ := fun hk => connectedComponentIn_subset _ _ hx (mem_image_of_mem _ hk)
        have h2 : IsPreconnected (insert y C) :=
          isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hy subset_closure)
        have h3 := h2.subset_connectedComponentIn (mem_insert_of_mem y (mem_connectedComponentIn hw))
          (insert_subset hyK (connectedComponentIn_subset _ _))
        exact Or.inl (mem_image_of_mem _ (h3 (mem_insert _ _)))
      · exact Or.inr hxc
    exact OnePoint.infty_notMem_image_coe (h1 (mem_connectedComponentIn hpole))
  · rintro ⟨hw, hunb⟩
    have hne : (Bornology.cobounded ℂ ⊓ 𝓟 (connectedComponentIn Kᶜ w)).NeBot := by
      refine inf_principal_neBot_iff.2 fun U hU => ?_
      by_contra h
      exact hunb (Bornology.isBounded_def.2 (mem_of_superset hU fun x hx hxC => h ⟨x, hx, hxC⟩))
    have ht : Tendsto pt (Bornology.cobounded ℂ ⊓ 𝓟 (connectedComponentIn Kᶜ w)) (𝓝 pole) := by
      have hcc : coclosedCompact ℂ = Bornology.cobounded ℂ := by
        rw [coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact]
      exact (hcc ▸ OnePoint.tendsto_coe_infty (X := ℂ)).mono_left inf_le_left
    have hcl : pole ∈ closure (pt '' connectedComponentIn Kᶜ w) :=
      mem_closure_of_tendsto ht (eventually_inf_principal.2 (Eventually.of_forall fun x hx => mem_image_of_mem _ hx))
    have hP : IsPreconnected (insert pole (pt '' connectedComponentIn Kᶜ w)) :=
      (isPreconnected_connectedComponentIn.image pt OnePoint.continuous_coe.continuousOn).subset_closure
        (subset_insert _ _) (insert_subset hcl subset_closure)
    exact hP.subset_connectedComponentIn (mem_insert _ _)
      (insert_subset hpole (image_subset_iff.2 hsub))
      (mem_insert_of_mem _ (mem_image_of_mem _ (mem_connectedComponentIn hw)))

/-- The domain in the coordinate `z = 1/(w - v)`. -/
def dom (A : Set ℂ) (v : ℂ) : Set ℂ := insert 0 {z | z ≠ 0 ∧ v + z⁻¹ ∈ out A}

lemma dom_props {K : Set ℂ} (hK : IsCompact K) (hc : IsConnected K) (hn : K.Nontrivial) {v : ℂ} (hv : v ∈ K) :
    IsOpen (dom K v) ∧ IsConnected (dom K v) ∧ IsSimplyConnected (dom K v) ∧ dom K v ≠ univ := by
  set U := connectedComponentIn (pt '' K)ᶜ pole with hU
  have hpole : pole ∈ (pt '' K)ᶜ := OnePoint.infty_notMem_image_coe
  have e : pt ⁻¹' (toPole v '' U) = dom K v := by
    ext z
    by_cases hz : z = 0
    · have h0 : toPole v pole = pt 0 := by
        have : (Homeomorph.addRight (-v)).onePointCongr pole = pole := rfl
        show invertHomeo ((Homeomorph.addRight (-v)).onePointCongr pole) = pt 0
        rw [this]; exact invert_pole
      subst hz
      exact iff_of_true ⟨pole, mem_connectedComponentIn hpole, h0⟩ (mem_insert _ _)
    · have h1 : toPole v (pt (v + z⁻¹)) = pt z := by
        rw [toPole_apply_pt, add_sub_cancel_left, invert_pt_of_ne (inv_ne_zero hz), inv_inv]
      rw [mem_preimage, ← h1, (toPole v).injective.mem_set_image, hU, mem_poleComp hK]
      simp [dom, hz]
  obtain ⟨h1, h2, h3⟩ := isSimplyConnected_toPole (F := pt '' K) (U := U)
    (hK.image OnePoint.continuous_coe).isClosed (hc.image _ OnePoint.continuous_coe.continuousOn)
    (p := v) (mem_image_of_mem _ hv) ⟨pole, hpole, rfl⟩
  rw [e] at h1 h2 h3
  refine ⟨h1, h2, h3, fun h => ?_⟩
  obtain ⟨w, hw, hwv⟩ := hn.exists_ne v
  have : (w - v)⁻¹ ∈ dom K v := h ▸ mem_univ _
  rcases this with h | ⟨-, h⟩
  · exact sub_ne_zero.2 hwv (inv_eq_zero.1 h)
  · rw [inv_inv, add_sub_cancel] at h
    exact h.1 hw

/-- `F z = a z + b + o(1)` for `F z = v + 1 / g (1/z)`. -/
lemma expansion {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g (ball 0 1)) (h0 : g 0 = 0)
    (hne : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → g ζ ≠ 0) (hc : deriv g 0 ≠ 0) (v : ℂ) :
    ∃ b, Tendsto (fun z => v + (g z⁻¹)⁻¹ - (deriv g 0)⁻¹ * z) (Bornology.cobounded ℂ) (𝓝 b) := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hh : DifferentiableOn ℂ (dslope g 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h00)).2 hd
  set k : ℂ → ℂ := fun ζ => (dslope g 0 ζ)⁻¹ with hk
  have hk0 : DifferentiableAt ℂ k 0 :=
    (hh.differentiableAt (isOpen_ball.mem_nhds h00)).inv (by rwa [dslope_same])
  have ht := (hasDerivAt_iff_tendsto_slope.1 hk0.hasDerivAt).comp (tendsto_inv₀_cobounded' (α := ℂ))
  refine ⟨v + deriv k 0, (tendsto_const_nhds.add ht).congr' ?_⟩
  filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop 1] with z hz
  have hz0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans hz)
  have hkz : k z⁻¹ = z⁻¹ * (g z⁻¹)⁻¹ := by
    simp only [hk, dslope_of_ne g (inv_ne_zero hz0), slope_def_field, h0, sub_zero]
    rw [inv_div, div_eq_mul_inv]
  have hk00 : k 0 = (deriv g 0)⁻¹ := by simp only [hk, dslope_same]
  show v + slope k 0 z⁻¹ = v + (g z⁻¹)⁻¹ - (deriv g 0)⁻¹ * z
  rw [slope_def_field, sub_zero, hkz, hk00, div_inv_eq_mul]
  field_simp
  ring

theorem exterior_exists {A : Set ℂ} (hA : IsCompact A) (hc : IsConnected A) (hn : A.Nontrivial) :
    ∃ (F : ℂ → ℂ) (a b : ℂ), a ≠ 0 ∧ DifferentiableOn ℂ F {z | 1 < ‖z‖} ∧ InjOn F {z | 1 < ‖z‖} ∧
      F '' {z | 1 < ‖z‖} = {w | w ∈ Aᶜ ∧ ¬ Bornology.IsBounded (connectedComponentIn Aᶜ w)} ∧
      Tendsto (fun z => F z - a * z) (Bornology.cobounded ℂ) (𝓝 b) := by
  obtain ⟨v, hv⟩ := hc.nonempty
  obtain ⟨hΩo, hΩc, hΩs, hΩne⟩ := dom_props hA hc hn hv
  have h0Ω : (0 : ℂ) ∈ dom A v := mem_insert _ _
  obtain ⟨φ, hφ, hφ0, hre, -⟩ := exists_isConformalBijection_ball hΩo hΩc hΩs hΩne h0Ω
  obtain ⟨hφd, hφb⟩ : DifferentiableOn ℂ φ (dom A v) ∧ BijOn φ (dom A v) (ball 0 1) := ⟨hφ.1, hφ.2⟩
  set g := Function.invFunOn φ (dom A v) with hg
  have hinv := hφb.invOn_invFunOn
  have hgb : BijOn g (ball 0 1) (dom A v) := (bijOn_comm hinv).2 hφb
  have hg0 : g 0 = 0 := by
    have h : g (φ 0) = 0 := hinv.1 h0Ω
    rwa [hφ0] at h
  have hgD : ∀ w ∈ dom A v, HasDerivAt g (deriv φ w)⁻¹ (φ w) := fun w hw =>
    QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn hΩo hφd hφb.injOn hw
  have hgd : DifferentiableOn ℂ g (ball 0 1) := fun ζ hζ => by
    have h := hgD (g ζ) (hgb.mapsTo hζ)
    rw [show φ (g ζ) = ζ from hinv.2 hζ] at h
    exact h.differentiableAt.differentiableWithinAt
  have hc0 : deriv g 0 ≠ 0 := by
    have h := hgD 0 h0Ω
    rw [hφ0] at h
    rw [h.deriv]
    exact inv_ne_zero fun h => by simp [h] at hre
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hgne : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → g ζ ≠ 0 := fun ζ hζ h0 h =>
    h0 (hgb.injOn hζ h00 (h.trans hg0.symm))
  have hmem : ∀ z : ℂ, 1 < ‖z‖ → z⁻¹ ∈ ball (0 : ℂ) 1 ∧ z⁻¹ ≠ 0 := fun z hz => by
    refine ⟨?_, inv_ne_zero (norm_pos_iff.1 (one_pos.trans hz))⟩
    rw [mem_ball_zero_iff, norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  obtain ⟨b, hb⟩ := expansion hgd hg0 hgne hc0 v
  refine ⟨fun z => v + (g z⁻¹)⁻¹, (deriv g 0)⁻¹, b, inv_ne_zero hc0, ?_, ?_, ?_, hb⟩
  · intro z hz
    have h1 := hmem z hz
    have h2 : DifferentiableAt ℂ (fun z => g z⁻¹) z :=
      (hgd.differentiableAt (isOpen_ball.mem_nhds h1.1)).comp z
        (differentiableAt_inv (norm_pos_iff.1 (one_pos.trans hz)))
    exact ((differentiableAt_const v).add (h2.inv (hgne _ h1.1 h1.2))).differentiableWithinAt
  · intro x hx y hy h
    exact inv_injective (hgb.injOn (hmem x hx).1 (hmem y hy).1 (inv_injective (add_left_cancel h)))
  · apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      have h1 := hmem z hz
      rcases hgb.mapsTo h1.1 with h | ⟨-, h⟩
      · exact absurd h (hgne _ h1.1 h1.2)
      · exact h
    · intro w hw
      have hwv : w - v ≠ 0 := sub_ne_zero.2 fun h => hw.1 (h ▸ hv)
      have hz' : (w - v)⁻¹ ∈ dom A v := by
        refine Or.inr ⟨inv_ne_zero hwv, ?_⟩
        rw [inv_inv, add_sub_cancel]
        exact hw
      set ζ := φ (w - v)⁻¹ with hζ
      have hζb : ζ ∈ ball (0 : ℂ) 1 := hφb.mapsTo hz'
      have hgζ : g ζ = (w - v)⁻¹ := hinv.1 hz'
      have hζ0 : ζ ≠ 0 := fun h => by
        rw [h, hg0] at hgζ
        exact inv_ne_zero hwv hgζ.symm
      refine ⟨ζ⁻¹, ?_, ?_⟩
      · rw [mem_ofPred_eq, norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.2 hζ0)).2 (mem_ball_zero_iff.1 hζb)
      · show v + (g ζ⁻¹⁻¹)⁻¹ = w
        rw [inv_inv, hgζ, inv_inv, add_sub_cancel]

/-- The exterior map in the coordinates of the disc and of `z = 1/(w - v)`. -/
def inner (F : ℂ → ℂ) (v : ℂ) : ℂ → ℂ := fun ζ => if ζ = 0 then 0 else (F ζ⁻¹ - v)⁻¹

lemma inner_props {A : Set ℂ} {F : ℂ → ℂ} {a b v : ℂ} (hv : v ∈ A) (ha : a ≠ 0)
    (hd : DifferentiableOn ℂ F {z | 1 < ‖z‖}) (hi : InjOn F {z | 1 < ‖z‖})
    (him : F '' {z | 1 < ‖z‖} = out A) (hb : Tendsto (fun z => F z - a * z) (Bornology.cobounded ℂ) (𝓝 b)) :
    DifferentiableOn ℂ (inner F v) (ball 0 1) ∧ InjOn (inner F v) (ball 0 1) ∧
      inner F v '' ball 0 1 = dom A v := by
  have hmem : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → 1 < ‖ζ⁻¹‖ := fun ζ hζ h0 => by
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.2 h0)).2 (mem_ball_zero_iff.1 hζ)
  have hout : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → F ζ⁻¹ ∈ out A := fun ζ hζ h0 =>
    him ▸ mem_image_of_mem F (hmem ζ hζ h0)
  have hne : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → F ζ⁻¹ - v ≠ 0 := fun ζ hζ h0 =>
    sub_ne_zero.2 fun h => (hout ζ hζ h0).1 (h ▸ hv)
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h0 : inner F v 0 = 0 := ite_eq_left rfl
  have hval : ∀ ζ : ℂ, ζ ≠ 0 → inner F v ζ = (F ζ⁻¹ - v)⁻¹ := fun ζ h => ite_eq_right h
  have hopen : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hdiff : DifferentiableOn ℂ (inner F v) (ball 0 1 \ {0}) := fun ζ hζ => by
    have h1 : DifferentiableAt ℂ (fun ζ => F ζ⁻¹) ζ :=
      (hd.differentiableAt (hopen.mem_nhds (hmem ζ hζ.1 hζ.2))).comp ζ (differentiableAt_inv hζ.2)
    have h2 : DifferentiableAt ℂ (fun ζ => (F ζ⁻¹ - v)⁻¹) ζ :=
      (h1.sub_const v).inv (hne ζ hζ.1 hζ.2)
    refine (h2.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ne.mem_nhds hζ.2] with x hx using hval x hx
  have hcont : ContinuousAt (inner F v) 0 := by
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, h0]
    have h1 : Tendsto (fun ζ : ℂ => F ζ⁻¹ - a * ζ⁻¹) (𝓝[≠] 0) (𝓝 b) :=
      hb.comp (tendsto_inv₀_nhdsNE_zero (α := ℂ))
    have h2 : Tendsto (fun ζ : ℂ => ζ) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h3 : Tendsto (fun ζ : ℂ => ζ / (a + (F ζ⁻¹ - a * ζ⁻¹ - v) * ζ)) (𝓝[≠] 0) (𝓝 (0 / (a + (b - v) * 0))) :=
      h2.div (tendsto_const_nhds.add ((h1.sub_const v).mul h2)) (by simpa using ha)
    rw [zero_div] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ζ (hζ : ζ ≠ 0)
    have : a + (F ζ⁻¹ - a * ζ⁻¹ - v) * ζ = (F ζ⁻¹ - v) * ζ := by field_simp; ring
    rw [hval ζ hζ, this, div_mul_cancel_right₀ hζ]
  refine ⟨(Complex.differentiableOn_compl_singleton_and_continuousAt_iff (isOpen_ball.mem_nhds h00)).1
    ⟨hdiff, hcont⟩, ?_, ?_⟩
  · have hz : ∀ ζ ∈ ball (0 : ℂ) 1, inner F v ζ = 0 → ζ = 0 := fun ζ hζ h => by
      by_contra h'
      rw [hval ζ h'] at h
      exact hne ζ hζ h' (inv_eq_zero.1 h)
    intro x hx y hy h
    by_cases hx0 : x = 0
    · rw [hx0] at h ⊢
      exact (hz y hy (h.symm.trans h0)).symm
    by_cases hy0 : y = 0
    · rw [hy0, h0] at h
      exact absurd (hz x hx h) hx0
    rw [hval x hx0, hval y hy0] at h
    exact inv_injective (hi (hmem x hx hx0) (hmem y hy hy0) (sub_left_injective (inv_injective h)))
  · apply Subset.antisymm
    · rintro _ ⟨ζ, hζ, rfl⟩
      by_cases h : ζ = 0
      · rw [h, h0]; exact mem_insert _ _
      rw [hval ζ h]
      refine Or.inr ⟨inv_ne_zero (hne ζ hζ h), ?_⟩
      rw [inv_inv, add_sub_cancel]
      exact hout ζ hζ h
    · rintro z (rfl | ⟨hz0, hz⟩)
      · exact ⟨0, h00, h0⟩
      rw [← him] at hz
      obtain ⟨t, ht, hFt⟩ := hz
      have ht0 : t ≠ 0 := norm_pos_iff.1 (one_pos.trans ht)
      refine ⟨t⁻¹, ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_inv]
        exact inv_lt_one_of_one_lt₀ ht
      · rw [hval _ (inv_ne_zero ht0), inv_inv, hFt, add_sub_cancel_left, inv_inv]

theorem exterior_unique {A : Set ℂ} (hA : IsCompact A) (hc : IsConnected A) (hn : A.Nontrivial)
    {F₁ F₂ : ℂ → ℂ} {a₁ b₁ a₂ b₂ : ℂ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hd₁ : DifferentiableOn ℂ F₁ {z | 1 < ‖z‖}) (hd₂ : DifferentiableOn ℂ F₂ {z | 1 < ‖z‖})
    (hi₁ : InjOn F₁ {z | 1 < ‖z‖}) (hi₂ : InjOn F₂ {z | 1 < ‖z‖})
    (him₁ : F₁ '' {z | 1 < ‖z‖} = {w | w ∈ Aᶜ ∧ ¬ Bornology.IsBounded (connectedComponentIn Aᶜ w)})
    (him₂ : F₂ '' {z | 1 < ‖z‖} = {w | w ∈ Aᶜ ∧ ¬ Bornology.IsBounded (connectedComponentIn Aᶜ w)})
    (hb₁ : Tendsto (fun z => F₁ z - a₁ * z) (Bornology.cobounded ℂ) (𝓝 b₁))
    (hb₂ : Tendsto (fun z => F₂ z - a₂ * z) (Bornology.cobounded ℂ) (𝓝 b₂)) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ EqOn F₂ (fun z => F₁ (u * z)) {z | 1 < ‖z‖} := by
  obtain ⟨v, hv⟩ := hc.nonempty
  obtain ⟨gd₁, gi₁, gm₁⟩ := inner_props hv ha₁ hd₁ hi₁ him₁ hb₁
  obtain ⟨gd₂, gi₂, gm₂⟩ := inner_props hv ha₂ hd₂ hi₂ him₂ hb₂
  set f₁ := inner F₁ v with hf₁
  set f₂ := inner F₂ v with hf₂
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have key : ∀ f f' : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → InjOn f (ball 0 1) → f 0 = 0 →
      DifferentiableOn ℂ f' (ball 0 1) → f' 0 = 0 → f' '' ball 0 1 = f '' ball 0 1 →
      ∃ τ : ℂ → ℂ, DifferentiableOn ℂ τ (ball 0 1) ∧ MapsTo τ (ball 0 1) (ball 0 1) ∧ τ 0 = 0 ∧
        ∀ ζ ∈ ball (0 : ℂ) 1, f (τ ζ) = f' ζ := by
    intro f f' hd hi h0 hd' h0' hm
    have hex : ∀ ζ ∈ ball (0 : ℂ) 1, ∃ x ∈ ball (0 : ℂ) 1, f x = f' ζ := fun ζ hζ =>
      (hm ▸ mem_image_of_mem f' hζ : f' ζ ∈ f '' ball 0 1)
    set s := Function.invFunOn f (ball (0 : ℂ) 1) with hs
    have h1 : ∀ ζ ∈ ball (0 : ℂ) 1, s (f' ζ) ∈ ball (0 : ℂ) 1 ∧ f (s (f' ζ)) = f' ζ := fun ζ hζ =>
      ⟨Function.invFunOn_mem (hex ζ hζ), Function.invFunOn_eq (hex ζ hζ)⟩
    refine ⟨fun ζ => s (f' ζ), fun ζ hζ => ?_, fun ζ hζ => (h1 ζ hζ).1, ?_, fun ζ hζ => (h1 ζ hζ).2⟩
    · have h2 := QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn isOpen_ball hd hi (h1 ζ hζ).1
      rw [(h1 ζ hζ).2] at h2
      exact (h2.differentiableAt.comp ζ (hd'.differentiableAt (isOpen_ball.mem_nhds hζ))).differentiableWithinAt
    · show s (f' 0) = 0
      have h : s (f 0) = 0 := hi.leftInvOn_invFunOn h00
      rw [h0] at h
      rwa [h0']
  have h01 : f₁ 0 = 0 := ite_eq_left rfl
  have h02 : f₂ 0 = 0 := ite_eq_left rfl
  obtain ⟨τ, τd, τm, τ0, τe⟩ := key f₁ f₂ gd₁ gi₁ h01 gd₂ h02 (gm₂.trans gm₁.symm)
  obtain ⟨σ, σd, σm, σ0, σe⟩ := key f₂ f₁ gd₂ gi₂ h02 gd₁ h01 (gm₁.trans gm₂.symm)
  have hστ : ∀ ζ ∈ ball (0 : ℂ) 1, σ (τ ζ) = ζ := fun ζ hζ =>
    gi₂ (σm (τm hζ)) hζ ((σe _ (τm hζ)).trans (τe ζ hζ))
  have hnorm : ∀ ζ ∈ ball (0 : ℂ) 1, ‖τ ζ‖ = ‖ζ‖ := fun ζ hζ => by
    refine le_antisymm (Complex.norm_le_norm_of_mapsTo_ball τd (τm.mono_right ball_subset_closedBall) τ0
      (mem_ball_zero_iff.1 hζ)) ?_
    have := Complex.norm_le_norm_of_mapsTo_ball σd (σm.mono_right ball_subset_closedBall) σ0
      (mem_ball_zero_iff.1 (τm hζ))
    rwa [hστ ζ hζ] at this
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; norm_num
  obtain ⟨C, hC, hτC⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' (f := τ) (c := 0)
    (R₁ := 1) (R₂ := 1) τd (by rw [τ0]; exact τm.mono_right ball_subset_closedBall) ⟨1 / 2, hhalf, by
      rw [dslope_of_ne _ (by norm_num : (1 / 2 : ℂ) ≠ 0), slope_def_field, τ0, sub_zero, sub_zero,
        norm_div, hnorm _ hhalf, div_self (by norm_num)]
      norm_num⟩
  rw [div_one] at hC
  have hC0 : C ≠ 0 := norm_pos_iff.1 (by rw [hC]; exact one_pos)
  refine ⟨C⁻¹, by rw [norm_inv, hC, inv_one], fun z hz => ?_⟩
  have hz0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans hz)
  have hζ : z⁻¹ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  have h1 : τ z⁻¹ = (C⁻¹ * z)⁻¹ := by
    simp only [hτC hζ, τ0, zero_add, sub_zero, smul_eq_mul, mul_inv, inv_inv]
    ring
  have h2 := τe _ hζ
  rw [h1] at h2
  have h3 : (C⁻¹ * z)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (inv_ne_zero hC0) hz0)
  simp only [hf₁, hf₂, inner, if_neg h3, if_neg (inv_ne_zero hz0), inv_inv] at h2
  exact (sub_left_injective (inv_injective h2)).symm

end MoT.Pf.S23_C1
