/- A homeomorphism of the plane which takes a curve `η` to a curve `η'` takes the exterior map of the
hull of `η [-T, T]`, turned by the first time outside it, to that of `η'`, provided it is holomorphic
outside the hull. So the normalized curves differ by a homeomorphism `V` which is the identity to
first order at `∞`. -/
import MoT.Sec23Words

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open MoT.Sec23
open MoT.Pf.S23_C1 (out exterior_exists)

namespace MoT.Pf.S23_T5a

/-! ### A homeomorphism of the plane and the unbounded component -/

/-- A homeomorphism of the plane takes unbounded sets to unbounded sets. -/
theorem not_isBounded_image (U : ℂ ≃ₜ ℂ) {S : Set ℂ} (hS : ¬ Bornology.IsBounded S) :
    ¬ Bornology.IsBounded (U '' S) := fun h => by
  have h1 : IsCompact (U.symm '' closure (U '' S)) :=
    h.isCompact_closure.image U.symm.continuous
  refine hS (h1.isBounded.subset fun z hz => ?_)
  exact ⟨U z, subset_closure (mem_image_of_mem _ hz), U.symm_apply_apply z⟩

theorem image_mem_out (U : ℂ ≃ₜ ℂ) {A : Set ℂ} {z : ℂ} (hz : z ∈ out A) : U z ∈ out (U '' A) := by
  have hzA : z ∈ Aᶜ := hz.1
  refine ⟨fun h => hzA (U.injective.mem_set_image.1 h), fun h => ?_⟩
  refine not_isBounded_image U hz.2 (h.subset ?_)
  rw [U.image_connectedComponentIn hzA, U.image_compl]

theorem image_out (U : ℂ ≃ₜ ℂ) (A : Set ℂ) : U '' out A = out (U '' A) := by
  refine Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact image_mem_out U hz
  · have h := image_mem_out U.symm hw
    rw [show U.symm '' (U '' A) = A from U.toEquiv.symm_image_image A] at h
    exact ⟨U.symm w, h, U.apply_symm_apply w⟩

theorem mem_out_iff (U : ℂ ≃ₜ ℂ) (A : Set ℂ) (z : ℂ) : U z ∈ out (U '' A) ↔ z ∈ out A := by
  rw [← image_out]; exact U.injective.mem_set_image

/-! ### The turned exterior map of the image -/

/-- The expansion of an exterior map, as a statement about `F w - a w - b`. -/
theorem tendsto_sub_of_isExtMap {A : Set ℂ} {F : ℂ → ℂ} {a b : ℂ} (h : IsExtMap A F a b) :
    Tendsto (fun w => F w - a * w - b) (Bornology.cobounded ℂ) (𝓝 0) := by
  simpa only [sub_self] using h.2.2.2.2.sub_const b

theorem eventually_one_lt_norm : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, 1 < ‖w‖ :=
  (tendsto_norm_cobounded_atTop (E := ℂ)).eventually (eventually_gt_atTop 1)

theorem tendsto_cobounded_of_isExtMap {A : Set ℂ} {F : ℂ → ℂ} {a b : ℂ} (h : IsExtMap A F a b) :
    Tendsto F (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  have h1 : Tendsto (fun w : ℂ => ‖a‖ * ‖w‖) (Bornology.cobounded ℂ) atTop :=
    (tendsto_norm_cobounded_atTop (E := ℂ)).const_mul_atTop (norm_pos_iff.2 h.1)
  have h2 : Tendsto (fun w => -‖F w - a * w‖) (Bornology.cobounded ℂ) (𝓝 (-‖b‖)) :=
    h.2.2.2.2.norm.neg
  refine tendsto_atTop_mono (fun w => ?_) (h1.atTop_add h2)
  have := norm_sub_norm_le (a * w) (a * w - F w)
  rw [sub_sub_cancel, norm_mul, norm_sub_rev] at this
  exact this

/-- The reciprocal of a conformal map of `{|w| > 1}` which goes to `∞` there, read at `1 / ζ`, has
a simple zero at `0`: the map has a simple pole. -/
theorem exists_expansion_of_injOn {G : ℂ → ℂ} (hd : DifferentiableOn ℂ G {w | 1 < ‖w‖})
    (hi : InjOn G {w | 1 < ‖w‖}) (h0 : ∀ w : ℂ, 1 < ‖w‖ → G w ≠ 0)
    (ht : Tendsto G (Bornology.cobounded ℂ) (Bornology.cobounded ℂ)) :
    ∃ a b : ℂ, a ≠ 0 ∧ Tendsto (fun w => G w - a * w) (Bornology.cobounded ℂ) (𝓝 b) := by
  set k : ℂ → ℂ := fun ζ => if ζ = 0 then 0 else (G ζ⁻¹)⁻¹ with hk
  have hk0 : k 0 = 0 := ite_eq_left rfl
  have hkne : ∀ ζ : ℂ, ζ ≠ 0 → k ζ = (G ζ⁻¹)⁻¹ := fun ζ h => ite_eq_right h
  have hmem : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → 1 < ‖ζ⁻¹‖ := fun ζ h h' => by
    rw [norm_inv]; exact one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 h', mem_ball_zero_iff.1 h⟩
  have hinvt : Tendsto (fun ζ : ℂ => ζ⁻¹) (𝓝[≠] (0 : ℂ)) (Bornology.cobounded ℂ) :=
    tendsto_inv₀_nhdsNE_zero
  have hk0t : Tendsto k (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have h : Tendsto (fun ζ : ℂ => (G ζ⁻¹)⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
      (tendsto_inv₀_cobounded (α := ℂ)).comp (ht.comp hinvt)
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    exact (hkne ζ hζ).symm
  have hkd : DifferentiableOn ℂ k (ball 0 1 \ {0}) := by
    have h1 : DifferentiableOn ℂ (fun ζ : ℂ => (G ζ⁻¹)⁻¹) (ball 0 1 \ {0}) := by
      have h2 : DifferentiableOn ℂ (fun ζ : ℂ => G ζ⁻¹) (ball 0 1 \ {0}) :=
        hd.comp (differentiableOn_id.inv fun ζ hζ => hζ.2) fun ζ hζ => hmem ζ hζ.1 hζ.2
      exact h2.inv fun ζ hζ => h0 _ (hmem ζ hζ.1 hζ.2)
    exact h1.congr fun ζ hζ => hkne ζ hζ.2
  have hkc : ContinuousAt k 0 := by
    refine continuousAt_iff_punctured_nhds.2 ?_
    rw [hk0]; exact hk0t
  have hkD : DifferentiableOn ℂ k (ball 0 1) :=
    ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (ball_mem_nhds (0 : ℂ) one_pos)).1 ⟨hkd, hkc⟩)
  have hki : InjOn k (ball 0 1) := by
    intro x hx y hy hxy
    by_cases hx0 : x = 0
    · by_cases hy0 : y = 0
      · rw [hx0, hy0]
      · rw [hx0, hk0, hkne y hy0] at hxy
        exact absurd (inv_eq_zero.1 hxy.symm) (h0 _ (hmem y hy hy0))
    · by_cases hy0 : y = 0
      · rw [hy0, hk0, hkne x hx0] at hxy
        exact absurd (inv_eq_zero.1 hxy) (h0 _ (hmem x hx hx0))
      · rw [hkne x hx0, hkne y hy0, inv_inj] at hxy
        exact inv_injective (hi (hmem x hx hx0) (hmem y hy hy0) hxy)
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hc : deriv k 0 ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hkD hki h00
  have hkn : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → k ζ ≠ 0 := fun ζ h h' h'' =>
    h' (hki h h00 (h''.trans hk0.symm))
  obtain ⟨b, h⟩ := MoT.Pf.S23_C1.expansion hkD hk0 hkn hc 0
  refine ⟨(deriv k 0)⁻¹, b, inv_ne_zero hc, h.congr' ?_⟩
  have h1 : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, w ≠ 0 := by
    filter_upwards [eventually_one_lt_norm] with w hw
    exact norm_pos_iff.1 (zero_lt_one.trans hw)
  filter_upwards [h1] with w hw
  rw [hkne _ (inv_ne_zero hw), inv_inv, inv_inv, zero_add]

/-- The first time outside the hull is the same for the two curves, and `U` after the turned
exterior map of the first is the turned exterior map of the second. -/
theorem exists_data {e : ℕ → ℝ} (he : DenseRange e) {T : ℝ} {η η' : ℝ → ℂ}
    (hc : Continuous η) (hs : Function.Surjective η) (hn : (η '' Icc (-T) T).Nontrivial)
    (U : ℂ ≃ₜ ℂ) (hU : ∀ s, U (η s) = η' s)
    (hd : DifferentiableOn ℂ U (out (η '' Icc (-T) T))) :
    ∃ F : ℂ → ℂ, IsExtMap (η '' Icc (-T) T) F (normPair e T η).1 (normPair e T η).2 ∧
      IsExtMap (η' '' Icc (-T) T) (U ∘ F) (normPair e T η').1 (normPair e T η').2 := by
  set A := η '' Icc (-T) T with hA
  set A' := η' '' Icc (-T) T with hA'
  have hAA : U '' A = A' := by
    rw [hA, hA', image_image]; exact image_congr fun s _ => hU s
  have hAc : IsCompact A := isCompact_Icc.image hc
  have hne : (Icc (-T) T).Nonempty := hn.nonempty.of_image
  have hAconn : IsConnected A :=
    (isConnected_Icc (nonempty_Icc.1 hne)).image _ hc.continuousOn
  have hc' : Continuous η' := by
    rw [show η' = U ∘ η from funext fun s => (hU s).symm]; exact U.continuous.comp hc
  have hAc' : IsCompact A' := isCompact_Icc.image hc'
  have hAconn' : IsConnected A' := hAA ▸ hAconn.image _ U.continuous.continuousOn
  have hn' : A'.Nontrivial := hAA ▸ hn.image U.injective
  -- the first time outside
  have hmem : ∀ s, η' s ∈ out A' ↔ η s ∈ out A := fun s => by
    rw [← hU s, ← hAA]; exact mem_out_iff U A (η s)
  have hN : firstOutside e A' η' = firstOutside e A η := by
    unfold firstOutside
    exact congrArg sInf (Set.ext fun n => hmem (e n))
  have hex : {n | η (e n) ∈ out A}.Nonempty := by
    have hout : IsOpen (out A) := by
      refine isOpen_iff_forall_mem_open.2 fun w hw => ?_
      refine ⟨connectedComponentIn Aᶜ w, fun v hv => ⟨connectedComponentIn_subset _ _ hv, ?_⟩,
        hAc.isClosed.isOpen_compl.connectedComponentIn, mem_connectedComponentIn hw.1⟩
      rw [← connectedComponentIn_eq hv]; exact hw.2
    obtain ⟨F, a, b, -, -, -, him, -⟩ := exterior_exists hAc hAconn hn
    change F '' {w | 1 < ‖w‖} = out A at him
    have h2 : F 2 ∈ out A :=
      him ▸ mem_image_of_mem F (show (1 : ℝ) < ‖(2 : ℂ)‖ by norm_num)
    obtain ⟨t, ht⟩ := hs (F 2)
    exact he.exists_mem_open (hout.preimage hc) ⟨t, show η t ∈ out A from ht ▸ h2⟩
  set z := η (e (firstOutside e A η)) with hz
  have hzo : z ∈ out A := Nat.sInf_mem hex
  have hz' : η' (e (firstOutside e A' η')) = U z := by rw [hN, hz, hU]
  -- the normalizations are the chosen ones
  have hpair : ∀ (B : Set ℂ) (ζ : ℝ → ℂ), IsCompact B → IsConnected B → B.Nontrivial →
      ζ '' Icc (-T) T = B → ζ (e (firstOutside e B ζ)) ∈ out B →
      IsNormalizer B (ζ (e (firstOutside e B ζ))) (normPair e T ζ).1 (normPair e T ζ).2 := by
    intro B ζ hBc hBconn hBn hB hzB
    subst hB
    obtain ⟨a, b, hab⟩ := exists_isNormalizer hBc hBconn hBn hzB
    have h : ∃ p : ℂ × ℂ, IsNormalizer (ζ '' Icc (-T) T)
        (ζ (e (firstOutside e (ζ '' Icc (-T) T) ζ))) p.1 p.2 := ⟨(a, b), hab⟩
    have hn : normPair e T ζ = h.choose := by
      rw [normPair]; exact dite_eq_left h
    rw [hn]; exact h.choose_spec
  obtain ⟨F, hF, r, hr, hFr⟩ := hpair A η hAc hAconn hn rfl hzo
  have hFo : MapsTo F {w | 1 < ‖w‖} (out A) := hF.2.2.2.1 ▸ mapsTo_image _ _
  have hUF : DifferentiableOn ℂ (U ∘ F) {w | 1 < ‖w‖} := hd.comp hF.2.1 hFo
  have hUFi : InjOn (U ∘ F) {w | 1 < ‖w‖} := U.injective.comp_injOn hF.2.2.1
  have hUFim : (U ∘ F) '' {w | 1 < ‖w‖} = out A' := by
    rw [image_comp, hF.2.2.2.1, image_out, hAA]
  have hUcob : Tendsto U (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    rw [Metric.cobounded_eq_cocompact]
    exact U.isClosedEmbedding.tendsto_cocompact
  -- a simple pole, after moving a point of `A'` to `0`
  obtain ⟨v, hv⟩ := hn'.nonempty
  have htv : Tendsto (fun w => (U ∘ F) w - v) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    have h1 : Tendsto (fun x : ℂ => x - v) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
      rw [Metric.cobounded_eq_cocompact]
      exact (Homeomorph.subRight v).isClosedEmbedding.tendsto_cocompact
    exact h1.comp (hUcob.comp (tendsto_cobounded_of_isExtMap hF))
  obtain ⟨a, b, ha, hab⟩ := exists_expansion_of_injOn (G := fun w => (U ∘ F) w - v)
    (hUF.sub_const v)
    (fun x hx y hy h => hUFi hx hy (sub_left_injective h))
    (fun w hw h => by
      have : (U ∘ F) w ∈ out A' := hUFim ▸ mem_image_of_mem _ hw
      exact this.1 ((sub_eq_zero.1 h) ▸ hv)) htv
  have hUFe : IsExtMap A' (U ∘ F) a (b + v) := by
    refine ⟨ha, hUF, hUFi, hUFim, (hab.add_const v).congr fun w => ?_⟩
    ring
  have hzo' : η' (e (firstOutside e A' η')) ∈ out A' := by
    rw [hz', ← hAA]; exact (mem_out_iff U A z).2 hzo
  have hnorm : IsNormalizer A' (η' (e (firstOutside e A' η'))) a (b + v) :=
    ⟨U ∘ F, hUFe, r, hr, by rw [hz', Function.comp_apply, hFr]⟩
  obtain ⟨h1, h2⟩ := IsNormalizer.unique hAc' hAconn' hn' (hpair A' η' hAc' hAconn' hn' rfl hzo') hnorm
  exact ⟨F, hF, by rw [h1, h2]; exact hUFe⟩

/-- An exterior map takes neighbourhoods of `∞` onto neighbourhoods of `∞`. -/
theorem cobounded_le_map {A : Set ℂ} {F : ℂ → ℂ} {a b v : ℂ} (hF : IsExtMap A F a b) (hv : v ∈ A) :
    Bornology.cobounded ℂ ≤ map F (Bornology.cobounded ℂ) := by
  intro S hS
  obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1
    (show ∀ᶠ w in Bornology.cobounded ℂ, F w ∈ S from hS)
  obtain ⟨hkD, hki, -⟩ := MoT.Pf.S23_C1.inner_props hv hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1 hF.2.2.2.2
  set k := MoT.Pf.S23_C1.inner F v with hk
  have hk0 : k 0 = 0 := ite_eq_left rfl
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hc : deriv k 0 ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hkD hki h00
  set r : ℝ := (max R 1 + 1)⁻¹ with hr
  have hr0 : 0 < r := by have := le_max_right R 1; positivity
  have hopen : k '' ball 0 r ∈ 𝓝 (0 : ℂ) := by
    have h := (hkD.analyticAt (ball_mem_nhds (0 : ℂ) one_pos)).hasStrictDerivAt.map_nhds_eq hc
    rw [hk0] at h
    exact h ▸ image_mem_map (ball_mem_nhds _ hr0)
  have hinv : Tendsto (fun y : ℂ => (y - v)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := by
    refine (tendsto_inv₀_cobounded (α := ℂ)).comp ?_
    rw [Metric.cobounded_eq_cocompact]
    exact (Homeomorph.subRight v).isClosedEmbedding.tendsto_cocompact
  have hne : ∀ᶠ y : ℂ in Bornology.cobounded ℂ, y ≠ v :=
    (Bornology.isBounded_singleton (x := v)).compl
  change ∀ᶠ y in Bornology.cobounded ℂ, y ∈ S
  filter_upwards [hinv.eventually hopen, hne] with y hy hyv
  obtain ⟨ζ, hζ, h⟩ := hy
  have hζ0 : ζ ≠ 0 := fun h0 => by
    rw [h0, hk0] at h
    exact inv_ne_zero (sub_ne_zero.2 hyv) h.symm
  have hF2 : F ζ⁻¹ = y := by
    rw [show k ζ = (F ζ⁻¹ - v)⁻¹ from ite_eq_right hζ0, inv_inj] at h
    exact sub_left_injective h
  have hbig : R < ‖ζ⁻¹‖ := by
    rw [mem_ball_zero_iff] at hζ
    rw [norm_inv]
    have h1 : max R 1 + 1 < ‖ζ‖⁻¹ :=
      (lt_inv_comm₀ (norm_pos_iff.2 hζ0) (by have := le_max_right R 1; positivity)).1 hζ
    have := le_max_left R 1
    linarith
  refine hF2 ▸ hR (x := ζ⁻¹) ?_
  rw [mem_compl_iff, mem_closedBall_zero_iff]
  exact not_le.2 hbig

/-- The expansion of `V = N' ∘ U ∘ N⁻¹` at `∞`. -/
theorem bounded_mul_sub {A A' : Set ℂ} {F : ℂ → ℂ} {U : ℂ → ℂ} {a b a' b' v : ℂ} (hv : v ∈ A)
    (hF : IsExtMap A F a b) (hF' : IsExtMap A' (U ∘ F) a' b') (V : ℂ ≃ₜ ℂ)
    (hV : ∀ z, V z = (U (a * z + b) - b') / a') :
    ∃ M : ℝ, ∀ᶠ z in Bornology.cobounded ℂ, ‖z * (V z - z)‖ ≤ M := by
  have ha : a ≠ 0 := hF.1
  have ha' : a' ≠ 0 := hF'.1
  -- the first map normalized: `g ζ = (F ζ - b) / a` is `ζ + o(1)`, then `ζ + O(1/ζ)`
  have hsimple : ∀ (G : ℂ → ℂ) (c d : ℂ), c ≠ 0 → DifferentiableOn ℂ G {w | 1 < ‖w‖} →
      Tendsto (fun w => G w - c * w) (Bornology.cobounded ℂ) (𝓝 d) →
      ∃ M : ℝ, ∀ᶠ w in Bornology.cobounded ℂ, ‖w * (G w - c * w - d)‖ ≤ M := by
    intro G c d hc hG ht
    set k : ℂ → ℂ := fun ζ => if ζ = 0 then d else G ζ⁻¹ - c * ζ⁻¹ with hk
    have hkne : ∀ ζ : ℂ, ζ ≠ 0 → k ζ = G ζ⁻¹ - c * ζ⁻¹ := fun ζ h => ite_eq_right h
    have hk0 : k 0 = d := ite_eq_left rfl
    have hinvt : Tendsto (fun ζ : ℂ => ζ⁻¹) (𝓝[≠] (0 : ℂ)) (Bornology.cobounded ℂ) :=
      tendsto_inv₀_nhdsNE_zero
    have hmem : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → 1 < ‖ζ⁻¹‖ := fun ζ h h' => by
      rw [norm_inv]; exact one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 h', mem_ball_zero_iff.1 h⟩
    have hkc : ContinuousAt k 0 := by
      refine continuousAt_iff_punctured_nhds.2 ?_
      rw [hk0]
      refine (ht.comp hinvt).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      exact (hkne ζ hζ).symm
    have hkd : DifferentiableOn ℂ k (ball 0 1 \ {0}) := by
      have h1 : DifferentiableOn ℂ (fun ζ : ℂ => G ζ⁻¹ - c * ζ⁻¹) (ball 0 1 \ {0}) := by
        have hinv : DifferentiableOn ℂ (fun ζ : ℂ => ζ⁻¹) (ball 0 1 \ {0}) :=
          differentiableOn_id.inv fun ζ hζ => hζ.2
        exact (hG.comp hinv fun ζ hζ => hmem ζ hζ.1 hζ.2).sub (hinv.const_mul c)
      exact h1.congr fun ζ hζ => hkne ζ hζ.2
    have hkD : DifferentiableOn ℂ k (ball 0 1) :=
      (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
        (ball_mem_nhds (0 : ℂ) one_pos)).1 ⟨hkd, hkc⟩
    have hO := (hkD.differentiableAt (ball_mem_nhds (0 : ℂ) one_pos)).isBigO_sub
    obtain ⟨M, hM⟩ := hO.bound
    refine ⟨M, ?_⟩
    have h1 : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, w ≠ 0 := by
      filter_upwards [eventually_one_lt_norm] with w hw
      exact norm_pos_iff.1 (zero_lt_one.trans hw)
    have h2 := (tendsto_inv₀_cobounded (α := ℂ)).eventually hM
    filter_upwards [h1, h2] with w hw hw2
    rw [sub_zero, hk0, hkne _ (inv_ne_zero hw), inv_inv, norm_inv] at hw2
    rw [norm_mul]
    calc ‖w‖ * ‖G w - c * w - d‖ ≤ ‖w‖ * (M * ‖w‖⁻¹) :=
          mul_le_mul_of_nonneg_left hw2 (norm_nonneg w)
      _ = M := by rw [mul_left_comm, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), mul_one]
  obtain ⟨M₁, h₁⟩ := hsimple F a b ha hF.2.1 hF.2.2.2.2
  obtain ⟨M₂, h₂⟩ := hsimple (U ∘ F) a' b' ha' hF'.2.1 hF'.2.2.2.2
  -- `ζ = g ζ + o(1)`, and `V (g ζ) - g ζ = (V (g ζ) - ζ) - (g ζ - ζ)`
  set M : ℝ := ‖a'‖⁻¹ * M₂ + ‖a‖⁻¹ * M₁ with hM
  have key : ∀ᶠ w in Bornology.cobounded ℂ,
      ‖(F w - b) / a * (V ((F w - b) / a) - (F w - b) / a)‖ ≤ 2 * M := by
    have hsmall : ∀ᶠ w in Bornology.cobounded ℂ, ‖F w - a * w - b‖ ≤ ‖a‖ := by
      have := (tendsto_sub_of_isExtMap hF).norm
      rw [norm_zero] at this
      exact this.eventually_le_const (norm_pos_iff.2 ha)
    filter_upwards [h₁, h₂, hsmall,
      (tendsto_norm_cobounded_atTop (E := ℂ)).eventually (eventually_ge_atTop 1)] with w k1 k2 k3 k4
    set z := (F w - b) / a with hz
    have hw : 0 < ‖w‖ := lt_of_lt_of_le one_pos k4
    have hzw : z - w = a⁻¹ * (F w - a * w - b) := by rw [hz]; field_simp; ring
    have hVz : V z - w = a'⁻¹ * ((U ∘ F) w - a' * w - b') := by
      have : a * z + b = F w := by rw [hz]; field_simp; ring
      rw [hV, this, Function.comp_apply]; field_simp; ring
    have hz2 : ‖z‖ ≤ 2 * ‖w‖ := by
      have h1 : ‖z - w‖ ≤ 1 := by
        rw [hzw, norm_mul, norm_inv]
        exact (inv_mul_le_one₀ (norm_pos_iff.2 ha)).2 k3
      have h2 := norm_le_norm_add_norm_sub' z w
      linarith
    have hdiff : ‖w‖ * ‖V z - z‖ ≤ M := by
      have h1 : V z - z = (V z - w) - (z - w) := by ring
      have h2 : ‖w‖ * ‖V z - w‖ ≤ ‖a'‖⁻¹ * M₂ := by
        rw [hVz, norm_mul, norm_inv, mul_left_comm, ← norm_mul]
        exact mul_le_mul_of_nonneg_left k2 (inv_nonneg.2 (norm_nonneg _))
      have h3 : ‖w‖ * ‖z - w‖ ≤ ‖a‖⁻¹ * M₁ := by
        rw [hzw, norm_mul, norm_inv, mul_left_comm, ← norm_mul]
        exact mul_le_mul_of_nonneg_left k1 (inv_nonneg.2 (norm_nonneg _))
      rw [h1, hM]
      refine le_trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw.le) ?_
      rw [mul_add]
      exact add_le_add h2 h3
    rw [norm_mul]
    calc ‖z‖ * ‖V z - z‖ ≤ 2 * ‖w‖ * ‖V z - z‖ :=
          mul_le_mul_of_nonneg_right hz2 (norm_nonneg _)
      _ = 2 * (‖w‖ * ‖V z - z‖) := by ring
      _ ≤ 2 * M := mul_le_mul_of_nonneg_left hdiff zero_le_two
  -- every large `z` is a `g w` with `w` large
  have hT := cobounded_le_map hF hv (show {y : ℂ | ‖(y - b) / a * (V ((y - b) / a) - (y - b) / a)‖
    ≤ 2 * M} ∈ map F (Bornology.cobounded ℂ) from key)
  have haff : Tendsto (fun z => a * z + b) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    rw [Metric.cobounded_eq_cocompact]
    exact (affineHomeomorph a b ha).isClosedEmbedding.tendsto_cocompact
  refine ⟨2 * M, ?_⟩
  filter_upwards [haff.eventually hT] with z hz
  have h' : ‖(a * z + b - b) / a * (V ((a * z + b - b) / a) - (a * z + b - b) / a)‖ ≤ 2 * M := hz
  rwa [add_sub_cancel_right, mul_div_cancel_left₀ z ha] at h'

/-! ### The two statements -/

/-- The normalizations turn `U` into a homeomorphism `V` between the normalized curves. -/
def conj (U : ℂ ≃ₜ ℂ) (a b a' b' : ℂ) (ha : a ≠ 0) (ha' : a' ≠ 0) : ℂ ≃ₜ ℂ :=
  (affineHomeomorph a b ha).trans (U.trans (affineHomeomorph a' b' ha').symm)

@[simp] theorem conj_apply (U : ℂ ≃ₜ ℂ) (a b a' b' : ℂ) (ha : a ≠ 0) (ha' : a' ≠ 0) (z : ℂ) :
    conj U a b a' b' ha ha' z = (U (a * z + b) - b') / a' := rfl

theorem conj_normCurve {e : ℕ → ℝ} {T : ℝ} {η η' : ℝ → ℂ} {U : ℂ ≃ₜ ℂ} (hU : ∀ s, U (η s) = η' s)
    (ha : (normPair e T η).1 ≠ 0) (ha' : (normPair e T η').1 ≠ 0) (s : ℝ) :
    conj U (normPair e T η).1 (normPair e T η).2 (normPair e T η').1 (normPair e T η').2 ha ha'
      (normCurve e T η s) = normCurve e T η' s := by
  have h : (normPair e T η).1 * normCurve e T η s + (normPair e T η).2 = η s := by
    rw [normCurve, mul_div_cancel₀ _ ha, sub_add_cancel]
  rw [conj_apply, h, hU]; rfl

theorem t23_5a_cell (e : ℕ → ℝ) (he : DenseRange e) (T : ℝ) (η η' : ℝ → ℂ)
    (hc : Continuous η) (hs : Function.Surjective η) (hn : (η '' Icc (-T) T).Nontrivial)
    (U : ℂ ≃ₜ ℂ) (hU : ∀ s, U (η s) = η' s)
    (a b : ℝ) (ha : -T ≤ a) (hb : b ≤ T) (hd : DifferentiableOn ℂ U (η '' Icc a b)ᶜ) :
    ∃ V : ℂ ≃ₜ ℂ, (∀ s, V (normCurve e T η s) = normCurve e T η' s) ∧
      DifferentiableOn ℂ V (normCurve e T η '' Icc a b)ᶜ ∧
      ∃ M : ℝ, ∀ᶠ z in Bornology.cobounded ℂ, ‖z * (V z - z)‖ ≤ M := by
  have hsub : out (η '' Icc (-T) T) ⊆ (η '' Icc a b)ᶜ := fun w hw h =>
    hw.1 (image_mono (Icc_subset_Icc ha hb) h)
  obtain ⟨F, hF, hF'⟩ := exists_data he hc hs hn U hU (hd.mono hsub)
  obtain ⟨v, hv⟩ := hn.nonempty
  refine ⟨conj U _ _ _ _ hF.1 hF'.1, conj_normCurve hU hF.1 hF'.1, ?_,
    bounded_mul_sub hv hF hF' _ fun z => rfl⟩
  have hm : MapsTo (fun z => (normPair e T η).1 * z + (normPair e T η).2)
      (normCurve e T η '' Icc a b)ᶜ (η '' Icc a b)ᶜ := by
    rintro z hz ⟨s, hs', h⟩
    refine hz ⟨s, hs', ?_⟩
    rw [normCurve, h, add_sub_cancel_right, mul_div_cancel_left₀ z hF.1]
  have h1 : DifferentiableOn ℂ (fun z => (normPair e T η).1 * z + (normPair e T η).2)
      (normCurve e T η '' Icc a b)ᶜ :=
    ((differentiable_id.const_mul _).add_const _).differentiableOn
  exact ((hd.comp h1 hm).sub_const _).div_const _

theorem t23_5a_none (e : ℕ → ℝ) (he : DenseRange e) (T : ℝ) (η η' : ℝ → ℂ)
    (hc : Continuous η) (hs : Function.Surjective η) (hn : (η '' Icc (-T) T).Nontrivial)
    (U : ℂ ≃ₜ ℂ) (hU : ∀ s, U (η s) = η' s) (hd : Differentiable ℂ U) :
    normCurve e T η = normCurve e T η' := by
  obtain ⟨F, hF, hF'⟩ := exists_data he hc hs hn U hU hd.differentiableOn
  obtain ⟨v, hv⟩ := hn.nonempty
  set V := conj U _ _ _ _ hF.1 hF'.1 with hV
  obtain ⟨M, hM⟩ := bounded_mul_sub hv hF hF' V fun z => rfl
  have hVd : Differentiable ℂ fun z => V z - z := by
    have h1 : Differentiable ℂ fun z : ℂ => (normPair e T η).1 * z + (normPair e T η).2 :=
      (differentiable_id.const_mul _).add_const _
    exact (((hd.comp h1).sub_const _).div_const _).sub differentiable_id
  have h0 : Tendsto (fun z => V z - z) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    have h1 : Tendsto (fun z : ℂ => M * ‖z⁻¹‖) (Bornology.cobounded ℂ) (𝓝 0) := by
      simpa using (tendsto_inv₀_cobounded (α := ℂ)).norm.const_mul M
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hM, eventually_one_lt_norm] with z hz h1z
    have hz0 : ‖z‖ ≠ 0 := (zero_lt_one.trans h1z).ne'
    rw [norm_mul] at hz
    calc ‖V z - z‖ = ‖z‖ * ‖V z - z‖ * ‖z⁻¹‖ := by rw [norm_inv]; field_simp
      _ ≤ M * ‖z⁻¹‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  funext s
  have h := conj_normCurve (e := e) (T := T) hU hF.1 hF'.1 s
  have h2 : V (normCurve e T η s) = normCurve e T η s :=
    sub_eq_zero.1 (hVd.apply_eq_of_tendsto_cocompact _ h0)
  exact h2.symm.trans h

end MoT.Pf.S23_T5a
