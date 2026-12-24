import MoT.Pf.S19_main
import MoT.S17BR

/-! # Definitions and lemmas for `SkBJoin` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical unitInterval
open IGBlueprint MoT.Sfc

namespace MoT.SkB

variable {Ω : Type} [MeasurableSpace Ω]

/-! ## Couplings on a product -/

/-- The law of the pair of a coupling. -/
theorem Coupled.map_pair {γ : ℝ} {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hC : Coupled γ P h ξ) :
    AEMeasurable (fun x => (h x, ξ x)) P ∧
      P.map (fun x => (h x, ξ x)) = (coneField γ (4 - γ ^ 2)).prod (curveLaw γ) := by
  have := hC.prob
  refine ⟨hC.field.1.prodMk hC.curve.1, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map hC.field.1 hC.curve.1).1 hC.indep, hC.field.2, hC.curve.2]

/-- The standard normal law has the null sets of Lebesgue measure. -/
theorem volume_ac_gauss : (volume : Measure ℝ) ≪ gaussianReal 0 1 := gaussianReal_absolutelyContinuous' 0 one_ne_zero

/-! ## 17.N17.6 and 17.N17.7 as principles -/

/-- What holds almost surely at the time zero for every coupling, and does not see a similarity, holds at each fixed time. -/
theorem at_time {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {E : PlaneField → Contour → Prop}
    (hE : ∀ s : ℝ, 0 < s → ∀ h c, E h c → E (similar γ (s : ℂ) (h, c)).1 (similar γ (s : ℂ) (h, c)).2)
    (h0 : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ᵐ x ∂P, E (h x) (quantumCurve γ (h x) (ξ x)))
    {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hC : Coupled γ P h ξ) (t : ℝ) :
    ∀ᵐ x ∂P, E (rerootField γ (h x) (quantumCurve γ (h x) (ξ x)) t) (reroot (quantumCurve γ (h x) (ξ x)) t) := by
  have := hC.prob
  obtain ⟨h', ξ', s, hC', -, hs, -, H⟩ := MoT.S17BR.n17_6_check γ hγ P h ξ hC (fun _ => t) aemeasurable_const (indepFun_const_left _ _)
  filter_upwards [H, h0 P h' ξ' hC'] with x h1 h2
  have h3 := hE (s x) (hs x) _ _ h2
  rw [← h1] at h3
  exact h3

/-! ## Theorem 17.1 -/

/-- The loop of a proper curve is continuous. -/
theorem continuousOn_loop {c : Contour} (hc : c.proper) :
    ContinuousOn (fun u : ℝ => if u ∈ Ioo (0 : ℝ) 1 then pt (c.η (Real.log (u / (1 - u)))) else pole) unitInterval := by
  have hpt : Continuous fun z : ℂ => pt z := OnePoint.continuous_coe
  set f := fun u : ℝ => if u ∈ Ioo (0 : ℝ) 1 then pt (c.η (Real.log (u / (1 - u)))) else pole with hf
  have hev : ∀ {l : Filter ℝ}, (∀ᶠ u in l, u ∈ Ioo (0 : ℝ) 1) → ∀ {L : Filter ℝ}, Tendsto (fun u : ℝ => Real.log (u / (1 - u))) l L →
      ∀ {y : Sph}, Tendsto (pt ∘ c.η) L (𝓝 y) → Tendsto f l (𝓝 y) := fun h1 _ h2 _ h3 =>
    (h3.comp h2).congr' (h1.mono fun u hu => (ite_eq_left hu).symm)
  have hend : ∀ v : ℝ, v ∉ Ioo (0 : ℝ) 1 → Tendsto f (𝓝[unitInterval \ {v}] v) (𝓝 pole) →
      ContinuousWithinAt f unitInterval v := fun v hv h => by
    have : f v = pole := ite_eq_right hv
    rw [← continuousWithinAt_sdiff_self]
    show Tendsto _ _ _
    rwa [this]
  intro v hv
  rcases eq_or_lt_of_le hv.1 with h0 | h0
  · subst h0
    refine hend 0 (by simp) ?_
    have hw : 𝓝[unitInterval \ {0}] (0 : ℝ) ≤ 𝓝[>] 0 := nhdsWithin_mono _ fun u hu => lt_of_le_of_ne hu.1.1 (Ne.symm hu.2)
    have h1 : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
    refine hev (h1.filter_mono hw) ?_ hc.2.1
    refine Tendsto.mono_left (Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)) hw
    · have : ContinuousAt (fun u : ℝ => u / (1 - u)) 0 := by fun_prop (disch := norm_num)
      have h2 := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using h2
    · exact h1.mono fun u hu => div_pos hu.1 (sub_pos.2 hu.2)
  rcases eq_or_lt_of_le hv.2 with h1 | h1
  · subst h1
    refine hend 1 (by simp) ?_
    have hw : 𝓝[unitInterval \ {1}] (1 : ℝ) ≤ 𝓝[<] 1 := nhdsWithin_mono _ fun u hu => lt_of_le_of_ne hu.1.2 hu.2
    have h1 : ∀ᶠ u in 𝓝[<] (1 : ℝ), u ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
    refine hev (h1.filter_mono hw) ?_ hc.2.2
    refine Tendsto.mono_left (Real.tendsto_log_atTop.comp ?_) hw
    have h3 : Tendsto (fun u : ℝ => 1 - u) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, h1.mono fun u hu => sub_pos.2 hu.2⟩
      have : ContinuousAt (fun u : ℝ => 1 - u) 1 := by fun_prop
      simpa using this.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    have h4 : Tendsto (fun u : ℝ => u) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    exact h4.pos_mul_atTop one_pos h3.inv_tendsto_nhdsGT_zero
  · have hI : v ∈ Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hne : (1 : ℝ) - v ≠ 0 := (sub_pos.2 h1).ne'
    have hg : ContinuousAt (fun u : ℝ => Real.log (u / (1 - u))) v := by
      refine ContinuousAt.log (continuousAt_id.div (continuousAt_const.sub continuousAt_id) hne) (div_pos h0 (sub_pos.2 h1)).ne'
    refine ((hpt.comp hc.1).continuousAt.comp hg).congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds hI] with u hu using (ite_eq_left hu).symm

/-- A similarity does not change the decorated surface. -/
theorem onSphere₁_similar (γ : ℝ) {s : ℝ} (hs : 0 < s) (h : PlaneField) {c : Contour} (hc : c.proper) :
    onSphere₁ γ (similar γ (s : ℂ) (h, c)).1 (similar γ (s : ℂ) (h, c)).2 = onSphere₁ γ h c := by
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  symm
  refine Quot.sound ⟨(s : ℂ)⁻¹, inv_ne_zero hs0, Prod.ext rfl (funext fun _ => ?_)⟩
  show loop (dilate (s : ℂ) c) = (loop c).map (atInfinity (mulChart ((s : ℂ)⁻¹)⁻¹))
  have hcont : Continuous (atInfinity (mulChart ((s : ℂ)⁻¹)⁻¹)) := by
    rw [inv_inv]
    exact ((Homeomorph.mulLeft₀ (s : ℂ) hs0).onePointCongr).continuous
  unfold loop
  rw [IGBlueprint.Lib.N79_1StubAfter.map_ofFun_on (continuousOn_loop hc) isCompact_univ (fun _ _ => mem_univ _) hcont.continuousOn]
  refine congrArg Curve.ofFun (funext fun u => ?_)
  simp only [Function.comp_apply]
  split_ifs
  · simp only [inv_inv]; rfl
  · rfl

/-- **Theorem 17.1** from `n17_6`. -/
theorem thm17_1 : ∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (t : ℝ),
    let η := fun x => quantumCurve γ (h x) (ξ x)
    let X := fun x => onSphere₁ γ (h x) (η x)
    let Y := fun x => onSphere₁ γ (rerootField γ (h x) (η x) t) (reroot (η x) t)
    AEMeasurable X P ∧ AEMeasurable Y P ∧ P.map X = P.map Y := by
  intro Ω _ γ hγ P h ξ hC t η X Y
  have := hC.prob
  obtain ⟨h', ξ', s, hC', -, hs, -, H⟩ := MoT.S17BR.n17_6_check γ hγ P h ξ hC (fun _ => t) aemeasurable_const (indepFun_const_left _ _)
  set Φ := fun p : PlaneField × Contour => onSphere₁ γ p.1 (quantumCurve γ p.1 p.2) with hΦ
  have hm : ∀ {h : Ω → PlaneField} {ξ : Ω → Contour}, Coupled γ P h ξ → AEMeasurable (fun x => Φ (h x, ξ x)) P ∧
      P.map (fun x => Φ (h x, ξ x)) = ((coneField γ (4 - γ ^ 2)).prod (curveLaw γ)).map Φ := fun {h ξ} H => by
    obtain ⟨h1, h2⟩ := Coupled.map_pair H
    have h3 : AEMeasurable Φ (P.map fun x => (h x, ξ x)) := h2 ▸ (MoT.S17BR.n17_6_meas_check γ hγ).2
    exact ⟨h3.comp_aemeasurable h1, by rw [← h2, AEMeasurable.map_map_of_aemeasurable h3 h1]; rfl⟩
  have hY : Y =ᵐ[P] fun x => Φ (h' x, ξ' x) := by
    filter_upwards [H, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h' ξ' hC'] with x h1 h2
    have h3 := onSphere₁_similar γ (hs x) (h' x) h2.2.1
    rw [← h1] at h3
    exact h3
  exact ⟨(hm hC).1, (hm hC').1.congr hY.symm, by rw [Measure.map_congr hY, (hm hC').2]; exact (hm hC).2⟩

/-! ## The other numbered statements -/

/-- **Lemma 18.1.** -/
theorem lemma18_1 : ∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) (n : ℕ),
    let η := fun x => quantumCurve γ (h x) (ξ x)
    (∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, GoodWalks γ (h x) (η x) (markTimes (η x) z ∪ range T ∪ range s)) ∧
      (∀ t i, AEMeasurable (fun x => (walk (γ ^ 2) (η x) t i, wallLen γ (h x) (walk (γ ^ 2) (η x) t i))) P) ∧
      ∀ i, AEMeasurable (fun p : Ω × ℝ =>
        (walk (γ ^ 2) (η p.1) p.2 i, wallLen γ (h p.1) (walk (γ ^ 2) (η p.1) p.2 i))) (P.prod volume) := MoT.Pf.S19_main.lemma18_1

/-- **Proposition 19.1.** -/
theorem prop19_1 : ∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (t : ℝ),
    ∃ r : Side → Ω → RawChain (Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧
      (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) t e (r e x)) ∧
      P.map (fun x => (beads γ (r .left x), beads γ (r .right x))) = (halfLaw γ).prod (halfLaw γ) := MoT.Pf.S19_main.prop19_1

end MoT.SkB
