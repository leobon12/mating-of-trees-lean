import MoT.Num.N23_C3Q2
import MoT.Num.N23_C3Q3
import IGBlueprint.Lib.N20_0RandomGap
import IGBlueprint.Lib.N20_0Density
import IGBlueprint.Lib.N22_1StationaryGapKernel
import IGBlueprint.Lib.GapContraction

/-! # The stationary copy of the tilted angle, driven by the same noise -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Real

namespace MoT.N23

/-- Two tilted angles with the same driving path and the same start agree. -/
theorem tiltEq_unique {κ : ℝ} (hκ : 0 < κ) (W θ θ' : ℝ≥0 → ℝ) (h : TiltEq κ W θ) (h' : TiltEq κ W θ')
    (h0 : θ 0 = θ' 0) : θ = θ' :=
  funext fun s => le_antisymm (tiltEq_mono hκ W θ θ' h h' h0.le s).1 (tiltEq_mono hκ W θ' θ h' h h0.ge s).1

/-- Two tilted angles with the same driving path approach each other at rate `4/κ`, uniformly in their starts. -/
theorem abs_sub_tiltEq_le {κ : ℝ} (hκ : 0 < κ) (W θ θ' : ℝ≥0 → ℝ) (h : TiltEq κ W θ) (h' : TiltEq κ W θ') (s : ℝ≥0) :
    |θ s - θ' s| ≤ π * Real.exp (-(4 / κ) * s) := by
  have key : ∀ f g : ℝ≥0 → ℝ, TiltEq κ W f → TiltEq κ W g → f 0 ≤ g 0 → |g s - f s| ≤ π * Real.exp (-(4 / κ) * s) := by
    intro f g hf hg h0
    have m := tiltEq_mono hκ W f g hf hg h0 s
    rw [abs_of_nonneg (sub_nonneg.2 m.1)]
    refine m.2.trans ?_
    rw [mul_comm π]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    linarith [(hg.2.1 0).2, (hf.2.1 0).1]
  rcases le_total (θ 0) (θ' 0) with h0 | h0
  · rw [abs_sub_comm]
    exact key θ θ' h h' h0
  · exact key θ' θ h' h h0

theorem isProbabilityMeasure_tiltLaw {κ : ℝ} (hκ : κ ∈ Ioo 0 4) : IsProbabilityMeasure (tiltLaw κ) := by
  have := IGBlueprint.Lib.N20_0.gapLaw_probability (q := κ) (ρ := 2) (μ := 0) hκ.1 (by norm_num)
  rw [← map_gapLaw_eq_tiltLaw hκ]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_id.div_const 2).aemeasurable).2 this.1

/-- Order of two solutions of the gap equation with the same driving path. -/
private theorem gapEq_le {q ρ μ : ℝ} (hρ : -2 ≤ ρ) {B X Y : ℝ≥0 → ℝ} (hX : IGBlueprint.GapEq q ρ μ B X)
    (hY : IGBlueprint.GapEq q ρ μ B Y) (h0 : X 0 ≤ Y 0) (t : ℝ≥0) : X t ≤ Y t := by
  by_contra hc
  have hcont : Continuous fun s => Y s - X s := hY.1.sub hX.1
  obtain ⟨s, hs, hs0⟩ : ∃ s ∈ Icc (0 : ℝ≥0) t, Y s - X s = 0 :=
    intermediate_value_Icc' bot_le hcont.continuousOn
      ⟨(sub_neg.2 (not_le.1 hc)).le, sub_nonneg.2 h0⟩
  have h := IGBlueprint.Lib.GapContraction.gapContraction q ρ μ hρ B X Y hX hY s t hs.2
  rw [abs_sub_comm (X s), hs0, abs_zero, mul_zero] at h
  exact hc (sub_nonpos.1 ((le_abs_self _).trans h))

/-- **The stationary copy.** On the product with the invariant law, there are a tilted angle from `x` and a tilted angle from the
first coordinate, driven by the same Brownian motion; the second one has the invariant law at every time, and the two are
exponentially close. -/
theorem exists_stationary_copy {κ : ℝ} (hκ : κ ∈ Ioo 0 4) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (x : ℝ) (hx : x ∈ Ioo 0 π) :
    ∃ θ θ' : ℝ≥0 → ℝ × Ω → ℝ,
      IsTiltedAngle κ x ((tiltLaw κ).prod P) (fun s p => W s p.2) θ ∧ (∀ s, Measurable (θ' s)) ∧
      (∀ᵐ p ∂(tiltLaw κ).prod P, θ' 0 p = p.1 ∧ TiltEq κ (fun s => W s p.2) fun s => θ' s p) ∧
      (∀ s, ((tiltLaw κ).prod P).map (θ' s) = tiltLaw κ) ∧
      ∀ᵐ p ∂(tiltLaw κ).prod P, ∀ s : ℝ≥0, |θ s p - θ' s p| ≤ π * Real.exp (-(4 / κ) * s) := by
  have hprob := isProbabilityMeasure_tiltLaw hκ
  have hκ' := hκ
  obtain ⟨hκ0, hκ4⟩ := hκ'
  set k : ℝ≥0 := κ.toNNReal with hk
  have hkc : (k : ℝ) = κ := Real.coe_toNNReal _ hκ0.le
  have hk0 : 0 < k := Real.toNNReal_pos.2 hκ0
  set c : ℝ≥0 := k / 4 with hc
  have hcn : c ≠ 0 := (div_pos hk0 (by norm_num)).ne'
  have hsc : Real.sqrt (c : ℝ) = Real.sqrt κ / 2 := by
    rw [hc, NNReal.coe_div, hkc, Real.sqrt_div hκ0.le]
    norm_num
  have hρ : (-2 : ℝ) < 2 := by norm_num
  set Q : Measure (ℝ × Ω) := (tiltLaw κ).prod P with hQ
  set W' : ℝ≥0 → ℝ × Ω → ℝ := fun s p => W s p.2 with hW'
  have hsnd : HasLaw (Prod.snd : ℝ × Ω → Ω) P Q :=
    ⟨measurable_snd.aemeasurable, (measurePreserving_snd (μ := tiltLaw κ) (ν := P)).map_eq⟩
  have hW'b : IsBrownianReal W' Q :=
    { toIsPreBrownianReal := ⟨fun I => (hW.toIsPreBrownianReal.hasLaw I).comp hsnd⟩
      cont := (measurePreserving_snd (μ := tiltLaw κ) (ν := P)).quasiMeasurePreserving.ae hW.cont }
  -- the driving path, in a measurable continuous version
  obtain ⟨G, hGm, hGc, hG0, hG, hae⟩ := QuantumZipper.RS.exists_good_version0 hW
  set D : ℝ≥0 → Ω → ℝ := fun t ω => -((Real.sqrt (c : ℝ))⁻¹ * G (c * t) ω) with hD
  have hDb : IsBrownianReal D P := (hG.smul hcn).neg
  have hDm : ∀ t, Measurable (D t) := fun t => ((hGm _).const_mul _).neg
  have hDc : ∀ ω, Continuous (D · ω) := fun ω =>
    (continuous_const.mul ((hGc ω).comp (continuous_const.mul continuous_id))).neg
  have hD0 : ∀ ω, D 0 ω = 0 := fun ω => by simp [hD, hG0]
  set H := QuantumZipper.RS.toCPath D hDc with hH
  have hHm : Measurable H := QuantumZipper.RS.measurable_toCPath hDm hDc
  have hcan : ∀ t ω, IGBlueprint.Lib.RadTransfer.canonBM0 t (H ω) = D t ω := fun t ω => by
    change D t ω - D 0 ω = D t ω
    rw [hD0, sub_zero]
  have h00 : ∀ᵐ f ∂(P.map H), f.1 0 = 0 := by
    have hS : MeasurableSet {f : QuantumZipper.RS.CPath | f.1 0 = 0} :=
      measurableSet_eq_fun (QuantumZipper.RS.measurable_canonBM 0) measurable_const
    exact (ae_map_iff hHm.aemeasurable hS).2 (ae_of_all _ fun ω => hD0 ω)
  have hHB : IsBrownianReal IGBlueprint.Lib.RadTransfer.canonBM0 (P.map H) := by
    have hc := QuantumZipper.RS.isBrownianReal_canonBM hDb.toIsPreBrownianReal hDm hDc
    refine ⟨hc.toIsPreBrownianReal.congr fun t => ?_,
      ae_of_all _ IGBlueprint.Lib.RadTransfer.continuous_canonBM0⟩
    filter_upwards [h00] with f hf
    simp [IGBlueprint.Lib.RadTransfer.canonBM0, QuantumZipper.RS.canonBM, hf]
  have hdrv : ∀ᵐ p ∂Q, (fun t : ℝ≥0 => 2 / Real.sqrt κ * W (k / 4 * t) p.2) =
      fun t => -IGBlueprint.Lib.RadTransfer.canonBM0 t (H p.2) := by
    have h : ∀ᵐ ω ∂P, ∀ t, G t ω = W t ω := hae
    filter_upwards [(measurePreserving_snd (μ := tiltLaw κ) (ν := P)).quasiMeasurePreserving.ae h] with p hp
    funext t
    rw [hcan]
    simp only [hD, neg_neg, hsc, hp, ← hc, inv_div]
  -- the starting point of the copy
  have hy : ∀ᵐ p ∂Q, p.1 ∈ Ioo 0 π := by
    have h : ∀ᵐ y ∂tiltLaw κ, y ∈ Ioo 0 π := by
      have hac : tiltLaw κ ≪ volume.restrict (Ioo 0 π) := by
        unfold tiltLaw IGBlueprint.normalize IGBlueprint.weight
        exact (withDensity_absolutelyContinuous _ _).smul_left _
      exact hac.ae_le (ae_restrict_mem measurableSet_Ioo)
    exact (measurePreserving_fst (μ := tiltLaw κ) (ν := P)).quasiMeasurePreserving.ae h
  set Z : ℝ × Ω → ℝ := fun p => 2 * p.1 with hZ
  have hZm : Measurable Z := measurable_fst.const_mul 2
  have hlawH : Q.map (fun p => H p.2) = P.map H := by
    have h := Measure.map_map (μ := Q) hHm measurable_snd
    rw [(measurePreserving_snd (μ := tiltLaw κ) (ν := P)).map_eq] at h
    exact h.symm
  have hgood := IGBlueprint.Lib.N20_0.ae_goodGap_indep (P := Q) (q := κ) (ρ := 2) (μ := 0) (Z := Z) (H := fun p => H p.2)
    hκ0 hρ hZm (hHm.comp measurable_snd) (indepFun_prod (measurable_id.const_mul 2) hHm)
    (hy.mono fun p hp => ⟨by simp only [hZ]; linarith [hp.1], by simp only [hZ]; linarith [hp.2]⟩)
    (hlawH.symm ▸ hHB)
  set Y : ℝ × Ω → ℝ≥0 → ℝ := fun p =>
    IGBlueprint.Lib.OneLaw.gapPath κ 2 0 (Z p) IGBlueprint.Lib.RadTransfer.canonBM0 (H p.2) with hY
  -- solutions from rational starts stay inside
  have hrat : ∀ᵐ p ∂Q, ∀ a : ℚ, (a : ℝ) ∈ Ioo 0 π → ∃ X : ℝ≥0 → ℝ,
      IGBlueprint.GapEq κ 2 0 (fun t => -IGBlueprint.Lib.RadTransfer.canonBM0 t (H p.2)) X ∧
        X 0 = 2 * a ∧ ∀ t, X t ∈ Ioo 0 (2 * π) := by
    refine ae_all_iff.2 fun a => ?_
    by_cases ha : (a : ℝ) ∈ Ioo 0 π
    swap
    · exact ae_of_all _ fun p h => absurd h ha
    obtain ⟨θa, hθa⟩ := exists_isTiltedAngle ⟨hκ0, hκ4⟩ Q W' hW'b a ha
    filter_upwards [hθa.start, hθa.equation, hdrv] with p h0 he hd _
    have e := (tiltEq_iff_gapEq hk0 (fun s => W' s p) (fun s => θa s p)).1 (by rw [hkc]; exact he)
    rw [hkc] at e
    refine ⟨fun t => 2 * θa (k / 4 * t) p, ?_, ?_, fun t => ?_⟩
    · rw [← hd]; exact e.1
    · simp only [mul_zero, h0]
    · exact ⟨by linarith [(e.2 (k / 4 * t)).1], by linarith [(e.2 (k / 4 * t)).2]⟩
  have hYg : ∀ᵐ p ∂Q, Y p 0 = 2 * p.1 ∧ TiltEq κ (fun s => W s p.2) (fun s => Y p (s / c) / 2) := by
    filter_upwards [hgood, hrat, hy, hdrv] with p hg hr hp hd
    have hE := IGBlueprint.Lib.N20_0.gapEq_of_goodGap hg (IGBlueprint.Lib.RadTransfer.canonBM0_zero _)
    have h0 : Y p 0 = 2 * p.1 := by
      have h := hg.2.2.2 0
      simpa [IGBlueprint.Lib.RadTransfer.canonBM0_zero, IGBlueprint.cotInt] using h
    obtain ⟨a, ha0, hap⟩ := exists_rat_btwn hp.1
    obtain ⟨b, hbp, hbπ⟩ := exists_rat_btwn hp.2
    obtain ⟨Xa, hXa, hXa0, hXai⟩ := hr a ⟨ha0, hap.trans hp.2⟩
    obtain ⟨Xb, hXb, hXb0, hXbi⟩ := hr b ⟨hp.1.trans hbp, hbπ⟩
    have hlow : ∀ t, Xa t ≤ Y p t := gapEq_le (by norm_num) hXa hE (by
      change Xa 0 ≤ Y p 0
      rw [hXa0, h0]; linarith)
    have hup : ∀ t, Y p t ≤ Xb t := gapEq_le (by norm_num) hE hXb (by
      change Y p 0 ≤ Xb 0
      rw [hXb0, h0]; linarith)
    have hin : ∀ t, Y p t ∈ Ioo 0 (2 * π) := fun t =>
      ⟨(hXai t).1.trans_le (hlow t), (hup t).trans_lt (hXbi t).2⟩
    refine ⟨h0, ?_⟩
    have e := tiltEq_iff_gapEq hk0 (fun s => W s p.2) (fun s => Y p (s / c) / 2)
    rw [hkc] at e
    refine e.2 ⟨?_, fun s => ⟨by linarith [(hin (s / c)).1], by linarith [(hin (s / c)).2]⟩⟩
    have e2 : (fun t : ℝ≥0 => 2 * (Y p (k / 4 * t / c) / 2)) = Y p := by
      funext t
      rw [← hc, mul_div_cancel_left₀ _ hcn]
      ring
    rw [hd, e2]
    exact hE
  obtain ⟨θ, hθ⟩ := exists_isTiltedAngle ⟨hκ0, hκ4⟩ Q W' hW'b x hx
  have hm2 := fun t => IGBlueprint.Lib.RMk.measurable_gapPath2 (q := κ) (ρ := 2) (μ := 0)
    IGBlueprint.Lib.RadTransfer.measurable_canonBM0 IGBlueprint.Lib.RadTransfer.continuous_canonBM0 hκ0 hρ t
  refine ⟨θ, fun s p => Y p (s / c) / 2, hθ, fun s => ?_, ?_, fun s => ?_, ?_⟩
  · exact ((hm2 (s / c)).comp (hZm.prodMk (hHm.comp measurable_snd))).div_const 2
  · filter_upwards [hYg] with p h
    refine ⟨?_, h.2⟩
    rw [zero_div, h.1]
    ring
  · have h2 : Measurable fun y : ℝ => 2 * y := measurable_id.const_mul 2
    have htl : (tiltLaw κ).map (fun y => 2 * y) = IGBlueprint.gapLaw κ 2 0 := by
      rw [← map_gapLaw_eq_tiltLaw ⟨hκ0, hκ4⟩, Measure.map_map h2 (measurable_id'.div_const 2)]
      have : ((fun y : ℝ => 2 * y) ∘ fun x : ℝ => x / 2) = id := by
        funext y
        simp only [Function.comp_apply, id_eq]
        ring
      rw [this, Measure.map_id]
    have hpair : Q.map (fun p => (Z p, H p.2)) = (IGBlueprint.gapLaw κ 2 0).prod (P.map H) := by
      rw [← htl, Measure.map_prod_map (tiltLaw κ) P h2 hHm]
      rfl
    have : IsProbabilityMeasure (P.map H) := (Measure.isProbabilityMeasure_map_iff hHm.aemeasurable).2 inferInstance
    have hst := IGBlueprint.Lib.N22_1.stationary_gap_kernel (q := κ) (ρ := 2) (μ := 0) hκ0 hρ hHB h00 (s / c)
    have e : (fun p => Y p (s / c) / 2) = (fun y : ℝ => y / 2) ∘
        (fun z => IGBlueprint.Lib.OneLaw.gapPath κ 2 0 z.1 IGBlueprint.Lib.RadTransfer.canonBM0 z.2 (s / c)) ∘
          fun p => (Z p, H p.2) := rfl
    have hZH : Measurable fun p : ℝ × Ω => (Z p, H p.2) := hZm.prodMk (hHm.comp measurable_snd)
    change Q.map (fun p => Y p (s / c) / 2) = tiltLaw κ
    rw [e, ← Measure.map_map (measurable_id'.div_const 2) ((hm2 (s / c)).comp hZH),
      ← Measure.map_map (hm2 (s / c)) hZH, hpair, hst,
      map_gapLaw_eq_tiltLaw ⟨hκ0, hκ4⟩]
  · filter_upwards [hθ.equation, hYg] with p h1 h2 s
    exact abs_sub_tiltEq_le hκ0 _ _ _ h1 h2.2 s

/-- The stationary copy on a space of its own: for every start there are a probability space, a tilted angle from that start and a
second angle with the same driving path which has the invariant law at every time. -/
theorem stationary_copy {κ : ℝ} (hκ : κ ∈ Ioo 0 4) :
    ∀ x ∈ Ioo 0 π, ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (_ : IsProbabilityMeasure Q)
      (W θ Y : ℝ≥0 → Ω' → ℝ), IsTiltedAngle κ x Q W θ ∧ (∀ s, Measurable (Y s)) ∧
        (∀ᵐ ω ∂Q, TiltEq κ (fun s => W s ω) fun s => Y s ω) ∧ ∀ s, Q.map (Y s) = tiltLaw κ := by
  intro x hx
  obtain ⟨P, hP, hW, -⟩ := IGBlueprint.Lib.RadTransfer.exists_wiener
  obtain ⟨θ, Y, hθ, hY, he, hlaw, -⟩ := exists_stationary_copy hκ P _ hW x hx
  have := isProbabilityMeasure_tiltLaw hκ
  exact ⟨_, inferInstance, (tiltLaw κ).prod P, inferInstance, _, θ, Y, hθ, hY, he.mono fun _ h => h.2, hlaw⟩

#print axioms tiltEq_mono
#print axioms tiltEq_iff_gapEq
#print axioms map_gapLaw_eq_tiltLaw
#print axioms exists_isTiltedAngle
#print axioms exists_stationary_copy
#print axioms stationary_copy

end MoT.N23
