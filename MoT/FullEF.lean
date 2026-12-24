import MoT.FullEE
import MoT.S19BRB
import MoT.Sk22Join

/-!
# Items for every embedding, part F: the pair of boundary lengths (1.10)

`walk_moved`, `incr_moved`: walks and net lengths under a complex factor, if the curve at the time is good in both charts. `lengthPair_moved`: the pair of
lengths is that of the first-hit chart. `item1_10_any`: **1.10 for every embedding** (`BrownianLengthsAny`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.Sfc MoT.Pf.S17_N17_2 MoT.S26TRA MoT.S19BRB

local notation "I" => unitInterval

variable {γ : ℝ}

/-! ## One uniform variable less -/

theorem pair_strip {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U] {P : Measure Ω} {ν : Measure U} [IsProbabilityMeasure ν] (hP : IsProbabilityMeasure P)
    {s r : ℝ} {Z₀ : ℝ → Ω × U → ℝ × ℝ} {Z : ℝ → Ω → ℝ × ℝ} (h : BrownianPair s r Z₀ (P.prod ν)) (e : ∀ᵐ q ∂P.prod ν, ∀ t, Z t q.1 = Z₀ t q) :
    BrownianPair s r Z P where
  prob := hP
  meas t := (map_strip (h.meas t) (e.mono fun q hq => hq t)).1
  zero := ae_strip (ν := ν) (by filter_upwards [h.zero, e] with q h1 h2; rw [h2, h1])
  cont := ae_strip (ν := ν) (by filter_upwards [h.cont, e] with q h1 h2; simpa only [h2] using h1)
  indep n t ht := by
    have h1 := h.indep n t ht
    have m0 : ∀ i : Fin n, AEMeasurable (fun q => Z₀ (t i.succ) q - Z₀ (t i.castSucc) q) (P.prod ν) := fun i => (h.meas _).sub (h.meas _)
    have m1 := fun i : Fin n => map_strip (F := fun ω => Z (t i.succ) ω - Z (t i.castSucc) ω) (m0 i) (e.mono fun q hq => by simp only [hq])
    have m2 := map_strip (F := fun ω (i : Fin n) => Z (t i.succ) ω - Z (t i.castSucc) ω)
      (G := fun q (i : Fin n) => Z₀ (t i.succ) q - Z₀ (t i.castSucc) q) (AEMeasurable.of_eval m0) (e.mono fun q hq => by simp only [hq])
    refine (iIndepFun_iff_map_fun_eq_pi_map fun i => (m1 i).1).2 ?_
    rw [m2.2, (iIndepFun_iff_map_fun_eq_pi_map m0).1 h1]
    congr 1; funext i; exact ((m1 i).2).symm
  law a b hab x y := by
    have h1 : AEMeasurable (fun q => x * (Z₀ b q - Z₀ a q).1 + y * (Z₀ b q - Z₀ a q).2) (P.prod ν) := by
      have := (h.meas b).sub (h.meas a)
      exact (this.fst.const_mul x).add (this.snd.const_mul y)
    rw [← h.law a b hab x y]
    exact (map_strip h1 (e.mono fun q hq => by simp only [hq])).2

/-! ## Walks and lengths -/

/-- The curve at the time `t` in two charts gives the dilation of the walks. -/
theorem dil_of {k : ℝ} {m : ℂ} (hm : m ≠ 0) {c : Contour} {t : ℝ} (h : Clockable (reroot c t)) (h1 : EqvC k (clocked volume (reroot c t)))
    (h2 : EqvC k (clocked volume (reroot (dilate m c) t))) : Dil k m (clocked volume (reroot c t)) := by
  refine ⟨h1.1, ?_⟩
  have e : clocked volume (reroot (dilate m c) t) = clocked volume (dilate m (clocked volume (reroot c t))) := by
    obtain ⟨A, ρ, hA, hρ, eA⟩ := h
    have e0 : clocked volume (reroot c t) = A := clocked_of hA hρ eA
    rw [reroot_dilate, e0]
    rw [show dilate m (reroot c t) = retime (dilate m A) ρ by rw [eA]; rfl]
    exact clocked_rt (clockable_dilate (e0 ▸ h1.1) hm) ρ hρ
  rw [← e]
  exact walks_of_eqvC h2 h1 hm e

/-- From the property of the curve at `t` for almost every factor. -/
theorem dil_ae {k : ℝ} {c : Contour} (h : EqvC k c) : ∀ᵐ m : ℂ, Dil k m c := by
  filter_upwards [h.2, Measure.ae_ne volume (0 : ℂ)] with m h1 h2 using ⟨h.1, h1 h2⟩

theorem incr_moved {m : ℂ} (hm : m ≠ 0) {h : PlaneField} {c : Contour} {S : Set ℝ} (hG : GoodWalks γ h c S) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S)
    (hc : ∀ u, Clockable (reroot c u)) (d1 : Dil (γ ^ 2) m (clocked volume (reroot c s))) (d2 : Dil (γ ^ 2) m (clocked volume (reroot c t))) (i : Side) :
    increment γ (chg γ ⊤ (fun z => m⁻¹ * z) h) (dilate m c) i s t = increment γ h c i s t := by
  have e : chg γ ⊤ (fun z => m⁻¹ * z) h = chg γ ⊤ (fn m⁻¹ (ib m 0)) h := by congr 1; funext z; simp [fn, ib]
  rw [e]
  exact increment_af hm hG hs ht i (walk_dil hm (hc _) d1 i) (walk_dil hm (hc _) d2 i)

/-- Two charts one after the other. -/
theorem similar_similar (γ : ℝ) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (p : PlaneField × Contour) :
    similar γ a (similar γ b p) = similar γ (a * b) p := by
  refine Prod.ext ?_ ?_
  · show chg γ ⊤ (mulChart a⁻¹) (chg γ ⊤ (mulChart b⁻¹) p.1) = chg γ ⊤ (mulChart (a * b)⁻¹) p.1
    rw [chg_chg γ (inv_ne_zero hb) (inv_ne_zero ha), mul_inv, mul_comm]
  · exact congrArg Contour.mk (funext fun t => (mul_assoc a b _).symm)

theorem lengthWalk_dilate (m : ℂ) (c : Contour) (z : ℝ → ℝ) (t u : ℝ) : lengthWalk (dilate m c).η z t u = m * lengthWalk c.η z t u := rfl

theorem cut_dilate {m : ℂ} (hm : m ≠ 0) (c : Contour) (t : ℝ) : Sfc.cut (dilate m c) t = (fun z => m * z) '' Sfc.cut c t := by
  unfold Sfc.cut past future
  rw [image_inter (mul_right_injective₀ hm), image_image, image_image]; rfl

theorem AllTimes.dilate {m : ℂ} (hm : m ≠ 0) {c : Contour} {Z : ℝ → ℝ × ℝ} (H : AllTimes c Z) : AllTimes (dilate m c) Z := by
  refine ⟨fun i s t => ?_, fun t => ?_⟩
  · obtain ⟨u, hu, v, hv, h1, h2⟩ := H.1 i s t
    exact ⟨u, hu, v, hv, h1, fun w hw => congrArg (m * ·) (h2 w hw)⟩
  · rw [cut_dilate hm, H.2 t, image_iUnion]
    exact iUnion_congr fun i => by rw [image_image]; rfl

theorem ae_allTimes (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, AllTimes (quantumCurve γ (h x) (ξ x)) (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))) := by
  filter_upwards [MoT.JNH.thm20_1 γ hγ P h ξ hC (TopologicalSpace.denseSeq ℂ) (TopologicalSpace.denseRange_denseSeq ℂ)] with x hx
  refine ⟨fun i s t => ?_, hx.2⟩
  obtain ⟨u, hu, v, hv, h1, -, h3⟩ := (hx.1 i).merge s t
  exact ⟨u, hu, v, hv, h1, h3⟩

/-- **The pair of lengths** of the given chart: that of the first-hit chart. -/
theorem ae_pair (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}
    (hC : AnyCoupled γ P h ξ) {h₀ : Ω × I → PlaneField} {ξ₀ : Ω × I → Contour} (hC₀ : Coupled γ (P.prod (volume : Measure I)) h₀ ξ₀)
    (H : ∀ᵐ q ∂P.prod (volume : Measure I), ∃ m : ℂ, Moved γ m (h₀ q) (ξ₀ q) (h q.1) (ξ q.1)) :
    ∀ᵐ q ∂P.prod (volume : Measure I), let Z₀ := lengthPair γ (h₀ q) (quantumCurve γ (h₀ q) (ξ₀ q))
      IsPair γ (h q.1) (quantumCurve γ (h q.1) (ξ q.1)) Z₀ ∧ lengthPair γ (h q.1) (quantumCurve γ (h q.1) (ξ q.1)) = Z₀ := by
  have := hC.prob
  have hE := ae_eqvC hγ
  have h00 : ∀ᵐ x ∂P, EqvC (γ ^ 2) (ξ x) := ae_of_ae_map hC.curve.1 (by rw [hC.curve.2]; exact hE)
  filter_upwards [H, ae_add (ae_times_any hγ hC hE), ae_time0 hγ hC₀ hE, S19BRB.ae_fix hγ hC₀ 0 hE, ae_clockable hγ hC₀, ae_good1 hγ hC₀, ae_path hγ hC₀,
    ae_add h00] with q ⟨m, M⟩ h1 h2 h3 h4 h5 h6 h7
  have e0 : clocked volume (reroot (quantumCurve γ (h q.1) (ξ q.1)) 0) = ξ q.1 := by
    obtain ⟨r, hr, e⟩ := M.clock
    have hz : (quantumCurve γ (h q.1) (ξ q.1)).η 0 = 0 := by rw [M.curve]; show m * _ = 0; rw [M.zero, mul_zero]
    rw [reroot_zero hz]
    exact clocked_of (σ := r.symm) (area_of_md M.md) (by rw [OrderIso.symm_apply_eq, hr]) (retime_inv e)
  have g0 : EqvC (γ ^ 2) (clocked volume (reroot (quantumCurve γ (h q.1) (ξ q.1)) 0)) := by rw [e0]; exact h7
  rw [M.curve] at h1 g0
  have d0 := dil_of M.ne (h4 0) h3 g0
  have key : IsPair γ (h q.1) (quantumCurve γ (h q.1) (ξ q.1)) (lengthPair γ (h₀ q) (quantumCurve γ (h₀ q) (ξ₀ q))) := by
    refine ⟨h6.1.1, ?_⟩
    filter_upwards [h6.1.2, h1, h2, h5] with t a1 a2 a3 ⟨S, a4, a5, a6⟩ i
    rw [a1 i, M.curve, M.field]
    exact (incr_moved M.ne a6 a4 a5 h4 d0 (dil_of M.ne (h4 t) a3 a2) i).symm
  exact ⟨key, lengthPair_eq key⟩

/-- **Item 1.10 for every embedding.** -/
theorem item1_10_any (γ : ℝ) (hγ : γ ∈ Ioo 0 2) : BrownianLengthsAny γ := by
  obtain ⟨v, hv, B⟩ := MoT.Sk22.join1_10 γ hγ
  refine ⟨v, hv, fun {Ω} _ P h ξ hC => ?_⟩
  have := hC.prob
  obtain ⟨h₀, ξ₀, hC₀, H⟩ := exists_moved hγ hC
  have h1 := ae_pair hγ hC hC₀ H
  obtain ⟨b1, b2, b3⟩ := B _ h₀ ξ₀ hC₀
  refine ⟨pair_strip hC.prob b1 (h1.mono fun q hq t => congrFun hq.2 _), ae_strip (ν := (volume : Measure I)) ?_, fun t => ae_strip (ν := (volume : Measure I)) ?_,
    ae_strip (ν := (volume : Measure I)) ?_⟩
  · filter_upwards [h1] with q hq
    rw [hq.2]; exact hq.1
  · filter_upwards [H, h1, b3 t, S19BRB.ae_fix hγ hC₀ 0 (ae_eqvC hγ), S19BRB.ae_fix hγ hC₀ t (ae_eqvC hγ), ae_goodfix hγ hC₀ t, ae_clockable hγ hC₀]
      with q ⟨m, M⟩ g1 g2 g3 g4 ⟨S, g5, g6, g7⟩ g8
    filter_upwards [(qmp_mulC M.ne).ae (dil_ae g3), (qmp_mulC M.ne).ae (dil_ae g4), Measure.ae_ne volume (0 : ℂ)] with a a1 a2 a3 i
    rw [g1.2, M.sim, similar_similar γ a3 M.ne, g2 i]
    exact (incr_moved (mul_ne_zero a3 M.ne) g7 g5 g6 g8 a1 a2 i).symm
  · filter_upwards [H, h1, ae_allTimes hγ hC₀] with q ⟨m, M⟩ g1 g2
    rw [g1.2, M.curve]; exact g2.dilate M.ne

end MoT.Full
