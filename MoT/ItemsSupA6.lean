import MoT.ItemsB

/-!
# Supplement to item 1.9, part 2: the order in which the curve visits the points

In the paper the space-filling curve visits `w` before `z` if the flow line of angle `π/2` from `w` merges into that from `z` on its right side.
The curve of the library is built with the other side, so it is the curve of the paper run backwards. Here: the reversed curve has the order of the
paper, the same law, and Theorem 1.9 for it is the theorem for the curve of the closing list with `t` replaced by `-t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Items

open MoT.Sfc MoT.Full MoT.S26TRA MoT.Pf.S17_N17_2 MoT.Pf.S17_N1 IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin

namespace Sup

local notation "I" => unitInterval

variable {γ : ℝ}

/-- The curve run backwards. -/
abbrev back (c : Contour) : Contour := retime c fun t => -t

theorem back_time {μ : Measure ℂ} {c : Contour} (h : MeasureTime μ c) : MeasureTime μ (back c) := by
  intro a b hab
  have e : (back c).interval a b = c.interval (-b) (-a) := by
    show (c.η ∘ fun t => -t) '' Icc a b = c.η '' Icc (-b) (-a)
    rw [image_comp]; congr 1
    exact image_neg_Icc a b
  rw [e, h _ _ (neg_le_neg hab)]
  congr 1; ring

/-- The backward clock. -/
theorem back_clock {c a : Contour} (τ : ℝ ≃o ℝ) (h0 : τ 0 = 0) (h : c = retime a τ) : ∃ σ : ℝ ≃o ℝ, σ 0 = 0 ∧ back c = retime (back a) σ := by
  let σ : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (fun t => -τ (-t)) (fun a b hab => neg_lt_neg (τ.strictMono (neg_lt_neg hab)))
    fun t => ⟨-τ.symm (-t), by simp⟩
  have hσ : ∀ t, σ t = -τ (-t) := fun _ => rfl
  refine ⟨σ, by rw [hσ, neg_zero, h0, neg_zero], ?_⟩
  rw [h]
  refine congrArg Contour.mk (funext fun t => ?_)
  show a.η (τ (-t)) = a.η (-σ t)
  rw [hσ, neg_neg]

theorem back_clocked {μ : Measure ℂ} {c a : Contour} (hT : MeasureTime μ a) (τ : ℝ ≃o ℝ) (h0 : τ 0 = 0) (h : c = retime a τ) :
    clocked μ (back c) = back a :=
  have ⟨σ, h1, h2⟩ := back_clock τ h0 h
  clocked_unique (back_time hT) σ h1 h2

theorem back_proper {c : Contour} (h : c.proper) : (back c).proper :=
  ⟨h.1.comp continuous_neg, h.2.2.comp tendsto_neg_atBot_atTop, h.2.1.comp tendsto_neg_atTop_atBot⟩

/-- The two charts for the backward curves. -/
theorem moved_back {m : ℂ} {h₀ h : PlaneField} {ξ₀ ξ : Contour} (M : Moved γ m h₀ ξ₀ h ξ) (hT : MeasureTime (planeArea γ h₀) (quantumCurve γ h₀ ξ₀))
    (hc : ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧ ξ₀ = retime (quantumCurve γ h₀ ξ₀) τ) (h1 : back ξ ∈ Md) (h2 : back ξ₀ ∈ Md) :
    Moved γ m h₀ (back ξ₀) h (back ξ) := by
  obtain ⟨τ, a1, a2⟩ := hc
  obtain ⟨σ, b1, b2⟩ := M.clock
  have e0 : quantumCurve γ h₀ (back ξ₀) = back (quantumCurve γ h₀ ξ₀) := back_clocked hT τ a1 a2
  have e1 : quantumCurve γ h (back ξ) = back (quantumCurve γ h ξ) := back_clocked M.time σ b1 b2
  refine ⟨M.ne, M.field, ?_, M.area, ?_, ?_, ?_, ?_, ?_, h1, h2, ?_⟩
  · rw [e0, e1, M.curve]; rfl
  · rw [e1]; exact back_time M.time
  · rw [e1]; exact back_clock σ b1 b2
  · rw [e0]; exact back_proper M.proper
  · rw [e0]; exact M.onto.comp neg_surjective
  · rw [e0]; show (quantumCurve γ h₀ ξ₀).η (-0) = 0; rw [neg_zero, M.zero]
  · rw [clocked_dilate h2 M.ne]
    conv_lhs => rw [M.lebesgue, clocked_dilate M.md₀ M.ne]
    refine congrArg Contour.mk (funext fun t => ?_)
    show m * ξ₀.η (_ * -t) = m * ξ₀.η (-(_ * t))
    rw [mul_neg]

/-- The backward curve is again in the setting. -/
theorem any_back (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hC : AnyCoupled γ P h ξ) :
    AnyCoupled γ P h fun x => back (ξ x) := by
  obtain ⟨r1, r2⟩ := MoT.Pf.S17_N17_2.curveLaw_reverse γ hγ
  have r1' : AEMeasurable (fun c : Contour => back c) (P.map ξ) := by rw [hC.curve.2]; exact r1
  refine ⟨hC.prob, hC.meas, hC.field, ⟨r1'.comp_aemeasurable hC.curve.1, ?_⟩, hC.indep.comp₀ hC.meas hC.curve.1 aemeasurable_id r1'⟩
  have h1 := AEMeasurable.map_map_of_aemeasurable r1' hC.curve.1
  rw [hC.curve.2, r2] at h1
  exact h1.symm

/-- The backward curve in quantum time, and its pair of lengths. -/
theorem pair_back (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hC : AnyCoupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      quantumCurve γ (h x) (back (ξ x)) = back η ∧
        lengthPair γ (h x) (back η) = fun t => (lengthPair γ (h x) η (-t)).swap := by
  have := hC.prob
  have hB := any_back hγ hC
  obtain ⟨h₀, ξ₀, hC₀, H⟩ := exists_moved hγ hC
  have hB₀ := (rev_coupled hγ hC₀).1
  have m1 : ∀ᵐ x ∂P, back (ξ x) ∈ Md := ae_of_ae_map (p := fun c => c ∈ Md) hB.curve.1 (by rw [hB.curve.2]; exact ae_Md hγ)
  have m2 : ∀ᵐ q ∂P.prod (volume : Measure I), back (ξ₀ q) ∈ Md :=
    ae_of_ae_map (p := fun c => c ∈ Md) hB₀.curve.1 (by rw [hB₀.curve.2]; exact ae_Md hγ)
  have H' : ∀ᵐ q ∂P.prod (volume : Measure I), ∃ m : ℂ, Moved γ m (h₀ q) (back (ξ₀ q)) (h q.1) (back (ξ q.1)) := by
    filter_upwards [H, MoT.Pf.S17_N17_3.quantum_clock γ hγ _ _ _ hC₀, ae_add m1, m2] with q ⟨m, M⟩ h1 h2 h3
    obtain ⟨hT, -, -, -, -, τ, -, h0, hτ⟩ := h1
    exact ⟨m, moved_back M hT ⟨τ, h0, hτ⟩ h2 h3⟩
  refine ae_strip (ν := (volume : Measure I)) ?_
  filter_upwards [H, ae_pair hγ hC hC₀ H, ae_pair hγ hB hB₀ H', (rev_coupled hγ hC₀).2, MoT.S19BRB.n19_7_moves γ hγ _ _ _ hC₀ 0 1 one_ne_zero]
    with q ⟨m, M⟩ p1 p2 p3 p4
  obtain ⟨σ, b1, b2⟩ := M.clock
  have e1 : quantumCurve γ (h q.1) (back (ξ q.1)) = back (quantumCurve γ (h q.1) (ξ q.1)) := back_clocked M.time σ b1 b2
  refine ⟨e1, ?_⟩
  have p5 := p2.2
  rw [e1, p3] at p5
  rw [p5, p1.2]
  exact p4.2.2.2.1

/-- A two-sided planar Brownian motion run backwards. -/
theorem pair_neg {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {s r : ℝ} {Z : ℝ → Ω → ℝ × ℝ} (h : BrownianPair s r Z P) :
    BrownianPair s r (fun t => Z (-t)) P where
  prob := h.prob
  meas t := h.meas (-t)
  zero := by simpa only [neg_zero] using h.zero
  cont := h.cont.mono fun x hx => hx.comp continuous_neg
  indep n t ht := by
    have hu : Monotone fun i : Fin (n + 1) => -t (Fin.rev i) := fun a b hab => neg_le_neg (ht (Fin.rev_le_rev.2 hab))
    have h2 := (h.indep n _ hu).precomp (g := (Fin.rev : Fin n → Fin n)) Fin.rev_injective
    have h3 := h2.comp (fun _ => fun z : ℝ × ℝ => -z) fun _ => measurable_neg
    refine h3.congr fun i => ae_of_all _ fun x => ?_
    show -(Z (-t (Fin.rev (Fin.rev i).succ)) x - Z (-t (Fin.rev (Fin.rev i).castSucc)) x) = Z (-t i.succ) x - Z (-t i.castSucc) x
    rw [Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev, neg_sub]
  law a b hab x y := by
    have h1 := h.law (-b) (-a) (neg_le_neg hab) (-x) (-y)
    have e1 : (fun ω => x * (Z (-b) ω - Z (-a) ω).1 + y * (Z (-b) ω - Z (-a) ω).2) =
        fun ω => -x * (Z (-a) ω - Z (-b) ω).1 + -y * (Z (-a) ω - Z (-b) ω).2 := by
      funext ω; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    rw [e1, h1]
    congr 2; ring

/-- The curve of a whole-plane field has the law `curveLaw γ`. -/
theorem contour_law (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {z : SeedList} {h : Ω → PlaneField} {L R : Ω → Tree}
    (hW : WholeTrees (γ ^ 2) P z h L R) : HasLawOn P (fun x => ordinaryContour (γ ^ 2) (h x)) (curveLaw γ) := by
  have hk := flowing_sq hγ
  have hF : Measurable (planeContour (γ ^ 2)) := (n32_2 _ hk).1.1
  have hh : HasLawOn P h (plaw (sd (γ ^ 2))) := by
    show HasLawOn P h (Background.plane (sd (γ ^ 2)).r).law
    rw [sd_r hk]; exact hW.2.1.2.2.2.1
  have hR := meas_reduce (γ ^ 2)
  refine ⟨(hF.comp hR).comp_aemeasurable hh.1, ?_⟩
  unfold curveLaw
  rw [law_eq hk, Measure.map_map hF hR, ← hh.2, AEMeasurable.map_map_of_aemeasurable (hF.comp hR).aemeasurable hh.1]
  rfl

end Sup

/-- **The order of the curve in the paper** (page 25: "`w` comes before `z` if it is the case that `η^L_w` merges with `η^L_z` on its right
side. ... Space-filling `SLE_{κ'}` is the unique, continuous, non-self-crossing and non-self-tracing path which visits the `z_n` according to this
ordering"), and Theorem 1.9 for this curve.

*In Lean:* `back c` is `c` run backwards, `t ↦ c(-t)`.
1. Let `h` be a whole-plane field, `z` a dense list of points, `L` and `R` the flow lines of angle `π/2` and `-π/2` from these points
   (`WholeTrees`), and `ζ` the backward curve of the library for `h`. Its law is `curveLaw γ`, the law of the curve in item 1.9. Almost surely it
   visits the points `z i` at different times `T i`, which are dense, with `T i < T j` exactly if the line from `z i` merges into the line from
   `z j` on the right side (`port = 1`; `port = 0` is the left side).
2. In the setting of item 1.9 the curve `back ξ` is again in this setting, in every embedding, and in quantum time it is `back η`.
3. The boundary lengths as the paper takes them: the flow lines from a point do not change if the curve is run backwards, so the pair at the time
   `t` is `Z(-t)`, with `Z = (L, R)` as in item 1.9. With the same speed as in `item_1_10` this is a two-sided Brownian motion with the
   covariance (1.8).
4. `lengthPair` gives for the backward curve the pair `Z(-t)` with `L` and `R` exchanged, since its walks are named by the side as seen from the
   curve. So all of item 1.9 holds for the curve of the paper. -/
theorem item_1_9_order (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (z : SeedList) (h : Ω → PlaneField) (L R : Ω → Tree), WholeTrees (γ ^ 2) P z h L R →
      let ζ := fun x => Sup.back (ordinaryContour (γ ^ 2) (h x))
      HasLawOn P ζ (curveLaw γ) ∧
        ∀ᵐ x ∂P, Continuous (ζ x).η ∧ ∃ T : ℕ → ℝ, DenseRange T ∧ Function.Injective T ∧ (∀ i, (ζ x).η (T i) = z i) ∧
          ∀ i j, T i < T j ↔ i ≠ j ∧ port (γ ^ 2) (π / 2) z (L x) i j = 1) ∧
    ∃ v > 0, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), AnyCoupled γ P h ξ →
      let η := fun x => quantumCurve γ (h x) (ξ x)
      let Z := fun x => lengthPair γ (h x) (η x)
      AnyCoupled γ P h (fun x => Sup.back (ξ x)) ∧ (∀ᵐ x ∂P, quantumCurve γ (h x) (Sup.back (ξ x)) = Sup.back (η x)) ∧
        BrownianPair 1 (-Real.cos (4 * π / kappa' γ)) (fun t x => Z x (-(v * t))) P ∧
        ∀ᵐ x ∂P, lengthPair γ (h x) (Sup.back (η x)) = fun t => (Z x (-t)).swap := by
  refine ⟨fun P z h L R hW => ?_, ?_⟩
  · have hl := Sup.contour_law hγ hW
    obtain ⟨r1, r2⟩ := MoT.Pf.S17_N17_2.curveLaw_reverse γ hγ
    have r1' : AEMeasurable (fun c : Contour => Sup.back c) (P.map fun x => ordinaryContour (γ ^ 2) (h x)) := by rw [hl.2]; exact r1
    refine ⟨⟨r1'.comp_aemeasurable hl.1, ?_⟩, ?_⟩
    · have h1 := AEMeasurable.map_map_of_aemeasurable r1' hl.1
      rw [hl.2, r2] at h1
      exact h1.symm
    · filter_upwards [(n32_2 _ (flowing_sq hγ)).1.2 P z h L R hW] with x hx
      obtain ⟨hc, T, h1, h2, h3, h4⟩ := hx.2.2.1.1
      refine ⟨hc.comp continuous_neg, fun i => -T i, neg_surjective.denseRange.comp h1 continuous_neg, fun i j e => h2 (neg_injective e),
        fun i => ?_, fun i j => ?_⟩
      · show (ordinaryContour (γ ^ 2) (h x)).η (- -T i) = z i
        rw [neg_neg]; exact h4 i
      · have hij := h3 i j
        have hd : leftOrder (γ ^ 2) z (L x) i j ↔ i ≠ j ∧ port (γ ^ 2) (π / 2) z (L x) i j = 0 := Iff.rfl
        have h01 : port (γ ^ 2) (π / 2) z (L x) i j = 1 ↔ port (γ ^ 2) (π / 2) z (L x) i j ≠ 0 := by
          generalize port (γ ^ 2) (π / 2) z (L x) i j = q
          revert q; decide
        rw [neg_lt_neg_iff, h01]
        constructor
        · intro hlt
          have hne : i ≠ j := fun e => by subst e; exact lt_irrefl _ hlt
          exact ⟨hne, fun h0 => (hij.1 (hd.2 ⟨hne, h0⟩)).not_gt hlt⟩
        · rintro ⟨hne, h0⟩
          refine lt_of_le_of_ne (not_lt.1 fun hlt => h0 (hd.1 (hij.2 hlt)).2) fun e => hne (h2 e).symm
  · obtain ⟨v, hv, B⟩ := item_1_10 γ hγ
    refine ⟨v, hv, fun P h ξ hC => ⟨Sup.any_back hγ hC, (Sup.pair_back hγ hC).mono fun x hx => hx.1, ?_,
      (Sup.pair_back hγ hC).mono fun x hx => hx.2⟩⟩
    have := Sup.pair_neg (B P h ξ hC).1
    simpa only [mul_neg] using this

end MoT.Items
