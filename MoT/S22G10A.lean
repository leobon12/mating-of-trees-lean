import MoT.Sk22Def
import MoT.Pf.S22_G1h
import MoT.Pf.S22_G1l
import MoT.Pf.S22_G2

/-!
# Piece 22.G10, part A: the chord

* `diam_le_gap`: while the points `±x` are not swallowed, their gap `D_t = g_t(x) - g_t(-x)` is at least the diameter of the hull (22.G1).
* `bare_bm`: the driver of the ordinary chord, divided by `√K`, is a Brownian motion on the space of stages.
* `gap_law`: the bound of 22.G2 for the chord.

Text `31-comparison.tex` 139-151.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real ComplexConjugate
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.StrongMarkov
open QuantumZipper (fwdHull fwdMap swallowTime)

namespace MoT.S22G10

open MoT.Sk22

/-! ## The gap and the diameter -/

/-- The gap of two real marks which are not swallowed is at least the diameter of the hull. -/
theorem diam_le_gap {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {t x : ℝ} (ht : 0 < t) (hx : 0 < x) (ha : alive W t x) :
    Metric.diam (fwdHull W t) ≤ gapSpan W t x := by
  obtain ⟨hA, hc, h0, hg, hr⟩ := Pf.S22_G1l.loewner_hull hW hW0 ht
  obtain ⟨α, β, G, -, -, h3, -, h5, h6, -, -, h9, -⟩ := Pf.S22_G1h.hull_exterior hA hc h0 hg
  have hK : IsOpen (closure (fwdHull W t) ∪ conj '' closure (fwdHull W t))ᶜ :=
    (isClosed_closure.union (Complex.conjCLE.toHomeomorph.isClosedMap _ isClosed_closure)).isOpen_compl
  have key : ∀ y : ℝ, y ≠ 0 → ENNReal.ofReal t < swallowTime W (y : ℂ) →
      (y : ℂ) ∉ closure (fwdHull W t) ∧ (G y).re = (fwdMap W t (y : ℂ)).re + W t := by
    intro y hy hs
    obtain ⟨h1, h2⟩ := hr y hy hs
    refine ⟨h1, ?_⟩
    have hm : (y : ℂ) ∈ (closure (fwdHull W t) ∪ conj '' closure (fwdHull W t))ᶜ := by
      rintro (h | ⟨w, hw, hwy⟩)
      · exact h1 h
      · refine h1 ?_
        have : w = (y : ℂ) := by rw [← Complex.conj_conj w, hwy, Complex.conj_ofReal]
        exact this ▸ hw
    rw [h2 G h5 (h6.continuousOn.continuousAt (hK.mem_nhds hm))]
    simp
  obtain ⟨p1, p2⟩ := key x hx.ne' ha.1
  obtain ⟨n1, n2⟩ := key (-x) (neg_ne_zero.2 hx.ne') ha.2
  have e1 := (h9 x p1).2.1 hx
  have e2 := (h9 (-x) n1).2.2 (neg_lt_zero.2 hx)
  unfold gapSpan
  linarith

/-- At time zero nothing is swallowed. -/
theorem fwdHull_zero {W : ℝ → ℝ} (hW : Continuous W) : fwdHull W 0 = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => ?_
  have h1 := QuantumZipper.swallowTime_pos hW hz.1
  have h2 := hz.2
  rw [ENNReal.ofReal_zero] at h2
  exact absurd (h1.trans_le h2) (lt_irrefl _)

/-! ## The driver of the chord -/

/-- The driver divided by `√K`, on the space of stages. -/
def bm (K : ℝ) (t : ℝ≥0) (a : Stage) : ℝ := (√K)⁻¹ * wP t a

theorem bare_good {K : ℝ} (hK : 0 < K) : ∀ᵐ a ∂stageLaw K .bare, a ∈ GoodSt := by
  have e1 : IsEmpty (Fin Word.bare.left.length) := ⟨fun i => absurd i.2 (Nat.not_lt_zero _)⟩
  have e2 : IsEmpty (Fin Word.bare.right.length) := ⟨fun i => absurd i.2 (Nat.not_lt_zero _)⟩
  refine ae_goodSt hK N4_6.ready_bare.1 ?_ ?_ <;> simp

theorem wP_eq {a : Stage} (h : a ∈ GoodSt) (t : ℝ≥0) : wP t a = a.W t := by
  have h1 : a ∈ DrvGood := ⟨h.2.2.1, h.2.2.2⟩
  simp only [wP, ite_eq_left h1]

theorem bare_bm {K : ℝ} (hK : 0 < K) : IsBrownianReal (bm K) (stageLaw K .bare) := by
  obtain ⟨e, X, hrun, -, hlaw⟩ : IsStageLaw K .bare (stageLaw K .bare) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK N4_6.ready_bare.1)
  obtain ⟨hXm, ⟨F, B, hE⟩, -⟩ := hrun
  have hgood : ∀ᵐ ω ∂e.law, X ω ∈ GoodSt := by
    have := bare_good hK
    rw [← hlaw] at this
    exact ae_of_ae_map hXm.aemeasurable this
  have hs : 0 < √K := Real.sqrt_pos.2 hK
  have hB : IsBrownianReal B e.law := hE.2.1.1
  have heq : ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, bm K t (X ω) = B t ω := by
    filter_upwards [hgood, hE.2.2.2.2.2] with ω h1 h2 t
    have h7 := h2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (by
      show _ < (X ω).life
      rw [h1.2.1]; exact ENNReal.coe_lt_top)
    have e1 : (Finset.univ : Finset (Fin Word.bare.left.length)) = ∅ := rfl
    have e2 : (Finset.univ : Finset (Fin Word.bare.right.length)) = ∅ := rfl
    rw [e1, e2] at h7
    have h8 : (X ω).W t = √K * B t ω := by simpa using h7
    rw [bm, wP_eq h1, h8, inv_mul_cancel_left₀ hs.ne']
  have hm : ∀ t, Measurable (bm K t) := fun t => (measurable_wP t).const_mul _
  refine ⟨⟨fun I => ?_⟩, ae_of_all _ fun a => (continuous_wP a).const_mul _⟩
  have hI : Measurable fun a : Stage => I.restrict (bm K · a) := measurable_pi_iff.2 fun i => hm i
  refine ⟨hI.aemeasurable, ?_⟩
  rw [← hlaw, Measure.map_map hI hXm, ← (hB.toIsPreBrownianReal.hasLaw I).map_eq]
  refine Measure.map_congr ?_
  filter_upwards [heq] with ω h
  funext i
  exact h i

/-- The marks `±x` reach the gap `c` before one of them is swallowed. -/
def Reach (x c : ℝ) : Set Stage := {a | ∃ t : ℝ, 0 ≤ t ∧ alive a.realDriver t x ∧ c ≤ gapSpan a.realDriver t x}

/-- **22.G2 (upper bound) for the chord.** -/
theorem gap_law {K : ℝ} (hK : 4 < K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x c : ℝ, 0 < x → 2 * x < c →
      stageLaw K .bare (Reach x c) ≤ ENNReal.ofReal (C * (2 * x / c) ^ (α * (K / 2 - 2))) := by
  have hK0 : 0 < K := by linarith
  obtain ⟨C, hC, h⟩ := Pf.S22_G2.two_gaps_upper.{0} hK hα hα1
  refine ⟨C, hC, fun x c hx hxc => ?_⟩
  have hB := bare_bm hK0
  have : IsProbabilityMeasure (stageLaw K .bare) := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have h1 := h hB (fun t => (measurable_wP t).const_mul _) (fun a => (continuous_wP a).const_mul _) x c hx hxc
  have hd : ∀ᵐ a ∂stageLaw K .bare, QuantumZipper.drive K (bm K) a = a.realDriver := by
    filter_upwards [bare_good hK0] with a ha
    funext s
    simp only [QuantumZipper.drive, bm, Drive.realDriver]
    rw [mul_inv_cancel_left₀ (Real.sqrt_pos.2 hK0).ne', wP_eq ha]
  refine le_trans (measure_mono_ae ?_) (((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) ?_).2 h1))
  · filter_upwards [hd] with a ha
    rintro ⟨t, ht, h2, h3⟩
    refine ⟨t, ht, ?_⟩
    rw [ha]
    exact ⟨h2.1, h2.2, h3⟩
  · have : 0 < c := by linarith
    positivity

end MoT.S22G10
