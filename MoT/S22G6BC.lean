import MoT.S22G6BB
import MoT.SkBDef
import MoT.Sk04Def

/-!
# 22.G6b, part C: the bank points and the running minimum, for one sample

`timed_of`: the timed list of the half with its reading (`HalfLift`, `HalfRead`) gives the chord in the quantum clock (`Timed`). `Records`: every bank point is
visited at a record time of the path. `marks`: the two implications of 22.G6b.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal
open IGBlueprint.Lib.N33_1FinHo (Full)
open MoT.Sfc MoT.SkB

namespace MoT.S22G6B

/-- The list of the future half for `k ≤ 2`: one entry. -/
def oneBead (l : ℝ) (h₀ : HField) (c : Curve) : RawChain (Dec hWin 1) := fun n => if n = 0 then some (l, (h₀, fun _ => c)) else none

theorem bankPos_one (γ l : ℝ) (h₀ : HField) (c : Curve) (i : Side) (y : ℝ) :
    bankPos γ (forget (oneBead l h₀ c)) i 0 y = bankLen γ h₀ i (Ioc 0 y) := by
  have h1 : ∀ j : ℕ, ¬((forget (oneBead l h₀ c) j).isSome ∧ lab (forget (oneBead l h₀ c)) j < lab (forget (oneBead l h₀ c)) 0) := by
    rintro j ⟨h2, h3⟩
    rcases eq_or_ne j 0 with rfl | hj
    · exact lt_irrefl _ h3
    · simp [forget, RawChain.map, oneBead, hj] at h2
  unfold bankPos
  simp only [h1, ite_false, tsum_zero, zero_add]
  rfl

variable {γ : ℝ} {g : PlaneField} {c : Contour} {l : ℝ} {h₀ : HField} {a : Stage} {V : ℕ → Region} {F : ℕ → SphereMap} {b : ℕ → ℝ → Sph}

/-- **The chord in the quantum clock.** -/
theorem timed_of (hk : γ ^ 2 ≤ 2) (hL : HalfLift γ g c 0 .right (oneBead l h₀ a.path) V F b) (hR : HalfRead γ g c 0 .right (oneBead l h₀ a.path) V b)
    (hc : Continuous c.η) (hA : planeArea γ g = volume.map c.η) (hM : planeArea γ g {z | (c.η ⁻¹' {z}).Nontrivial} = 0) :
    beadTimes c 0 .right (V 0) = Ici 0 ∧ Timed γ h₀ a (b 0) := by
  have h0 : oneBead l h₀ a.path 0 = some (l, (h₀, fun _ => a.path)) := rfl
  have hs : (oneBead l h₀ a.path 0).isSome := rfl
  obtain ⟨n, -, hn, hT⟩ := hR.thick hk
  obtain rfl : 0 = n := hn 0 hs
  have hB := (hL.entry 0 l _ h0).2
  refine ⟨hT, ⟨hT ▸ hB.cont, fun u hu e => ?_, ?_, hB.start, ?_, ?_, ?_⟩⟩
  · have h1 := (hR.closing 0 hs u (hT ▸ hu)).1 e
    rw [hT] at h1
    have h2 : u + 1 ≤ u := h1.2 (show (0 : ℝ) ≤ u + 1 by linarith)
    linarith
  · exact (hR.opening 0 hs 0 (hT ▸ self_mem_Ici)).2 (by rw [hT]; exact isLeast_Ici)
  · have h1 := hR.clock 0 l _ h0
    rwa [hT] at h1
  · obtain ⟨τ, h1, -, h2, h3⟩ := hR.untimed 0 l _ h0
    rw [hT, interior_Ici] at h2
    exact ⟨τ, h1, h2, h3⟩
  · rw [hA] at hM
    have h1 := Measure.preimage_null_of_map_null hc.measurable.aemeasurable hM
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with v hv h2 w hw e
    by_contra hne
    refine hv ⟨w, ?_, v, rfl, hne⟩
    have e1 := (hB.maps w (hT ▸ hw)).2
    have e2 := (hB.maps v (hT ▸ h2)).2
    rw [e] at e1
    have e3 := OnePoint.coe_injective (e1.symm.trans e2)
    simpa [Side.sign] using e3

/-- Every bank point is visited at a record time of the path `z`, whose level is the length up to it. -/
def Records (γ : ℝ) (h₀ : HField) (b : ℝ → Sph) (z : ℝ → ℝ × ℝ) : Prop :=
  ∀ (i : Side) (y : ℝ), 0 < y → bankLen γ h₀ i (Ioc 0 y) < ⊤ ∧
    ∃ v, 0 ≤ v ∧ (∀ w ∈ Icc 0 v, coord i (z v) ≤ coord i (z w)) ∧ b v = realPt (i.sign * y) ∧
      coord i (z v) = -(bankLen γ h₀ i (Ioc 0 y)).toReal

theorem coord_cont (i : Side) : Continuous (coord i) := by
  cases i
  · exact continuous_fst
  · exact continuous_snd

/-- **22.G6b for one sample.** -/
theorem marks {b : ℝ → Sph} {z : ℝ → ℝ × ℝ} (H : Timed γ h₀ a b) (h : Full a) (h1 : ∀ q : ℚ, a.path.visits (realPt q) = 1) (hz : Continuous z)
    (hR : Records γ h₀ b z) (hG : ∀ i : Side, Sk04.Grows fun x => bankLen γ h₀ i (Ioc 0 x)) {u : ℝ} (hu : 0 ≤ u) (i : Side) {y : ℝ} (hy : 0 < y) :
    (ENNReal.ofReal (Sk22.runDepth z i u) < bankLen γ h₀ i (Ioc 0 y) → realPt (i.sign * y) ∉ b '' Icc 0 u) ∧
      (realPt (i.sign * y) ∉ b '' Icc 0 u → ENNReal.ofReal (Sk22.runDepth z i u) ≤ bankLen γ h₀ i (Ioc 0 y)) := by
  have hbd : BddBelow ((fun s => coord i (z s)) '' Icc 0 u) :=
    (isCompact_Icc.image ((coord_cont i).comp hz)).bddBelow
  constructor
  · intro hlt hv
    -- a rational point a little nearer to zero
    have h2 : ∀ᶠ x in 𝓝 y, ENNReal.ofReal (Sk22.runDepth z i u) < bankLen γ h₀ i (Ioc 0 x) :=
      ((hG i).cont.continuousAt (Ioi_mem_nhds hy)).eventually (lt_mem_nhds hlt)
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h2
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hy (sub_lt_self y hε))
    have hq0 : (0 : ℝ) < q := (le_max_left _ _).trans_lt hq1
    have h3 := hb (y := (q : ℝ)) (by
      have := (le_max_right _ _).trans_lt hq1
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    obtain ⟨w, hw, ew⟩ := H.visited_mono h hq0 hq2.le hu hv
    obtain ⟨hfin, v, hv0, -, ev, hl⟩ := hR i q hq0
    have h4 : a.path.visits (realPt (i.sign * (q : ℝ))) = 1 := by
      cases i
      · simpa [Side.sign] using h1 (-q)
      · simpa [Side.sign] using h1 q
    have hne : i.sign * (q : ℝ) ≠ 0 := by cases i <;> simp [Side.sign, hq0.ne']
    have h5 : w = v := H.unique hne h4 hw.1 hv0 ew ev
    have h6 : (bankLen γ h₀ i (Ioc 0 (q : ℝ))).toReal ≤ Sk22.runDepth z i u := by
      have := csInf_le hbd ⟨v, h5 ▸ hw, rfl⟩
      simp only [hl] at this
      unfold Sk22.runDepth; linarith
    rw [← ENNReal.ofReal_toReal hfin.ne] at h3
    exact absurd h3 (not_lt.2 (ENNReal.ofReal_le_ofReal h6))
  · intro hn
    obtain ⟨hfin, v, hv0, hr, ev, hl⟩ := hR i y hy
    have huv : u < v := by
      by_contra hc
      exact hn ⟨v, ⟨hv0, not_lt.1 hc⟩, ev⟩
    rw [← ENNReal.ofReal_toReal hfin.ne]
    refine ENNReal.ofReal_le_ofReal ?_
    have : -(bankLen γ h₀ i (Ioc 0 y)).toReal ≤ sInf ((fun s => coord i (z s)) '' Icc 0 u) := by
      refine le_csInf ⟨_, 0, ⟨le_rfl, hu⟩, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      rw [← hl]
      exact hr w ⟨hw.1, hw.2.trans huv.le⟩
    unfold Sk22.runDepth; linarith

end MoT.S22G6B
