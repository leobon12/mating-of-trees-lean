import IGBlueprint.Lib.N32_3FinSi
import IGBlueprint.Lib.N73_1FinSym
import MoT.S22G6CDef
import MoT.Pf.S19_N19_Ub
import MoT.SkBDef

/-!
# 22.G6c, part C: the reading of one half, for one sample

`half_chart`: the timed list of the future half at `t` with its reading (`HalfLift`, `HalfRead`), with one entry, gives a `HalfChart`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal
open MoT.Sfc MoT.SkB

namespace MoT.S22G6C

/-- A list with one entry. -/
def one (l : ℝ) (p : Dec hWin 1) : RawChain (Dec hWin 1) := fun n => if n = 0 then some (l, p) else none

variable {γ : ℝ} {g : PlaneField} {c : Contour} {t l : ℝ} {p : Dec hWin 1} {V : ℕ → Region} {F : ℕ → SphereMap} {b : ℕ → ℝ → Sph}

theorem one_zero : one l p 0 = some (l, p) := rfl

theorem openHalf_eq : openHalf c t .right = pt '' interior (future c t) := by
  unfold openHalf onSphere halfImage
  rw [show Side.right.select (past c t) (future c t) = future c t by simp [Side.select]]
  rfl

theorem beadTimes_one (hk : γ ^ 2 ≤ 2) (hR : HalfRead γ g c t .right (one l p) V b) : beadTimes c t .right (V 0) = Ici 0 := by
  obtain ⟨n, -, hn, hT⟩ := hR.thick hk
  obtain rfl : 0 = n := hn 0 rfl
  exact hT

/-- The one component is the whole open half. -/
theorem comp_eq (hL : HalfLift γ g c t .right (one l p) V F b) : V 0 = openHalf c t .right := by
  have h0 := (hL.entry 0 l p rfl).2.comp
  refine Subset.antisymm ?_ fun w hw => ?_
  · obtain ⟨z, -, e⟩ := h0
    rw [e]; exact connectedComponentIn_subset _ _
  · obtain ⟨n, ⟨h1, h2⟩, -⟩ := hL.all _ ⟨w, hw, rfl⟩
    have hn : n = 0 := by
      by_contra hn
      simp [one, hn] at h1
    subst hn
    rw [h2]; exact mem_connectedComponentIn hw

theorem half_chart (hk : γ ^ 2 ≤ 2) (hL : HalfLift γ g c t .right (one l p) V F b) (hR : HalfRead γ g c t .right (one l p) V b) :
    HalfChart c t (F 0) (localCoord (F 0)) (b 0) := by
  have hT := beadTimes_one hk hR
  have hB := (hL.entry 0 l p rfl).2
  obtain ⟨x, y, hF⟩ := hB.chart
  have hV : V 0 = pt '' interior (future c t) := (comp_eq hL).trans openHalf_eq
  have hpole : pole ∉ V 0 := by
    rw [hV]; rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty z h
  have hpt : ∀ z : ℂ, pt z ∈ V 0 ↔ z ∈ interior (future c t) := fun z => by
    rw [hV]; exact OnePoint.coe_injective.mem_set_image
  have hset : {w : ℂ | pt w ∈ V 0} = interior (future c t) := Set.ext hpt
  have hout : ∀ u, outPath c t .right u = pt (c.η (t + u)) := fun u => by simp [outPath, Side.sign]
  have h1 := N13_1Fin.cc_conformal hpole hF
  rw [hset] at h1
  have hmaps : ∀ u, 0 ≤ u → b 0 u ∈ closure half ∧ F 0 (b 0 u) = pt (c.η (t + u)) := fun u hu => by
    have h := hB.maps u (hT ▸ hu)
    rwa [hout] at h
  refine ⟨h1, fun z hz => N13_1Fin.cc_pt hpole hF hz, hT ▸ hB.cont, fun u hu => (hmaps u hu).1, fun u hu => (hmaps u hu).2, fun u hu h => ?_, ?_, ?_, ?_⟩
  · by_contra hn
    refine Pf.S19_N19_U.chart_outside hF.1 hpole (hmaps u hu).1 hn ?_
    rw [(hmaps u hu).2]; exact (hpt _).2 h
  · rw [← hT]
    refine closure_mono fun u hu => ?_
    have h2 := hR.visits 0 rfl hu
    refine ⟨?_, ?_⟩
    · have := interior_subset h2
      rwa [hT] at this
    · have h3 : outPath c t .right u ∈ V 0 := hu
      rw [hout] at h3
      exact (hpt _).1 h3
  · exact (hR.opening 0 rfl 0 (hT ▸ self_mem_Ici)).2 (by rw [hT]; exact isLeast_Ici)
  · obtain ⟨τ, a1, -, a2, a3⟩ := hR.untimed 0 l p rfl
    rw [hT, interior_Ici] at a2
    have hc : Tendsto (p.2 0).run (𝓝 1) (𝓝 pole) := by
      have := (N17_2Window.continuous_run (p.2 0)).tendsto 1
      rwa [show (p.2 0).run 1 = pole from hB.finish] at this
    refine tendsto_def.2 fun U hU => ?_
    obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.1 (hc hU)
    have hm : max (1 / 2) (1 - δ / 2) ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
    have hpos : 0 < τ (max (1 / 2) (1 - δ / 2)) := a2.subset ⟨_, hm, rfl⟩
    filter_upwards [eventually_gt_atTop (τ (max (1 / 2) (1 - δ / 2)))] with u hu
    obtain ⟨s, hs1, rfl⟩ := a2.superset (hpos.trans hu)
    have hs2 := (a1.lt_iff_lt hm hs1).1 hu
    show b 0 (τ s) ∈ U
    rw [← a3 s hs1]
    refine hs (show s ∈ Metric.ball (1 : ℝ) δ from ?_)
    have := (le_max_right (1 / 2) (1 - δ / 2)).trans_lt hs2
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs1.2]

end MoT.S22G6C
