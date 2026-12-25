import MoT.Num.N23_RootDef
import IGBlueprint.Lib.N48_6FinRlm

/-! # 23.5: the image of the content measure in the plane is a Borel function of the curve -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Piece

/-- The point of the curve depends in a Borel way on the curve and the time. -/
theorem measurable_point_pair : Measurable fun q : Curve × ℝ => point q.1 q.2 :=
  IGBlueprint.Lib.N1_1.measurable_value.comp IGBlueprint.Lib.N48_6Fin.meas_runs

/-- The image of the content measure in the plane has a version which depends on the curve in a Borel way. -/
theorem measurable_content_image (γ : ℝ) (m : Curve → Measure ℝ) (hm : Measurable m)
    (h : ∀ᵐ a ∂adjLaw (γ ^ 2) 0 0, IsContentMeasure (dim γ) a (m a)) :
    ∃ ρ : Curve → Measure ℂ, Measurable ρ ∧ ∀ᵐ a ∂adjLaw (γ ^ 2) 0 0, ρ a = (m a).map (point a) := by
  set S : ℕ → Set ℝ := fun n => Icc ((n : ℝ) + 2)⁻¹ (1 - ((n : ℝ) + 2)⁻¹) with hS
  have hpos : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := fun n => by positivity
  have hD : ∀ n, MeasurableSet (disjointed S n) := MeasurableSet.disjointed fun n => measurableSet_Icc
  have hU : ⋃ n, disjointed S n = Ioo (0 : ℝ) 1 := by
    rw [iUnion_disjointed]
    ext x
    simp only [mem_iUnion, hS, mem_Icc, mem_Ioo]
    refine ⟨fun ⟨n, h1, h2⟩ => ⟨(hpos n).trans_le h1, lt_of_le_of_lt h2 (by linarith [hpos n])⟩,
      fun hx => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hx.1 (sub_pos.2 hx.2))
    have hle : ((n : ℝ) + 2)⁻¹ ≤ 1 / ((n : ℝ) + 1) := by
      rw [one_div]; gcongr; norm_num
    have := lt_min_iff.1 (hle.trans_lt hn)
    exact ⟨n, this.1.le, by linarith [this.2]⟩
  set G : Set Curve := {a | m a (Ioo 0 1)ᶜ = 0 ∧ ∀ n, m a (S n) ≠ ∞} with hGdef
  have hG : MeasurableSet G := by
    refine MeasurableSet.inter
      ((Measure.measurable_coe measurableSet_Ioo.compl).comp hm (measurableSet_singleton 0)) ?_
    show MeasurableSet {a : Curve | ∀ n : ℕ, m a (S n) ≠ ∞}
    rw [show {a : Curve | ∀ n : ℕ, m a (S n) ≠ ∞} = ⋂ n, {a : Curve | m a (S n) ≠ ∞} by ext; simp]
    exact MeasurableSet.iInter fun n =>
      ((Measure.measurable_coe measurableSet_Icc).comp hm (measurableSet_singleton ∞)).compl
  set κ : Kernel Curve ℝ := ⟨fun a => if a ∈ G then m a else 0, Measurable.ite hG hm measurable_const⟩
  have hin : ∀ a ∈ G, κ a = m a := fun a ha => if_pos ha
  have hout : ∀ a ∉ G, κ a = 0 := fun a ha => if_neg ha
  have hfin : ∀ a n, κ a (disjointed S n) ≠ ∞ := by
    intro a n
    by_cases ha : a ∈ G
    · rw [hin a ha]
      exact ne_top_of_le_ne_top (ha.2 n) (measure_mono (disjointed_subset S n))
    · simp [hout a ha]
  set E : ℕ × ℕ → Set Curve := fun p => {a | ⌊(κ a (disjointed S p.1)).toReal⌋₊ = p.2}
  have hE : ∀ p, MeasurableSet (E p) := fun p =>
    (Nat.measurable_floor.comp (Kernel.measurable_coe κ (hD p.1)).ennreal_toReal)
      (measurableSet_singleton p.2)
  set η : ℕ × ℕ → Kernel Curve ℝ := fun p => Kernel.piecewise (hE p) (κ.restrict (hD p.1)) 0 with hηdef
  have hη : ∀ p, IsFiniteKernel (η p) := by
    intro p
    refine ⟨⟨(p.2 : ℝ≥0∞) + 1, ENNReal.add_lt_top.2 ⟨ENNReal.natCast_lt_top _, ENNReal.one_lt_top⟩,
      fun a => ?_⟩⟩
    rw [hηdef]
    dsimp only
    rw [Kernel.piecewise_apply]
    split_ifs with ha
    · rw [Kernel.restrict_apply, Measure.restrict_apply_univ]
      have h0 : ⌊(κ a (disjointed S p.1)).toReal⌋₊ = p.2 := ha
      have h1 : (κ a (disjointed S p.1)).toReal ≤ (p.2 : ℝ) + 1 := by
        rw [← h0]; exact (Nat.lt_floor_add_one _).le
      rw [← ENNReal.ofReal_toReal (hfin a p.1)]
      refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
      rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    · simp
  have hsum : κ = Kernel.sum η := by
    refine Kernel.ext fun a => ?_
    rw [Kernel.sum_apply]
    have h1 : ∀ n, Measure.sum (fun k => η (n, k) a) = (κ a).restrict (disjointed S n) := by
      intro n
      refine Measure.ext fun T hT => ?_
      rw [Measure.sum_apply _ hT, tsum_eq_single ⌊(κ a (disjointed S n)).toReal⌋₊]
      · have : a ∈ E (n, ⌊(κ a (disjointed S n)).toReal⌋₊) := rfl
        simp only [hηdef, Kernel.piecewise_apply, if_pos this, Kernel.restrict_apply]
      · intro k hk
        have : a ∉ E (n, k) := fun h => hk h.symm
        simp only [hηdef, Kernel.piecewise_apply, if_neg this]
        rfl
    have h2 : Measure.sum (fun p => η p a) = Measure.sum fun n => Measure.sum fun k => η (n, k) a := by
      refine Measure.ext fun T hT => ?_
      rw [Measure.sum_apply _ hT, Measure.sum_apply _ hT, ENNReal.tsum_prod']
      exact tsum_congr fun n => (Measure.sum_apply _ hT).symm
    rw [h2]
    simp only [h1]
    rw [← Measure.restrict_iUnion (disjoint_disjointed S) hD, hU]
    symm
    by_cases ha : a ∈ G
    · rw [hin a ha]
      exact Measure.restrict_eq_self_of_ae_mem (ae_iff.2 ha.1)
    · simp [hout a ha]
  have hκ : IsSFiniteKernel κ := by
    rw [hsum]
    exact Kernel.isSFiniteKernel_sum (hκs := fun p => by have := hη p; infer_instance)
  have hpt : ∀ a : Curve, Measurable (point a) := fun a =>
    measurable_point_pair.comp measurable_prodMk_left
  refine ⟨fun a => (κ a).map (point a), ?_, ?_⟩
  · refine Measure.measurable_of_measurable_coe _ fun T hT => ?_
    have h1 : ∀ a, (κ a).map (point a) T
        = κ a (Prod.mk a ⁻¹' ((fun q : Curve × ℝ => point q.1 q.2) ⁻¹' T)) := fun a =>
      Measure.map_apply (hpt a) hT
    simp only [h1]
    exact Kernel.measurable_kernel_prodMk_left (measurable_point_pair hT)
  · filter_upwards [h] with a ha
    have : a ∈ G := ⟨ha.supp, fun n => ha.finite _ _ (hpos n) (by linarith [hpos n])⟩
    show (κ a).map (point a) = _
    rw [hin a this]

end MoT.N23.Piece
