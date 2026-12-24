import MoT.S05M2Def

/-! # Piece M2, part (c): boundary values of families of functions on the disk -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory IGBlueprint TopologicalSpace

namespace MoT.S05M2

/-- A countable dense sequence of the unit disk. -/
def dsk (n : ℕ) : ball (0 : ℂ) 1 :=
  haveI : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
  denseSeq (ball (0 : ℂ) 1) n

theorem dense_dsk : DenseRange dsk :=
  haveI : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
  denseRange_denseSeq _

theorem neBot_iff {ζ : ℂ} : (𝓝[ball 0 1] ζ).NeBot ↔ ζ ∈ closedBall (0 : ℂ) 1 := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero]

/-- The limit at `ζ` exists if and only if the Cauchy condition holds on the dense sequence. -/
theorem lim_iff {Y : Type*} [MetricSpace Y] [CompleteSpace Y] {g : ℂ → Y} (hc : ContinuousOn g (ball 0 1)) (ζ : ℂ) :
    (∃ y, Tendsto g (𝓝[ball 0 1] ζ) (𝓝 y)) ↔ ∀ n : ℕ, ∃ m : ℕ, ∀ i j : ℕ,
      dist (dsk i : ℂ) ζ < 1 / ((m : ℝ) + 1) → dist (dsk j : ℂ) ζ < 1 / ((m : ℝ) + 1) →
        dist (g (dsk i)) (g (dsk j)) ≤ 1 / ((n : ℝ) + 1) := by
  constructor
  · rintro ⟨y, hy⟩ n
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) / 2 := by positivity
    obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.1 hy _ hn
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine ⟨m, fun i j hi hj => ?_⟩
    have h1 := h (dsk i).2 (hi.trans hm)
    have h2 := h (dsk j).2 (hj.trans hm)
    linarith [dist_triangle_right (g (dsk i)) (g (dsk j)) y]
  · intro h
    by_cases hb : (𝓝[ball 0 1] ζ).NeBot
    swap
    · rw [not_neBot] at hb
      exact ⟨g 0, hb ▸ tendsto_bot⟩
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨m, hm⟩ := h n
    have hm0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    refine ⟨g '' (ball ζ (1 / ((m : ℝ) + 1)) ∩ ball 0 1), image_mem_map (inter_mem_nhdsWithin' hm0), ?_⟩
    rintro _ ⟨x, ⟨hx, hx1⟩, rfl⟩ _ ⟨y, ⟨hy, hy1⟩, rfl⟩
    refine lt_of_le_of_lt ?_ hn
    have hgc : Continuous fun q : ball (0 : ℂ) 1 × ball (0 : ℂ) 1 => dist (g q.1) (g q.2) := by
      have h1 := continuousOn_iff_continuous_domRestrict.1 hc
      exact (h1.comp continuous_fst).dist (h1.comp continuous_snd)
    by_contra hlt
    push Not at hlt
    have ho : IsOpen {q : ball (0 : ℂ) 1 × ball (0 : ℂ) 1 | dist (q.1 : ℂ) ζ < 1 / ((m : ℝ) + 1) ∧
        dist (q.2 : ℂ) ζ < 1 / ((m : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) < dist (g q.1) (g q.2)} :=
      (isOpen_lt ((continuous_subtype_val.comp continuous_fst).dist continuous_const) continuous_const).inter
        ((isOpen_lt ((continuous_subtype_val.comp continuous_snd).dist continuous_const) continuous_const).inter
          (isOpen_lt continuous_const hgc))
    obtain ⟨⟨i, j⟩, h1, h2, h3⟩ := (dense_dsk.prodMap dense_dsk).exists_mem_open ho
      ⟨(⟨x, hx1⟩, ⟨y, hy1⟩), hx, hy, hlt⟩
    exact absurd (hm i j h1 h2) (not_le.2 h3)
where
  inter_mem_nhdsWithin' {ζ : ℂ} {r : ℝ} (hr : 0 < r) : ball ζ r ∩ ball 0 1 ∈ 𝓝[ball 0 1] ζ :=
    Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds ζ hr)) self_mem_nhdsWithin

/-- The radial approach. -/
def rad (n : ℕ) (ζ : ℂ) : ℂ := ((1 - 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * ζ

theorem rad_tendsto {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 1) : Tendsto (fun n => rad n ζ) atTop (𝓝[ball 0 1] ζ) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
  · have h1 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := ((Complex.continuous_ofReal.tendsto _).comp h1).mul_const ζ
    simpa [rad] using h2
  · have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [mem_ball_zero_iff, rad, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    nlinarith [mem_closedBall_zero_iff.1 hζ, norm_nonneg ζ]

variable {Ω : Type*} [MeasurableSpace Ω] {Y : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {G : Ω → ℂ → Y}

theorem meas_set (hG : Measurable fun p : Ω × ℂ => G p.1 p.2) (hc : ∀ ω, ContinuousOn (G ω) (ball 0 1)) :
    MeasurableSet {p : Ω × ℂ | ∃ y, Tendsto (G p.1) (𝓝[ball 0 1] p.2) (𝓝 y)} := by
  let := upgradeIsCompletelyMetrizable Y
  have hd : ∀ i, Measurable fun p : Ω × ℂ => G p.1 (dsk i) := fun i =>
    hG.comp (measurable_fst.prodMk measurable_const)
  have hn : ∀ (i m : ℕ), MeasurableSet {p : Ω × ℂ | dist (dsk i : ℂ) p.2 < 1 / ((m : ℝ) + 1)} := fun i m =>
    measurableSet_lt (measurable_const.dist measurable_snd) measurable_const
  have e : {p : Ω × ℂ | ∃ y, Tendsto (G p.1) (𝓝[ball 0 1] p.2) (𝓝 y)} = ⋂ n : ℕ, ⋃ m : ℕ, ⋂ i : ℕ, ⋂ j : ℕ,
      ({p : Ω × ℂ | dist (dsk i : ℂ) p.2 < 1 / ((m : ℝ) + 1)}ᶜ ∪
        ({p : Ω × ℂ | dist (dsk j : ℂ) p.2 < 1 / ((m : ℝ) + 1)}ᶜ ∪
          {p | dist (G p.1 (dsk i)) (G p.1 (dsk j)) ≤ 1 / ((n : ℝ) + 1)})) := by
    ext p
    simp only [mem_ofPred_eq, lim_iff (hc p.1), mem_iInter, mem_iUnion, mem_union, mem_compl_iff, imp_iff_not_or]
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun j => (hn i m).compl.union ((hn j m).compl.union
      (measurableSet_le ((hd i).dist (hd j)) measurable_const))

theorem meas_bval [Nonempty Y] (hG : Measurable fun p : Ω × ℂ => G p.1 p.2)
    (hc : ∀ ω, ContinuousOn (G ω) (ball 0 1)) : Measurable fun p : Ω × ℂ => bval (G p.1) p.2 := by
  classical
  have hr : ∀ n, Measurable fun p : Ω × ℂ => G p.1 (rad n p.2) := fun n =>
    hG.comp (measurable_fst.prodMk (measurable_snd.const_mul _))
  have hl : Measurable fun p : Ω × ℂ => limUnder atTop fun n => G p.1 (rad n p.2) :=
    (StronglyMeasurable.limUnder fun n => (hr n).stronglyMeasurable).measurable
  have hb : MeasurableSet {p : Ω × ℂ | p.2 ∈ closedBall (0 : ℂ) 1} := measurable_snd measurableSet_closedBall
  have e : (fun p : Ω × ℂ => bval (G p.1) p.2) = fun p => if p.2 ∈ closedBall (0 : ℂ) 1 then
      (if ∃ y, Tendsto (G p.1) (𝓝[ball 0 1] p.2) (𝓝 y) then limUnder atTop (fun n => G p.1 (rad n p.2))
        else Classical.choice ‹_›) else limUnder (⊥ : Filter ℂ) fun _ => Classical.choice ‹Nonempty Y› := by
    funext p
    split_ifs with h1 h2
    · obtain ⟨y, hy⟩ := h2
      have := neBot_iff.2 h1
      exact hy.limUnder_eq.trans (hy.comp (rad_tendsto h1)).limUnder_eq.symm
    · exact limUnder_of_not_tendsto h2
    · have h3 : 𝓝[ball (0 : ℂ) 1] p.2 = ⊥ := not_neBot.1 fun h => h1 (neBot_iff.1 h)
      simp only [bval, h3, limUnder, Filter.map_bot]
  rw [e]
  exact Measurable.ite hb (Measurable.ite (meas_set hG hc) hl measurable_const) measurable_const

omit [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem bval_ext [T2Space Y] [Nonempty Y] {g f : ℂ → Y} {A : Set ℂ} (hA : A ⊆ sphere 0 1)
    (hf : ContinuousOn f (ball 0 1 ∪ A)) (hfg : EqOn f g (ball 0 1)) : EqOn (bval g) f A := fun ζ hζ => by
  have := neBot_iff.2 (sphere_subset_closedBall (hA hζ))
  have h1 : Tendsto f (𝓝[ball 0 1] ζ) (𝓝 (f ζ)) :=
    (hf ζ (Or.inr hζ)).mono_left (nhdsWithin_mono _ subset_union_left)
  exact (h1.congr' (eventually_mem_nhdsWithin.mono fun _ hw => hfg hw)).limUnder_eq

end MoT.S05M2
