import MoT.S04L5
import MoT.S13R3D
import MoT.Sec22G8Def
import MoT.Sk22Def

/-!
# 22.G9, part B: the events under the law of `h_*`, and the box event

* `exists_bump`: a smooth probability density with support in `(0,1)`.
* `lengths`: with probability at least `7/8` both lengths of a thick wedge up to `c₀` are below `1` and up to `C₀` above `3`.
* `ae_driver`: the driver of the chord is continuous and starts at `0`.
* `box`: the box event of 22.C3a, read on rational times: a Borel event of the pair on `[0,1]`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real ContDiff
open IGBlueprint IGBlueprint.Lib MoT.Sfc MoT.Lev

namespace MoT.S22G9
open Sk22 Sec22

theorem exists_bump : ∃ ϕ : ℝ → ℝ, IsBump ϕ := by
  let f : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  refine ⟨f.normed volume, f.contDiff_normed, f.nonneg_normed, ?_, f.integral_normed⟩
  rw [f.tsupport_normed_eq, Real.closedBall_eq_Icc]
  exact Icc_subset_Ioo (by norm_num [f]) (by norm_num [f])

/-- Both lengths up to `c` are below `1`, up to `C` above `3`. -/
def lens (γ c C : ℝ) : Set HField := {h | ∀ i, bankLen γ h i (Ioc 0 c) < 1 ∧ 3 < bankLen γ h i (Ioc 0 C)}

theorem measurableSet_lens (γ c C : ℝ) : MeasurableSet (lens γ c C) := by
  have e : lens γ c C = ⋂ i, {h | bankLen γ h i (Ioc 0 c) < 1} ∩ {h | 3 < bankLen γ h i (Ioc 0 C)} := by
    ext h; simp [lens]
  rw [e]
  exact MeasurableSet.iInter fun i => (measurableSet_lt (S13R3.measurable_bankLen γ i measurableSet_Ioc) measurable_const).inter
    (measurableSet_lt measurable_const (S13R3.measurable_bankLen γ i measurableSet_Ioc))

/-- "Under the independent `h_*` law one can take fixed bounds `c₀`, `C₀` on the two Euclidean distances to all lengths in `[1,3]`." -/
theorem lengths {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 ≤ W) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ thickField γ W (lens γ c C)ᶜ ≤ 1 / 8 := by
  let S : ℕ → Set HField := fun n => (lens γ (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1))ᶜ
  have hlim : Tendsto (fun n => thickField γ W (S n)) atTop (𝓝 0) := by
    have h0 : ∀ᵐ h ∂thickField γ W, ∀ᶠ n in atTop, h ∉ S n := by
      filter_upwards [(S04L5.two_ends hγ).1 W hW] with h hh
      have t1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n => mem_Ioi.2 (by positivity)⟩
      have t2 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      have h1 : ∀ i, ∀ᶠ n : ℕ in atTop, bankLen γ h i (Ioc 0 (1 / ((n : ℝ) + 1))) < 1 ∧ 3 < bankLen γ h i (Ioc 0 ((n : ℝ) + 1)) := fun i =>
        (((hh.2 i).zero.comp t1).eventually_lt_const one_pos).and (((hh.2 i).top.comp t2).eventually_const_lt (by simp))
      filter_upwards [h1 .left, h1 .right] with n h2 h3 h4
      refine h4 fun i => ?_
      cases i
      · exact h2
      · exact h3
    have h5 := tendsto_measure_of_ae_tendsto_indicator (μ := thickField γ W) (A := ∅) (As := S) atTop MeasurableSet.empty
      (fun n => (measurableSet_lens _ _ _).compl) (B := univ) MeasurableSet.univ (measure_ne_top _ _) (.of_forall fun n => subset_univ _)
      (h0.mono fun h hh => hh.mono fun n hn => by simp [hn])
    rwa [measure_empty] at h5
  obtain ⟨n, hn⟩ := (hlim.eventually_le_const (show (0 : ℝ≥0∞) < 1 / 8 by simp)).exists
  exact ⟨_, _, by positivity, by positivity, hn⟩

/-- From the lengths of `h_*` to the places of the ends of the support interval. -/
theorem lens_mem {γ c C x l : ℝ} {h : HField} (hh : h ∈ lens γ c C) {i : Side} (hx : bankLen γ h i (Ioc 0 x) = ENNReal.ofReal l)
    (hl : l ∈ Icc (1 : ℝ) 3) : c < x ∧ x < C := by
  constructor
  · by_contra hn
    have h1 := (measure_mono (Ioc_subset_Ioc_right (not_lt.1 hn))).trans_lt (hh i).1
    rw [hx, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos] at h1
    linarith [hl.1]
  · by_contra hn
    have h1 := (hh i).2.trans_le (measure_mono (Ioc_subset_Ioc_right (not_lt.1 hn)))
    rw [hx, show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)] at h1
    linarith [hl.2]

theorem ae_driver {K : ℝ} (hK : 0 < K) : ∀ᵐ a ∂stageLaw K .bare, Continuous a.realDriver ∧ a.realDriver 0 = 0 := by
  filter_upwards [StrongMarkov.ae_goodSt hK N1_3.ordered_bare StrongMarkov.bare_sumL StrongMarkov.bare_sumR] with a ha
  obtain ⟨-, -, h1, h2⟩ := ha
  refine ⟨h1.1.comp continuous_real_toNNReal, ?_⟩
  simp only [Drive.realDriver, Real.toNNReal_zero]
  exact h2

/-! ## The box event -/

/-- The path on `[0,1]` stays above `-δ` in both coordinates at rational times and ends in `[1,2]²`. -/
def box (δ : ℝ) : Set (Icc (0 : ℝ) 1 → ℝ × ℝ) :=
  {w | (∀ q : ℚ, ∀ hq : (q : ℝ) ∈ Icc (0 : ℝ) 1, -δ ≤ (w ⟨q, hq⟩).1 ∧ -δ ≤ (w ⟨q, hq⟩).2) ∧
    (w ⟨1, right_mem_Icc.2 zero_le_one⟩).1 ∈ Icc (1 : ℝ) 2 ∧ (w ⟨1, right_mem_Icc.2 zero_le_one⟩).2 ∈ Icc (1 : ℝ) 2}

theorem measurableSet_box (δ : ℝ) : MeasurableSet (box δ) := by
  have e : box δ = (⋂ (q : ℚ) (hq : (q : ℝ) ∈ Icc (0 : ℝ) 1), {w | -δ ≤ (w ⟨q, hq⟩).1} ∩ {w | -δ ≤ (w ⟨q, hq⟩).2}) ∩
      ({w | (w ⟨1, right_mem_Icc.2 zero_le_one⟩).1 ∈ Icc (1 : ℝ) 2} ∩ {w | (w ⟨1, right_mem_Icc.2 zero_le_one⟩).2 ∈ Icc (1 : ℝ) 2}) := by
    ext w; simp only [box, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  rw [e]
  refine MeasurableSet.inter (MeasurableSet.iInter fun q => MeasurableSet.iInter fun hq =>
    (measurableSet_le measurable_const (measurable_fst.comp (measurable_pi_apply _))).inter
      (measurableSet_le measurable_const (measurable_snd.comp (measurable_pi_apply _)))) ?_
  exact ((measurable_fst.comp (measurable_pi_apply _)) measurableSet_Icc).inter ((measurable_snd.comp (measurable_pi_apply _)) measurableSet_Icc)

/-- For a continuous path from `0` in the box event: `0 ≤ b_i(1) ≤ δ`. -/
theorem box_depth {z : ℝ → ℝ × ℝ} (hz : Continuous z) (h0 : z 0 = 0) {δ : ℝ} (h : (fun u : Icc (0 : ℝ) 1 => z u) ∈ box δ) (i : Side) :
    0 ≤ runDepth z i 1 ∧ runDepth z i 1 ≤ δ ∧ coord i (z 1) ∈ Icc (1 : ℝ) 2 := by
  have hc : Continuous fun s => coord i (z s) := by
    cases i <;> simp only [coord, Side.select] <;> first | exact hz.fst | exact hz.snd
  have hq : ∀ s ∈ Icc (0 : ℝ) 1, -δ ≤ coord i (z s) := by
    have hcl : IsClosed {s : ℝ | -δ ≤ coord i (z s)} := isClosed_le continuous_const hc
    have hsub : Ioo (0 : ℝ) 1 ∩ range ((↑) : ℚ → ℝ) ⊆ {s | -δ ≤ coord i (z s)} := by
      rintro _ ⟨hs, q, rfl⟩
      have := h.1 q (Ioo_subset_Icc_self hs)
      cases i
      · exact this.1
      · exact this.2
    have h1 := closure_minimal hsub hcl
    have h2 := closure_minimal (Rat.denseRange_cast (𝕜 := ℝ) |>.open_subset_closure_inter (isOpen_Ioo (a := (0 : ℝ)) (b := 1))) isClosed_closure
    rw [closure_Ioo zero_ne_one] at h2
    exact h2.trans h1
  have hne : ((fun s => coord i (z s)) '' Icc 0 1).Nonempty := ⟨_, mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)⟩
  have hb : BddBelow ((fun s => coord i (z s)) '' Icc 0 1) := (isCompact_Icc.image hc).bddBelow
  refine ⟨?_, ?_, ?_⟩
  · have h1 : sInf ((fun s => coord i (z s)) '' Icc 0 1) ≤ coord i (z 0) := csInf_le hb (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
    have h2 : coord i (z 0) = 0 := by rw [h0]; cases i <;> rfl
    unfold runDepth; linarith
  · have h1 : -δ ≤ sInf ((fun s => coord i (z s)) '' Icc 0 1) := le_csInf hne (forall_mem_image.2 hq)
    unfold runDepth; linarith
  · cases i
    · exact h.2.1
    · exact h.2.2

end MoT.S22G9
