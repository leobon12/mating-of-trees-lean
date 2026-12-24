import MoT.S27OAB
import MoT.S33M1C
import MoT.S27F6A

/-!
# Piece 27.O1, part C: the stack property holds almost surely

From the lemmas of 33.M1: before a jump `t` the infimum from `r` is constant, so it is the infimum up to a time `s` which is good for all rational
times. If it is below `x_{r-}`, this is `sep_of_core`; it is not equal to `x_{r-}`, because `x_{r-}` is a limit of the infima from times `< r`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.S33M1
open scoped NNReal ENNReal Real

namespace MoT.S27OA

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}
variable {x : ℝ≥0 → ℝ} {r s t : ℝ≥0}

/-- The value before a jump is not the infimum after it, up to a good time. -/
theorem ne_left (hx : IsGoodPath x) (hr : r ∈ jumps x) (hrs : r < s) (h : ∀ q : ℚ≥0, (q : ℝ≥0) < s → Off q (fun u => x u) (infOn x q s)) :
    infOn x r s ≠ Function.leftLim x r := by
  intro he
  have hc := hx.cadlag
  have hj : Function.leftLim x r < x r := sub_pos.1 hr
  obtain ⟨c, hc1, hc2⟩ := exists_between hj
  obtain ⟨b, hb, hb'⟩ := right_near hc r hc2
  obtain ⟨q, h1, h2⟩ := exists_rat (lt_min hrs hb)
  have hqs := h2.trans_le (min_le_left _ _)
  have hqb := h2.trans_le (min_le_right _ _)
  have h3 : c ≤ infOn x r q := le_infOn h1.le fun u hu => (hb' u hu.1 (hu.2.trans_lt hqb)).le
  have h4 : infOn x q s = Function.leftLim x r := by
    have := infOn_split hc h1.le hqs.le
    rcases min_choice (infOn x r q) (infOn x q s) with h5 | h5
    · rw [h5] at this; linarith
    · rw [← h5, ← this, he]
  obtain ⟨n, hn⟩ := h q hqs
  rw [h4] at hn
  have he0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h0 : 0 < r := S27F6.jump_pos_time hr
  have h5 := hc.tendsto_nhdsLT_leftLim r
  obtain ⟨d, hd, hd'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h0).1 ((h5.eventually (lt_mem_nhds (sub_lt_self _ he0))).and
    (h5.eventually (gt_mem_nhds (lt_add_of_pos_right _ he0))))
  obtain ⟨u, hu1, hu2⟩ := exists_rat hd
  have huq : (u : ℝ≥0) < q := hu2.trans h1
  rcases hn u (by exact_mod_cast huq.le) with h6 | ⟨v, hv1, hv2, hv3⟩
  · exact absurd (h6 u le_rfl (by exact_mod_cast huq.le)) (not_le.2 (hd' ⟨hu1, hu2⟩).2)
  · have hv1' : (u : ℝ≥0) ≤ v := by exact_mod_cast hv1
    have hv2' : (v : ℝ≥0) ≤ q := by exact_mod_cast hv2
    rcases lt_or_ge (v : ℝ≥0) r with h7 | h7
    · exact absurd hv3 (not_le.2 (hd' ⟨hu1.trans_le hv1', h7⟩).1)
    · have h8 : infOn x r s ≤ x v := S33J1.inf_le hc ⟨h7, hv2'.trans hqs.le⟩
      have hv3' : x v ≤ Function.leftLim x r - 1 / ((n : ℝ) + 1) := hv3
      linarith

theorem stack_of (hx : IsGoodPath x) (hgood : ∀ᵐ t ∂leb, ∀ q : ℚ≥0, (q : ℝ≥0) < t → Off q (fun s => x s) (infOn x q t)) : Stack x := by
  intro r hr t ht hrt
  obtain ⟨b, hrb, hbt, hb⟩ := const_before hx ht hrt
  obtain ⟨s, hs, hs'⟩ : ∃ s ∈ Ioo b t, ∀ q : ℚ≥0, (q : ℝ≥0) < s → Off q (fun s => x s) (infOn x q s) := by
    by_contra h
    push Not at h
    have h1 : leb (Ioo b t) = 0 := measure_mono_null (fun s hs => by
      obtain ⟨q, h2, h3⟩ := h s hs
      exact fun h4 => h3 (h4 q h2)) hgood
    obtain ⟨c, hc1, hc2⟩ := exists_between hbt
    have h2 := measure_mono_null (show Ioc b c ⊆ Ioo b t from fun s hs => ⟨hs.1, hs.2.trans_lt hc2⟩) h1
    rw [MoT.Pf.S27_F1.leb_Ioc, ENNReal.coe_eq_zero] at h2
    exact absurd h2 (tsub_pos_of_lt hc1).ne'
  have hrs := hrb.trans_lt hs.1
  have hne := ne_left hx hr hrs hs'
  rw [hb s hs] at hne
  rcases lt_or_gt_of_ne hne with hm | hm
  · have h1 := core hx hrs (by rw [hb s hs]; exact hm) hs'
    rw [hb s hs] at h1
    rcases sep_of_core hx hrt hm h1 with h2 | ⟨a, ⟨h2, h3, h4, h5, -⟩, -⟩
    · exact Or.inl h2.1
    · exact Or.inr (Or.inr ⟨a, h2, h3, h4, h5⟩)
  · refine Or.inr (Or.inl ?_)
    rw [S27F6.height_after hrt.le]
    exact lt_max_of_lt_left (sub_pos.2 hm)

theorem ae_stack (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hg : ∀ᵐ ω ∂P, IsGoodPath (path X ω)) : ∀ᵐ ω ∂P, Stack (path X ω) := by
  filter_upwards [hg, ae_all_iff.2 (ae_off_after hp hX)] with ω hx hoff
  exact stack_of hx (ae_all_iff.2 hoff)

end MoT.S27OA
