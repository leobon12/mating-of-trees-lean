import MoT.S33M3E
import MoT.S33M3F

/-!
# 27.O3, part C: heights and line coordinates as Borel functions of a record

`HT`, `LC` look at the path before the end only; they are `Lev.height`, `Lev.lineCoord` where the path is regular.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S27O3

open MoT.Lev MoT.S33M3 MoT.S32L6C

variable {y y' : ℝ≥0 → ℝ} {d s t : ℝ≥0}

/-- The infimum over `[s,t]`, seen along the dense sequence and at the end. -/
def mi (y : ℝ≥0 → ℝ) (s t : ℝ≥0) : EReal := min (⨅ k, if s ≤ q k ∧ q k < t then (y (q k) : EReal) else ⊤) (Rr y t : ℝ)

theorem mi_eq (hy : Reg y d) (ht : t < d) (hst : s ≤ t) (hb : BddBelow (y '' Icc s t)) : mi y s t = (infOn y s t : ℝ) := by
  have hR := hy.value ht
  refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_min (le_iInf fun k => ?_) ?_)
  · obtain ⟨c', h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    obtain ⟨_, ⟨u, hu, rfl⟩, h3⟩ := exists_lt_of_csInf_lt ⟨_, mem_image_of_mem y (⟨le_rfl, hst⟩ : s ∈ Icc s t)⟩ (EReal.coe_lt_coe_iff.1 h1)
    refine lt_of_le_of_lt ?_ h2
    rcases hu.2.eq_or_lt with rfl | h4
    · exact (min_le_right _ _).trans (by rw [hR]; exact_mod_cast h3.le)
    · have hr : Reg y t := fun v hv => hy v (hv.trans ht)
      obtain ⟨k, k1, k2, k3⟩ := hr.seen hu.1 h4 h3
      refine (min_le_left _ _).trans ((iInf_le _ k).trans ?_)
      rw [ite_eq_left ⟨k1, k2⟩]
      exact_mod_cast k3.le
  · split_ifs with hk
    · exact_mod_cast csInf_le hb (mem_image_of_mem y ⟨hk.1, hk.2.le⟩)
    · exact le_top
  · rw [hR]
    exact_mod_cast csInf_le hb (mem_image_of_mem y (⟨hst, le_rfl⟩ : t ∈ Icc s t))

theorem mi_congr (hy : Reg y d) (hy' : Reg y' d) (h : ∀ u < d, y u = y' u) (ht : t < d) : mi y s t = mi y' s t := by
  unfold mi
  rw [hy.value ht, hy'.value ht, h t ht]
  refine congrArg (min · _) (iInf_congr fun k => ?_)
  split_ifs with hk
  · rw [h _ (hk.2.trans ht)]
  · rfl

def HT (y : ℝ≥0 → ℝ) (s t : ℝ≥0) : ℝ := if t < s then 0 else max ((mi y s t).toReal - Ll y s) 0
def LC (y : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := -(mi y 0 t).toReal

theorem HT_eq (hy : Reg y d) (h0 : 0 < s) (hs : s < d) (ht : t < d) (hb : BddBelow (y '' Icc s t)) : HT y s t = height y s t := by
  unfold HT height
  split_ifs with h
  · rfl
  · rw [mi_eq hy ht (not_lt.1 h) hb, hy.left_value hs h0, EReal.toReal_coe]

theorem LC_eq (hy : Reg y d) (ht : t < d) (hb : BddBelow (y '' Icc 0 t)) : LC y t = lineCoord y t := by
  rw [LC, mi_eq hy ht zero_le hb, EReal.toReal_coe]; rfl

theorem HT_congr (hy : Reg y d) (hy' : Reg y' d) (h : ∀ u < d, y u = y' u) (hs : s < d) (ht : t < d) : HT y s t = HT y' s t := by
  unfold HT
  rw [mi_congr hy hy' h ht, Ll_congr h hs]

theorem LC_congr (hy : Reg y d) (hy' : Reg y' d) (h : ∀ u < d, y u = y' u) (ht : t < d) : LC y t = LC y' t := by
  unfold LC
  rw [mi_congr hy hy' h ht]

variable {X 𝓓 : Type*} [MeasurableSpace X] [MeasurableSpace 𝓓] {p : ℝ} {ρ : X → Rcd 𝓓} {σ τ : X → ℝ≥0}

theorem meas_mi (h : Measurable ρ) (hs : Measurable σ) (ht : Measurable τ) : Measurable fun x => mi (pth p (ρ x)) (σ x) (τ x) := by
  have h1 : ∀ k, MeasurableSet {x | σ x ≤ q k ∧ q k < τ x} := fun k => by
    have h2 : MeasurableSet {x | σ x ≤ q k} := measurableSet_le hs measurable_const
    have h3 : MeasurableSet {x | q k < τ x} := measurableSet_lt measurable_const ht
    exact h2.inter h3
  exact Measurable.min (Measurable.iInf fun k => Measurable.ite (h1 k) (meas_val h (q k)).coe_real_ereal measurable_const)
    (meas_Rr h ht).coe_real_ereal

theorem meas_HT (h : Measurable ρ) (hs : Measurable σ) (ht : Measurable τ) : Measurable fun x => HT (pth p (ρ x)) (σ x) (τ x) :=
  Measurable.ite (measurableSet_lt ht hs) measurable_const (((meas_mi h hs ht).ereal_toReal.sub (meas_Ll h hs)).max measurable_const)

theorem meas_LC (h : Measurable ρ) (ht : Measurable τ) : Measurable fun x => LC (pth p (ρ x)) (τ x) :=
  (meas_mi h measurable_const ht).ereal_toReal.neg

end MoT.S27O3
