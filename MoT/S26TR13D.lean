import MoT.Sk26Exp
import MoT.S33P1D
import MoT.S26FA
import MoT.Sec23Records

/-!
# 26.Tr13, part D: tools for the limit

* `exists_seq`: a subsequence along which countably many sequences of events of probability `→ 0` stop almost surely.
* `exp_coord`, `exp_min`, `exp_link`, `tag_time`: the times and the coordinates of `e_n` in the clock of the sample.
* `cayley_lim`: convergence of points of the closed half-plane, read in the disk.
* `bdry_nice`: the boundary point at the length of `(-∞, y]` is `y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR13

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.For

theorem exists_seq {α ι : Type} [Countable ι] [Nonempty ι] [MeasurableSpace α] {Q : Measure α} {B : ι → ℕ → Set α}
    (hB : ∀ i, Tendsto (fun n => Q (B i n)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ᵐ w ∂Q, ∀ i, ∀ᶠ k in atTop, w ∉ B i (φ k) := by
  obtain ⟨g, hg⟩ := exists_surjective_nat ι
  have h1 : ∀ k : ℕ, ∃ n, k ≤ n ∧ ∑ j ∈ Finset.range (k + 1), Q (B (g j) n) < (2⁻¹ : ℝ≥0∞) ^ k := fun k => by
    have h2 : Tendsto (fun n => ∑ j ∈ Finset.range (k + 1), Q (B (g j) n)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range (k + 1)) fun j _ => hB (g j)
    exact ((eventually_ge_atTop k).and (h2.eventually_lt_const (ENNReal.pow_pos (by simp) k))).exists
  choose φ hφ hs using h1
  refine ⟨φ, tendsto_atTop_mono hφ tendsto_id, ?_⟩
  have h3 : ∑' k, Q (⋃ j ∈ Finset.range (k + 1), B (g j) (φ k)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) (by rw [ENNReal.tsum_geometric]; simp) ?_
    exact ENNReal.tsum_le_tsum fun k => (measure_biUnion_finset_le _ _).trans (hs k).le
  filter_upwards [ae_eventually_notMem h3] with w hw i
  obtain ⟨j, rfl⟩ := hg i
  filter_upwards [hw, eventually_ge_atTop j] with k h4 h5 h6
  exact h4 (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le h5))) h6)

section Time

variable {Ω : Type} {Z : ℝ≥0 → Ω → ℝ × ℝ} {z : ℝ → ℝ × ℝ} {q : Exper Ω} {R : ℝ≥0}

theorem exp_coord (hz : ∀ t : ℝ≥0, Z t q.1.1 = z t) (hR : 0 < R) (i : Side) {w : ℝ≥0} (hw : w ≤ q.1.2 / R ^ 2) :
    coord i (expPath Z R q w) = (R : ℝ)⁻¹ * (coord i.opp (z (q.1.2 - R ^ 2 * w)) - coord i.opp (z q.1.2)) := by
  have h1 : R ^ 2 * w ≤ q.1.2 := by
    rw [mul_comm]; exact (le_div_iff₀ (by positivity)).1 hw
  rw [expPath, hz, hz, NNReal.coe_sub h1]
  push_cast
  cases i <;> rfl

theorem exp_min (hz : ∀ t : ℝ≥0, Z t q.1.1 = z t) (hR : 0 < R) (i : Side) {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ q.1.2 / R ^ 2)
    (H : ∀ w ∈ Icc s t, coord i (expPath Z R q s) ≤ coord i (expPath Z R q w)) :
    ∀ r ∈ Icc (q.1.2 - R ^ 2 * t : ℝ) (q.1.2 - R ^ 2 * s), coord i.opp (z (q.1.2 - R ^ 2 * s)) ≤ coord i.opp (z r) := by
  intro r hr
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have h2 : (0 : ℝ) < R ^ 2 := by positivity
  have h3 : (s : ℝ) ≤ (q.1.2 - r) / R ^ 2 := by rw [le_div_iff₀ h2]; linarith [hr.2]
  have h4 : (q.1.2 - r) / R ^ 2 ≤ (t : ℝ) := by rw [div_le_iff₀ h2]; linarith [hr.1]
  obtain ⟨w, hw⟩ : ∃ w : ℝ≥0, (w : ℝ) = (q.1.2 - r) / R ^ 2 := ⟨⟨_, s.2.trans h3⟩, rfl⟩
  rw [← hw] at h3 h4
  have h5 := H w ⟨NNReal.coe_le_coe.1 h3, NNReal.coe_le_coe.1 h4⟩
  rw [exp_coord hz hR i (hst.trans ht), exp_coord hz hR i ((NNReal.coe_le_coe.1 h4).trans ht),
    mul_le_mul_iff_right₀ (inv_pos.2 hR'), sub_le_sub_iff_right] at h5
  rwa [hw, mul_div_cancel₀ _ h2.ne', sub_sub_cancel] at h5

theorem exp_link (hz : ∀ t : ℝ≥0, Z t q.1.1 = z t) (hR : 0 < R) (i : Side) {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ q.1.2 / R ^ 2)
    (he : coord i (expPath Z R q s) = coord i (expPath Z R q t))
    (H : ∀ w ∈ Icc s t, coord i (expPath Z R q s) ≤ coord i (expPath Z R q w)) :
    ((q.1.2 - R ^ 2 * s : ℝ), (q.1.2 - R ^ 2 * t : ℝ)) ∈ treeRel fun r => coord i.opp (z r) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  refine ⟨?_, fun r hr => exp_min hz hR i hst ht H r ?_⟩
  · rw [exp_coord hz hR i (hst.trans ht), exp_coord hz hR i ht] at he
    exact sub_left_injective (mul_left_cancel₀ (inv_pos.2 hR').ne' he)
  · have : (q.1.2 - R ^ 2 * t : ℝ) ≤ q.1.2 - R ^ 2 * s := by
      have : (s : ℝ) ≤ t := hst
      gcongr
    rwa [uIcc_of_ge this] at hr

/-- A time of `e_n` in the clock of the tagged bead. -/
theorem tag_time {m : ℝ≥0 → Ω → ℝ≥0} (hR : 0 < R) (hoc : Sk24.tagOpen m Z q < Sk24.tagClose m Z q) (hcT : Sk24.tagClose m Z q ≤ q.1.2) {u : ℝ≥0}
    (h1 : expStart m Z R q < u) (h2 : u < expStop m Z R q) :
    0 < u - expStart m Z R q ∧ ((u - expStart m Z R q : ℝ≥0) : ℝ) < (R : ℝ)⁻¹ ^ 2 * (Sk24.tagClose m Z q - Sk24.tagOpen m Z q) ∧
      (Sk24.tagClose m Z q - (R : ℝ) ^ 2 * (u - expStart m Z R q : ℝ≥0) : ℝ) = q.1.2 - (R : ℝ) ^ 2 * u := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have e1 : (expStart m Z R q : ℝ) = (q.1.2 - Sk24.tagClose m Z q) / (R : ℝ) ^ 2 := by
    rw [expStart, NNReal.coe_div, NNReal.coe_sub hcT, NNReal.coe_pow]
  have e2 : (expStop m Z R q : ℝ) = (q.1.2 - Sk24.tagOpen m Z q) / (R : ℝ) ^ 2 := by
    rw [expStop, NNReal.coe_div, NNReal.coe_sub (hoc.le.trans hcT), NNReal.coe_pow]
  have h2' : (u : ℝ) < expStop m Z R q := h2
  refine ⟨tsub_pos_of_lt h1, ?_, ?_⟩ <;> rw [NNReal.coe_sub h1.le, e1]
  · rw [e2] at h2'
    have : (R : ℝ)⁻¹ ^ 2 * (Sk24.tagClose m Z q - Sk24.tagOpen m Z q) =
        (q.1.2 - Sk24.tagOpen m Z q) / (R : ℝ) ^ 2 - (q.1.2 - Sk24.tagClose m Z q) / (R : ℝ) ^ 2 := by field_simp; ring
    rw [this]; linarith
  · field_simp; ring

end Time

theorem cayley_lim {p : Sph} {P : ℕ → Sph} (hp : p ∈ closure half) (hP : ∀ᶠ n in atTop, P n ∈ closure half)
    (h : Tendsto (fun n => cayley (P n)) atTop (𝓝 (cayley p))) : Tendsto P atTop (𝓝 p) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hns.eventually hP)
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  obtain ⟨p', hp', ψ, hψ, h1⟩ := hK.tendsto_subseq (x := fun n => P (ns (n₀ + n))) fun n => hn₀ _ (Nat.le_add_right _ _)
  have hc : ContinuousOn cayley (closure half) := Lib.N5_3Fin.continuousOn_toRound
  have h2 : Tendsto (fun n => cayley (P (ns (n₀ + ψ n)))) atTop (𝓝 (cayley p')) :=
    (hc p' hp').tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, .of_forall fun n => hn₀ _ (Nat.le_add_right _ _)⟩)
  have h3 : Tendsto (fun n => ns (n₀ + ψ n)) atTop atTop :=
    hns.comp ((tendsto_atTop_mono (fun n => Nat.le_add_left n n₀) tendsto_id).comp hψ.tendsto_atTop)
  obtain rfl := S26F.cayley_inj hp' hp (tendsto_nhds_unique h2 (h.comp h3))
  exact ⟨fun n => n₀ + ψ n, h1⟩

theorem bdry_nice {γ : ℝ} {g : HField} (H : S33P1.Nice γ g) {l v y : ℝ} (hl : rootLen γ g univ = ENNReal.ofReal l) (hv : v ∈ Ioo 0 l)
    (hy : (rootLen γ g).real (Iic y) = v) : bdryPt γ g v = realPt y := by
  have : IsFiniteMeasure (rootLen γ g) := ⟨H.fin⟩
  have e : ENNReal.ofReal v = rootLen γ g (Iic y) := by rw [← hy]; exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  unfold bdryPt
  rw [ite_eq_left ⟨hv.1, by rw [hl]; exact (ENNReal.ofReal_lt_ofReal_iff (hv.1.trans hv.2)).2 hv.2⟩]
  have h2 : {x : ℝ | ENNReal.ofReal v ≤ rootLen γ g (Iic x)} = Ici y := by
    ext w
    rw [mem_ofPred_eq, e, mem_Ici]
    refine ⟨fun h => not_lt.1 fun h3 => ?_, fun h => measure_mono (Iic_subset_Iic.2 h)⟩
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn h3
    obtain ⟨p', hp1', hp2'⟩ := exists_rat_btwn hp2
    have h4 := H.supp p p' (by exact_mod_cast hp1')
    have h5 : rootLen γ g (Iic w) + rootLen γ g (Ioo (p : ℝ) p') ≤ rootLen γ g (Iic y) := by
      rw [← measure_union (show Disjoint (Iic w) (Ioo (p : ℝ) p') from disjoint_left.2 fun a ha hb => ((mem_Iic.1 ha).trans_lt hp1).not_gt hb.1) measurableSet_Ioo]
      exact measure_mono (union_subset (Iic_subset_Iic.2 h3.le) fun a ha => ha.2.le.trans hp2'.le)
    exact absurd h (not_le.2 ((ENNReal.lt_add_right (measure_ne_top _ _) h4.ne').trans_le h5))
  rw [h2, csInf_Ici]

end MoT.S26TR13
