import MoT.S32L1BC
import MoT.S32L1BD
import MoT.S32L1BE
import MoT.Pf.S02_B5a

/-!
# 32.L1b, part H: almost every path is a `LadderPath`

`ae_null` (Fubini from part B), `sum_drops` (from 27.F4, `S27F4.f4_sup_by_jumps`) and `ae_ladderPath`, which puts the parts B to E together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L1B

open MoT.Lev MoT.S32L1A MoT.Sk31

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {Y : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

/-! ## The paths -/

/-- The zero set is Lebesgue null. -/
theorem ae_null (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (hm : ∀ t, Measurable (Y t)) :
    ∀ᵐ ω ∂P, leb (infSet (path Y ω)) = 0 := by
  have mn : Measurable fun ω => nxt (path Y ω) := measurable_nxt.comp (measurable_pi_iff.2 hm)
  set A : Set (Ω × ℝ≥0) := {q | Pf.S02_B5.lc (nxt (path Y q.1)) q.2 = q.2} with hA
  have mA : MeasurableSet A := by
    have h1 : Measurable fun q : Ω × ℝ≥0 => (nxt (path Y q.1), q.2) := (mn.comp measurable_fst).prodMk measurable_snd
    have h2 := Measurable.comp (g := fun p : (ℝ≥0 → ℝ≥0) × ℝ≥0 => Pf.S02_B5.lc p.1 p.2) (f := fun q : Ω × ℝ≥0 => (nxt (path Y q.1), q.2))
      Pf.S02_B5.measurable_lc h1
    exact measurableSet_eq_fun h2 measurable_snd
  have hiff : ∀ᵐ ω ∂P, ∀ t, (ω, t) ∈ A ↔ t ∈ infSet (path Y ω) := by
    filter_upwards [ae_reg hp hY, ae_unbdd hp hY, ae_next hp hY] with ω h1 h2 h3 t
    have hg : Pf.S02_B4a.Good (infSet (path Y ω)) := ⟨h1.nice.isClosed, h1.nice.zero_mem, h2⟩
    have h4 : Pf.S02_B5.lc (nxt (path Y ω)) t = nxt (path Y ω) t := Pf.S02_B5.lc_eq hg (fun t => by rw [← h3]; rfl) t
    have h5 : (ω, t) ∈ A ↔ next (infSet (path Y ω)) t = t := by
      show Pf.S02_B5.lc (nxt (path Y ω)) t = t ↔ _
      rw [h4, h3]
    have h6 := Pf.S02_B4a.nx_spec hg t
    rw [h5]
    refine ⟨fun h => ?_, fun h => le_antisymm (Pf.S02_B4a.nx_le h le_rfl) h6.2⟩
    have h7 : Pf.S02_B4a.nx (infSet (path Y ω)) t = t := h
    exact h7 ▸ h6.1
  have : SFinite leb := by unfold leb; infer_instance
  have hz : leb {(0 : ℝ≥0)} = 0 := by
    rw [leb, Measure.map_apply measurable_real_toNNReal (measurableSet_singleton 0),
      Measure.restrict_apply (measurable_real_toNNReal (measurableSet_singleton 0))]
    refine measure_mono_null (t := {(0 : ℝ)}) (fun x hx => ?_) Real.volume_singleton
    exact le_antisymm (Real.toNNReal_eq_zero.1 hx.1) hx.2
  have h1 : (leb.prod P) (Prod.swap ⁻¹' A) = 0 := by
    rw [Measure.measure_prod_null (measurable_swap mA)]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hz] with t ht
    have ht0 : 0 < t := pos_iff_ne_zero.2 ht
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hiff, ae_notMem hp hY hm ht0] with ω h2 h3 h4
    exact h3 ((h2 t).1 h4)
  have h2 : (P.prod leb) A = 0 := by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap mA, h1]
  filter_upwards [(Measure.measure_prod_null mA).1 h2, hiff] with ω h3 h4
  have : infSet (path Y ω) = Prod.mk ω ⁻¹' A := Set.ext fun t => (h4 t).symm
  rw [this]
  exact h3

/-- The infimum is minus the running supremum of `-y`. -/
theorem infOn_neg (y : ℝ≥0 → ℝ) (t : ℝ≥0) : -infOn y 0 t = Sec27.runSup (fun t => -y t) t := by
  unfold infOn Sec27.runSup
  rw [← Real.sSup_neg, ← image_neg_eq_neg, image_image]

/-- `-I` is the sum of the drops. -/
theorem sum_drops {y : ℝ≥0 → ℝ} (h : Reg y) {t : ℝ≥0}
    (hs : HasSum (fun r : (jumps (fun t => -y t) ∩ Iic t : Set ℝ≥0) =>
      max (-y r - Function.leftLim (Sec27.runSup fun t => -y t) r) 0) (Sec27.runSup (fun t => -y t) t)) :
    HasSum (fun r : {r // r ∈ drops y ∧ r ≤ t} => oldMin y r - y r) (-infOn y 0 t) := by
  have hb : ∀ t, BddAbove ((fun t => -y t) '' Icc 0 t) := fun t => by
    obtain ⟨u, hu, hm⟩ := h.nice.attains (zero_le : 0 ≤ t)
    exact ⟨-y u, by rintro _ ⟨r, hr, rfl⟩; exact neg_le_neg (hm r hr)⟩
  have mono := runSup_mono hb
  have hl : ∀ r, 0 < r → Function.leftLim (Sec27.runSup fun t => -y t) r = -oldMin y r := fun r hr => by
    have hne : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hr⟩
    refine le_antisymm (le_of_tendsto (mono.tendsto_leftLim r) ?_) ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      rw [← infOn_neg]
      refine neg_le_neg (le_csInf ⟨y 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_)
      rintro _ ⟨v, hv, rfl⟩
      exact nice_oldMin_le h.nice (hv.2.trans_lt hq)
    · rw [neg_le]
      refine le_oldMin hr fun q hq => ?_
      have := (le_runSup hb le_rfl).trans (mono.le_leftLim hq)
      have h8 : -y q ≤ Function.leftLim (Sec27.runSup fun t => -y t) r := this
      linarith
  rw [infOn_neg]
  set f : ℝ≥0 → ℝ := fun r => max (-y r - Function.leftLim (Sec27.runSup fun t => -y t) r) 0 with hf
  have h1 := (hasSum_subtype_iff_indicator (f := f)).1 hs
  have h2 : (jumps (fun t => -y t) ∩ Iic t).indicator f = {r | r ∈ drops y ∧ r ≤ t}.indicator fun r => oldMin y r - y r := by
    funext r
    by_cases hr : r ∈ drops y ∧ r ≤ t
    · have hr0 : 0 < r := hr.1.1
      have hne : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hr0⟩
      have hj : r ∈ jumps fun t => -y t := by
        have h3 : Function.leftLim (fun t => -y t) r ≤ -oldMin y r := le_of_tendsto (h.leftX r) (by
          filter_upwards [self_mem_nhdsWithin] with q hq using neg_le_neg (nice_oldMin_le h.nice hq))
        show 0 < -y r - _
        linarith [hr.1.2]
      rw [indicator_of_mem (show r ∈ jumps (fun t => -y t) ∩ Iic t from ⟨hj, hr.2⟩), indicator_of_mem (show r ∈ {r | r ∈ drops y ∧ r ≤ t} from hr)]
      simp only [hf]
      rw [hl r hr0, max_eq_left (by linarith [hr.1.2])]
      ring
    · rw [indicator_of_notMem (show r ∉ {r | r ∈ drops y ∧ r ≤ t} from hr)]
      by_cases hj : r ∈ jumps (fun t => -y t) ∩ Iic t
      · rw [indicator_of_mem hj]
        have hr0 : 0 < r := Pf.S27_F1.pos_of_jump (ne_of_gt hj.1)
        simp only [hf]
        rw [hl r hr0]
        refine max_eq_right ?_
        by_contra hc
        exact hr ⟨⟨hr0, by linarith [not_le.1 hc]⟩, hj.2⟩
      · rw [indicator_of_notMem hj]
  rw [h2] at h1
  exact (hasSum_subtype_iff_indicator (f := fun r => oldMin y r - y r) (s := {r | r ∈ drops y ∧ r ≤ t})).2 h1

/-- **The path facts.** -/
theorem ae_ladderPath (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (h𝓕 : IsIncrFilt 𝓕 Y P) :
    ∀ᵐ ω ∂P, LadderPath (path Y ω) := by
  have hm : ∀ t, Measurable (Y t) := fun t => (h𝓕.adapted t).mono (𝓕.le t) le_rfl
  filter_upwards [ae_reg hp hY, ae_null hp hY hm, ae_start hp hY hm, ae_nocreep hp hY h𝓕, MoT.Pf.S27_F3.f3_both_signs hp hY,
    MoT.S27F4.f4_sup_by_jumps hp hY] with ω h1 h2 h3 h4 h5 h6
  have hleft : ∀ t, Tendsto (path Y ω) (𝓝[<] t) (𝓝 (Function.leftLim (path Y ω) t)) := fun t => by
    have h7 := (h1.leftX t).neg
    simp only [neg_neg] at h7
    exact tendsto_leftLim_of_tendsto ⟨_, h7⟩
  refine Pre.ladder ⟨h1.nice, hleft, h2, fun t ht => ?_, h4, fun ε hε => ?_, fun t => sum_drops h1 (h6 t), h1.zero⟩
  · rcases (zero_le : 0 ≤ t).eq_or_lt with rfl | ht0
    · have : jump (path Y ω) 0 = 0 := Pf.S27_F1.jump_zero
      unfold jump at this
      linarith
    · exact h3 t ht0 _ (hleft t) ht
  · obtain ⟨t, ht, h7⟩ := (h5 ε hε).2
    exact ⟨t, ht, by rw [h1.zero]; show Y t ω < 0; linarith⟩

end MoT.S32L1B
