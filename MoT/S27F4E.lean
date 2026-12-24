import MoT.S27F4A

/-!
# 27.F4, part E: measurability of the running supremum and of the left limits
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec27
open scoped NNReal ENNReal

namespace MoT.S27F4

/-! ## The running supremum by countably many values -/

/-- Dyadic points of `[0,1]`. -/
def th (i : ℕ × ℕ) : ℝ≥0 := min 1 ((i.1 : ℝ≥0) / 2 ^ i.2)

/-- The supremum ovr the points `t θ`, `θ` dyadic. -/
def supG (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := ⨆ i, x (t * th i)

lemma mul_th_le (t : ℝ≥0) (i : ℕ × ℕ) : t * th i ≤ t := mul_le_of_le_one_right zero_le (min_le_left _ _)

lemma supG_eq {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (t : ℝ≥0) : supG x t = runSup x t := by
  have hb : BddAbove (range fun i => x (t * th i)) :=
    ⟨runSup x t, by rintro _ ⟨i, rfl⟩; exact le_runSup hx (mul_th_le t i)⟩
  refine le_antisymm (ciSup_le fun i => le_runSup hx (mul_th_le t i)) (runSup_le fun r hr => ?_)
  rcases hr.eq_or_lt with rfl | hr
  · have := le_ciSup hb (1, 0)
    have h1 : x (r * th (1, 0)) = x r := by simp [th]
    exact h1 ▸ this
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ, H⟩ := Pf.S27_F1.near hx r hε
    have ht : 0 < t := zero_le.trans_lt hr
    have h1 : r / t < min 1 ((r + δ.toNNReal) / t) :=
      lt_min ((div_lt_one ht).2 hr) ((div_lt_div_iff_of_pos_right ht).2 (lt_add_of_pos_right r (Real.toNNReal_pos.2 hδ)))
    obtain ⟨q, ⟨i, rfl⟩, hq1, hq2⟩ := Pf.S27_F1.exists_dyadic h1
    have h2 : th i = (i.1 : ℝ≥0) / 2 ^ i.2 := min_eq_right (hq2.le.trans (min_le_left _ _))
    have h3 : r < t * th i := by rw [h2, mul_comm]; exact (div_lt_iff₀ ht).1 hq1
    have h4 : t * th i < r + δ.toNNReal := by rw [h2, mul_comm]; exact (lt_div_iff₀ ht).1 (hq2.trans_le (min_le_right _ _))
    have h3' := NNReal.coe_lt_coe.2 h3
    have h4' := NNReal.coe_lt_coe.2 h4
    rw [NNReal.coe_add, Real.coe_toNNReal _ hδ.le] at h4'
    have h5 := abs_lt.1 ((H (t * th i) (by rw [abs_lt]; constructor <;> linarith)).2 h3.le)
    have h6 := le_ciSup hb i
    change x (t * th i) ≤ supG x t at h6
    linarith [h5.1]

lemma measurable_supG (t : ℝ≥0) : Measurable fun x : ℝ≥0 → ℝ => supG x t :=
  Measurable.iSup fun _ => measurable_pi_apply _

lemma neg_infOn {x : ℝ≥0 → ℝ} (t : ℝ≥0) : -infOn x 0 t = runSup (fun s => -x s) t := by
  rw [infOn, runSup, Real.sInf_def, neg_neg]
  congr 1
  ext y
  simp only [Set.mem_neg, mem_image]
  exact ⟨fun ⟨r, h1, h2⟩ => ⟨r, h1, by rw [h2, neg_neg]⟩, fun ⟨r, h1, h2⟩ => ⟨r, h1, by rw [← h2, neg_neg]⟩⟩

/-! ## Joint measurability -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {X : ℝ≥0 → Ω → ℝ}

lemma measurable_joint (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, IsCadlag (path X ω)) :
    Measurable fun q : Ω × ℝ≥0 => X q.2 q.1 := by
  have h1 : ∀ n : ℕ, Measurable fun q : Ω × ℝ≥0 => X ((⌊q.2 * (n + 1)⌋₊ + 1 : ℕ) / (n + 1)) q.1 := by
    intro n
    have h2 : Measurable fun q : Ω × ℕ => X ((q.2 + 1 : ℕ) / (n + 1)) q.1 :=
      measurable_from_prod_countable_left fun k => by exact hm (((k + 1 : ℕ) : ℝ≥0) / (n + 1))
    exact h2.comp (measurable_fst.prodMk (Nat.measurable_floor.comp (measurable_snd.mul_const _)))
  refine measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun ⟨ω, t⟩ => ?_)
  have h3 : ContinuousWithinAt (path X ω) (Ioi t) t := (hc ω).isRightContinuous t
  refine h3.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ : ℕ => t) (h := fun n : ℕ => t + 1 / ((n : ℝ≥0) + 1))
      tendsto_const_nhds ?_ (fun n => ?_) (fun n => ?_)
    · simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    · dsimp only
      rw [le_div_iff₀ (by positivity)]
      push_cast
      exact (Nat.lt_floor_add_one _).le
    · dsimp only
      rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
      push_cast
      gcongr
      exact Nat.floor_le zero_le
  · rw [mem_Ioi, lt_div_iff₀ (by positivity)]
    push_cast
    exact Nat.lt_floor_add_one _

lemma measurable_joint_left (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, IsCadlag (path X ω)) :
    Measurable fun q : Ω × ℝ≥0 => Function.leftLim (path X q.1) q.2 := by
  have hj := measurable_joint hm hc
  have h1 : ∀ n : ℕ, Measurable fun q : Ω × ℝ≥0 => X (q.2 * (1 - 1 / ((n : ℝ≥0) + 1))) q.1 := fun n =>
    hj.comp (measurable_fst.prodMk (measurable_snd.mul_const _))
  refine measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun ⟨ω, t⟩ => ?_)
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [zero_mul, leftLim_zero]
    exact tendsto_const_nhds
  · refine (Pf.S27_F1.tendsto_left (hc ω) t).comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩)
    · have h2 : Tendsto (fun n : ℕ => (1 : ℝ≥0) - 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
      simpa using h2.const_mul t
    · refine mul_lt_of_lt_one_right (pos_iff_ne_zero.2 ht) (tsub_lt_self one_pos (by positivity))

lemma measurable_joint_sup (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, IsCadlag (path X ω)) :
    Measurable fun q : Ω × ℝ≥0 => runSup (path X q.1) q.2 := by
  have hj := measurable_joint hm hc
  simp_rw [fun q : Ω × ℝ≥0 => (supG_eq (hc q.1) q.2).symm]
  exact Measurable.iSup fun i => hj.comp (measurable_fst.prodMk (measurable_snd.mul_const _))

end MoT.S27F4
