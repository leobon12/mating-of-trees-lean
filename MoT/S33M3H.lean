import MoT.Sk33Def

/-!
# 33.M3, part H: the times of the rearranged jumps converge

If one piece separates almost all pairs of times, every exchange which should take place does so finally; so by dominated convergence the new
time of the jump `r` tends to `τ_a - τ_r(0)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology MoT.Lev MoT.Sk33
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M3

/-- The number of pieces, and the smallest size, at the step `n`. -/
def Nn (n : ℕ) : ℕ := n.factorial
def en (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem en_pos (n : ℕ) : 0 < en n := Nat.one_div_pos_of_nat
theorem Nn_pos (n : ℕ) : 1 ≤ Nn n := n.factorial_pos

theorem tendsto_Nn : Tendsto (fun n => (Nn n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono Nat.self_le_factorial tendsto_id)

theorem tendsto_en : Tendsto en atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- Different numbers lie finally in different cells. -/
theorem floor_sep {u v l : ℝ} (hl : 0 < l) (h : u < v) : ∀ᶠ n in atTop, ⌊Nn n * u / l⌋ < ⌊Nn n * v / l⌋ := by
  have h1 : 0 < (v - u) / l := div_pos (sub_pos.2 h) hl
  filter_upwards [(tendsto_Nn.atTop_mul_const h1).eventually_ge_atTop 1] with n hn
  have : (Nn n * u / l : ℝ) + 1 ≤ Nn n * v / l := by
    have e : (Nn n : ℝ) * v / l = Nn n * u / l + Nn n * ((v - u) / l) := by field_simp; ring
    rw [e]
    linarith
  calc ⌊(Nn n * u / l : ℝ)⌋ < ⌊(Nn n * u / l : ℝ)⌋ + 1 := Int.lt_succ _
    _ = ⌊(Nn n * u / l : ℝ) + 1⌋ := (Int.floor_add_one _).symm
    _ ≤ _ := Int.floor_mono this

variable {x : ℝ≥0 → ℝ} {a : ℝ}

theorem flip_of_sep (ha : 0 < a) {s t : ℝ≥0} (h : Separated x s t) : ∀ᶠ n in atTop, Flip x a (en n) (Nn n) s t := by
  rcases h with h | ⟨c, h, -⟩
  · filter_upwards [floor_sep ha h.1] with n hn using Or.inl hn
  · obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
    have hl : 0 < jump x c := h1
    filter_upwards [floor_sep hl h4, tendsto_en.eventually (gt_mem_nhds hl)] with n hn hn'
    exact Or.inr ⟨c, h1, h2, hn', h3, hn⟩

section Meas
variable (hb : ∀ t, BddBelow (x '' Icc 0 t))
include hb

theorem infOn_anti {s t t' : ℝ≥0} (h1 : s ≤ t) (h : t ≤ t') : infOn x s t' ≤ infOn x s t :=
  csInf_le_csInf ((hb t').mono (image_mono (Icc_subset_Icc_left zero_le))) ⟨_, mem_image_of_mem x ⟨le_rfl, h1⟩⟩
    (image_mono (Icc_subset_Icc_right h))

theorem measurable_lineCoord : Measurable (lineCoord x) :=
  Monotone.measurable fun _ _ h => neg_le_neg (infOn_anti hb zero_le h)

theorem measurable_height (c : ℝ≥0) : Measurable (height x c) := by
  have h1 : Antitone fun t => infOn x c (max c t) := fun s t h => infOn_anti hb (le_max_left _ _) (max_le_max le_rfl h)
  have h2 : height x c = fun t => if t < c then 0 else max (infOn x c (max c t) - Function.leftLim x c) 0 := by
    funext t
    unfold height
    split_ifs with h
    · rfl
    · rw [max_eq_right (not_lt.1 h)]
  rw [h2]
  exact Measurable.ite measurableSet_Iio measurable_const ((h1.measurable.sub_const _).max measurable_const)

omit hb in
theorem measurable_cell {f : ℝ≥0 → ℝ} (hf : Measurable f) (N : ℕ) (l : ℝ) : Measurable fun t => ⌊N * f t / l⌋ :=
  ((hf.const_mul _).div_const _).floor

theorem measurableSet_flip (hc : (jumps x).Countable) (ε : ℝ) (N : ℕ) (r : ℝ≥0) :
    MeasurableSet {t | Flip x a ε N t r} ∧ MeasurableSet {t | Flip x a ε N r t} := by
  have h1 := measurable_cell (measurable_lineCoord hb) N a
  constructor
  · have e : {t | Flip x a ε N t r} = {t | ⌊N * lineCoord x t / a⌋ < ⌊N * lineCoord x r / a⌋} ∪
        ⋃ c ∈ jumps x, (Ioi c ∩ {t | ε < jump x c ∧ 0 < height x c r} ∩
          {t | ⌊N * height x c r / jump x c⌋ < ⌊N * height x c t / jump x c⌋}) := by
      ext t
      simp only [Flip, mem_ofPred_eq, mem_union, mem_iUnion, mem_inter_iff, mem_Ioi, exists_prop]
      exact or_congr_right (exists_congr fun c => by tauto)
    rw [e]
    exact (measurableSet_lt h1 measurable_const).union (.biUnion hc fun c _ => (measurableSet_Ioi.inter (.const _)).inter
      (measurableSet_lt measurable_const (measurable_cell (measurable_height hb c) N _)))
  · have e : {t | Flip x a ε N r t} = {t | ⌊N * lineCoord x r / a⌋ < ⌊N * lineCoord x t / a⌋} ∪
        ⋃ c ∈ jumps x, ({t | c < r ∧ ε < jump x c} ∩ {t | 0 < height x c t} ∩
          {t | ⌊N * height x c t / jump x c⌋ < ⌊N * height x c r / jump x c⌋}) := by
      ext t
      simp only [Flip, mem_ofPred_eq, mem_union, mem_iUnion, mem_inter_iff, exists_prop]
      exact or_congr_right (exists_congr fun c => by tauto)
    rw [e]
    exact (measurableSet_lt measurable_const h1).union (.biUnion hc fun c _ => ((MeasurableSet.const _).inter
      (measurableSet_lt measurable_const (measurable_height hb c))).inter
        (measurableSet_lt (measurable_cell (measurable_height hb c) N _) measurable_const))

end Meas

/-- **The new times converge.** -/
theorem tendsto_rearr (hb : ∀ t, BddBelow (x '' Icc 0 t)) (hc : (jumps x).Countable) (ha : 0 < a) {r : ℝ≥0}
    (hrS : r ≤ lineTime x a)
    (hI : ∀ s t : ℝ≥0, leb (Ioo s t) = ((t - s : ℝ≥0) : ℝ≥0∞)) (hfin : leb (Iic (lineTime x a)) ≠ ⊤)
    (h1 : ∀ᵐ t ∂leb, circleTime x r 0 < t → Separated x r t) (h2 : ∀ᵐ t ∂leb, t < r → Separated x t r) :
    Tendsto (fun n => rearrStart x a (en n) (Nn n) r) atTop (𝓝 (lineTime x a - circleTime x r 0)) := by
  have h3 := tendsto_measure_of_ae_tendsto_indicator (μ := leb) atTop
    (A := Ioo (circleTime x r 0) (lineTime x a))
    (As := fun n => {t | (t < r ∧ ¬ Flip x a (en n) (Nn n) t r) ∨
      (circleTime x r 0 < t ∧ t < lineTime x a ∧ Flip x a (en n) (Nn n) r t)}) measurableSet_Ioo (fun n => ?_)
    (B := Iic (lineTime x a)) measurableSet_Iic hfin (.of_forall fun n t ht => ?_) ?_
  · rw [hI] at h3
    have := (ENNReal.tendsto_toNNReal ENNReal.coe_ne_top).comp h3
    rw [ENNReal.toNNReal_coe] at this
    exact this
  · obtain ⟨m1, m2⟩ := measurableSet_flip (a := a) hb hc (en n) (Nn n) r
    exact (measurableSet_Iio.inter m1.compl).union (measurableSet_Ioi.inter (measurableSet_Iio.inter m2))
  · rcases ht with ht | ht
    · exact ht.1.le.trans hrS
    · exact ht.2.1.le
  · filter_upwards [h1, h2] with t ht1 ht2
    by_cases hA : t ∈ Ioo (circleTime x r 0) (lineTime x a)
    · filter_upwards [flip_of_sep ha (ht1 hA.1)] with n hn
      exact ⟨fun _ => hA, fun _ => Or.inr ⟨hA.1, hA.2, hn⟩⟩
    · by_cases htr : t < r
      · filter_upwards [flip_of_sep ha (ht2 htr)] with n hn
        refine ⟨fun h => ?_, fun h => absurd h hA⟩
        rcases h with h | h
        · exact absurd hn h.2
        · exact ⟨h.1, h.2.1⟩
      · refine .of_forall fun n => ⟨fun h => ?_, fun h => absurd h hA⟩
        rcases h with h | h
        · exact absurd h.1 htr
        · exact ⟨h.1, h.2.1⟩

end MoT.S33M3
