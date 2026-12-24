import MoT.Pf.S27_F1a

/-!
# 33.M2, part A: passage times of one path, and Borel versions of evaluation and passage

`pass z r v` is the first time from `r` on after which the path is below `v`; `circleTime` and `lineTime` are of this form.
`IsPass` says it without an infimum. `ev z t` is the value at `t`, as a Borel function of the path and the time together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M2

open MoT.Lev MoT.Pf.S27_F1

/-! ## Passage times -/

/-- The first time from `r` on after which `z` is below `v`. -/
def pass (z : ℝ≥0 → ℝ) (r : ℝ≥0) (v : ℝ) : ℝ≥0 := sInf {t | r ≤ t ∧ z t < v}

theorem circleTime_eq (z : ℝ≥0 → ℝ) (r : ℝ≥0) (h : ℝ) : circleTime z r h = pass z r (Function.leftLim z r + h) := rfl

theorem lineTime_eq (z : ℝ≥0 → ℝ) (y : ℝ) : lineTime z y = pass z 0 (-y) := by
  simp [lineTime, pass]

/-- `z` is below `v` at times arbitrarily close after `τ` (or at `τ`). -/
def Dips (z : ℝ≥0 → ℝ) (τ : ℝ≥0) (v : ℝ) : Prop := ∀ δ : ℝ≥0, 0 < δ → ∃ t, τ ≤ t ∧ t < τ + δ ∧ z t < v

/-- `τ` is the passage time from `r` below `v`. -/
structure IsPass (z : ℝ≥0 → ℝ) (r : ℝ≥0) (v : ℝ) (τ : ℝ≥0) : Prop where
  le : r ≤ τ
  low : ∀ t, r ≤ t → t < τ → v ≤ z t
  dips : Dips z τ v

theorem IsPass.eq {z : ℝ≥0 → ℝ} {r τ : ℝ≥0} {v : ℝ} (h : IsPass z r v τ) : pass z r v = τ := by
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_) (le_csInf ?_ ?_)
  · obtain ⟨t, h1, h2, h3⟩ := h.dips δ hδ
    exact (csInf_le (s := {t | r ≤ t ∧ z t < v}) (OrderBot.bddBelow _) ⟨h.le.trans h1, h3⟩).trans h2.le
  · obtain ⟨t, h1, -, h3⟩ := h.dips 1 one_pos
    exact ⟨t, h.le.trans h1, h3⟩
  · rintro t ⟨h1, h2⟩
    by_contra hlt
    exact absurd h2 (not_lt.2 (h.low t h1 (not_le.1 hlt)))

theorem isPass {z : ℝ≥0 → ℝ} {r : ℝ≥0} {v : ℝ} (h : ∃ t, r ≤ t ∧ z t < v) : IsPass z r v (pass z r v) := by
  refine ⟨le_csInf h fun t ht => ht.1, fun t h1 h2 => ?_, fun δ hδ => ?_⟩
  · by_contra hlt
    exact absurd (csInf_le (s := {t | r ≤ t ∧ z t < v}) (OrderBot.bddBelow _) ⟨h1, not_le.1 hlt⟩) (not_le.2 h2)
  · obtain ⟨t, ht, h2⟩ := exists_lt_of_csInf_lt h (lt_add_of_pos_right (pass z r v) hδ)
    exact ⟨t, csInf_le (OrderBot.bddBelow _) ht, h2, ht.2⟩

theorem IsPass.unique {z : ℝ≥0 → ℝ} {r τ τ' : ℝ≥0} {v : ℝ} (h : IsPass z r v τ) (h' : IsPass z r v τ') : τ = τ' :=
  h.eq.symm.trans h'.eq

/-- Right continuity in the form of a neighbourhood. -/
theorem right_near {z : ℝ≥0 → ℝ} (hz : IsCadlag z) (t : ℝ≥0) {v : ℝ} (h : v < z t) : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ s, t ≤ s → s < t + δ → v < z s := by
  have h1 : ContinuousWithinAt z (Ici t) t := continuousWithinAt_Ioi_iff_Ici.1 (hz.1 t)
  obtain ⟨u, hu, h2⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 (h1.eventually (lt_mem_nhds h))
  refine ⟨u - t, tsub_pos_of_lt hu, fun s hs hs' => h2 ⟨hs, ?_⟩⟩
  rwa [add_tsub_cancel_of_le (show t ≤ u from hu.out.le)] at hs'

theorem le_leftLim {z : ℝ≥0 → ℝ} (hz : IsCadlag z) {r t : ℝ≥0} (hr : r < t) {v : ℝ} (h : ∀ s, r ≤ s → s < t → v ≤ z s) :
    v ≤ Function.leftLim z t := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨r, hr⟩
  refine ge_of_tendsto (tendsto_left hz t) ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with s hs
  exact h s hs.1.le hs.2

/-- Passages are exact when the path has no downward jump. -/
theorem IsPass.val {z : ℝ≥0 → ℝ} (hz : IsCadlag z) (hup : ∀ t, 0 ≤ jump z t) {r τ : ℝ≥0} {v : ℝ} (h : IsPass z r v τ) (hr : v ≤ z r) :
    z τ = v := by
  refine le_antisymm (not_lt.1 fun hlt => ?_) ?_
  · obtain ⟨δ, hδ, h1⟩ := right_near hz τ hlt
    obtain ⟨t, h2, h3, h4⟩ := h.dips δ hδ
    exact absurd (h1 t h2 h3) (not_lt.2 h4.le)
  · rcases h.le.eq_or_lt with rfl | hlt
    · exact hr
    · have h1 := le_leftLim hz hlt h.low
      have h2 := hup τ
      unfold jump at h2
      linarith

/-- No jump at a passage time. -/
theorem IsPass.no_jump {z : ℝ≥0 → ℝ} (hz : IsCadlag z) (hup : ∀ t, 0 ≤ jump z t) {r τ : ℝ≥0} {v : ℝ} (h : IsPass z r v τ) (hr : v ≤ z r)
    (hlt : r < τ) : jump z τ = 0 := by
  have h1 := le_leftLim hz hlt h.low
  have h2 := hup τ
  have h3 := h.val hz hup hr
  unfold jump at h2 ⊢
  linarith

theorem Dips.after {z : ℝ≥0 → ℝ} {τ : ℝ≥0} {v : ℝ} (h : Dips z τ v) (hv : v ≤ z τ) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ t, τ < t ∧ t < τ + δ ∧ z t < v := by
  obtain ⟨t, h1, h2, h3⟩ := h δ hδ
  refine ⟨t, h1.lt_of_ne ?_, h2, h3⟩
  rintro rfl
  exact absurd h3 (not_lt.2 hv)

/-- Two paths which agree up to `S` have the same passages before `S`. -/
theorem IsPass.congr {z z' : ℝ≥0 → ℝ} {r τ S : ℝ≥0} {v : ℝ} (h : IsPass z r v τ) (he : ∀ t < S, z' t = z t) (hS : τ < S) : IsPass z' r v τ := by
  refine ⟨h.le, fun t h1 h2 => by rw [he t (h2.trans hS)]; exact h.low t h1 h2, fun δ hδ => ?_⟩
  obtain ⟨t, h1, h2, h3⟩ := h.dips (min δ (S - τ)) (lt_min hδ (tsub_pos_of_lt hS))
  have h4 : t < S := h2.trans_le (by
    calc τ + min δ (S - τ) ≤ τ + (S - τ) := by gcongr; exact min_le_right _ _
      _ = S := add_tsub_cancel_of_le hS.le)
  exact ⟨t, h1, h2.trans_le (by gcongr; exact min_le_left _ _), by rwa [he t h4]⟩

/-! ## Evaluation at a random time -/

/-- The value at `t`, read on the dyadic times after `t`. -/
def ev (z : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := limUnder atTop fun m : ℕ => z ((⌈t * 2 ^ m⌉₊ : ℝ≥0) / 2 ^ m)

theorem measurable_ev : Measurable fun p : (ℝ≥0 → ℝ) × ℝ≥0 => ev p.1 p.2 := by
  refine (StronglyMeasurable.limUnder fun m : ℕ => Measurable.stronglyMeasurable ?_).measurable
  have h : Measurable fun p : ℕ × (ℝ≥0 → ℝ) => p.2 ((p.1 : ℝ≥0) / 2 ^ m) :=
    measurable_from_prod_countable_right fun k => measurable_pi_apply ((k : ℝ≥0) / 2 ^ m)
  exact h.comp (((measurable_snd.mul_const _).nat_ceil).prodMk measurable_fst)

theorem tendsto_dyad (t : ℝ≥0) : Tendsto (fun m : ℕ => (⌈t * 2 ^ m⌉₊ : ℝ≥0) / 2 ^ m) atTop (𝓝[≥] t) := by
  have h1 : ∀ m : ℕ, t ≤ (⌈t * 2 ^ m⌉₊ : ℝ≥0) / 2 ^ m := fun m => by
    rw [le_div_iff₀ (by positivity)]; exact Nat.le_ceil _
  have h2 : ∀ m : ℕ, (⌈t * 2 ^ m⌉₊ : ℝ≥0) / 2 ^ m ≤ t + (1 / 2) ^ m := fun m => by
    rw [div_le_iff₀ (by positivity), add_mul, ← mul_pow]
    simpa using (Nat.ceil_lt_add_one (zero_le (a := t * 2 ^ m))).le
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ h1 h2, .of_forall h1⟩
  have h3 : Tendsto (fun m : ℕ => t + (1 / 2 : ℝ≥0) ^ m) atTop (𝓝 (t + 0)) :=
    tendsto_const_nhds.add (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
      rw [← NNReal.coe_lt_coe]; norm_num))
  rwa [add_zero] at h3

theorem ev_eq {z : ℝ≥0 → ℝ} {t : ℝ≥0} (h : ContinuousWithinAt z (Ici t) t) : ev z t = z t :=
  (h.tendsto.comp (tendsto_dyad t)).limUnder_eq

theorem cad_right {z : ℝ≥0 → ℝ} (hz : IsCadlag z) (t : ℝ≥0) : ContinuousWithinAt z (Ici t) t := continuousWithinAt_Ioi_iff_Ici.1 (hz.1 t)

theorem ev_cad {z : ℝ≥0 → ℝ} (hz : IsCadlag z) (t : ℝ≥0) : ev z t = z t := ev_eq (cad_right hz t)

/-! ## The passage of the line as a Borel function -/

/-- The dyadic times. -/
def dy (k : ℕ × ℕ) : ℝ≥0 := (k.1 : ℝ≥0) / 2 ^ k.2

/-- `lineTime`, read on the dyadic times. -/
def LT (z : ℝ≥0 → ℝ) (y : ℝ) : ℝ≥0 := (⨅ k : ℕ × ℕ, if z (dy k) < -y then (dy k : ℝ≥0∞) else ⊤).toNNReal

theorem measurable_LT : Measurable fun p : (ℝ≥0 → ℝ) × ℝ => LT p.1 p.2 := by
  refine ENNReal.measurable_toNNReal.comp (Measurable.iInf fun k => Measurable.ite ?_ measurable_const measurable_const)
  exact measurableSet_lt ((measurable_pi_apply _).comp measurable_fst) measurable_snd.neg

theorem LT_eq {z : ℝ≥0 → ℝ} (hz : IsCadlag z) (y : ℝ) : LT z y = lineTime z y := by
  have key : ∀ t, z t < -y → ∀ δ : ℝ≥0, 0 < δ → ∃ k, z (dy k) < -y ∧ dy k < t + δ := fun t ht δ hδ => by
    have h1 := (cad_right hz t).tendsto.comp (tendsto_dyad t)
    have h2 := (tendsto_nhdsWithin_iff.1 (tendsto_dyad t)).1
    obtain ⟨m, h3, h4⟩ := ((h1.eventually (gt_mem_nhds ht)).and (h2.eventually (gt_mem_nhds (lt_add_of_pos_right t hδ)))).exists
    exact ⟨(_, m), h3, h4⟩
  unfold LT
  by_cases hne : ∃ t, z t < -y
  · have hp : IsPass z 0 (-y) (lineTime z y) := by
      rw [lineTime_eq]; exact isPass (by obtain ⟨t, ht⟩ := hne; exact ⟨t, zero_le, ht⟩)
    have : (⨅ k : ℕ × ℕ, if z (dy k) < -y then (dy k : ℝ≥0∞) else ⊤) = (lineTime z y : ℝ≥0∞) := by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) (le_iInf fun k => ?_)
      · obtain ⟨t, -, h2, h3⟩ := hp.dips (δ / 2) (half_pos hδ)
        obtain ⟨k, h4, h5⟩ := key t h3 (δ / 2) (half_pos hδ)
        refine (iInf_le _ k).trans ?_
        rw [ite_eq_left h4]
        have h6 : dy k ≤ lineTime z y + δ := by
          calc dy k ≤ t + δ / 2 := h5.le
            _ ≤ lineTime z y + δ / 2 + δ / 2 := by gcongr
            _ = lineTime z y + δ := by rw [add_assoc, add_halves]
        exact_mod_cast h6
      · split_ifs with h
        · refine ENNReal.coe_le_coe.2 (not_lt.1 fun hlt => ?_)
          exact absurd h (not_lt.2 (hp.low _ zero_le hlt))
        · exact le_top
    rw [this, ENNReal.toNNReal_coe]
  · push Not at hne
    have h1 : ∀ k, ¬ z (dy k) < -y := fun k => not_lt.2 (hne _)
    have h2 : {t | z t < -y} = ∅ := eq_empty_of_forall_notMem fun t ht => absurd ht (not_lt.2 (hne t))
    simp [h1, lineTime, h2]

end MoT.S33M2
