import MoT.S02CLI

/-!
# 2.coneLim, part J: the inverse limit

`exists_start`: a probability law on runs which start at the vertex, live, and are distributed as `nuS θ (ag n)` from age `ag n` on, for all `n`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev InteractingSLE
open scoped NNReal ENNReal Real

namespace MoT.S02CL

open MoT.S24N5A MoT.S02C10B MoT.Sec2C8b MoT.Pf.S02_C2i MoT.Pf.S02_C8bc

variable {θ : ℝ}

/-- The consistent sequences. -/
def Cons : Set (ℕ → Run) := {ω | ∀ n, shiftRun (ag n - ag (n + 1)) (ω (n + 1)) = ω n}

lemma farD_shift {ε : ℝ} {η : ℝ≥0∞} {a c d : ℝ≥0} {q : Run} (h : shiftRun d q ∈ farD θ ε η a c) : q ∈ farD θ ε η (d + a) (d + c) := by
  obtain ⟨h1, ⟨u, hu, h2⟩, h3⟩ := h
  rw [shiftRun_snd] at h1
  have h4 : d + c < q.2 := lt_tsub_iff_left.1 h1
  have h5 : d < q.2 := (le_add_right le_rfl).trans_lt h4
  rw [shiftRun_fst h5] at h2 h3
  exact ⟨h4, ⟨d + u, add_le_add le_rfl hu, h2⟩, h3⟩

/-- The consistent sequences for which some late piece is far before age `ag j`. -/
def bad (θ ε : ℝ) (η : ℝ≥0∞) (k j i : ℕ) : Set (ℕ → Run) :=
  Cons ∩ {ω | ω (j + 1 + i) ∈ farD θ ε η (ag j - ag (j + 1 + i)) (ag k - ag (j + 1 + i))}

lemma bad_mono (θ ε : ℝ) (η : ℝ≥0∞) {k j : ℕ} (hkj : k < j) : Monotone (bad θ ε η k j) := by
  refine monotone_nat_of_le_succ fun i ω hω => ⟨hω.1, ?_⟩
  have h1 := hω.2
  have a0 : ag (j + 1 + i + 1) ≤ ag (j + 1 + i) := ag_le (Nat.le_succ _)
  have a1 : ag (j + 1 + i) ≤ ag j := ag_le (by omega)
  have a2 : ag (j + 1 + i) ≤ ag k := ag_le (by omega)
  have e : ∀ {x y z : ℝ≥0}, x ≤ y → y ≤ z → y - x + (z - y) = z - x := fun h1 h2 => by rw [add_comm, tsub_add_tsub_cancel h2 h1]
  rw [mem_ofPred_eq, ← hω.1 (j + 1 + i)] at h1
  have h2 := farD_shift h1
  rw [e a0 a1, e a0 a2] at h2
  exact h2

variable {ν : Measure (ℕ → Run)}

lemma bad_null (hθ : θ ∈ Ioo 0 π) (hν : ∀ n, ν.map (fun ω => ω n) = nuS θ (ag n)) {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : η ≠ 0)
    (hη' : η ≠ ⊤) (k : ℕ) : ν (⋂ j, ⋂ _ : k < j, ⋃ i, bad θ ε η k j i) = 0 := by
  have h1 : ∀ j, k < j → ν (⋂ j, ⋂ _ : k < j, ⋃ i, bad θ ε η k j i) ≤ bd θ ε η j := fun j hj => by
    refine (measure_mono (iInter₂_subset j hj)).trans ?_
    rw [(bad_mono θ ε η hj).measure_iUnion]
    refine iSup_le fun i => (measure_mono inter_subset_right).trans ?_
    refine le_trans (le_of_eq ?_) (nuS_farD hθ hε hη hη' hj (show j < j + 1 + i by omega))
    have mE : Measurable fun ω : ℕ → Run => ω (j + 1 + i) := measurable_pi_apply _
    rw [← hν, Measure.map_apply mE (measurableSet_farD _ _ _ _ _)]
    rfl
  exact le_antisymm (ge_of_tendsto (tendsto_bd hθ hε hη) ((eventually_gt_atTop k).mono h1)) zero_le

/-- The levels `1/(l+1)`. -/
def lev (l : ℕ) : ℝ≥0∞ := ((l + 1 : ℕ) : ℝ≥0∞)⁻¹

lemma lev_pos (l : ℕ) : lev l ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)

lemma lev_ne_top (l : ℕ) : lev l ≠ ⊤ := ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 l.succ_ne_zero)

lemma exists_lev {x : ℝ≥0∞} (hx : x ≠ 0) : ∃ l, lev l ≤ x := by
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hx
  exact ⟨n, (ENNReal.inv_le_inv.2 (Nat.cast_le.2 n.le_succ)).trans hn.le⟩

/-- Consistent sequences which are not bad stay near the vertex at small ages. -/
lemma near_of_not_bad (hθ : θ ∈ Ioo 0 π) {ω : ℕ → Run} (hC : ω ∈ Cons) (hin : ∀ n, 0 < (ω n).2 → (ω n).1 0 ∈ Lev.sector θ)
    (hA : ∃ n, 0 < (ω n).2) (hb : ∀ k l i : ℕ, ω ∉ ⋂ j, ⋂ _ : k < j, ⋃ m, bad θ (1 / ((i : ℝ) + 1)) (lev l) k j m) (ε : ℝ) (hε : 0 < ε) :
    ∃ j, ∀ m ≥ j, 0 < (ω m).2 → ∀ u ≤ ag j - ag m, ‖(ω m).1 u‖ ≤ ε := by
  obtain ⟨k, hk⟩ := hA
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt hε
  obtain ⟨l, hl⟩ := exists_lev (ENNReal.ofReal_pos.2 (Pf.S02_C3.harm_pos hθ (hin k hk))).ne'
  have h := hb k l i
  simp only [mem_iInter, mem_iUnion, not_forall, not_exists] at h
  obtain ⟨j, hj, h⟩ := h
  refine ⟨j + 1, fun m hm _ u hu => ?_⟩
  by_contra hc
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 : shiftRun (ag k - ag (j + 1 + n)) (ω (j + 1 + n)) = ω k := consist hC (by omega)
  have h2 : ag k - ag (j + 1 + n) < (ω (j + 1 + n)).2 := by
    rw [← h1, shiftRun_snd] at hk
    exact tsub_pos_iff_lt.1 hk
  refine h n ⟨hC, h2, ⟨u, hu.trans (tsub_le_tsub_right (ag_le j.le_succ) _), hi.trans (not_le.1 hc)⟩, ?_⟩
  have h3 := shiftRun_fst h2 0
  rw [h1, add_zero] at h3
  rw [← h3]
  exact hl

/-- **The law of the runs from the vertex**, with end distance in `(1,2)`. -/
theorem exists_start (hθ : θ ∈ Ioo 0 π) : ∃ μ : Measure Run, IsProbabilityMeasure μ ∧ (∀ n, μ.map (shiftRun (ag n)) = nuS θ (ag n)) ∧
    ∀ᵐ q ∂μ, q ∈ Start := by
  have hp : ∀ n, IsProbabilityMeasure (nuS θ (ag n)) := fun n => prob_nuS hθ (ag_pos n)
  obtain ⟨ν, hνp, hν, hC⟩ := InteractingSLE.Kolmogorov.exists_map_eval_eq_of_inverseSystem (Y := fun _ => Run)
    (fun n => shiftRun (ag n - ag (n + 1))) (fun n => measurable_shiftRun _) (fun n => nuS θ (ag n)) fun n => by
      have h := nuS_shift hθ (ag_pos (n + 1)) (tsub_pos_of_lt (ag_anti n.lt_succ_self))
      rwa [add_tsub_cancel_of_le (ag_le n.le_succ)] at h
  have mE : ∀ n, Measurable fun ω : ℕ → Run => ω n := fun n => measurable_pi_apply n
  have hin : ∀ᵐ ω ∂ν, ∀ n, 0 < (ω n).2 → (ω n).1 0 ∈ Lev.sector θ := ae_all_iff.2 fun n =>
    ae_of_ae_map (f := fun ω : ℕ → Run => ω n) (mE n).aemeasurable (by rw [hν n]; exact nuS_inside hθ _)
  have hA : ∀ᵐ ω ∂ν, ∃ n, 0 < (ω n).2 := by
    have m : MeasurableSet {ω : ℕ → Run | ∃ n, 0 < (ω n).2} := by
      have e : {ω : ℕ → Run | ∃ n, 0 < (ω n).2} = ⋃ n, (fun ω : ℕ → Run => ω n) ⁻¹' {q | 0 < q.2} := by ext ω; simp
      rw [e]
      exact MeasurableSet.iUnion fun n => mE n (measurableSet_long 0)
    refine (mem_ae_iff_prob_eq_one m).2 (le_antisymm prob_le_one ?_)
    refine le_of_tendsto' (tendsto_alive hθ) fun n => ?_
    rw [← hν n, Measure.map_apply (mE n) (measurableSet_long 0)]
    exact measure_mono fun ω h => ⟨n, h⟩
  have hB : ∀ᵐ ω ∂ν, ∀ k l i : ℕ, ω ∉ ⋂ j, ⋂ _ : k < j, ⋃ m, bad θ (1 / ((i : ℝ) + 1)) (lev l) k j m :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun l => ae_all_iff.2 fun i =>
      measure_eq_zero_iff_ae_notMem.1 (bad_null hθ hν (by positivity) (lev_pos l) (lev_ne_top l) k)
  have hG : ∀ᵐ ω ∂ν, ω ∈ pieces '' Start := by
    filter_upwards [hC, hin, hA, hB] with ω h1 h2 h3 h4 using glue h1 h3 (near_of_not_bad hθ h1 h2 h3 h4)
  -- the inverse of the injective map `pieces`
  have : StandardBorelSpace Start := measurableSet_Start.standardBorel
  have he : MeasurableEmbedding fun q : Start => pieces q := Measurable.measurableEmbedding (measurable_pieces.comp measurable_subtype_coe)
    fun q q' h => Subtype.ext (pieces_inj q.2 q'.2 h)
  have hr : range (fun q : Start => pieces q) = pieces '' Start := by
    ext ω; simp [mem_image]
  have hmap : (ν.comap fun q : Start => pieces q).map (fun q : Start => pieces q) = ν := by
    rw [he.map_comap, hr]
    exact Measure.restrict_eq_self_of_ae_mem hG
  have h1 : ((ν.comap fun q : Start => pieces q).map Subtype.val).map pieces = ν := by
    rw [Measure.map_map measurable_pieces measurable_subtype_coe]; exact hmap
  refine ⟨(ν.comap fun q : Start => pieces q).map Subtype.val, ⟨?_⟩, fun n => ?_, ?_⟩
  · have h2 := congrArg (fun μ : Measure (ℕ → Run) => μ univ) h1
    simp only [Measure.map_apply measurable_pieces MeasurableSet.univ, preimage_univ, measure_univ] at h2
    exact h2
  · rw [← hν n, ← h1, Measure.map_map (mE n) measurable_pieces, h1]
    rfl
  · exact (ae_map_iff measurable_subtype_coe.aemeasurable measurableSet_Start).2 (ae_of_all _ fun q => q.2)

end MoT.S02CL
