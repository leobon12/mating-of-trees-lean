import MoT.S02CLA

/-!
# 2.coneLim, part H: a run from its pieces

The ages `ag n = 2^{-n}`. `glue`: a consistent sequence of runs `ω n` (the run seen from age `ag n` on), alive for large `n` and near the vertex
at small ages, comes from one run which starts at the vertex. `pieces_inj`: this run is unique.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev InteractingSLE
open scoped NNReal ENNReal Real

namespace MoT.S02CL

open MoT.S24N5A MoT.S02C10B MoT.Sec2C8b MoT.Pf.S02_C2i MoT.Pf.S02_C8bc

/-- The ages `2^{-n}`. -/
def ag (n : ℕ) : ℝ≥0 := (1 / 2) ^ n

lemma ag_pos (n : ℕ) : 0 < ag n := by unfold ag; positivity

lemma ag_anti : StrictAnti ag := pow_right_strictAnti₀ (by norm_num) (by rw [one_div]; exact NNReal.inv_lt_one_iff two_ne_zero |>.2 one_lt_two)

lemma ag_le {n m : ℕ} (h : n ≤ m) : ag m ≤ ag n := ag_anti.antitone h

lemma ag_le_one (n : ℕ) : ag n ≤ 1 := (ag_le (Nat.zero_le n)).trans_eq (pow_zero _)

lemma tendsto_ag : Tendsto ag atTop (𝓝 0) :=
  NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by rw [one_div]; exact NNReal.inv_lt_one_iff two_ne_zero |>.2 one_lt_two)

lemma exists_ag {u : ℝ≥0} (hu : 0 < u) (n : ℕ) : ∃ m ≥ n, ag m < u :=
  ((eventually_ge_atTop n).and (tendsto_ag.eventually (gt_mem_nhds hu))).exists

lemma shiftRun_of_lt {a : ℝ≥0} {q : Run} (h : a < q.2) : shiftRun a q = (toC fun s => q.1 (a + s), q.2 - a) := ite_eq_left h

lemma shiftRun_of_le {a : ℝ≥0} {q : Run} (h : q.2 ≤ a) : shiftRun a q = dead := ite_eq_right (not_lt.2 h)

lemma shiftRun_fst {a : ℝ≥0} {q : Run} (h : a < q.2) (s : ℝ≥0) : (shiftRun a q).1 s = q.1 (a + s) := by
  rw [shiftRun_of_lt h]; exact shift_apply _ _ _

lemma shiftRun_snd (a : ℝ≥0) (q : Run) : (shiftRun a q).2 = q.2 - a := by
  rcases lt_or_ge a q.2 with h | h
  · rw [shiftRun_of_lt h]
  · rw [shiftRun_of_le h, tsub_eq_zero_of_le h]; rfl

lemma run_ext {q q' : Run} (h1 : ∀ s, q.1 s = q'.1 s) (h2 : q.2 = q'.2) : q = q' := Prod.ext (ContinuousMap.ext h1) h2

lemma shiftRun_add (a b : ℝ≥0) (q : Run) : shiftRun a (shiftRun b q) = shiftRun (b + a) q := by
  rcases lt_or_ge (b + a) q.2 with h | h
  · have hb : b < q.2 := (le_add_right le_rfl).trans_lt h
    have ha : a < (shiftRun b q).2 := by rw [shiftRun_snd]; exact lt_tsub_iff_left.2 h
    refine run_ext (fun s => ?_) ?_
    · rw [shiftRun_fst ha, shiftRun_fst hb, shiftRun_fst h, add_assoc]
    · rw [shiftRun_snd, shiftRun_snd, shiftRun_snd, tsub_tsub]
  · rw [shiftRun_of_le h, shiftRun_of_le]
    rw [shiftRun_snd]
    exact tsub_le_iff_left.2 h

/-- The pieces of a run. -/
def pieces (q : Run) : ℕ → Run := fun n => shiftRun (ag n) q

lemma measurable_pieces : Measurable pieces := measurable_pi_iff.2 fun n => measurable_shiftRun (ag n)

/-- The runs which start at the vertex and have a positive lifetime. -/
def Start : Set Run := {q | q.1 0 = 0 ∧ 0 < q.2}

lemma measurableSet_Start : MeasurableSet Start :=
  (measurableSet_eq_fun ((measurable_evalC 0).comp measurable_fst) measurable_const).inter (measurableSet_long 0)

lemma pieces_inj : InjOn pieces Start := by
  intro q hq q' hq' h
  have hn : ∀ n, shiftRun (ag n) q = shiftRun (ag n) q' := fun n => congrFun h n
  obtain ⟨m, -, hm⟩ := exists_ag hq.2 0
  have hs : ∀ n, q.2 - ag n = q'.2 - ag n := fun n => by rw [← shiftRun_snd, ← shiftRun_snd, hn n]
  have hlt : ∀ n, ag n < q.2 → ag n < q'.2 := fun n h1 => tsub_pos_iff_lt.1 (hs n ▸ tsub_pos_of_lt h1)
  refine run_ext (fun u => ?_) ?_
  · rcases eq_or_ne u 0 with rfl | hu
    · rw [hq.1, hq'.1]
    · obtain ⟨n, -, h1⟩ := exists_ag (lt_min (pos_iff_ne_zero.2 hu) hq.2) 0
      have h2 := h1.trans_le (min_le_right _ _)
      have h3 := congrArg (fun p : Run => p.1 (u - ag n)) (hn n)
      simp only [shiftRun_fst h2, shiftRun_fst (hlt n h2), add_tsub_cancel_of_le (h1.trans_le (min_le_left _ _)).le] at h3
      exact h3
  · have := hs m
    rw [← tsub_add_cancel_of_le hm.le, this, tsub_add_cancel_of_le (hlt m hm).le]

/-- Consistency for all pairs of ages. -/
lemma consist {ω : ℕ → Run} (hC : ∀ n, shiftRun (ag n - ag (n + 1)) (ω (n + 1)) = ω n) {n m : ℕ} (h : n ≤ m) :
    shiftRun (ag n - ag m) (ω m) = ω n := by
  have hC' : ∀ n k, shiftRun (ag n - ag (n + k)) (ω (n + k)) = ω n := fun n k => by
    induction k with
    | zero =>
      rw [add_zero, tsub_self]
      rcases lt_or_ge 0 (ω n).2 with h | h
      · exact run_ext (fun s => by rw [shiftRun_fst h, zero_add]) (by rw [shiftRun_snd, tsub_zero])
      · rw [← hC n, shiftRun_add, add_zero]
    | succ k ih =>
      have e : ag (n + k) - ag (n + k + 1) + (ag n - ag (n + k)) = ag n - ag (n + (k + 1)) := by
        rw [add_comm, tsub_add_tsub_cancel (ag_le (n.le_add_right k)) (ag_le (n + k).le_succ)]
        rfl
      rw [← ih, ← hC (n + k), shiftRun_add, e]
      rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact hC' n k

/-- **Gluing.** -/
theorem glue {ω : ℕ → Run} (hC : ∀ n, shiftRun (ag n - ag (n + 1)) (ω (n + 1)) = ω n) (hA : ∃ n, 0 < (ω n).2)
    (hN : ∀ ε : ℝ, 0 < ε → ∃ j, ∀ m ≥ j, 0 < (ω m).2 → ∀ u ≤ ag j - ag m, ‖(ω m).1 u‖ ≤ ε) : ω ∈ pieces '' Start := by
  obtain ⟨n0, h0⟩ := hA
  have hCle : ∀ {n m}, n ≤ m → shiftRun (ag n - ag m) (ω m) = ω n := consist hC
  have al : ∀ {m}, n0 ≤ m → ag n0 - ag m < (ω m).2 := fun {m} h => by
    rw [← hCle h, shiftRun_snd] at h0
    exact tsub_pos_iff_lt.1 h0
  -- pieces of later ages agree
  have hv : ∀ {n m}, n0 ≤ n → n ≤ m → ∀ s, (ω n).1 s = (ω m).1 (ag n - ag m + s) := fun {n m} h1 h2 s => by
    have h3 : ag n - ag m < (ω m).2 := (tsub_le_tsub_right (ag_le h1) _).trans_lt (al (h1.trans h2))
    conv_lhs => rw [← hCle h2]
    rw [shiftRun_fst h3]
  choose mm hm1 hm2 using fun u : {u : ℝ≥0 // 0 < u} => exists_ag u.2 n0
  let Y : ℝ≥0 → ℂ := fun u => if h : 0 < u then (ω (mm ⟨u, h⟩)).1 (u - ag (mm ⟨u, h⟩)) else 0
  have Y0 : Y 0 = 0 := dite_eq_right (lt_irrefl _)
  have key : ∀ {n u}, n0 ≤ n → ag n ≤ u → Y u = (ω n).1 (u - ag n) := fun {n u} h1 h2 => by
    have hu : 0 < u := (ag_pos n).trans_le h2
    have e : Y u = (ω (mm ⟨u, hu⟩)).1 (u - ag (mm ⟨u, hu⟩)) := dite_eq_left hu
    have h3 : ag (mm ⟨u, hu⟩) ≤ u := (hm2 ⟨u, hu⟩).le
    have h4 := hm1 ⟨u, hu⟩
    rw [e]
    generalize mm ⟨u, hu⟩ = m at h3 h4
    rcases le_total n m with h | h
    · rw [hv h1 h, add_comm, tsub_add_tsub_cancel h2 (ag_le h)]
    · rw [hv h4 h, add_comm, tsub_add_tsub_cancel h3 (ag_le h)]
  have hY : Continuous Y := by
    rw [continuous_iff_continuousAt]
    intro u
    rcases eq_or_ne u 0 with rfl | hu
    · rw [ContinuousAt, Y0, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨j, hj⟩ := hN (ε / 2) (half_pos hε)
      filter_upwards [gt_mem_nhds (ag_pos j)] with v hvj
      rw [dist_zero_right]
      refine lt_of_le_of_lt ?_ (half_lt_self hε)
      rcases eq_or_ne v 0 with rfl | hv0
      · rw [Y0, norm_zero]; exact (half_pos hε).le
      · obtain ⟨m, hm, h1⟩ := exists_ag (pos_iff_ne_zero.2 hv0) (max j n0)
        have h2 := (le_max_right _ _).trans hm
        rw [key h2 h1.le]
        exact hj m ((le_max_left _ _).trans hm) (zero_le.trans_lt (al h2)) _ (tsub_le_tsub_right hvj.le _)
    · obtain ⟨m, hm, h1⟩ := exists_ag (pos_iff_ne_zero.2 hu) n0
      have h2 : ContinuousAt (fun v => (ω m).1 (v - ag m)) u := by fun_prop
      refine h2.congr ?_
      filter_upwards [lt_mem_nhds h1] with v hv1 using (key hm hv1.le).symm
  let q : Run := (⟨Y, hY⟩, (ω n0).2 + ag n0)
  have hq2 : q.2 = (ω n0).2 + ag n0 := rfl
  have hq1 : ∀ u, q.1 u = Y u := fun _ => rfl
  have big : ∀ {m}, n0 ≤ m → shiftRun (ag m) q = ω m := fun {m} h => by
    have h1 : ag m < q.2 := by rw [hq2]; exact (ag_le h).trans_lt (lt_add_of_pos_left _ h0)
    refine run_ext (fun s => ?_) ?_
    · rw [shiftRun_fst h1, hq1, key h (le_add_right le_rfl), add_tsub_cancel_left]
    · have h2 := congrArg Prod.snd (hCle h)
      rw [shiftRun_snd] at h2
      rw [shiftRun_snd, hq2, ← h2]
      have h3 := (al h).le
      have h4 := ag_le h
      rw [← NNReal.coe_inj, NNReal.coe_sub (by rw [h2, ← hq2]; exact h1.le), NNReal.coe_add, NNReal.coe_sub h3, NNReal.coe_sub h4]
      ring
  refine ⟨q, ⟨Y0, by rw [hq2]; exact add_pos_of_pos_of_nonneg h0 zero_le⟩, funext fun m => ?_⟩
  change shiftRun (ag m) q = ω m
  rcases le_total n0 m with h | h
  · exact big h
  · rw [← hCle h, ← big le_rfl, shiftRun_add, add_tsub_cancel_of_le (ag_le h)]

end MoT.S02CL
