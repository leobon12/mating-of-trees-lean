import MoT.S33P3CB

/-!
# Piece 33.P3c, part C: the reversed segment read forwards (deterministic)

`W = Wp p x` is minus the process of the circle disks. By `bck_limit` the reversed process is `X'_t = -N - W_{(S-t)-}`, `S = τ_N`, `t < S`; so the
passages of `X'`, which 33.M3 gives, are statements on `W` (`rev`). `Rev` collects what the shape of one side needs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3C

open MoT.Lev MoT.S33J1
open MoT.Pf.S27_F1 (Phi)

variable {x : ℝ≥0 → ℝ} {p : ℝ} {N : ℕ}

/-- The left limits of a right continuous function with left limits converge from the right to the value. -/
theorem right_left {W : ℝ≥0 → ℝ} (hW : IsCadlag W) (c : ℝ≥0) : Tendsto (Function.leftLim W) (𝓝[>] c) (𝓝 (W c)) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_
  have h1 : ∀ᶠ t in 𝓝[>] c, W t ∈ Metric.closedBall (W c) ε := (hW.isRightContinuous c).eventually (Metric.closedBall_mem_nhds _ hε)
  obtain ⟨b, hb, hb'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h1
  filter_upwards [Ioo_mem_nhdsGT hb] with s hs
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨c, hs.1⟩
  refine Metric.isClosed_closedBall.mem_of_tendsto (hW.tendsto_nhdsLT_leftLim s) ?_
  filter_upwards [Ioo_mem_nhdsLT hs.1] with t ht using hb' ⟨ht.1, ht.2.trans hs.2⟩

/-- **A first passage of the reversed process is a last passage of `W`.** -/
theorem rev {W X' : ℝ≥0 → ℝ} (hW : IsCadlag W) {S r w₀ : ℝ≥0} {m k C : ℝ} (hX : ∀ t < S, X' t = C - Function.leftLim W (S - t)) (hk : k = C - m)
    (h0 : w₀ < S) (hE : sInf {t | r ≤ t ∧ X' t < m} = S - w₀) :
    (∀ w, w₀ < w → w < S - r → W w ≤ k) ∧ ∀ w₁ < w₀, ∃ w, w₁ < w ∧ w < w₀ ∧ k < W w := by
  have hpos : 0 < S - w₀ := tsub_pos_of_lt h0
  constructor
  · intro w hw hwr
    by_contra hc
    rw [not_le] at hc
    obtain ⟨w', h1, h2⟩ := (((right_left hW w).eventually_const_lt hc).and (Ioo_mem_nhdsGT hwr)).exists
    have h3 : w' < S := h2.2.trans_le tsub_le_self
    have h4 : S - w' < S - w₀ := tsub_lt_tsub_left_of_le h3.le (hw.trans h2.1)
    have h5 : S - w' < sInf {t | r ≤ t ∧ X' t < m} := hE ▸ h4
    refine notMem_of_lt_csInf h5 (OrderBot.bddBelow _) (show r ≤ S - w' ∧ X' (S - w') < m from ⟨(lt_tsub_comm.1 h2.2).le, ?_⟩)
    rw [hX _ (h4.trans_le tsub_le_self), tsub_tsub_cancel_of_le h3.le]
    linarith
  · intro w₁ h1
    have hne : {t | r ≤ t ∧ X' t < m}.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.1 h, NNReal.sInf_empty] at hE
      exact hpos.ne hE
    have h2 : sInf {t | r ≤ t ∧ X' t < m} < S - w₁ := hE ▸ tsub_lt_tsub_left_of_le h0.le h1
    obtain ⟨t, ht, ht'⟩ := exists_lt_of_csInf_lt hne h2
    have h3 : S - w₀ ≤ t := hE ▸ csInf_le (OrderBot.bddBelow _) ht
    have h4 : t < S := ht'.trans_le tsub_le_self
    have h5 : w₁ < S - t := lt_tsub_comm.1 ht'
    have h6 : k < Function.leftLim W (S - t) := by have := ht.2; rw [hX t h4] at this; linarith
    have : (𝓝[<] (S - t)).NeBot := nhdsLT_neBot_of_exists_lt ⟨w₁, h5⟩
    obtain ⟨w, h7, h8⟩ := (((hW.tendsto_nhdsLT_leftLim _).eventually_const_lt h6).and (Ioo_mem_nhdsLT h5)).exists
    exact ⟨w, h8.1, h8.2.trans_le (tsub_le_iff_tsub_le.1 h3), h7⟩

/-- What the clauses 3 and 4 of 33.M3 say of the segment `[0,N]`; `X'` is the process of the backward record. -/
structure Mirror (x X' : ℝ≥0 → ℝ) (N : ℕ) : Prop where
  circle : ∀ v ∈ jumps x, cl x v < lineTime x N →
    (∀ᵐ h' ∂volume.restrict (Ioo 0 (jump x v)), circleTime X' (lineTime x N - cl x v) (jump x v - h') = lineTime x N - circleTime x v h') ∧
      circleTime X' (lineTime x N - cl x v) 0 = lineTime x N - v
  line : ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) N), lineTime X' (N - y) = lineTime x N - lineTime x y

/-- **What is known of `W` on one sample.** -/
structure Rev (p : ℝ) (x : ℝ≥0 → ℝ) : Prop extends Sums p x where
  line_pass : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), (∀ w, lineTime x y < w → Wp p x w ≤ -y) ∧
    ∀ w₁ < lineTime x y, ∃ w, w₁ < w ∧ w < lineTime x y ∧ -y < Wp p x w
  circ_pass : ∀ v ∈ jumps x, ∀ᵐ h ∂volume.restrict (Ioo 0 (jump x v)),
    (∀ w, circleTime x v h < w → w < cl x v → Wp p x w ≤ Wp p x (cl x v) - (jump x v - h)) ∧
      ∀ w₁ < circleTime x v h, ∃ w, w₁ < w ∧ w < circleTime x v h ∧ Wp p x (cl x v) - (jump x v - h) < Wp p x w
  circ_min : ∀ v ∈ jumps x, Wp p x (cl x v) ≤ Wp p x v

section
variable {X' : ℝ≥0 → ℝ}

theorem Sums.back_eq (H : Sums p x) (hX' : ∀ t, X' t = Phi 1 p (bck x N) t) :
    ∀ t < lineTime x N, X' t = -N - Function.leftLim (Wp p x) (lineTime x N - t) := fun t ht => by rw [hX', H.bck_limit ht]

theorem Sums.left_back (H : Sums p x) (hX' : ∀ t, X' t = Phi 1 p (bck x N) t) {c : ℝ≥0} (hc : c < lineTime x N) :
    Function.leftLim X' (lineTime x N - c) = -N - Wp p x c := by
  set S := lineTime x N
  have hr : 0 < S - c := tsub_pos_of_lt hc
  have : (𝓝[<] (S - c)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hr⟩
  refine leftLim_eq_of_tendsto ?_
  have h1 : Tendsto (fun t : ℝ≥0 => S - t) (𝓝[<] (S - c)) (𝓝[>] c) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 : Continuous fun t : ℝ≥0 => S - t := by fun_prop
      have h3 := h2.tendsto (S - c)
      rw [tsub_tsub_cancel_of_le hc.le] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact lt_tsub_comm.1 (mem_Iio.1 ht)
  refine (((right_left H.wp_cadlag c).comp h1).const_sub (-(N : ℝ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (H.back_eq hX' t (lt_of_lt_of_le ht tsub_le_self)).symm

end

/-- **From 33.M3 to the statements on `W`.** -/
theorem Sums.rev (H : Sums p x) (X' : ℕ → ℝ≥0 → ℝ) (hX' : ∀ N t, X' N t = Phi 1 p (bck x N) t) (hM : ∀ N : ℕ, 0 < N → Mirror x (X' N) N) :
    Rev p x := by
  have hx := H.good
  have hW := H.wp_cadlag
  refine { H with line_pass := ?_, circ_pass := ?_, circ_min := ?_ }
  · have h1 : ∀ N : ℕ, ∀ᵐ y : ℝ, 0 < N → y ∈ Ioo (0 : ℝ) N → lineTime (X' N) (N - y) = lineTime x N - lineTime x y := fun N => by
      rcases Nat.eq_zero_or_pos N with h | h
      · exact Eventually.of_forall fun y h' => absurd h h'.ne'
      · filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (hM N h).line] with y hy _ using hy
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [ae_all_iff.2 h1] with y hy hy0
    have hy0' : (0 : ℝ) < y := hy0
    have key : ∀ N : ℕ, 0 < N → lineTime x y < lineTime x N →
        (∀ w, lineTime x y < w → w < lineTime x N → Wp p x w ≤ -y) ∧ ∀ w₁ < lineTime x y, ∃ w, w₁ < w ∧ w < lineTime x y ∧ -y < Wp p x w := by
      intro N hN h2
      have hyN : y < N := by
        by_contra h
        exact absurd h2 (not_lt.2 ((line_le_iff hx (Nat.cast_nonneg N) hy0'.le).2 (not_lt.1 h)))
      have h3 := MoT.S33P3C.rev (r := 0) (m := -(N - y)) (k := -y) hW (H.back_eq (hX' N)) (by ring) h2 (by
        rw [← hy N hN ⟨hy0', hyN⟩, lineTime]; congr 1; ext t; simp)
      rwa [tsub_zero] at h3
    obtain ⟨N, hN, h2⟩ := exists_nat_lt hx (lineTime x y)
    refine ⟨fun w hw => ?_, (key N hN h2).2⟩
    obtain ⟨M, hM, h3⟩ := exists_nat_lt hx w
    exact (key M hM (hw.trans h3)).1 w hw h3
  · intro v hv
    obtain ⟨N, hN, h2⟩ := exists_nat_lt hx (cl x v)
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 ((hM N hN).circle v hv h2).1] with h hh hmem
    have h3 := circle_between hx hv ⟨hmem.1.le, hmem.2.le⟩
    have h4 := MoT.S33P3C.rev (r := lineTime x N - cl x v) (m := -N - Wp p x (cl x v) + (jump x v - h)) (k := Wp p x (cl x v) - (jump x v - h)) hW
      (H.back_eq (hX' N)) (by ring) (h3.2.trans_lt h2) (by rw [← hh hmem, circleTime, H.left_back (hX' N) h2])
    rwa [tsub_tsub_cancel_of_le h2.le] at h4
  · intro v hv
    obtain ⟨N, hN, h2⟩ := exists_nat_lt hx (cl x v)
    have h3 := (cl_pass hx hv).1
    have h4 := (MoT.S33P3C.rev (r := lineTime x N - cl x v) (m := -N - Wp p x (cl x v) + 0) (k := Wp p x (cl x v)) hW
      (H.back_eq (hX' N)) (by ring) (h3.trans h2) (by rw [← ((hM N hN).circle v hv h2).2, circleTime, H.left_back (hX' N) h2])).2
    have h5 : Wp p x (cl x v) ≤ Function.leftLim (Wp p x) v := by
      by_contra hc
      rw [not_le] at hc
      have : (𝓝[<] v).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, jump_pos hv⟩
      obtain ⟨b, hb, hb'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (jump_pos hv)).1 ((hW.tendsto_nhdsLT_leftLim v).eventually_lt_const hc)
      obtain ⟨w, k1, k2, k3⟩ := h4 b hb
      exact lt_asymm k3 (hb' ⟨k1, k2⟩)
    exact h5.trans (sub_nonneg.1 (H.jump_nonneg v))

/-- Every passed position of the line is a lower bound for `-W`. -/
theorem Rev.low (R : Rev p x) {y : ℝ} (hy : 0 ≤ y) {u : ℝ≥0} (h : lineTime x y ≤ u) : Wp p x u ≤ -y := by
  have hx := R.good
  have hae := (ae_restrict_iff' measurableSet_Ioi).1 R.line_pass
  have key : ∀ y₁ y₂ : ℝ, 0 ≤ y₁ → y₁ < y₂ → (∀ y' ∈ Ioo y₁ y₂, lineTime x y' < u) → ∃ y' ∈ Ioo y₁ y₂, Wp p x u ≤ -y' := by
    intro y₁ y₂ h1 h2 h3
    by_contra hc
    push Not at hc
    have h4 : volume (Ioo y₁ y₂) = 0 := by
      refine measure_mono_null (fun y' hy' => ?_) (ae_iff.1 hae)
      exact fun h5 => absurd ((h5 (h1.trans_lt hy'.1)).1 u (h3 y' hy')) (not_le.2 (hc y' hy'))
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h4
    linarith
  rcases hy.lt_or_eq with h0 | h0
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨y', h1, h2⟩ := key (max 0 (y - ε)) y (le_max_left _ _) (max_lt h0 (by linarith)) fun y' hy' =>
      (line_strict hx ((le_max_left _ _).trans hy'.1.le) hy'.2).trans_le h
    linarith [(le_max_right (0 : ℝ) (y - ε)).trans_lt h1.1]
  · subst h0
    rw [R.zero] at h
    rcases h.lt_or_eq with h | h
    · have hne : {t | x t < -(0 : ℝ)}.Nonempty := by
        by_contra hc
        refine hx.unbdd ⟨-0, ?_⟩
        rintro _ ⟨t, rfl⟩
        exact not_lt.1 fun h' => hc ⟨t, h'⟩
      have h0' : sInf {t | x t < -(0 : ℝ)} < u := by rw [show sInf {t | x t < -(0 : ℝ)} = 0 from R.zero]; exact h
      obtain ⟨t, ht, htu⟩ := exists_lt_of_csInf_lt hne h0'
      have ht' : x t < -0 := ht
      obtain ⟨y', h1, h2⟩ := key 0 (-x t) le_rfl (by linarith) fun y' hy' =>
        lt_of_le_of_lt (csInf_le (OrderBot.bddBelow _) (show x t < -y' by linarith [hy'.2])) htu
      linarith [h1.1]
    · rw [← h, ← (R.zero : lineTime x 0 = 0), R.wp_line le_rfl]

end MoT.S33P3C
