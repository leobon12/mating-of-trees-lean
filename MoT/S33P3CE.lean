import MoT.S33P3CC
import MoT.S33P3CD

/-!
# Piece 33.P3c, part E: the shape of one side (deterministic)

The bead `i ∈ I` has the glued length `a_i`, the real length `d_i` and the glued interval `(A_i - a_i, A_i)`; it is closed at `τ_{A_i}`.
`Y_u = -W_u - ∑_{τ_{A_i} ≤ u} (a_i + d_i)`. As `-W_u` is at least the sum of the `a_i` of the closed beads (`Rev.low`), with equality at `u = τ_{A_i}`,
`Y_u ≥ -∑_{τ_{A_i} ≤ u} d_i` with equality at the closing times. This gives the minima and `-inf Y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3C

open MoT.Lev MoT.S33J1

/-- The beads of an exterior chain, by their lengths. -/
structure Beads (I : Set ℕ) (A a d : ℕ → ℝ) : Prop where
  a_pos : ∀ i ∈ I, 0 < a i
  d_pos : ∀ i ∈ I, 0 < d i
  inj : ∀ i ∈ I, ∀ j ∈ I, A i = A j → i = j
  sum : ∀ i ∈ I, HasSum ({j | j ∈ I ∧ A j ≤ A i}.indicator a) (A i)
  summable : ∀ y : ℝ, Summable ({j | j ∈ I ∧ A j ≤ y}.indicator d)

/-- The beads which are closed at the time `u`. -/
def closed (x : ℝ≥0 → ℝ) (I : Set ℕ) (A : ℕ → ℝ) (u : ℝ≥0) : Set ℕ := {i | i ∈ I ∧ lineTime x (A i) ≤ u}

/-- One sample: the process `Y` of the side. -/
structure Side1 (p : ℝ) (x : ℝ≥0 → ℝ) (I : Set ℕ) (A a d : ℕ → ℝ) (Y : ℝ≥0 → ℝ) : Prop where
  rev : Rev p x
  beads : Beads I A a d
  proc : ∀ u, Y u = -(Wp p x u + (wts (fun i : I => lineTime x (A i)) (fun i : I => a i + d i) (Iic u)).toReal)

variable {p : ℝ} {x : ℝ≥0 → ℝ} {I : Set ℕ} {A a d : ℕ → ℝ} {Y : ℝ≥0 → ℝ} {i j : ℕ} {u : ℝ≥0} {v : ℝ≥0}

/-! ## Sums over the closed beads -/

theorem ind_nonneg {f : ℕ → ℝ} (hf : ∀ i ∈ I, 0 < f i) {J : Set ℕ} (hJ : J ⊆ I) (j : ℕ) : 0 ≤ J.indicator f j :=
  indicator_nonneg (fun k hk => (hf k (hJ hk)).le) j

theorem ind_mono {f : ℕ → ℝ} (hf : ∀ i ∈ I, 0 < f i) {J K : Set ℕ} (hK : K ⊆ I) (h : J ⊆ K) (j : ℕ) : J.indicator f j ≤ K.indicator f j := by
  by_cases hj : j ∈ J
  · rw [indicator_of_mem hj, indicator_of_mem (h hj)]
  · rw [indicator_of_notMem hj]; exact ind_nonneg hf hK j

/-- One more bead. -/
theorem ind_add {f : ℕ → ℝ} (hf : ∀ i ∈ I, 0 < f i) {J K : Set ℕ} (hK : K ⊆ I) (h : J ⊆ K) (hi : i ∈ K) (hi' : i ∉ J) (j : ℕ) :
    J.indicator f j + (if j = i then f i else 0) ≤ K.indicator f j := by
  by_cases hj : j = i
  · subst hj
    rw [indicator_of_notMem hi', indicator_of_mem hi]; simp
  · rw [ite_eq_right hj, add_zero]; exact ind_mono hf hK h j

theorem Beads.a_le (B : Beads I A a d) (hi : i ∈ I) : a i ≤ A i := by
  have h := le_hasSum (B.sum i hi) i fun j _ => ind_nonneg B.a_pos (fun _ h => h.1) j
  rwa [indicator_of_mem (show i ∈ {j | j ∈ I ∧ A j ≤ A i} from ⟨hi, le_rfl⟩)] at h

theorem Beads.A_pos (B : Beads I A a d) (hi : i ∈ I) : 0 < A i := (B.a_pos i hi).trans_le (B.a_le hi)

/-- The glued intervals are disjoint. -/
theorem Beads.gap (B : Beads I A a d) (hi : i ∈ I) (hj : j ∈ I) (h : A j < A i) : A j ≤ A i - a i := by
  have := hasSum_le (ind_add (J := {k | k ∈ I ∧ A k ≤ A j}) (K := {k | k ∈ I ∧ A k ≤ A i}) B.a_pos (fun _ h => h.1) (fun k hk => ⟨hk.1, hk.2.trans h.le⟩)
    (show i ∈ {k | k ∈ I ∧ A k ≤ A i} from ⟨hi, le_rfl⟩) (fun h' => absurd h'.2 (not_le.2 h))) ((B.sum j hj).add (hasSum_ite_eq i (a i))) (B.sum i hi)
  linarith

namespace Side1

variable (S : Side1 p x I A a d Y)
include S

theorem good : IsGoodPath x := S.rev.good

theorem time_le (hi : i ∈ I) (hj : j ∈ I) : lineTime x (A j) ≤ lineTime x (A i) ↔ A j ≤ A i :=
  line_le_iff S.good (S.beads.A_pos hj).le (S.beads.A_pos hi).le

theorem closed_at (hi : i ∈ I) : closed x I A (lineTime x (A i)) = {j | j ∈ I ∧ A j ≤ A i} := by
  ext j
  exact and_congr_right fun hj => S.time_le hi hj

/-- A finite set of closed beads has a last one. -/
theorem last {F : Finset ℕ} (hF : ∀ j ∈ F, j ∈ closed x I A u) (h : F.Nonempty) :
    ∃ i ∈ F, ∀ j ∈ F, j ∈ closed x I A (lineTime x (A i)) := by
  obtain ⟨i, hi, hm⟩ := F.exists_max_image A h
  exact ⟨i, hi, fun j hj => by rw [S.closed_at (hF i hi).1]; exact ⟨(hF j hj).1, hm j hj⟩⟩

omit S in
theorem sum_filter (f : ℕ → ℝ) (J : Set ℕ) (F : Finset ℕ) : ∑ j ∈ F, J.indicator f j = ∑ j ∈ F.filter (· ∈ J), f j := by
  rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ => indicator_apply _ _ _

theorem a_fin (u : ℝ≥0) (F : Finset ℕ) : ∑ j ∈ F, (closed x I A u).indicator a j ≤ -Wp p x u := by
  rw [sum_filter]
  set F' := F.filter (· ∈ closed x I A u)
  have hF : ∀ j ∈ F', j ∈ closed x I A u := fun j hj => (Finset.mem_filter.1 hj).2
  rcases F'.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty]
    have := S.rev.low le_rfl (u := u) (by rw [show lineTime x 0 = 0 from S.rev.zero]; exact zero_le)
    linarith
  · obtain ⟨i, hi, hm⟩ := S.last hF h
    have hiI := (hF i hi).1
    have h1 := sum_le_hasSum F' (fun j _ => ind_nonneg S.beads.a_pos (fun _ h => h.1) j) (S.beads.sum i hiI)
    have h2 : ∑ j ∈ F', a j = ∑ j ∈ F', {j | j ∈ I ∧ A j ≤ A i}.indicator a j := Finset.sum_congr rfl fun j hj => by
      have := hm j hj
      rw [S.closed_at hiI] at this
      rw [indicator_of_mem this]
    have h3 := S.rev.low (S.beads.A_pos hiI).le (hF i hi).2
    linarith

theorem a_summable (u : ℝ≥0) : Summable ((closed x I A u).indicator a) :=
  summable_of_sum_le (ind_nonneg S.beads.a_pos fun _ h => h.1) (S.a_fin u)

theorem a_le_neg (u : ℝ≥0) : ∑' j, (closed x I A u).indicator a j ≤ -Wp p x u :=
  Real.tsum_le_of_sum_le (ind_nonneg S.beads.a_pos fun _ h => h.1) (S.a_fin u)

theorem d_summable (u : ℝ≥0) : Summable ((closed x I A u).indicator d) := by
  obtain ⟨N, -, hN⟩ := exists_nat_lt S.good u
  refine Summable.of_nonneg_of_le (ind_nonneg S.beads.d_pos fun _ h => h.1)
    (ind_mono (K := {j | j ∈ I ∧ A j ≤ N}) S.beads.d_pos (fun _ h => h.1) fun j hj => ⟨hj.1, ?_⟩) (S.beads.summable N)
  exact (line_le_iff S.good (S.beads.A_pos hj.1).le (Nat.cast_nonneg N)).1 (hj.2.trans hN.le)

/-- The real length of the closed beads. -/
theorem mass (u : ℝ≥0) : wts (fun i : I => lineTime x (A i)) (fun i : I => a i + d i) (Iic u) =
    ENNReal.ofReal (∑' j, (closed x I A u).indicator a j + ∑' j, (closed x I A u).indicator d j) := by
  have h0 : ∀ j, 0 ≤ (closed x I A u).indicator a j + (closed x I A u).indicator d j := fun j =>
    add_nonneg (ind_nonneg S.beads.a_pos (fun _ h => h.1) j) (ind_nonneg S.beads.d_pos (fun _ h => h.1) j)
  rw [← (S.a_summable u).tsum_add (S.d_summable u), ENNReal.ofReal_tsum_of_nonneg h0 ((S.a_summable u).add (S.d_summable u)),
    wts_apply _ _ measurableSet_Iic]
  refine (tsum_subtype I fun i => if lineTime x (A i) ∈ Iic u then ENNReal.ofReal (a i + d i) else 0).trans (tsum_congr fun j => ?_)
  by_cases h1 : j ∈ I
  · by_cases h2 : lineTime x (A j) ≤ u
    · have : j ∈ closed x I A u := ⟨h1, h2⟩
      simp [h1, h2, this]
    · have : j ∉ closed x I A u := fun h => h2 h.2
      simp [h1, h2, this]
  · have : j ∉ closed x I A u := fun h => h1 h.1
    simp [h1, this]

theorem mass_ne (u : ℝ≥0) : wts (fun i : I => lineTime x (A i)) (fun i : I => a i + d i) (Iic u) ≠ ⊤ := by
  rw [S.mass]; exact ENNReal.ofReal_ne_top

/-- **The formula of `Y`.** -/
theorem formula (u : ℝ≥0) : Y u = -Wp p x u - ∑' j, (closed x I A u).indicator a j - ∑' j, (closed x I A u).indicator d j := by
  rw [S.proc, S.mass, ENNReal.toReal_ofReal]
  · ring
  · exact add_nonneg (tsum_nonneg (ind_nonneg S.beads.a_pos fun _ h => h.1)) (tsum_nonneg (ind_nonneg S.beads.d_pos fun _ h => h.1))

theorem ge (u : ℝ≥0) : -∑' j, (closed x I A u).indicator d j ≤ Y u := by
  rw [S.formula]; linarith [S.a_le_neg u]

theorem at_bead (hi : i ∈ I) : Y (lineTime x (A i)) = -∑' j, (closed x I A (lineTime x (A i))).indicator d j := by
  rw [S.formula, S.rev.wp_line (S.beads.A_pos hi).le]
  have : ∑' j, (closed x I A (lineTime x (A i))).indicator a j = A i := by rw [S.closed_at hi]; exact (S.beads.sum i hi).tsum_eq
  rw [this]; ring

theorem time_pos (hi : i ∈ I) : 0 < lineTime x (A i) := (S31B4.line_time S.good (S.beads.A_pos hi).le).2.2 (S.beads.A_pos hi)

theorem at_zero : Y 0 = 0 := by
  have h1 : closed x I A 0 = ∅ := by
    ext j
    simp only [mem_empty_iff_false, iff_false]
    exact fun h => absurd (S.time_pos h.1) (not_lt.2 h.2)
  have h2 : Wp p x 0 = 0 := by
    have h3 := S.rev.wp_line (y := 0) le_rfl
    rwa [show lineTime x 0 = 0 from S.rev.zero, neg_zero] at h3
  rw [S.formula, h1, h2]; simp

/-! ## Jumps -/

theorem dist_cad : IsCadlag fun u => (wts (fun i : I => lineTime x (A i)) (fun i : I => a i + d i) (Iic u)).toReal := dist_cadlag S.mass_ne

theorem cadlag : IsCadlag Y := by
  have h := (S.rev.wp_cadlag.add S.dist_cad).continuous_comp continuous_neg
  exact (funext S.proc : Y = _) ▸ h

theorem jump_eq {s : ℝ≥0} (hs : s ≠ 0) :
    jump Y s = -jump (Wp p x) s - (wts (fun i : I => lineTime x (A i)) (fun i : I => a i + d i) {s}).toReal := by
  have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hs⟩
  have h1 := ((S.rev.wp_cadlag.tendsto_nhdsLT_leftLim s).add (S.dist_cad.tendsto_nhdsLT_leftLim s)).neg
  have h2 : Function.leftLim Y s = _ := leftLim_eq_of_tendsto (h1.congr fun u => (S.proc u).symm)
  rw [← dist_jump S.mass_ne hs, jump, jump, jump, h2, S.proc s]
  ring

omit S in
theorem no_mass {s : ℝ≥0} (h : ∀ i ∈ I, lineTime x (A i) ≠ s) : wts (fun i : I => lineTime x (A i)) (fun i : I => a i + d i) {s} = 0 := by
  rw [wts_apply _ _ (measurableSet_singleton _), ENNReal.tsum_eq_zero]
  exact fun i => ite_eq_right fun h' => h i i.2 h'

theorem circle_jump (hv : v ∈ jumps x) : jump Y (cl x v) = -jump x v := by
  rw [S.jump_eq (cl_pos S.good hv).ne', S.rev.jump_circ hv, no_mass fun i hi => (cl_ne S.good hv (S.beads.A_pos hi).le).symm]
  simp

theorem bead_inj (hi : i ∈ I) (hj : j ∈ I) (h : lineTime x (A i) = lineTime x (A j)) : i = j :=
  S.beads.inj i hi j hj (le_antisymm ((S.time_le hj hi).1 h.le) ((S.time_le hi hj).1 h.ge))

theorem bead_mass (hi : i ∈ I) : wts (fun i : I => lineTime x (A i)) (fun i : I => a i + d i) {lineTime x (A i)} = ENNReal.ofReal (a i + d i) :=
  (wts_apply _ _ (measurableSet_singleton _)).trans ((tsum_eq_single (⟨i, hi⟩ : I) fun j hj =>
    ite_eq_right fun h => hj (Subtype.ext (S.bead_inj j.2 hi h))).trans (ite_eq_left (mem_singleton _)))

theorem bead_jump (hi : i ∈ I) : jump Y (lineTime x (A i)) = -(a i + d i) := by
  rw [S.jump_eq (S.time_pos hi).ne', S.rev.jump_none fun v hv => cl_ne S.good hv (S.beads.A_pos hi).le, S.bead_mass hi,
    ENNReal.toReal_ofReal (add_pos (S.beads.a_pos i hi) (S.beads.d_pos i hi)).le]
  ring

theorem only {s : ℝ≥0} (h : jump Y s ≠ 0) : (∃ v ∈ jumps x, s = cl x v) ∨ ∃ i ∈ I, s = lineTime x (A i) := by
  by_contra hc
  push Not at hc
  refine h ?_
  rcases eq_or_ne s 0 with rfl | hs
  · exact MoT.Pf.S27_F1.jump_zero
  · rw [S.jump_eq hs, S.rev.jump_none fun v hv => (hc.1 v hv).symm, no_mass fun i hi => (hc.2 i hi).symm]
    simp

/-! ## Minima -/

theorem before (hi : i ∈ I) {w : ℝ≥0} (hw : w < lineTime x (A i)) :
    ∑' j, (closed x I A w).indicator d j + d i ≤ ∑' j, (closed x I A (lineTime x (A i))).indicator d j := by
  have h1 := (S.d_summable w).hasSum.add (hasSum_ite_eq i (d i))
  exact hasSum_le (ind_add (J := closed x I A w) (K := closed x I A (lineTime x (A i))) S.beads.d_pos (fun _ h => h.1)
    (fun j hj => ⟨hj.1, hj.2.trans hw.le⟩) ⟨hi, le_rfl⟩ fun h => absurd h.2 (not_le.2 hw)) h1
    (S.d_summable _).hasSum

theorem bead_min (hi : i ∈ I) {w : ℝ≥0} (hw : w < lineTime x (A i)) : Y (lineTime x (A i)) < Y w := by
  rw [S.at_bead hi]
  linarith [S.before hi hw, S.ge w, S.beads.d_pos i hi]

theorem removed (u : ℝ≥0) : HasSum ((closed x I A u).indicator d) (-infOn Y 0 u) := by
  have hmono : ∀ w ≤ u, ∑' j, (closed x I A w).indicator d j ≤ ∑' j, (closed x I A u).indicator d j := fun w hw =>
    (S.d_summable w).tsum_le_tsum (ind_mono S.beads.d_pos (fun _ h => h.1) fun j hj => ⟨hj.1, hj.2.trans hw⟩) (S.d_summable u)
  have hlow : ∀ w ≤ u, -∑' j, (closed x I A u).indicator d j ≤ Y w := fun w hw => by linarith [hmono w hw, S.ge w]
  have hle : ∀ w ≤ u, infOn Y 0 u ≤ Y w := fun w hw =>
    csInf_le ⟨_, by rintro _ ⟨q, hq, rfl⟩; exact hlow q hq.2⟩ (mem_image_of_mem _ ⟨zero_le, hw⟩)
  have : ∑' j, (closed x I A u).indicator d j = -infOn Y 0 u := by
    refine le_antisymm (Real.tsum_le_of_sum_le (ind_nonneg S.beads.d_pos fun _ h => h.1) fun F => ?_) ?_
    · rw [sum_filter]
      set F' := F.filter (· ∈ closed x I A u)
      have hF : ∀ j ∈ F', j ∈ closed x I A u := fun j hj => (Finset.mem_filter.1 hj).2
      rcases F'.eq_empty_or_nonempty with h | h
      · rw [h, Finset.sum_empty]
        have := hle 0 zero_le
        rw [S.at_zero] at this; linarith
      · obtain ⟨i, hi, hm⟩ := S.last hF h
        have h1 := (S.d_summable (lineTime x (A i))).sum_le_tsum F' fun j _ => ind_nonneg S.beads.d_pos (fun _ h => h.1) j
        have h2 : ∑ j ∈ F', d j = ∑ j ∈ F', (closed x I A (lineTime x (A i))).indicator d j := Finset.sum_congr rfl fun j hj => by
          rw [indicator_of_mem (hm j hj)]
        have h3 := hle _ (hF i hi).2
        rw [S.at_bead (hF i hi).1] at h3
        linarith
    · have : -∑' j, (closed x I A u).indicator d j ≤ infOn Y 0 u := by
        refine le_csInf ⟨_, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
        rintro _ ⟨q, hq, rfl⟩
        exact hlow q hq.2
      linarith
  rw [← this]; exact (S.d_summable u).hasSum

/-! ## Passages -/

/-- No bead is closed during a descent. -/
theorem closed_descent (hv : v ∈ jumps x) {w : ℝ≥0} (h1 : v ≤ w) (h2 : w ≤ cl x v) : closed x I A w = closed x I A (cl x v) := by
  ext j
  refine and_congr_right fun hj => ⟨fun h => h.trans h2, fun h => ?_⟩
  by_contra hc
  exact absurd (no_line S.good hv (S.beads.A_pos hj).le (h1.trans (not_le.1 hc).le)) (not_lt.2 h)

theorem descent (hv : v ∈ jumps x) {w : ℝ≥0} (h1 : v ≤ w) (h2 : w ≤ cl x v) : Y w - Y (cl x v) = Wp p x (cl x v) - Wp p x w := by
  rw [S.formula, S.formula, S.closed_descent hv h1 h2]; ring

theorem circle_min (hv : v ∈ jumps x) : ∃ w < cl x v, Y w ≤ Y (cl x v) :=
  ⟨v, (cl_pass S.good hv).1, by linarith [S.descent hv le_rfl (cl_pass S.good hv).1.le, S.rev.circ_min v hv]⟩

theorem circle_pass (hv : v ∈ jumps x) : ∀ᵐ z ∂volume.restrict (Ioo 0 (jump x v)),
    circleTime x v (jump x v - z) = sSup {w | w < cl x v ∧ Y w < Y (cl x v) + z} := by
  have h1 := (Measure.measurePreserving_sub_left volume (jump x v)).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Ioo).1 (S.rev.circ_pass v hv))
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [h1] with z hz hmem
  obtain ⟨h2, h3⟩ := hz ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  rw [sub_sub_cancel] at h2 h3
  have hh : jump x v - z ∈ Icc 0 (jump x v) := ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  have hb := circle_between S.good hv hh
  set τ := circleTime x v (jump x v - z) with hτ
  have hvτ : v < τ := by
    refine hb.1.lt_of_ne fun h => ?_
    have h4 := (circle_time S.good hv hh).val
    rw [← hτ, ← h] at h4
    have : jump x v = x v - Function.leftLim x v := rfl
    linarith [hmem.1]
  have key : ∀ w₁ < τ, ∃ w ∈ {w | w < cl x v ∧ Y w < Y (cl x v) + z}, w₁ < w := fun w₁ hw => by
    obtain ⟨w, k1, k2, k3⟩ := h3 (max w₁ v) (max_lt hw hvτ)
    have k4 : w < cl x v := k2.trans_le hb.2
    exact ⟨w, ⟨k4, by linarith [S.descent hv ((le_max_right _ _).trans k1.le) k4.le]⟩, (le_max_left _ _).trans_lt k1⟩
  refine (csSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_ key).symm
  · obtain ⟨w, hw, -⟩ := key v hvτ
    exact ⟨w, hw⟩
  · rintro w ⟨k1, k2⟩
    by_contra hc
    rw [not_le] at hc
    linarith [S.descent hv (hvτ.trans hc).le k1.le, h2 w hc k1]

/-- Over the glued interval of the bead `i` all earlier beads are closed. -/
theorem inside (hi : i ∈ I) {w : ℝ≥0} (h1 : lineTime x (A i - a i) ≤ w) (h2 : w < lineTime x (A i)) :
    Y w = -Wp p x w - (A i - a i) + (Y (lineTime x (A i)) + d i) := by
  have hset : ∀ j, j ∈ closed x I A w ↔ (j ∈ closed x I A (lineTime x (A i)) ∧ j ≠ i) := by
    intro j
    rw [S.closed_at hi]
    constructor
    · rintro ⟨k1, k2⟩
      have k3 : A j ≤ A i := (S.time_le hi k1).1 (k2.trans h2.le)
      exact ⟨⟨k1, k3⟩, fun h => absurd (h ▸ k2) (not_le.2 h2)⟩
    · rintro ⟨⟨k1, k2⟩, k3⟩
      have k4 : A j ≤ A i - a i := S.beads.gap hi k1 (k2.lt_of_ne fun h => k3 (S.beads.inj j k1 i hi h))
      exact ⟨k1, ((line_le_iff S.good (S.beads.A_pos k1).le ((S.beads.A_pos k1).le.trans k4)).2 k4).trans h1⟩
  have hiJ : i ∈ closed x I A (lineTime x (A i)) := ⟨hi, le_rfl⟩
  have hsum : ∀ f : ℕ → ℝ, Summable ((closed x I A (lineTime x (A i))).indicator f) →
      ∑' j, (closed x I A w).indicator f j = ∑' j, (closed x I A (lineTime x (A i))).indicator f j - f i := by
    intro f hf
    refine (HasSum.congr_fun (hf.hasSum.sub (hasSum_ite_eq i (f i))) fun j => ?_).tsum_eq
    by_cases hj : j = i
    · subst hj
      rw [indicator_of_notMem fun h => ((hset j).1 h).2 rfl, indicator_of_mem hiJ]; simp
    · rw [ite_eq_right hj, sub_zero, indicator_apply, indicator_apply]
      simp only [hset j, hj, ne_eq, not_false_eq_true, and_true]
  have h3 : ∑' j, (closed x I A (lineTime x (A i))).indicator a j = A i := by rw [S.closed_at hi]; exact (S.beads.sum i hi).tsum_eq
  rw [S.formula w, hsum a (S.a_summable _), hsum d (S.d_summable _), h3, S.at_bead hi]
  ring

theorem bead_pass (hi : i ∈ I) : ∀ᵐ z ∂volume.restrict (Ioo (d i) (a i + d i)),
    lineTime x (A i - (a i + d i) + z) = sSup {w | w < lineTime x (A i) ∧ Y w < Y (lineTime x (A i)) + z} := by
  have h1 := (measurePreserving_add_left volume (A i - (a i + d i))).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Ioi).1 S.rev.line_pass)
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [h1] with z hz hmem
  have hA := S.beads.a_le hi
  set y := A i - (a i + d i) + z with hy
  have hy1 : A i - a i < y := by linarith [hmem.1]
  have hy2 : y < A i := by linarith [hmem.2]
  have hy0 : 0 < y := by linarith
  obtain ⟨h2, h3⟩ := hz hy0
  have hl : lineTime x (A i - a i) < lineTime x y := line_strict S.good (by linarith) hy1
  have hr : lineTime x y < lineTime x (A i) := line_strict S.good hy0.le hy2
  have key : ∀ w₁ < lineTime x y, ∃ w ∈ {w | w < lineTime x (A i) ∧ Y w < Y (lineTime x (A i)) + z}, w₁ < w := fun w₁ hw => by
    obtain ⟨w, k1, k2, k3⟩ := h3 (max w₁ (lineTime x (A i - a i))) (max_lt hw hl)
    have k4 := k2.trans hr
    exact ⟨w, ⟨k4, by linarith [S.inside hi ((le_max_right _ _).trans k1.le) k4]⟩, (le_max_left _ _).trans_lt k1⟩
  refine (csSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_ key).symm
  · obtain ⟨w, hw, -⟩ := key _ hl
    exact ⟨w, hw⟩
  · rintro w ⟨k1, k2⟩
    by_contra hc
    rw [not_le] at hc
    linarith [S.inside hi (hl.trans hc).le k1, h2 w hc]

end Side1

end MoT.S33P3C
