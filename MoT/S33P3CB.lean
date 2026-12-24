import MoT.S33P3CA
import MoT.ZipCode
import MoT.Pf.S27_F1a
import MoT.Pf.S27_F1d

/-!
# Piece 33.P3c, part B: the compensated sums by first encounter, by disconnection, and of the reversed segment (deterministic)

`fwd x`: the jumps `v` at the times `v`; `circ x`: the same jumps at the ends `c_v` of the descents; `bck x N`: the jumps before `S = τ_N` at the
times `S - c_v`. For `t < S` the sums satisfy `bck [0,t] + circ [0,S-t) = fwd [0,S]`. So uniform convergence of the compensated sums of `bck`
on `[0,S)` for all `N` gives locally uniform convergence for `circ` (`circ_uniform`), and the limits are related by `bck_limit`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3C

open MoT.Lev MoT.S33J1
open MoT.Pf.S27_F1 (un mm Sn Phi lab_apply Sn_lab un_pos)

/-- The sum of the sizes `> 2^{-n}` as a measure on the times. -/
abbrev labt (ν : Measure (ℝ≥0 × ℝ)) (n : ℕ) : Measure ℝ≥0 := MoT.Pf.S27_F1.lab ν n

variable {x : ℝ≥0 → ℝ} {p : ℝ} {n : ℕ} {N : ℕ}

def fwd (x : ℝ≥0 → ℝ) : Measure (ℝ≥0 × ℝ) := markMeasure (jumps x) (jump x)

def circ (x : ℝ≥0 → ℝ) : Measure (ℝ≥0 × ℝ) := Measure.sum fun v : jumps x => Measure.dirac (cl x v, jump x v)

def bck (x : ℝ≥0 → ℝ) (N : ℕ) : Measure (ℝ≥0 × ℝ) :=
  Measure.sum fun v : Zip.segJumps x 0 N => Measure.dirac (lineTime x (0 + N) - circleTime x v 0, jump x v)

theorem Sn_eq (ν : Measure (ℝ≥0 × ℝ)) (n : ℕ) (t : ℝ≥0) : Sn 1 p ν n t = (labt ν n (Iic t)).toReal - t * mm 1 p n :=
  congrFun (Sn_lab ν n) t

theorem lab_points {ι : Type*} (g : ι → ℝ≥0 × ℝ) (n : ℕ) {I : Set ℝ≥0} (hI : MeasurableSet I) :
    labt (Measure.sum fun i => Measure.dirac (g i)) n I =
      ∑' i, if (g i).1 ∈ I ∧ un n < (g i).2 then ENNReal.ofReal (g i).2 else 0 := by
  have hA : MeasurableSet (I ×ˢ Ioi (un n)) := hI.prod measurableSet_Ioi
  have hm : Measurable fun q : ℝ≥0 × ℝ => ENNReal.ofReal q.2 := measurable_snd.ennreal_ofReal
  rw [labt, lab_apply _ n hI, ← lintegral_indicator hA, lintegral_sum_measure]
  refine tsum_congr fun i => ?_
  rw [lintegral_dirac' _ (hm.indicator hA), indicator_apply]
  simp only [mem_prod, mem_Ioi]

/-- The size of the jump `v`, if it is one and larger than `2^{-n}`. -/
def big (x : ℝ≥0 → ℝ) (n : ℕ) (v : ℝ≥0) : ℝ≥0∞ := if v ∈ jumps x ∧ un n < jump x v then ENNReal.ofReal (jump x v) else 0

theorem lab_set {J : Set ℝ≥0} (hJ : J ⊆ jumps x) (g : ℝ≥0 → ℝ≥0) (n : ℕ) {I : Set ℝ≥0} (hI : MeasurableSet I) :
    labt (Measure.sum fun v : J => Measure.dirac (g v, jump x v)) n I = ∑' v, if v ∈ J ∧ g v ∈ I then big x n v else 0 := by
  rw [lab_points (fun v : J => (g v, jump x v)) n hI, tsum_subtype J fun v => if g v ∈ I ∧ un n < jump x v then ENNReal.ofReal (jump x v) else 0]
  refine tsum_congr fun v => ?_
  by_cases h : v ∈ J
  · have := hJ h
    by_cases h1 : g v ∈ I <;> by_cases h2 : un n < jump x v <;> simp [big, h, h1, h2, this]
  · simp [h]

theorem lab_fwd (n : ℕ) {I : Set ℝ≥0} (hI : MeasurableSet I) :
    labt (fwd x) n I = ∑' v, if v ∈ jumps x ∧ v ∈ I then big x n v else 0 := lab_set (x := x) (J := jumps x) subset_rfl (fun v => v) n hI

theorem lab_circ (n : ℕ) {I : Set ℝ≥0} (hI : MeasurableSet I) :
    labt (circ x) n I = ∑' v, if v ∈ jumps x ∧ cl x v ∈ I then big x n v else 0 := lab_set (x := x) (J := jumps x) subset_rfl (cl x) n hI

theorem lab_bck (n : ℕ) {I : Set ℝ≥0} (hI : MeasurableSet I) :
    labt (bck x N) n I = ∑' v, if v ∈ Zip.segJumps x 0 N ∧ lineTime x (0 + N) - cl x v ∈ I then big x n v else 0 :=
  lab_set (x := x) (J := Zip.segJumps x 0 N) (fun _ h => h.1) (fun v => lineTime x (0 + N) - cl x v) n hI

/-! ## The relations of the sums -/

theorem circ_le (hx : IsGoodPath x) (n : ℕ) (t : ℝ≥0) : labt (circ x) n (Iic t) ≤ labt (fwd x) n (Iic t) := by
  rw [lab_circ n measurableSet_Iic, lab_fwd n measurableSet_Iic]
  refine ENNReal.tsum_le_tsum fun v => ?_
  by_cases h : v ∈ jumps x ∧ cl x v ∈ Iic t
  · rw [ite_eq_left h, ite_eq_left ⟨h.1, (cl_pass hx h.1).1.le.trans h.2⟩]
  · rw [ite_eq_right h]; exact zero_le

theorem circ_line (hx : IsGoodPath x) (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    labt (circ x) n (Iic (lineTime x y)) = labt (fwd x) n (Iic (lineTime x y)) := by
  rw [lab_circ n measurableSet_Iic, lab_fwd n measurableSet_Iic]
  refine tsum_congr fun v => ?_
  by_cases h : v ∈ jumps x
  · simp only [h, true_and, mem_Iic, cl_le_iff hx h hy]
  · simp [h]

theorem mem_seg (hx : IsGoodPath x) (h0 : lineTime x 0 = 0) {v : ℝ≥0} : v ∈ Zip.segJumps x 0 N ↔ v ∈ jumps x ∧ cl x v < lineTime x N := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  unfold Zip.segJumps
  simp only [mem_ofPred_eq, mem_Ioo, h0, zero_add]
  constructor
  · exact fun h => ⟨h.1, no_line hx h.1 hN h.2.2.le⟩
  · exact fun h => ⟨h.1, jump_pos h.1, (cl_pass hx h.1).1.trans h.2⟩

/-- `bck [0,t] + circ [0,S-t) = fwd [0,S]`. -/
theorem split (hx : IsGoodPath x) (h0 : lineTime x 0 = 0) (n : ℕ) {t : ℝ≥0} (ht : t < lineTime x N) :
    labt (bck x N) n (Iic t) + labt (circ x) n (Iio (lineTime x N - t)) = labt (fwd x) n (Iic (lineTime x N)) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have _ := ht
  rw [← circ_line hx n hN, lab_bck n measurableSet_Iic, lab_circ n measurableSet_Iio, lab_circ n measurableSet_Iic, ← ENNReal.tsum_add]
  refine tsum_congr fun v => ?_
  by_cases h : v ∈ jumps x
  · have hne := cl_ne hx h hN
    simp only [mem_seg hx h0, h, true_and, mem_Iic, mem_Iio, zero_add]
    rcases lt_or_ge (lineTime x N) (cl x v) with h1 | h1
    · have h2 : ¬ cl x v < lineTime x N - t := fun h2 => absurd (h2.trans_le tsub_le_self) (not_lt.2 h1.le)
      simp [not_lt.2 h1.le, not_le.2 h1, h2]
    · have h1' := h1.lt_of_ne hne
      by_cases h2 : cl x v < lineTime x N - t
      · have h3 : ¬ lineTime x N - cl x v ≤ t := by
          rw [not_le, lt_tsub_comm]; exact h2
        simp [h1, h2, h3]
      · have h3 : lineTime x N - cl x v ≤ t := by
          rw [not_lt, tsub_le_iff_right] at h2
          exact tsub_le_iff_right.2 (by rwa [add_comm])
        simp [h1, h1', h2, h3]
  · simp [h, mem_seg hx h0]

/-! ## Convergence -/

/-- The compensated sum over the times *before* `s`. -/
def Ln (p : ℝ) (x : ℝ≥0 → ℝ) (n : ℕ) (s : ℝ≥0) : ℝ := (labt (circ x) n (Iio s)).toReal - s * mm 1 p n

/-- What is known of the sums. -/
structure Sums (p : ℝ) (x : ℝ≥0 → ℝ) : Prop where
  good : IsGoodPath x
  zero : lineTime x 0 = 0
  fin : ∀ n t, labt (fwd x) n (Iic t) ≠ ⊤
  conv : ∀ t, Tendsto (fun n => Sn 1 p (fwd x) n t) atTop (𝓝 (x t))
  back : ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ∃ M, ∀ m ≥ M, ∀ n ≥ M, ∀ i : ℕ × ℕ, (i.1 : ℝ≥0) / 2 ^ i.2 < lineTime x N →
    |Sn 1 p (bck x N) m ((i.1 : ℝ≥0) / 2 ^ i.2) - Sn 1 p (bck x N) n ((i.1 : ℝ≥0) / 2 ^ i.2)| ≤ ε

/-- The limit of the compensated sums by disconnection; the process of the circle disks alone is `-lim`. -/
def Wp (p : ℝ) (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := Phi 1 p (circ x) t

theorem Sums.finc (H : Sums p x) (n : ℕ) (t : ℝ≥0) : labt (circ x) n (Iic t) ≠ ⊤ := ne_top_of_le_ne_top (H.fin n t) (circ_le H.good n t)

theorem Sums.finl (H : Sums p x) (n : ℕ) (t : ℝ≥0) : labt (circ x) n (Iio t) ≠ ⊤ :=
  ne_top_of_le_ne_top (H.finc n t) (measure_mono Iio_subset_Iic_self)

theorem Sums.fin' (H : Sums p x) (n : ℕ) (t : ℝ≥0) : ∫⁻ q in Iic t ×ˢ Ioi (un n), ENNReal.ofReal q.2 ∂circ x ≠ ⊤ := by
  rw [← lab_apply _ n measurableSet_Iic]; exact H.finc n t

theorem Sums.cad (H : Sums p x) (n : ℕ) : IsCadlag fun t => Sn 1 p (circ x) n t := MoT.Pf.S27_F1.cadlag_Sn H.fin' n

/-- The sum before `S - t` from the reversed sum. -/
theorem Sums.before (H : Sums p x) (n : ℕ) {t : ℝ≥0} (ht : t < lineTime x N) :
    Ln p x n (lineTime x N - t) = Sn 1 p (fwd x) n (lineTime x N) - Sn 1 p (bck x N) n t := by
  have h1 := split H.good H.zero n ht
  have h2 := H.fin n (lineTime x N)
  have h3 : labt (bck x N) n (Iic t) ≠ ⊤ := ne_top_of_le_ne_top h2 (h1 ▸ le_self_add)
  rw [Sn_eq, Sn_eq, ← h1, ENNReal.toReal_add h3 (H.finl n _), Ln, NNReal.coe_sub ht.le]
  ring

theorem Sums.tendsto_Ln (H : Sums p x) (n : ℕ) (u : ℝ≥0) : Tendsto (Ln p x n) (𝓝[>] u) (𝓝 (Sn 1 p (circ x) n u)) := by
  have h1 : Tendsto (fun t => Sn 1 p (circ x) n t) (𝓝[>] u) (𝓝 (Sn 1 p (circ x) n u)) := (H.cad n).isRightContinuous u
  have h2 : Continuous fun s : ℝ≥0 => (s : ℝ) * mm 1 p n := by fun_prop
  have h3 : Tendsto (fun s : ℝ≥0 => (labt (circ x) n (Iic u)).toReal - s * mm 1 p n) (𝓝[>] u) (𝓝 (Sn 1 p (circ x) n u)) := by
    rw [Sn_eq]; exact tendsto_const_nhds.sub ((h2.tendsto u).mono_left nhdsWithin_le_nhds)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 h1 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact sub_le_sub_right (ENNReal.toReal_mono (H.finl n s) (measure_mono fun _ h => lt_of_le_of_lt (mem_Iic.1 h) hs)) _
  · filter_upwards with s
    rw [Sn_eq]
    exact sub_le_sub_right (ENNReal.toReal_mono (H.finc n s) (measure_mono Iio_subset_Iic_self)) _

/-- **The sums by disconnection converge locally uniformly.** -/
theorem Sums.circ_uniform (H : Sums p x) (T : ℝ≥0) : TendstoUniformlyOn (fun n t => Sn 1 p (circ x) n t) (Wp p x) atTop (Iic T) := by
  obtain ⟨N, -, hT⟩ := exists_nat_lt H.good T
  have hC : ∀ ε : ℝ, 0 < ε → ∃ M, ∀ m ≥ M, ∀ n ≥ M, ∀ u ∈ Iic T, |Sn 1 p (circ x) m u - Sn 1 p (circ x) n u| ≤ ε := by
    intro ε hε
    obtain ⟨M₁, h1⟩ := H.back N (ε / 2) (by positivity)
    obtain ⟨M₂, h2⟩ := Metric.cauchySeq_iff.1 (H.conv (lineTime x N)).cauchySeq (ε / 2) (by positivity)
    refine ⟨max M₁ M₂, fun m hm n hn u hu => ?_⟩
    have hu' : u < lineTime x N := lt_of_le_of_lt hu hT
    refine le_of_tendsto_of_frequently (((H.tendsto_Ln m u).sub (H.tendsto_Ln n u)).abs) ?_
    rw [frequently_iff]
    intro A hA
    obtain ⟨b, hb, hb'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hA
    have hb0 : u < min b (lineTime x N) := lt_min hb hu'
    have h3 : lineTime x N - min b (lineTime x N) < lineTime x N - u := tsub_lt_tsub_left_of_le (min_le_right _ _) hb0
    obtain ⟨_, ⟨i, rfl⟩, h4, h5⟩ := MoT.Pf.S27_F1.exists_dyadic h3
    set q : ℝ≥0 := (i.1 : ℝ≥0) / 2 ^ i.2 with hq
    have hqS : q < lineTime x N := h5.trans_le tsub_le_self
    refine ⟨lineTime x N - q, hb' ⟨lt_tsub_comm.1 h5, ?_⟩, ?_⟩
    · have : lineTime x N - q < min b (lineTime x N) := by
        rw [tsub_lt_iff_right hqS.le]; rwa [tsub_lt_iff_left (min_le_right _ _)] at h4
      exact this.trans_le (min_le_left _ _)
    · rw [H.before m hqS, H.before n hqS]
      have h6 := h1 m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn) i hqS
      have h7 := h2 m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
      rw [Real.dist_eq] at h7
      rw [abs_le] at h6 ⊢
      rw [abs_lt] at h7
      constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]
  have hCau : ∀ u ∈ Iic T, CauchySeq fun n => Sn 1 p (circ x) n u := fun u hu => by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨M, hM⟩ := hC (ε / 2) (by positivity)
    exact ⟨M, fun m hm n hn => by rw [Real.dist_eq]; linarith [hM m hm n hn u hu]⟩
  refine UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto ?_ fun u hu => (hCau u hu).tendsto_limUnder
  refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
  obtain ⟨M, hM⟩ := hC (ε / 2) (by positivity)
  exact ⟨M, fun m hm n hn u hu => by rw [Real.dist_eq]; linarith [hM m hm n hn u hu]⟩

theorem Sums.wp_cadlag (H : Sums p x) : IsCadlag (Wp p x) := MoT.Pf.S27_F1.cadlag_of_uniform H.cad H.circ_uniform

theorem Sums.wp_tendsto (H : Sums p x) (u : ℝ≥0) : Tendsto (fun n => Sn 1 p (circ x) n u) atTop (𝓝 (Wp p x u)) :=
  (H.circ_uniform u).tendsto_at (mem_Iic.2 le_rfl)

theorem Sums.jump_tendsto (H : Sums p x) (s : ℝ≥0) : Tendsto (fun n => (labt (circ x) n {s}).toReal) atTop (𝓝 (jump (Wp p x) s)) := by
  refine (MoT.Pf.S27_F1.tendsto_jump H.cad H.wp_cadlag s (H.circ_uniform s)).congr fun n => ?_
  refine MoT.Pf.S27_F1.jump_Sn H.fin' (fun n => ?_) n s
  have hA : MeasurableSet (({0} : Set ℝ≥0) ×ˢ Ioi (un n)) := (measurableSet_singleton _).prod measurableSet_Ioi
  rw [circ, Measure.sum_apply _ hA, ENNReal.tsum_eq_zero]
  intro v
  rw [Measure.dirac_apply' _ hA, indicator_of_notMem]
  exact fun h => (cl_pos H.good v.2).ne' h.1

theorem Sums.left_tendsto (H : Sums p x) (s : ℝ≥0) : Tendsto (fun n => Ln p x n s) atTop (𝓝 (Function.leftLim (Wp p x) s)) := by
  have h1 := (H.wp_tendsto s).sub (H.jump_tendsto s)
  have h2 : Wp p x s - jump (Wp p x) s = Function.leftLim (Wp p x) s := by unfold jump; ring
  rw [h2] at h1
  refine h1.congr fun n => ?_
  have h3 : labt (circ x) n (Iic s) = labt (circ x) n (Iio s) + labt (circ x) n {s} := by
    rw [← measure_union (by simp) (measurableSet_singleton _), Iio_union_right]
  have h4 : labt (circ x) n {s} ≠ ⊤ := ne_top_of_le_ne_top (H.finc n s) (measure_mono (singleton_subset_iff.2 (mem_Iic.2 le_rfl)))
  rw [Sn_eq, h3, ENNReal.toReal_add (H.finl n s) h4, Ln]
  ring

/-- **The process of the reversed segment.** -/
theorem Sums.bck_limit (H : Sums p x) {t : ℝ≥0} (ht : t < lineTime x N) :
    Phi 1 p (bck x N) t = -N - Function.leftLim (Wp p x) (lineTime x N - t) := by
  refine Tendsto.limUnder_eq ?_
  have h1 := (H.conv (lineTime x N)).sub (H.left_tendsto (lineTime x N - t))
  rw [(S31B4.line_time H.good (Nat.cast_nonneg N)).1] at h1
  refine h1.congr fun n => ?_
  rw [H.before n ht]; ring

/-- At a passage time of the line the process of the circle disks is `y`. -/
theorem Sums.wp_line (H : Sums p x) {y : ℝ} (hy : 0 ≤ y) : Wp p x (lineTime x y) = -y := by
  refine tendsto_nhds_unique (H.wp_tendsto _) ?_
  have h1 := H.conv (lineTime x y)
  rw [(S31B4.line_time H.good hy).1] at h1
  refine h1.congr fun n => ?_
  rw [Sn_eq, Sn_eq, circ_line H.good n hy]

/-! ## The jumps -/

theorem Sums.jump_circ (H : Sums p x) {v : ℝ≥0} (hv : v ∈ jumps x) : jump (Wp p x) (cl x v) = jump x v := by
  have h0 : 0 < jump x v := hv
  refine tendsto_nhds_unique (H.jump_tendsto _) (tendsto_const_nhds.congr' ?_)
  have h1 : Tendsto un atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [h1.eventually_lt_const h0] with n hn
  rw [lab_circ n (measurableSet_singleton _), tsum_eq_single v]
  · rw [ite_eq_left ⟨hv, mem_singleton _⟩, big, ite_eq_left ⟨hv, hn⟩, ENNReal.toReal_ofReal h0.le]
  · intro w hw
    exact ite_eq_right fun h => hw (cl_inj H.good h.1 hv h.2)

theorem Sums.jump_none (H : Sums p x) {s : ℝ≥0} (hs : ∀ v ∈ jumps x, cl x v ≠ s) : jump (Wp p x) s = 0 := by
  refine tendsto_nhds_unique (H.jump_tendsto _) (tendsto_const_nhds.congr fun n => ?_)
  have h1 : labt (circ x) n {s} = 0 := by
    rw [lab_circ n (measurableSet_singleton _), ENNReal.tsum_eq_zero]
    exact fun v => ite_eq_right fun h => hs v h.1 h.2
  rw [h1]; rfl

theorem Sums.jump_nonneg (H : Sums p x) (s : ℝ≥0) : 0 ≤ jump (Wp p x) s := by
  by_cases h : ∃ v ∈ jumps x, cl x v = s
  · obtain ⟨v, hv, rfl⟩ := h
    rw [H.jump_circ hv]; exact le_of_lt hv
  · push Not at h
    exact (H.jump_none h).ge

end MoT.S33P3C
