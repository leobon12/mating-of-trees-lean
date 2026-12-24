import MoT.S32L1BB

/-!
# 32.L1b, part E: no jump from the infimum; the zero set and the passage times

Both by reversal at a fixed time.
* `ae_start`: a downward jump of `Y` from its infimum is, read backwards, an upward jump of `X` after which `X` stays above its value; but
  `X` falls below its value immediately after every jump (27.F3, `Pf.S27_F3.f3_fall`). (The text uses compensation.)
* `meets_add`: `P({Y = inf Y} meets [s,t]) + P(some passage time of X lies in [t-s,t)) = 1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L1B

open MoT.Lev MoT.S32L1A

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {Y : ℝ≥0 → Ω → ℝ}

/-- `1/(n+1)` -/
def dl (n : ℕ) : ℝ≥0 := 1 / (n + 1)

theorem dl_pos (n : ℕ) : 0 < dl n := by unfold dl; positivity

theorem tendsto_dl : Tendsto (fun n => (dl n : ℝ)) atTop (𝓝 0) := by
  simpa [dl] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- Up to `1/(n+1)`: an upward jump larger than `ε`, between two times of `C` before `t - c`, after which the path stays above. -/
def Jm (C : Set ℝ≥0) (t c : ℝ≥0) (ε : ℝ) (n : ℕ) : Set (ℝ≥0 → ℝ) :=
  {z | ∃ a ∈ C, ∃ b ∈ C, (a < b ∧ b < a + dl n ∧ b + c ≤ t) ∧ z a + ε < z b ∧ ∀ w ∈ C, b ≤ w → z b ≤ z w + dl n}

theorem measurableSet_Jm {C : Set ℝ≥0} (hC : C.Countable) (t c : ℝ≥0) (ε : ℝ) (n : ℕ) : MeasurableSet (Jm C t c ε n) := by
  have : Jm C t c ε n = ⋃ a ∈ C, ⋃ b ∈ C, {_z : ℝ≥0 → ℝ | a < b ∧ b < a + dl n ∧ b + c ≤ t} ∩ ({z | z a + ε < z b} ∩
      ⋂ w ∈ C, ⋂ (_ : b ≤ w), {z | z b ≤ z w + dl n}) := by
    ext z
    simp only [Jm, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, exists_prop]
  rw [this]
  refine .biUnion hC fun a _ => .biUnion hC fun b _ => (MeasurableSet.const _).inter ((measurableSet_lt ?_ ?_).inter
    (.biInter hC fun w _ => .iInter fun _ => measurableSet_le ?_ ?_)) <;> fun_prop

/-- A path of `X` which falls after every jump is not in all `Jm`. -/
theorem notMem_Jm {C : Set ℝ≥0} {t c : ℝ≥0} (hC : Refl t C) (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
    (hfall : ∀ r ∈ jumps x, ∀ e : ℝ≥0, 0 < e → infOn x r (r + e) < x r) : ∃ n, (fun r => x (min r t)) ∉ Jm C t c ε n := by
  by_contra hno
  push Not at hno
  choose a ha b hb h1 h2 h3 using hno
  simp only [min_eq_left (hC.le _ (ha _)), min_eq_left (hC.le _ (hb _))] at h2 h3
  obtain ⟨r, hr, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq fun n => (⟨zero_le, hC.le _ (hb n)⟩ : b n ∈ Icc 0 t)
  have hrc : r + c ≤ t := le_of_tendsto (hlim.add_const c) (.of_forall fun n => (h1 (φ n)).2.2)
  have hd : Tendsto (fun n => (dl (φ n) : ℝ)) atTop (𝓝 0) := tendsto_dl.comp hφ.tendsto_atTop
  have hbr : Tendsto (fun n => (b (φ n) : ℝ)) atTop (𝓝 r) := NNReal.tendsto_coe.2 hlim
  obtain ⟨δ, hδ, hnear⟩ := Pf.S27_F1.near hx r (η := ε / 4) (by linarith)
  have hev : ∀ᶠ n in atTop, |(b (φ n) : ℝ) - r| < δ / 2 ∧ (dl (φ n) : ℝ) < δ / 2 :=
    ((by simpa using (hbr.sub_const (r : ℝ)).abs : Tendsto (fun n => |(b (φ n) : ℝ) - r|) atTop (𝓝 0)).eventually
      (gt_mem_nhds (half_pos hδ))).and (hd.eventually (gt_mem_nhds (half_pos hδ)))
  have hpos : ∀ᶠ n in atTop, a (φ n) < r ∧ r ≤ b (φ n) ∧ x (a (φ n)) + ε < x (b (φ n)) ∧
      |x (a (φ n)) - Function.leftLim x r| < ε / 4 ∧ |x (b (φ n)) - x r| < ε / 4 := by
    filter_upwards [hev] with n ⟨h4, h5⟩
    have hab : (a (φ n) : ℝ) < b (φ n) := NNReal.coe_lt_coe.2 (h1 (φ n)).1
    have hba : (b (φ n) : ℝ) < a (φ n) + dl (φ n) := by exact_mod_cast (h1 (φ n)).2.1
    have h6 := abs_lt.1 h4
    have hA := hnear (a (φ n)) (abs_lt.2 ⟨by linarith, by linarith⟩)
    have hB := hnear (b (φ n)) (by linarith)
    have h7 := h2 (φ n)
    rcases lt_or_ge (a (φ n)) r with h8 | h8
    · rcases lt_or_ge (b (φ n)) r with h9 | h9
      · have := abs_lt.1 (hA.1 h8); have := abs_lt.1 (hB.1 h9); linarith
      · exact ⟨h8, h9, h7, hA.1 h8, hB.2 h9⟩
    · have := abs_lt.1 (hA.2 h8); have := abs_lt.1 (hB.2 (h8.trans (h1 (φ n)).1.le)); linarith
  have hj : r ∈ jumps x := by
    obtain ⟨n, -, -, h4, h5, h6⟩ := hpos.exists
    have := abs_lt.1 h5; have := abs_lt.1 h6
    show 0 < x r - Function.leftLim x r
    linarith
  have hr' : ∀ t, ContinuousWithinAt x (Ici t) t := fun t => continuousWithinAt_Ioi_iff_Ici.1 (hx.isRightContinuous t)
  have hxb : Tendsto (fun n => x (b (φ n))) atTop (𝓝 (x r)) :=
    (hr' r).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, hpos.mono fun n h => h.2.1⟩)
  have hCge : ∀ w ∈ C, r < w → x r ≤ x w := fun w hw hrw => by
    refine le_of_tendsto_of_tendsto hxb (by simpa using hd.const_add (x w)) ?_
    filter_upwards [hlim.eventually (gt_mem_nhds hrw)] with n hn
    have := h3 (φ n) w hw (le_of_lt hn)
    rwa [min_eq_left (hC.le w hw)] at this
  refine absurd (hfall r hj c hc) (not_lt.2 (le_csInf ⟨x r, r, ⟨le_rfl, le_self_add⟩, rfl⟩ ?_))
  rintro _ ⟨w, hw, rfl⟩
  rcases hw.1.eq_or_lt with rfl | hrw
  · exact le_rfl
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨q, hq, h4, -, h5⟩ := hC.right hC.top (hw.2.trans hrc) ((hr' w).tendsto.eventually (gt_mem_nhds hlt))
    exact absurd (hCge q hq (hrw.trans_le h4)) (not_le.2 h5)

/-- A downward jump of `y` from its infimum, read backwards. -/
theorem mem_Jm {C : Set ℝ≥0} {t c : ℝ≥0} (hC : Refl t C) {ε : ℝ} {y : ℝ≥0 → ℝ} (h : Reg y) {r : ℝ≥0} (hrt : r ≤ t) (hcr : c < r)
    {L : ℝ} (hl : Tendsto y (𝓝[<] r) (𝓝 L)) (hj : y r + ε < L) (hinf : ∀ w < r, L ≤ y w) (n : ℕ) :
    (fun v => y (t - v) - y t) ∈ Jm C t c ε n := by
  obtain ⟨m, hm1, hm2⟩ := exists_between hj
  have hδ : 0 < min (L - m) (dl n) := lt_min (by linarith) (NNReal.coe_pos.2 (dl_pos n))
  have hhalf : 0 < dl n / 2 := half_pos (dl_pos n)
  obtain ⟨a, ha, h1, h2, h3⟩ := hC.left (a := max c (r - dl n / 2)) (max_lt hcr (tsub_lt_self (zero_le.trans_lt hcr) hhalf)) hrt
    (hl.eventually (gt_mem_nhds (lt_add_of_pos_right L (NNReal.coe_pos.2 (dl_pos n)))))
  have hlt : ∀ᶠ q in 𝓝[≥] r, q < r + dl n / 2 := nhdsWithin_le_nhds (gt_mem_nhds (lt_add_of_pos_right r hhalf))
  obtain ⟨b, hb, h4, -, h5, h6⟩ := hC.right hC.top hrt
    (((h.nice.right r).tendsto.eventually (gt_mem_nhds (show y r < m - ε by linarith))).and hlt)
  have hab : a < b := h2.trans_le h4
  have hta := tsub_tsub_cancel_of_le (hC.le a ha)
  have htb := tsub_tsub_cancel_of_le (hC.le b hb)
  have hra : r < a + dl n / 2 := lt_add_of_tsub_lt_right ((le_max_right _ _).trans_lt h1)
  refine ⟨t - b, hC.symm b hb, t - a, hC.symm a ha, ⟨?_, ?_, ?_⟩, ?_, fun w hw hbw => ?_⟩
  · exact tsub_lt_tsub_left_of_le (hC.le b hb) hab
  · have h7 : b < a + dl n := by
      calc b < r + dl n / 2 := h6
        _ < a + dl n / 2 + dl n / 2 := add_lt_add_left hra _
        _ = a + dl n := by rw [add_assoc, add_halves]
    rw [← NNReal.coe_lt_coe] at h7 ⊢
    push_cast [NNReal.coe_sub (hC.le a ha), NNReal.coe_sub (hC.le b hb)] at h7 ⊢
    linarith
  · have h7 : c ≤ a := ((le_max_left _ _).trans_lt h1).le
    calc t - a + c ≤ t - a + a := by gcongr
      _ = t := tsub_add_cancel_of_le (hC.le a ha)
  · simp only [hta, htb]
    linarith [hinf a h2]
  · simp only [hta]
    have h7 : t - w ≤ a := by rw [tsub_le_iff_left] at hbw ⊢; rwa [add_comm]
    linarith [hinf (t - w) (h7.trans_lt h2)]

/-- **No jump of `Y` starts at the infimum.** -/
theorem ae_start (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (hm : ∀ t, Measurable (Y t)) :
    ∀ᵐ ω ∂P, ∀ r, 0 < r → ∀ L, Tendsto (path Y ω) (𝓝[<] r) (𝓝 L) → path Y ω r < L → ∃ w < r, path Y ω w < L := by
  have key : ∀ t k : ℕ, ∀ᵐ ω ∂P, ∀ r ≤ (t : ℝ≥0), dl k < r → ∀ L, Tendsto (path Y ω) (𝓝[<] r) (𝓝 L) → path Y ω r + dl k < L →
      ∃ w < r, path Y ω w < L := fun t k => by
    obtain ⟨C, hC, -⟩ := exists_refl (zero_le : 0 ≤ (t : ℝ≥0))
    have mA : MeasurableSet (⋂ n, Jm C t (dl k) (dl k) n) := .iInter fun n => measurableSet_Jm hC.count _ _ _ _
    have h0 : ∀ᵐ ω ∂P, (fun r => -Y (min r t) ω) ∉ ⋂ n, Jm C t (dl k) (dl k) n := by
      filter_upwards [ae_reg hp hY, MoT.Pf.S27_F3.f3_fall hp hY] with ω h1 h2 h3
      obtain ⟨n, hn⟩ := notMem_Jm hC (dl_pos k) (NNReal.coe_pos.2 (dl_pos k)) h1.cad h2
      exact hn (mem_iInter.1 h3 n)
    have h1 : ∀ᵐ ω ∂P, (fun r => Y (t - r) ω - Y t ω) ∉ ⋂ n, Jm C t (dl k) (dl k) n := by
      rw [ae_iff] at h0 ⊢
      simp only [not_not] at h0 ⊢
      rw [rev_event hY hm mA, h0]
    filter_upwards [ae_reg hp hY, h1] with ω h2 h3 r hr hkr L hL hj
    by_contra hno
    push Not at hno
    exact h3 (mem_iInter.2 fun n => mem_Jm hC h2 hr hkr hL hj hno n)
  filter_upwards [ae_all_iff.2 fun t => ae_all_iff.2 fun k => key t k] with ω h r hr L hL hj
  obtain ⟨t, ht⟩ := exists_nat_ge r
  obtain ⟨k, hk1, hk2⟩ := ((tendsto_dl.eventually (gt_mem_nhds (NNReal.coe_pos.2 hr))).and
    (tendsto_dl.eventually (gt_mem_nhds (sub_pos.2 hj)))).exists
  exact h t k r ht (NNReal.coe_lt_coe.1 hk1) L hL (by linarith)

/-! ## The zero set and the passage times -/

/-- Along `C`: a value in `[b,t]` lies strictly below all the values in `[0,b]`. -/
def Low (C : Set ℝ≥0) (b : ℝ≥0) : Set (ℝ≥0 → ℝ) := {z | ∃ v ∈ C, b ≤ v ∧ ∃ n : ℕ, ∀ w ∈ C, w ≤ b → z v + dl n < z w}

theorem measurableSet_Low {C : Set ℝ≥0} (hC : C.Countable) (b : ℝ≥0) : MeasurableSet (Low C b) := by
  have : Low C b = ⋃ v ∈ C, ⋃ (_ : b ≤ v), ⋃ n : ℕ, ⋂ w ∈ C, ⋂ (_ : w ≤ b), {z : ℝ≥0 → ℝ | z v + (dl n : ℝ) < z w} := by
    ext z
    simp only [Low, mem_ofPred_eq, mem_iUnion, mem_iInter, exists_prop]
  rw [this]
  refine .biUnion hC fun v _ => .iUnion fun _ => .iUnion fun n => .biInter hC fun w _ => .iInter fun _ => measurableSet_lt ?_ ?_ <;>
    fun_prop

theorem low_y {C : Set ℝ≥0} {s t : ℝ≥0} (hst : s ≤ t) (hC : Refl t C) (hs : s ∈ C) {y : ℝ≥0 → ℝ} (h : Nice y) :
    (fun v => y (t - v) - y t) ∈ Low C (t - s) ↔ ¬ (infSet y ∩ Icc s t).Nonempty := by
  constructor
  · rintro ⟨v, hv, hbv, n, hn⟩ ⟨u, hu, hus⟩
    have h1 : t - v ≤ s := by rw [tsub_le_iff_left] at hbv ⊢; rwa [add_comm]
    have h2 := h.mem_iff.1 hu (t - v) (h1.trans hus.1)
    obtain ⟨c, hc, h3, -, h4⟩ := hC.right hC.top hus.2
      ((h.right u).tendsto.eventually (gt_mem_nhds (lt_add_of_pos_right (y u) (NNReal.coe_pos.2 (dl_pos n)))))
    have h5 := hn (t - c) (hC.symm c hc) (tsub_le_tsub_left (hus.1.trans h3) t)
    simp only [tsub_tsub_cancel_of_le (hC.le c hc)] at h5
    linarith
  · intro hno
    obtain ⟨r, hr, hmr⟩ := h.attains (zero_le : 0 ≤ s)
    obtain ⟨u, hu, hmu⟩ := h.attains hst
    have h1 : y r < y u := by
      by_contra hle
      rw [not_lt] at hle
      refine hno ⟨u, h.mem_iff.2 fun q hq => ?_, hu⟩
      rcases le_total q s with h2 | h2
      · exact hle.trans (hmr q ⟨zero_le, h2⟩)
      · exact hmu q ⟨h2, hq.trans hu.2⟩
    obtain ⟨m, hm1, hm2⟩ := exists_between h1
    obtain ⟨c, hc, -, h3, h4⟩ := hC.right hs hr.2 ((h.right r).tendsto.eventually (gt_mem_nhds hm1))
    obtain ⟨n, hn⟩ := (tendsto_dl.eventually (gt_mem_nhds (sub_pos.2 hm2))).exists
    refine ⟨t - c, hC.symm c hc, tsub_le_tsub_left h3 t, n, fun w hw hwb => ?_⟩
    simp only [tsub_tsub_cancel_of_le (hC.le c hc)]
    have h5 := hmu (t - w) ⟨by rw [le_tsub_iff_right hst] at hwb; exact le_tsub_of_add_le_left hwb, tsub_le_self⟩
    linarith

theorem low_x {C : Set ℝ≥0} {b t : ℝ≥0} (hbt : b < t) (hC : Refl t C) (hb : b ∈ C) {y : ℝ≥0 → ℝ} (h : Reg y)
    (hpass : ∀ a : ℝ, 0 ≤ a → {t | -y t < -a}.Nonempty ∧ -y (lineTime (fun t => -y t) a) = -a) :
    (fun v => -y (min v t)) ∈ Low C b ↔ ∃ a : ℝ≥0, lineTime (fun t => -y t) a ∈ Ico b t := by
  constructor
  · rintro ⟨v, hv, hbv, n, hn⟩
    simp only [min_eq_left (hC.le v hv)] at hn
    have hd : (0 : ℝ) < dl n := NNReal.coe_pos.2 (dl_pos n)
    have h1 : ∀ w ≤ b, -y v + dl n ≤ -y w := fun w hw => by
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨c, hc, -, h3, h4⟩ := hC.right hb hw ((h.rightX w).tendsto.eventually (gt_mem_nhds hlt))
      have := hn c hc h3
      rw [min_eq_left (hC.le c hc)] at this
      linarith
    have h2 : 0 ≤ y v - dl n := by have := h1 0 zero_le; rw [h.zero] at this; linarith
    have hset : ∃ r < t, -y r < -(y v - dl n) := by
      rcases (hC.le v hv).eq_or_lt with rfl | hvt
      · have h3 := h.up v
        unfold jump at h3
        have h4 := (h.leftX v).eventually (gt_mem_nhds (show Function.leftLim (fun t => -y t) v < -(y v - dl n) by linarith))
        obtain ⟨r, -, -, hr, h5⟩ := hC.left hbt le_rfl h4
        exact ⟨r, hr, h5⟩
      · exact ⟨v, hvt, by linarith⟩
    obtain ⟨r, hr, h3⟩ := hset
    refine ⟨⟨y v - dl n, h2⟩, le_csInf ⟨r, h3⟩ fun q hq => ?_,
      lt_of_le_of_lt (csInf_le (OrderBot.bddBelow {t | -y t < -(y v - dl n)}) h3) hr⟩
    by_contra hlt
    have h4 := h1 q (not_le.1 hlt).le
    have h5 : -y q < -(y v - dl n) := hq
    linarith
  · rintro ⟨a, ha⟩
    obtain ⟨hne, hval⟩ := hpass a a.2
    obtain ⟨v₀, hv₀, hvt⟩ := (csInf_lt_iff (OrderBot.bddBelow _) hne).1 (show sInf {t | -y t < -(a : ℝ)} < t from ha.2)
    have h1 : lineTime (fun t => -y t) a ≤ v₀ := csInf_le (OrderBot.bddBelow _) hv₀
    obtain ⟨v, hv, h2, -, h3⟩ := hC.right hC.top hvt.le ((h.rightX v₀).tendsto.eventually (gt_mem_nhds hv₀))
    obtain ⟨n, hn⟩ := (tendsto_dl.eventually (gt_mem_nhds (sub_pos.2 h3))).exists
    refine ⟨v, hv, (ha.1.trans h1).trans h2, n, fun w hw hwb => ?_⟩
    simp only [min_eq_left (hC.le v hv), min_eq_left (hC.le w hw)]
    have h4 : -(a : ℝ) ≤ -y w := by
      rcases (hwb.trans ha.1).eq_or_lt with h5 | h5
      · rw [h5, hval]
      · exact not_lt.1 fun h6 => absurd (csInf_le (OrderBot.bddBelow _) (show w ∈ {t | -y t < -(a : ℝ)} from h6)) (not_le.2 h5)
    linarith

/-- **The zero set of `Y - inf Y` and the passage times of `X`.** -/
theorem meets_add (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (hm : ∀ t, Measurable (Y t)) {s t : ℝ≥0}
    (hs : 0 < s) (hst : s ≤ t) :
    P {ω | (infSet (path Y ω) ∩ Icc s t).Nonempty} +
      P {ω | ∃ a : ℝ≥0, lineTime (path (fun t ω => -Y t ω) ω) a ∈ Ico (t - s) t} = 1 := by
  obtain ⟨C, hC, hsC⟩ := exists_refl hst
  have hbt : t - s < t := tsub_lt_self (hs.trans_le hst) hs
  have h1 : P {ω | ∃ a : ℝ≥0, lineTime (path (fun t ω => -Y t ω) ω) a ∈ Ico (t - s) t} = P {ω | (infSet (path Y ω) ∩ Icc s t).Nonempty}ᶜ := by
    calc _ = P {ω | (fun r => -Y (min r t) ω) ∈ Low C (t - s)} := measure_congr (by
          filter_upwards [ae_reg hp hY, MoT.Pf.S27_F3.f3_passages hp hY] with ω h2 h3
          exact propext (low_x hbt hC (hC.symm s hsC) h2 fun a ha => ⟨(h3 a ha).1, (h3 a ha).2.1⟩).symm)
      _ = P {ω | (fun r => Y (t - r) ω - Y t ω) ∈ Low C (t - s)} := (rev_event hY hm (measurableSet_Low hC.count _)).symm
      _ = _ := measure_congr (by
          filter_upwards [ae_reg hp hY] with ω h2
          exact propext (low_y hst hC hsC h2.nice))
  have h2 : NullMeasurableSet {ω | (infSet (path Y ω) ∩ Icc s t).Nonempty} P := by
    refine NullMeasurableSet.congr (measurableSet_meets hst (f := path Y) fun u _ => hm u).nullMeasurableSet ?_
    filter_upwards [ae_reg hp hY] with ω h3
    exact propext (h3.nice.meets_iff hst)
  rw [h1, measure_add_measure_compl₀ h2, measure_univ]

end MoT.S32L1B
