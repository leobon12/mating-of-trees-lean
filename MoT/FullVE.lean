import MoT.FullVA
import MoT.S35Z2AD

/-!
# The code of one side, with the event "the path is càdlàg"

The σ-algebra of `Zip.SideCode` is that of the path and the list of its marked jumps. `sideMeas` contains in addition the event "the path is
right continuous with left limits". `tidy`: a map which is measurable from the first to the second σ-algebra, and the identity on the codes with
a càdlàg path. So statements on laws and on recovery pass from the first to the second.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace MoT.Full

open MoT.Zip MoT.S35Z2A
open MoT.Pf.S27_F1 (Psi Psi_eq measurable_Psi)

variable {γ : ℝ}

/-- **The σ-algebra on the codes of one side**: path, list of the marked jumps, and the event "the path is càdlàg". -/
@[reducible] def sideMeas (γ : ℝ) : MeasurableSpace (SideCode γ) :=
  MeasurableSpace.comap (fun s : SideCode γ => ((s.path, s.list), IsCadlag s.path)) inferInstance

/-! ## The jumps of a path of the line, seen from the time `-n` -/

/-- The path `v ↦ -y(v - n)` on `[0,∞)`: the downward jumps of `y` are its upward jumps. -/
def win (n : ℕ) (y : ℝ → ℝ) (v : ℝ≥0) : ℝ := -y (v - n)

theorem map_coe_sub (n : ℕ) (v : ℝ≥0) : Tendsto (fun s : ℝ≥0 => (s : ℝ) - n) (𝓝[<] v) (𝓝[<] ((v : ℝ) - n)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact ((NNReal.continuous_coe.sub continuous_const).tendsto v).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs using sub_lt_sub_right (NNReal.coe_lt_coe.2 hs) _

theorem win_cadlag (n : ℕ) {y : ℝ → ℝ} (hy : IsCadlag y) : IsCadlag (win n y) := by
  refine ⟨fun v => ?_, fun v => ?_⟩
  · refine Tendsto.neg ((hy.isRightContinuous ((v : ℝ) - n)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
    · exact ((NNReal.continuous_coe.sub continuous_const).tendsto v).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using sub_lt_sub_right (NNReal.coe_lt_coe.2 hs) _
  · obtain ⟨l, hl⟩ := hy.tendsto_nhdsLT ((v : ℝ) - n)
    exact ⟨-l, (hl.comp (map_coe_sub n v)).neg⟩

theorem jump_win (n : ℕ) {y : ℝ → ℝ} (hy : IsCadlag y) {v : ℝ≥0} (hv : 0 < v) : Lev.jump (win n y) v = -Lev.jump y ((v : ℝ) - n) := by
  obtain ⟨l, hl⟩ := hy.tendsto_nhdsLT ((v : ℝ) - n)
  have : (𝓝[<] v).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hv⟩
  have h1 : Function.leftLim (win n y) v = -l := leftLim_eq_of_tendsto (hl.comp (map_coe_sub n v)).neg
  have h2 : Function.leftLim y ((v : ℝ) - n) = l := leftLim_eq_of_tendsto hl
  show win n y v - _ = -(y _ - _)
  rw [h1, h2]; show -y _ - -l = _; ring

/-! ## The list has the jumps of the càdlàg reading -/

/-- The entries of a list in the window `(-n, n]`, up to `q - n`, of size above `b`. -/
def cellN (γ : ℝ) (b : ℝ) (n : ℕ) (q : ℝ) : Set (ℝ × ℝ × For.RDisk γ) := {p | (-(n : ℝ) < p.1 ∧ p.1 ≤ n ∧ b < p.2.1) ∧ p.1 + n ≤ q}

theorem measurable_win (b : ℝ) (n : ℕ) : MeasurableSet {p : ℝ × ℝ × For.RDisk γ | -(n : ℝ) < p.1 ∧ p.1 ≤ n ∧ b < p.2.1} :=
  (measurableSet_lt measurable_const measurable_fst).inter ((measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)))

theorem measurable_cellN (b : ℝ) (n : ℕ) (q : ℝ) : MeasurableSet (cellN γ b n q) :=
  (measurable_win b n).inter (measurableSet_le (measurable_fst.add_const _) measurable_const)

/-- The list of the code has the times and sizes of the downward jumps of the càdlàg reading of its path. -/
def Agree (s : SideCode γ) : Prop :=
  ∀ (b : ℚ) (n : ℕ) (q : ℚ), 0 < b → s.list (cellN γ b n q) = Psi (win n (reg s.path)) (cellX b (2 * n) q)

theorem measurable_agree : MeasurableSet {s : SideCode γ | Agree s} := by
  have h1 : Measurable fun s : SideCode γ => reg s.path := measurable_reg.comp (measurable_fst.comp measurable_code)
  have h2 : ∀ n : ℕ, Measurable fun s : SideCode γ => win n (reg s.path) := fun n =>
    measurable_pi_iff.2 fun v => (measurable_pi_iff.1 h1 ((v : ℝ) - n)).neg
  unfold Agree
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun b => .iInter fun n => .iInter fun q => .iInter fun _ => measurableSet_eq_fun ?_ ?_
  · exact (Measure.measurable_coe (measurable_cellN b n q)).comp (measurable_snd.comp measurable_code)
  · exact (Measure.measurable_coe (measurable_cellX b (2 * n) q)).comp (measurable_Psi.comp (h2 n))

/-- A code with a càdlàg path agrees. -/
theorem agree_of_cadlag {s : SideCode γ} (hs : IsCadlag s.path) : Agree s := by
  intro b n q hb
  have hb' : (0 : ℝ) < b := Rat.cast_pos.2 hb
  have mL := measurable_cellN (γ := γ) b n q
  have mX := measurable_cellX b (2 * n) q
  rw [reg_eq hs, Psi_eq (win_cadlag n hs), SideCode.list, Lev.markMeasure, Measure.sum_apply _ mL, Measure.sum_apply _ mX]
  have hpos : ∀ v ∈ Lev.jumps (win n s.path), 0 < v := fun v hv => jumps_pos hv
  let j : Lev.jumps (win n s.path) → falls s.path := fun v => ⟨((v : ℝ≥0) : ℝ) - n, by
    have h1 : 0 < Lev.jump (win n s.path) v := v.2
    rw [jump_win n hs (hpos v v.2)] at h1
    exact neg_pos.1 h1⟩
  have hj : Function.Injective j := fun v w h => Subtype.ext (NNReal.coe_injective (sub_left_injective (congrArg Subtype.val h : ((v : ℝ≥0) : ℝ) - n = ((w : ℝ≥0) : ℝ) - n)))
  rw [← hj.tsum_eq]
  · refine tsum_congr fun v => ?_
    have h0 : (0 : ℝ) < ((v : ℝ≥0) : ℝ) := NNReal.coe_pos.2 (hpos v v.2)
    rw [Measure.dirac_apply' _ mL, Measure.dirac_apply' _ mX, jump_win n hs (hpos v v.2)]
    have hiff : ((((v : ℝ≥0) : ℝ) - n, -Lev.jump s.path (((v : ℝ≥0) : ℝ) - n), s.mark (((v : ℝ≥0) : ℝ) - n)) : ℝ × ℝ × For.RDisk γ) ∈ cellN γ b n q ↔
        (((v : ℝ≥0), -Lev.jump s.path (((v : ℝ≥0) : ℝ) - n)) : ℝ≥0 × ℝ) ∈ cellX b (2 * n) q := by
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        refine ⟨⟨?_, h3⟩, ?_⟩
        · have h2 : ((v : ℝ≥0) : ℝ) - n ≤ n := h2
          show ((v : ℝ≥0) : ℝ) ≤ ((2 * n : ℕ) : ℝ)
          push_cast; linarith
        · have h4 : ((v : ℝ≥0) : ℝ) - n + n ≤ q := h4
          show ((v : ℝ≥0) : ℝ) ≤ q
          linarith
      · rintro ⟨⟨h1, h3⟩, h4⟩
        have h1 : ((v : ℝ≥0) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := h1
        have h4 : ((v : ℝ≥0) : ℝ) ≤ q := h4
        push_cast at h1
        refine ⟨⟨?_, ?_, h3⟩, ?_⟩
        · show -(n : ℝ) < ((v : ℝ≥0) : ℝ) - n; linarith
        · show ((v : ℝ≥0) : ℝ) - n ≤ n; linarith
        · show ((v : ℝ≥0) : ℝ) - n + n ≤ q; linarith
    by_cases h : (((v : ℝ≥0), -Lev.jump s.path (((v : ℝ≥0) : ℝ) - n)) : ℝ≥0 × ℝ) ∈ cellX b (2 * n) q
    · rw [indicator_of_mem h, indicator_of_mem (hiff.2 h)]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (hiff.1 h')]
  · intro r hr
    rw [Function.mem_support, Measure.dirac_apply' _ mL] at hr
    have h1 : -(n : ℝ) < (r : ℝ) := (mem_of_indicator_ne_zero hr).1.1
    have h2 : (((r : ℝ) + n).toNNReal : ℝ) = r + n := Real.coe_toNNReal _ (by linarith)
    have h3 : (((r : ℝ) + n).toNNReal : ℝ) - n = r := by rw [h2]; ring
    refine ⟨⟨((r : ℝ) + n).toNNReal, ?_⟩, Subtype.ext h3⟩
    show 0 < Lev.jump (win n s.path) _
    rw [jump_win n hs (Real.toNNReal_pos.2 (by linarith)), h3]
    exact neg_pos.2 r.2

/-- In an agreeing code the jumps of the path are those of its càdlàg reading. -/
theorem agree_jump {s : SideCode γ} (h : Agree s) (t : ℝ) {b : ℚ} (hb : 0 < b) :
    (b : ℝ) < -Lev.jump s.path t ↔ (b : ℝ) < -Lev.jump (reg s.path) t := by
  have hb' : (0 : ℝ) < b := Rat.cast_pos.2 hb
  have hx := win_cadlag (y := reg s.path)
  obtain ⟨n, hn⟩ := exists_nat_gt |t|
  obtain ⟨n1, n2⟩ := abs_lt.1 hn
  set x := win n (reg s.path) with hxd
  have hc : IsCadlag x := win_cadlag n (reg_cadlag _)
  have mL := measurable_win (γ := γ) b n
  have mX : MeasurableSet {p : ℝ≥0 × ℝ | (p.1 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ∧ (b : ℝ) < p.2} :=
    (measurableSet_le measurable_fst.coe_nnreal_real measurable_const).inter (measurableSet_lt measurable_const measurable_snd)
  have mf : Measurable fun p : ℝ × ℝ × For.RDisk γ => p.1 + n := measurable_fst.add_const _
  have mg : Measurable fun p : ℝ≥0 × ℝ => (p.1 : ℝ) := measurable_fst.coe_nnreal_real
  let μ : Measure ℝ := (s.list.restrict {p | -(n : ℝ) < p.1 ∧ p.1 ≤ n ∧ (b : ℝ) < p.2.1}).map fun p => p.1 + n
  let ν : Measure ℝ := ((Lev.markMeasure (Lev.jumps x) (Lev.jump x)).restrict {p | (p.1 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ∧ (b : ℝ) < p.2}).map fun p => (p.1 : ℝ)
  have eμ : ∀ S : Set ℝ, MeasurableSet S → μ S = s.list ({p | -(n : ℝ) < p.1 ∧ p.1 ≤ n ∧ (b : ℝ) < p.2.1} ∩ {p | p.1 + n ∈ S}) := fun S hS => by
    show Measure.map _ _ S = _
    rw [Measure.map_apply mf hS, Measure.restrict_apply (mf hS), inter_comm]; rfl
  have eν : ∀ S : Set ℝ, MeasurableSet S →
      ν S = Lev.markMeasure (Lev.jumps x) (Lev.jump x) ({p | (p.1 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ∧ (b : ℝ) < p.2} ∩ {p | (p.1 : ℝ) ∈ S}) := fun S hS => by
    show Measure.map _ _ S = _
    rw [Measure.map_apply mg hS, Measure.restrict_apply (mg hS), inter_comm]; rfl
  have : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [eν _ MeasurableSet.univ]
    refine S33P3A.marks_fin (mX.inter (mg MeasurableSet.univ)) ((Pf.S27_F1.finite_jumps hc hb' ((2 * n : ℕ) : ℝ≥0)).subset ?_)
    rintro v ⟨-, h1, -⟩
    exact ⟨NNReal.coe_le_coe.1 (by simpa using h1.1), h1.2.trans_le (le_abs_self _)⟩
  have e : μ = ν := by
    refine same_atoms (n := 2 * n) (fun q => ?_) ?_ ?_
    · rw [eμ _ measurableSet_Iic, eν _ measurableSet_Iic, ← Psi_eq hc]
      exact h b n q hb
    · rw [eμ _ measurableSet_Ioi]
      refine measure_mono_null (t := ∅) (fun p hp => ?_) measure_empty
      have h1 := hp.1.2.1; have h2 : ((2 * n : ℕ) : ℝ) < p.1 + n := hp.2
      push_cast at h2
      linarith
    · rw [eν _ measurableSet_Ioi]
      refine measure_mono_null (t := ∅) (fun p hp => ?_) measure_empty
      exact absurd hp.1.1 (not_le.2 hp.2)
  have h1 := eμ {t + n} (measurableSet_singleton _)
  rw [e, eν _ (measurableSet_singleton _)] at h1
  have z1 := list_zero s (mL.inter (mf (measurableSet_singleton (t + n))))
  have z2 := S33P3A.marks_zero (J := Lev.jumps x) (m := Lev.jump x) (mX.inter (mg (measurableSet_singleton (t + n))))
  have ht : (0 : ℝ) < t + n := by linarith
  have hv : ((t + n).toNNReal : ℝ) = t + n := Real.coe_toNNReal _ ht.le
  have hjv : Lev.jump x (t + n).toNNReal = -Lev.jump (reg s.path) t := by
    rw [hxd, jump_win n (reg_cadlag _) (Real.toNNReal_pos.2 ht), hv, add_sub_cancel_right]
  have L : (¬ s.list ({p | -(n : ℝ) < p.1 ∧ p.1 ≤ n ∧ (b : ℝ) < p.2.1} ∩ {p | p.1 + n ∈ ({t + (n : ℝ)} : Set ℝ)}) = 0) ↔ (b : ℝ) < -Lev.jump s.path t := by
    refine (not_congr z1).trans ⟨fun H => ?_, fun H H' => ?_⟩
    · push Not at H
      obtain ⟨r, hr, h2, h3⟩ := H
      have h3 : r + n = t + n := h3
      rw [← add_right_cancel h3]; exact h2.2.2
    · exact H' t (show Lev.jump s.path t < 0 by linarith) ⟨⟨n1, n2.le, H⟩, rfl⟩
  have R : (¬ Lev.markMeasure (Lev.jumps x) (Lev.jump x) ({p | (p.1 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ∧ (b : ℝ) < p.2} ∩ {p | (p.1 : ℝ) ∈ ({t + (n : ℝ)} : Set ℝ)}) = 0) ↔
      (b : ℝ) < -Lev.jump (reg s.path) t := by
    refine (not_congr z2).trans ⟨fun H => ?_, fun H H' => ?_⟩
    · push Not at H
      obtain ⟨r, hr, h2, h3⟩ := H
      have h3 : (r : ℝ) = t + n := h3
      have h4 : r = (t + n).toNNReal := NNReal.coe_injective (h3.trans hv.symm)
      rw [← hjv, ← h4]; exact h2.2
    · refine H' (t + n).toNNReal (show 0 < Lev.jump x _ by rw [hjv]; linarith) ⟨⟨?_, ?_⟩, hv⟩
      · show ((t + n).toNNReal : ℝ) ≤ _
        rw [hv]; push_cast; linarith
      · show (b : ℝ) < Lev.jump x _
        rw [hjv]; exact H
  rw [← L, ← R, h1]

/-- Two paths with the same downward jumps have the same list, for the same marks. -/
theorem list_congr {y y' : ℝ → ℝ} (m : ℝ → For.RDisk γ)
    (h : ∀ t, ∀ b : ℚ, 0 < b → ((b : ℝ) < -Lev.jump y t ↔ (b : ℝ) < -Lev.jump y' t)) : (⟨y, m⟩ : SideCode γ).list = (⟨y', m⟩ : SideCode γ).list := by
  have hle : ∀ {y y' : ℝ → ℝ}, (∀ t, ∀ b : ℚ, 0 < b → ((b : ℝ) < -Lev.jump y t → (b : ℝ) < -Lev.jump y' t)) → ∀ t, Lev.jump y t < 0 →
      Lev.jump y' t ≤ Lev.jump y t := fun h t ht => by
    by_contra hc
    obtain ⟨b, b1, b2⟩ := exists_rat_btwn (max_lt (neg_lt_neg (not_le.1 hc)) (neg_pos.2 ht))
    exact absurd (h t b (Rat.cast_pos.1 ((le_max_right _ _).trans_lt b1)) b2) (not_lt.2 ((le_max_left _ _).trans b1.le))
  have h1 := hle fun t b hb => (h t b hb).1
  have h2 := hle fun t b hb => (h t b hb).2
  have hF : falls y' = falls y := Set.ext fun t => ⟨fun ht => (h2 t ht).trans_lt ht, fun ht => (h1 t ht).trans_lt ht⟩
  have key : ∀ S : Set ℝ, S = falls y → (Measure.sum fun r : S => Measure.dirac ((r : ℝ), -Lev.jump y' r, m r)) =
      Measure.sum fun r : falls y => Measure.dirac ((r : ℝ), -Lev.jump y r, m r) := by
    rintro S rfl
    congr 1; funext r
    rw [le_antisymm (h1 r r.2) (h2 r ((h1 r r.2).trans_lt r.2))]
  exact (key _ hF).symm

/-! ## The map -/

/-- **A code with a càdlàg path from any code**: the identity if the path is càdlàg. -/
def tidy (s : SideCode γ) : SideCode γ := if Agree s then ⟨reg s.path, s.mark⟩ else ⟨0, fun _ => default⟩

theorem tidy_eq {s : SideCode γ} (hs : IsCadlag s.path) : tidy s = s := by
  unfold tidy; rw [ite_eq_left (agree_of_cadlag hs), reg_eq hs]

theorem tidy_cadlag (s : SideCode γ) : IsCadlag (tidy s).path := by
  unfold tidy
  split_ifs
  · exact reg_cadlag _
  · exact continuous_const.isCadlag

theorem measurable_tidy : @Measurable _ _ _ (sideMeas γ) (tidy (γ := γ)) := by
  have h1 : Measurable fun s : SideCode γ => (tidy s).path := by
    have e : (fun s : SideCode γ => (tidy s).path) = fun s => if s ∈ {s : SideCode γ | Agree s} then reg s.path else 0 := by
      funext s; unfold tidy; simp only [mem_ofPred_eq]; split_ifs <;> rfl
    rw [e]
    exact Measurable.ite measurable_agree (measurable_reg.comp (measurable_fst.comp measurable_code)) measurable_const
  have h2 : Measurable fun s : SideCode γ => (tidy s).list := by
    have e : (fun s : SideCode γ => (tidy s).list) =
        fun s => if s ∈ {s : SideCode γ | Agree s} then s.list else (⟨0, fun _ => default⟩ : SideCode γ).list := by
      funext s; unfold tidy; simp only [mem_ofPred_eq]
      split_ifs with h
      · exact (list_congr s.mark fun t b hb => agree_jump h t hb).symm
      · rfl
    rw [e]
    exact Measurable.ite measurable_agree (measurable_snd.comp measurable_code) measurable_const
  have h3 : Measurable fun s : SideCode γ => IsCadlag (tidy s).path := by
    simp only [tidy_cadlag]; exact measurable_const
  exact measurable_comap_iff.2 ((h1.prodMk h2).prodMk h3)

end MoT.Full
