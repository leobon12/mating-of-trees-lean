import IGBlueprint.S38Chord
import MoT.S29N0B
import MoT.Pf.S22_G1l

/-!
# 22.G6b, part A: the ordinary chord for `K ≥ 8` in capacity time

`Full a` (N33_1FinHoDet): the stage `a` visits every point of the open half-plane. For it the hulls are the visited points, and a real point is
swallowed exactly when it is visited.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal
open QuantumZipper (fwdHull swallowTime IsForwardSol)
open IGBlueprint.Lib.N16_1Fin (Nice nice_of_goodSt)
open IGBlueprint.Lib.N33_1FinHo (Full gm gm_zero)
open IGBlueprint.Lib.N33_1Fin (real_cont real_zero real_eta visited_mem)

namespace MoT.S22G6B

variable {a : Stage}

theorem gm_cont (h : Nice a) : Continuous (gm a) := real_eta h

theorem drives (h : Nice a) : Zip.Drives a a.path := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, rfl⟩

/-- In every interval of times the chord visits a point of the open half-plane which it has not visited before. -/
theorem fresh (h : Nice a) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) : ∃ v ∈ Ioo s t, 0 < (gm a v).im ∧ gm a v ∉ gm a '' Icc 0 s := by
  lift s to ℝ≥0 using hs
  lift t to ℝ≥0 using s.2.trans hst.le
  obtain ⟨v, hv, hr⟩ := S29N0.visit (drives h) (NNReal.coe_lt_coe.1 hst)
  have e : gm a v = a.η v := by unfold gm; rw [Real.toNNReal_coe]
  refine ⟨v, ⟨NNReal.coe_lt_coe.2 hv.1, NNReal.coe_lt_coe.2 hv.2⟩, by rw [e]; exact hr.1, ?_⟩
  rw [e]
  rintro ⟨r, hr', he⟩
  exact (S29N0.rest_off (drives h) s hr).2 ⟨r.toNNReal, ⟨bot_le, by rw [Real.toNNReal_le_iff_le_coe]; exact hr'.2⟩, he⟩

/-- The visited sets determine the time. -/
theorem time_le (h : Nice a) {s t : ℝ} (ht : 0 ≤ t) (hst : gm a '' Icc 0 s ⊆ gm a '' Icc 0 t) : s ≤ t := by
  by_contra hn
  obtain ⟨v, hv, -, h2⟩ := fresh h ht (not_le.1 hn)
  exact h2 (hst ⟨v, ⟨ht.trans hv.1.le, hv.2.le⟩, rfl⟩)

/-- **A real point is swallowed exactly when it is visited.** -/
theorem alive_iff (h : Full a) {y : ℝ} (hy : y ≠ 0) (s : ℝ≥0) :
    (s : ℝ≥0∞) < swallowTime a.realDriver (y : ℂ) ↔ (y : ℂ) ∉ gm a '' Icc 0 (s : ℝ) := by
  have hc := real_cont h.nice
  have h0 := real_zero h.nice
  have hg := gm_cont h.nice
  constructor
  · rintro hs ⟨r, hr, he⟩
    have hr0 : 0 < r := by
      refine lt_of_le_of_ne hr.1 fun e => hy ?_
      rw [← e, gm_zero h.nice] at he
      exact_mod_cast he.symm
    have hsp : (0 : ℝ) < s := hr0.trans_le hr.2
    have h1 := ((Pf.S22_G1l.loewner_hull hc h0 hsp).2.2.2.2 y hy (by rwa [ENNReal.ofReal_coe_nnreal])).1
    refine h1 ?_
    rw [← he]
    refine mem_closure_iff_nhds.2 fun U hU => ?_
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (hg.continuousAt.preimage_mem_nhds hU)
    obtain ⟨v, hv, h2, -⟩ := fresh h.nice (le_max_left 0 (r - ε / 2)) (max_lt hr0 (by linarith : r - ε / 2 < r))
    have hv0 : 0 ≤ v := (le_max_left _ _).trans hv.1.le
    refine ⟨gm a v, hb ?_, (h.hull_iff s.2 h2).2 ⟨v, ⟨hv0, hv.2.le.trans hr.2⟩, rfl⟩⟩
    have := (le_max_right 0 (r - ε / 2)).trans_lt hv.1
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hv.2]
  · intro hn
    have hcl : IsClosed (gm a ⁻¹' {(y : ℂ)}) := isClosed_singleton.preimage hg
    have hs : (s : ℝ) ∉ gm a ⁻¹' {(y : ℂ)} := fun e => hn ⟨s, ⟨s.2, le_rfl⟩, e⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl s hs
    set t : ℝ := s + ε / 2 with ht
    have hst : (s : ℝ) < t := by rw [ht]; linarith
    have ht0 : 0 ≤ t := s.2.trans hst.le
    have hnt : (y : ℂ) ∉ gm a '' Icc 0 t := by
      rintro ⟨r, hr, he⟩
      rcases le_total r s with h1 | h1
      · exact hn ⟨r, ⟨hr.1, h1⟩, he⟩
      · refine hb (show r ∈ Metric.ball (s : ℝ) ε from ?_) he
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.2]
    have hsub : closure (fwdHull a.realDriver t) ⊆ gm a '' Icc 0 t := by
      refine closure_minimal (fun u hu => ?_) (isCompact_Icc.image hg).isClosed
      exact (h.hull_iff ht0 hu.1).1 hu
    have h2 := InteractingSLE.RLC.G8Det.alive_of_notMem_closure hc (by rwa [h0]) ht0 fun h3 => hnt (hsub h3)
    refine lt_of_lt_of_le ?_ (QuantumZipper.ofReal_le_swallowTime ht0 h2)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (s.2.trans_lt hst)).2 hst

/-- A point farther out on the same side is swallowed later. -/
theorem visited_mono (h : Full a) {i : Side} {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) {s : ℝ} (hs : 0 ≤ s)
    (hy : ((i.sign * y : ℝ) : ℂ) ∈ gm a '' Icc 0 s) : ((i.sign * x : ℝ) : ℂ) ∈ gm a '' Icc 0 s := by
  have hc := real_cont h.nice
  have h0 := real_zero h.nice
  lift s to ℝ≥0 using hs
  have hi : ∀ z : ℝ, 0 < z → i.sign * z ≠ 0 := fun z hz => by cases i <;> simp [Side.sign, hz.ne']
  by_contra hn
  refine absurd hy ((alive_iff h (hi y (hx.trans_le hxy)) s).1 ?_)
  -- alive slightly later
  have h1 := (alive_iff h (hi x hx) s).2 hn
  unfold swallowTime at h1
  obtain ⟨_, ⟨T, ⟨hT, u, hu⟩, rfl⟩, h2⟩ := lt_sSup_iff.1 h1
  refine lt_of_lt_of_le h2 (QuantumZipper.ofReal_le_swallowTime hT ?_)
  cases i
  · have h3 := Pf.S22_G1l.isForwardSol_neg hu
    have h4 := Pf.S22_G1l.sol_of_le (W := fun s => -a.realDriver s) hc.neg (by simp [h0]) hT hx hxy (by simpa [Side.sign] using h3)
    obtain ⟨w, hw⟩ := h4
    have h5 := Pf.S22_G1l.isForwardSol_neg hw
    exact ⟨_, by simpa [Side.sign] using h5⟩
  · have h4 := Pf.S22_G1l.sol_of_le hc h0 hT hx hxy (by simpa [Side.sign] using hu)
    simpa [Side.sign] using h4

/-- **The chord for `K ≥ 8`.** Almost surely it visits every point of the open half-plane, and each rational real point once. -/
theorem ae_chord {K : ℝ} (hK : 8 ≤ K) :
    ∀ᵐ a ∂stageLaw K .bare, Full a ∧ ∀ q : ℚ, a.path.visits (realPt q) = 1 := by
  have hK4 : 4 < K := by linarith
  have hK0 : 0 < K := by linarith
  have hw : Word.bare.legal := N36_2Fin.bare_legal
  have hf : Word.bare.filling K := ⟨hw, fun s r _ => by
    rw [N36_2Fin.bare_cum]; unfold crit; linarith⟩
  have hl : Word.bare.nonneg := fun s r _ => by rw [N36_2Fin.bare_cum]
  have hp : AEMeasurable Stage.path (stageLaw K .bare) := PathMeasurable.aemeasurable_path hK0 hw.1
  have h1 := (n38_1 K .bare hK hf hl half (pt 0) pole id N17_2Close.stripChart_id).1
  have h2 : ∀ᵐ c ∂chordal K .bare, ∀ q : ℚ, c.visits (realPt q) = 1 := by
    refine ae_all_iff.2 fun q => ?_
    have := h1 (realPt q) (N19_1Rep.hopen.frontier_eq ▸ N4_5B.realPt_mem_frontier q)
    rwa [chordIn, N19_3Fin.inChart_id] at this
  filter_upwards [N6_5.ae_goodSt_legal hK0 hw, ae_of_ae_map hp (N38_1Fin.ae_fill hK hf), ae_of_ae_map hp h2] with a a1 a2 a3
  exact ⟨Full.of_trace (nice_of_goodSt a1) a2, a3⟩

end MoT.S22G6B
