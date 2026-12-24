import IGBlueprint.Lib.N38_1FinDn
import IGBlueprint.Lib.N51_3FinFlt
import IGBlueprint.Lib.N47_2FinBanGap
import MoT.S28C1B

/-!
# Piece 28.C1, E: the times at which `c` runs through the pieces

`Timed c c' φ`: the strictly increasing clock which carries `c` to `c' = c.map exchange`. `span`: for a gap `C` with image `U`, the curve
`c` is in `U` for the first time at the time `s` and for the last time at `t`, which are the times of the entrance and the exit.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal

namespace MoT.S28C1

open MoT.For
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun homeo_run part_move)

local notation "I" => unitInterval

/-- The clock from `c` to `c.map exchange`. -/
structure Timed (c : Curve) (φ : ℝ → ℝ) : Prop where
  clock : Clocked (c.map exchange) (exH ∘ c.run) φ
  strict : StrictMonoOn φ I

theorem exists_timed {c : Curve} (hc : c.start ≠ c.finish) : ∃ φ, Timed c φ := by
  obtain ⟨φ, hφ⟩ := clocked_fun (homeo_run (c := c) exH)
  refine ⟨φ, hφ, fun s hs t ht hst => ?_⟩
  obtain ⟨u, h1, h2, h3⟩ := N38_1Fin.no_pause hc (s := ⟨s, hs⟩) (t := ⟨t, ht⟩) hst
  have h1' : s ≤ u := h1
  have h2' : (u : ℝ) ≤ t := h2
  have hne : c.run u ≠ c.run s := by
    rw [N1_2.run_eq_rep c u, N1_2.run_eq_rep c ⟨s, hs⟩]; exact h3
  have hlt : s < u := lt_of_le_of_ne h1' fun e => hne (by rw [e])
  exact (hφ.lt_of hs u.2 hlt fun e => hne (exH.injective e).symm).trans_le (hφ.mono u.2 ht h2')

variable {L R c : Curve} {C D : Chamber} {φ : ℝ → ℝ} {s t : ℝ}

/-- The interval of `c` in a gap: `s`, `t` are the times of the entrance and the exit. -/
structure Span (c : Curve) (C : Chamber) (φ : ℝ → ℝ) (s t : ℝ) : Prop where
  s_mem : s ∈ I
  t_mem : t ∈ I
  lt : s < t
  first : φ s = C.first (c.map exchange)
  last : φ t = C.last (c.map exchange)
  at_s : c.run s = exH C.enter
  at_t : c.run t = exH C.leave
  sub : c.run '' Icc s t ⊆ closure (exH '' C.U)
  rim : frontier (exH '' C.U) ⊆ c.run '' Icc s t

theorem exists_span (h : frontierOrder L R (c.map exchange)) (hφ : Timed c φ) (hC : C.gap L R) : ∃ s t, Span c C φ s t := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := (h.2.2.2.2.2.2.2.1.1 C hC).2
  have e1 := N17_2Step.firstTime_spec h1
  have e2 := N17_2Step.firstTime_spec h2
  obtain ⟨s, hs, es⟩ := hφ.clock.surj e1.1
  obtain ⟨t, ht, et⟩ := hφ.clock.surj e2.1
  have hlt : s < t := (hφ.strict.lt_iff_lt hs ht).1 (by rw [es, et]; exact h3)
  have r1 : c.run s = exH C.enter := by
    rw [← e1.2, ← es, hφ.clock.run s hs]; exact (exH_exH _).symm
  have r2 : c.run t = exH C.leave := by
    rw [← e2.2, ← et, hφ.clock.run t ht]; exact (exH_exH _).symm
  have him : (C.piece (c.map exchange)).trace = exH '' (c.run '' Icc s t) := by
    show (Curve.between _ _ _).trace = _
    rw [N47_2Fin.trace_between ⟨h1, h2, h3.le⟩, ← es, ← et, ← image_comp]
    exact (hφ.clock.image hs ht hlt.le).antisymm (hφ.clock.image' hs ht)
  rw [him] at h4 h5
  refine ⟨s, t, hs, ht, hlt, es, et, r1, r2, ?_, ?_⟩
  · have := image_mono (f := exH) h4
    rwa [exH_image_image, exH.image_closure] at this
  · have := image_mono (f := exH) h5
    rwa [exH_image_image, exH.image_frontier] at this

/-- In the open region of a gap the curve is only during the interval of the gap. -/
theorem Span.only (hS : Span c C φ s t) (h : frontierOrder L R (c.map exchange)) (hφ : Timed c φ) (hC : C.gap L R) {r : ℝ}
    (hr : r ∈ I) (hu : c.run r ∈ exH '' C.U) : r ∈ Icc s t := by
  obtain ⟨x, hx, e⟩ := hu
  have hxt : (c.map exchange).run (φ r) = x := by
    rw [hφ.clock.run r hr]; show exH (c.run r) = x; rw [← e, exH_exH]
  obtain ⟨q, hq, hq1, hq2, hU⟩ := N17_3Fin.between_iff.1 hC.2.1
  have hoff : x ∉ L.trace ∩ R.trace := fun hn => by
    rw [hU] at hx; exact (connectedComponentIn_subset _ _ hx).2 (Or.inl hn.2)
  obtain ⟨D, ⟨hD, hxD, hDt⟩, -⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2 x ⟨⟨φ r, hφ.clock.maps hr, hxt⟩, hoff⟩
  have hopen : IsOpen C.U := (N17_3Fin.chart_spec hC.1).1.1.1.2.1.1
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hxD _ hopen hx
  obtain ⟨q', -, -, -, hU'⟩ := N17_3Fin.between_iff.1 hD.2.1
  have hCD : C = D := N17_1Fin.frontier_unique h hC hD (by
    rw [hU] at hy1 ⊢; rw [hU'] at hy2 ⊢; exact (connectedComponentIn_eq hy1).trans (connectedComponentIn_eq hy2).symm)
  have h1 := hDt ⟨hφ.clock.maps hr, hxt⟩
  rw [← hCD] at h1
  have h2 : C.first (c.map exchange) ≤ φ r ∧ φ r ≤ C.last (c.map exchange) := h1
  rw [← hS.first, ← hS.last] at h2
  exact ⟨(hφ.strict.le_iff_le hS.s_mem hr).1 h2.1, (hφ.strict.le_iff_le hr hS.t_mem).1 h2.2⟩

/-- A curve without simple pieces does not run in the union of two simple curves. -/
theorem not_two (hc : NoSimplePiece c) {A B : Curve} (hA : A.Simple) (hB : B.Simple) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ 1) : ∃ r ∈ Ioo u v, c.run r ∉ A.trace ∪ B.trace := by
  by_contra! hn
  have one : ∀ {a b : ℝ} {A : Curve}, A.Simple → u ≤ a → a < b → b ≤ v → ∃ r ∈ Ioo a b, c.run r ∉ A.trace := by
    intro a b A hA hua hab hbv
    by_contra! hn
    obtain ⟨a', ha1, ha2⟩ := exists_between hab
    obtain ⟨b', hb1, hb2⟩ := exists_between ha2
    refine hc a' b' (hu.trans (hua.trans ha1.le)) hb1 (hb2.trans_le (hbv.trans hv)) A hA ?_
    rw [N15_1.trace_part c (hu.trans (hua.trans ha1.le)) hb1.le (hb2.le.trans (hbv.trans hv))]
    rintro _ ⟨r, hr, rfl⟩
    exact hn r ⟨ha1.trans_le hr.1, hr.2.trans_lt hb2⟩
  obtain ⟨r, hr, hrA⟩ := one hA le_rfl huv le_rfl
  have ho : IsOpen (c.run ⁻¹' A.traceᶜ) := (N9_8.isClosed_trace A).isOpen_compl.preimage (N17_2Window.continuous_run c)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (ho.inter isOpen_Ioo) r ⟨hrA, hr⟩
  have hin : ∀ x ∈ Ioo (r - ε) (r + ε), c.run x ∉ A.trace ∧ x ∈ Ioo u v := fun x hx =>
    hb (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
  have h1 := (hin (r - ε / 2) ⟨by linarith, by linarith⟩).2
  have h2 := (hin (r + ε / 2) ⟨by linarith, by linarith⟩).2
  obtain ⟨x, hx, hxB⟩ := one hB h1.1.le (by linarith : r - ε / 2 < r + ε / 2) h2.2.le
  obtain ⟨h3, h4⟩ := hin x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact (hn x h4).elim h3 hxB

/-- During the interval of a gap the curve is in the open region at a dense set of times. -/
theorem Span.often (hS : Span c C φ s t) (h : frontierOrder L R (c.map exchange)) (hC : C.gap L R) (hc : NoSimplePiece c)
    {u v : ℝ} (hu : s ≤ u) (huv : u < v) (hv : v ≤ t) : ∃ r ∈ Ioo u v, c.run r ∈ exH '' C.U := by
  have gL := N6_5Fin.good_changeEnds ⟨h.1, h.2.2.1⟩
  have gR := N6_5Fin.good_changeEnds ⟨h.2.1, h.2.2.2.1⟩
  obtain ⟨r, hr, hn⟩ := not_two hc gL.1 gR.1 (hS.s_mem.1.trans hu) huv (hv.trans hS.t_mem.2)
  refine ⟨r, hr, ?_⟩
  by_contra hno
  have h1 := hS.sub (mem_image_of_mem _ ⟨hu.trans hr.1.le, hr.2.le.trans hv⟩)
  have h2 : c.run r ∈ frontier (exH '' C.U) := ⟨h1, fun hi => hno (interior_subset hi)⟩
  rw [← exH.image_frontier, hC.2.2.2.2.1, image_union] at h2
  rw [N6_6Pocket.trace_changeEnds, N6_6Pocket.trace_changeEnds] at hn
  exact hn (h2.imp (fun h3 => image_mono (N47_2Fin.between_sub hC.2.2.1) h3) fun h3 => image_mono (N47_2Fin.between_sub hC.2.2.2.1) h3)

theorem Span.firstIn (hS : Span c C φ s t) (h : frontierOrder L R (c.map exchange)) (hφ : Timed c φ) (hC : C.gap L R)
    (hc : NoSimplePiece c) : c.firstIn (exH '' C.U) = s := by
  have hl : ∀ r ∈ c.inRegion (exH '' C.U), s ≤ r := fun r hr => (hS.only h hφ hC hr.1 hr.2).1
  have hS' : ∀ v, s < v → ∃ r ∈ c.inRegion (exH '' C.U), r < v := fun v hv => by
    obtain ⟨r, hr, hrU⟩ := hS.often h hC hc le_rfl (lt_min hv hS.lt) (min_le_right _ _)
    exact ⟨r, ⟨⟨hS.s_mem.1.trans hr.1.le, (hr.2.le.trans (min_le_right _ _)).trans hS.t_mem.2⟩, hrU⟩, hr.2.trans_le (min_le_left _ _)⟩
  have hne : (c.inRegion (exH '' C.U)).Nonempty := by obtain ⟨r, hr, -⟩ := hS' t hS.lt; exact ⟨r, hr⟩
  exact csInf_eq_of_forall_ge_of_forall_gt_exists_lt hne hl hS'

theorem Span.lastIn (hS : Span c C φ s t) (h : frontierOrder L R (c.map exchange)) (hφ : Timed c φ) (hC : C.gap L R)
    (hc : NoSimplePiece c) : c.lastIn (exH '' C.U) = t := by
  have hl : ∀ r ∈ c.inRegion (exH '' C.U), r ≤ t := fun r hr => (hS.only h hφ hC hr.1 hr.2).2
  have hS' : ∀ v, v < t → ∃ r ∈ c.inRegion (exH '' C.U), v < r := fun v hv => by
    obtain ⟨r, hr, hrU⟩ := hS.often h hC hc (le_max_right v s) (max_lt hv hS.lt) le_rfl
    exact ⟨r, ⟨⟨hS.s_mem.1.trans ((le_max_right _ _).trans hr.1.le), hr.2.le.trans hS.t_mem.2⟩, hrU⟩, (le_max_left _ _).trans_lt hr.1⟩
  have hne : (c.inRegion (exH '' C.U)).Nonempty := by obtain ⟨r, hr, -⟩ := hS' s hS.lt; exact ⟨r, hr⟩
  exact csSup_eq_of_forall_le_of_forall_lt_exists_gt hne hl hS'

/-- **The part of `c` in a gap, seen from the other end, is the piece of the library.** -/
theorem Span.block (hS : Span c C φ s t) (h : frontierOrder L R (c.map exchange)) (hφ : Timed c φ) (hC : C.gap L R)
    (hc : NoSimplePiece c) : (c.inBlock (exH '' C.U)).map exchange = C.piece (c.map exchange) := by
  show (c.part (c.firstIn _) (c.lastIn _)).map exchange = (c.map exchange).part (C.first _) (C.last _)
  rw [hS.firstIn h hφ hC hc, hS.lastIn h hφ hC hc, ← hS.first, ← hS.last,
    hφ.clock.part (homeo_run exH) hS.s_mem hS.t_mem hS.lt.le (hφ.strict hS.s_mem hS.t_mem hS.lt)]
  exact (part_move c exH s t).symm

theorem Span.start (hS : Span c C φ s t) : (c.part s t).start = exH C.enter ∧ (c.part s t).finish = exH C.leave ∧
    (c.part s t).trace ⊆ closure (exH '' C.U) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hS.at_s]; exact (N51_3Fin.part_ends c s t).1
  · rw [← hS.at_t]; exact (N51_3Fin.part_ends c s t).2
  · rw [N15_1.trace_part c hS.s_mem.1 hS.lt.le hS.t_mem.2]; exact hS.sub

end MoT.S28C1
