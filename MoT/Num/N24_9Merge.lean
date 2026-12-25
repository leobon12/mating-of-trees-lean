import MoT.Num.N24_9Arcs

/-!
# 24.9: two arms have the same tail off the image

`Whole.merge`: if an arm of `u i` is off the image between the visits of `u i` and `u j` during a time interval, then it has a common tail with the arm of `u j` of the same
colour, from a time of this interval on. For the arm is covered there by the two arms of `u j` (`Smp.joint`), so it has a common arc with one of them (`baire`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N65_4Fin
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N59_1Fin (Ahead Loaded)

namespace MoT.Num.N24_9

open MoT.Num.N24_8

/-- `τ` is the stop of the bank of `u` of the colour `s`, read outward (after `z ↦ -1/z`): up to `τ` the bank is the arm, it does not meet infinity, and it ends on the real line. -/
structure Stp (C : Set Sample) (K : ℝ) (u : ℂ) (g : HField) (s : Side) (τ : ℝ) : Prop where
  stops : Stops C K (N59_1Fin.clean (Word.bare.outerSteps K)) s g univ (· ∈ s.ray) (outBank K .bare u g s) τ
  arm : (stoppedArm K .bare u g s).map exchange = (outBank K .bare u g s).part 0 τ
  np : ∀ t ∈ Icc (0 : ℝ) τ, (outBank K .bare u g s).run t ≠ pole
  start : (outBank K .bare u g s).run 0 = pt (-u⁻¹)
  end_ : ∃ y : ℝ, (outBank K .bare u g s).run τ = realPt y

namespace Stp

variable {C : Set Sample} {K : ℝ} {u : ℂ} {g : HField} {s : Side} {τ : ℝ} (h : Stp C K u g s τ)
include h

/-- The bank up to the stop is on the arm. -/
theorem mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) : exchange ((outBank K .bare u g s).run t) ∈ (stoppedArm K .bare u g s).trace := by
  have h1 : (outBank K .bare u g s).run t ∈ ((stoppedArm K .bare u g s).map exchange).trace := by
    rw [h.arm, N47_3Fin.trace_part _ le_rfl h.stops.time.1.le h.stops.time.2.le]; exact mem_image_of_mem _ ht
  rw [N67_1Fin.trace_map' N67_1Fin.ex_cont.continuousOn] at h1
  obtain ⟨x, hx, e⟩ := h1
  rwa [← e, N3_2.exchange_exchange]

/-- Each point of the arm is on the bank up to the stop. -/
theorem back {x : Sph} (hx : x ∈ (stoppedArm K .bare u g s).trace) : ∃ t ∈ Icc (0 : ℝ) τ, (outBank K .bare u g s).run t = exchange x := by
  have h1 : exchange x ∈ ((stoppedArm K .bare u g s).map exchange).trace := by
    rw [N67_1Fin.trace_map' N67_1Fin.ex_cont.continuousOn]; exact mem_image_of_mem _ hx
  rwa [h.arm, N47_3Fin.trace_part _ le_rfl h.stops.time.1.le h.stops.time.2.le] at h1

end Stp

namespace Whole

variable {C : Set Sample} {K : ℝ} {u : ℕ → ℂ} {g : HField} (h : Whole C K u g)
include h

/-- Each bank has its stop. -/
theorem stp (i : ℕ) (s : Side) : ∃ τ, Stp C K (u i) g s τ := by
  obtain ⟨-, τ, h2, h3⟩ := (h.seat i).main (hcA K) s univ
  have S := (h.seat i).sheet s
  obtain ⟨φ, hφ, hφs⟩ := S.pic
  have h0 : (outBank K .bare (u i) g s).run 0 = pt (-(u i)⁻¹) := by
    have := hφ.run 0 ⟨le_rfl, zero_le_one⟩
    rw [hφ.zero, S.start, N67_1Fin.out_zero (h.smp.up i)] at this; exact this
  have hnp : ∀ t ∈ Icc (0 : ℝ) τ, (outBank K .bare (u i) g s).run t ≠ pole := fun t ht => by
    rcases ht.1.eq_or_lt with e | h4
    · rw [← e, h0]; exact OnePoint.coe_ne_infty _
    · obtain ⟨r, hr, e⟩ := intermediate_value_Icc zero_le_one hφ.cts (show t ∈ Icc (φ 0) (φ 1) by rw [hφ.zero, hφ.one]; exact ⟨h4.le, ht.2.trans h2.time.2.le⟩)
      have r0 : 0 < r := lt_of_le_of_ne hr.1 fun e' => h4.ne (by rw [← e, ← e', hφ.zero])
      have r1 : r < 1 := lt_of_le_of_ne hr.2 fun e' => (ht.2.trans_lt h2.time.2).ne (by rw [← e, e', hφ.one])
      rw [← e, show (outBank K .bare (u i) g s).run (φ r) = _ from hφ.run r hr]
      exact S.npole r ⟨r0, r1⟩
  exact ⟨τ, h2, h3, hnp, h0, h2.real ⟨value _, mem_univ _, N74_1Full.pt_value (hnp τ ⟨h2.time.1.le, le_rfl⟩)⟩⟩

/-- The bank of `u i`, read outward, has the local description of `N24_8Core`. -/
theorem out_loc (i : ℕ) (s : Side) : Local C K .bare (N59_1Fin.clean (Word.bare.outerSteps K)) (fun j => -(u j)⁻¹) s g g univ (outBank K .bare (u i) g s) :=
  ((h.seat i).main (hcA K) s univ).1

/-- In each time interval an arm is in the open half-plane at some time. -/
theorem some_half {i : ℕ} {s : Side} {τ : ℝ} (S : Stp C K (u i) g s τ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ τ) :
    ∃ t ∈ Ioo a b, (outBank K .bare (u i) g s).run t ∈ half := by
  by_contra! hn
  set X := outBank K .bare (u i) g s with hX
  have hL := h.out_loc i s
  have hre : ∀ t ∈ Ioo a b, ∃ y : ℝ, X.run t = realPt y := fun t ht => by
    have hI : t ∈ Icc (0 : ℝ) τ := ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩
    rcases N7_3Fin.closed_cases (hL.sub (mem_image_of_mem _ ⟨hI.1, hI.2.trans S.stops.time.2.le⟩)) with h1 | h1 | h1
    · exact absurd h1 (hn t ht)
    · exact absurd h1 (S.np t hI)
    · exact h1
  have hc : ContinuousOn (fun t => (value (X.run t)).re) (Ioo a b) := fun t ht =>
    (Complex.continuous_re.continuousAt.comp ((WindSwap.continuousAt_value (S.np t ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩)).comp
      (N17_2Window.continuous_run X).continuousAt)).continuousWithinAt
  have hval : ∀ t ∈ Ioo a b, X.run t = realPt (value (X.run t)).re := fun t ht => by
    obtain ⟨y, hy⟩ := hre t ht
    rw [hy]; congr 1
  have hP : IsPreconnected ((fun t => (value (X.run t)).re) '' Ioo a b) := isPreconnected_Ioo.image _ hc
  -- two values
  have h1 := N67_1Fin.not_flat hL.len (a := a + (b - a) / 3) (b := b - (b - a) / 3) (by linarith) (by linarith) (by linarith [S.stops.time.2])
  have hsub : Icc (a + (b - a) / 3) (b - (b - a) / 3) ⊆ Ioo a b := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  unfold Curve.Nontrivial at h1
  rw [N47_3Fin.trace_part X (by linarith) (by linarith) (by linarith [S.stops.time.2])] at h1
  obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne⟩ := h1
  have hne' : (value (X.run x)).re ≠ (value (X.run y)).re := fun e => hne (by rw [hval x (hsub hx), hval y (hsub hy), e])
  have hr : ∃ q : ℚ, q ≠ 0 ∧ (q : ℝ) ∈ (fun t => (value (X.run t)).re) '' Ioo a b := by
    have key : ∀ p p' : ℝ, p < p' → p ∈ (fun t => (value (X.run t)).re) '' Ioo a b → p' ∈ (fun t => (value (X.run t)).re) '' Ioo a b →
        ∃ q : ℚ, q ≠ 0 ∧ (q : ℝ) ∈ (fun t => (value (X.run t)).re) '' Ioo a b := fun p p' hpp hp hp' => by
      obtain ⟨q, q1, q2⟩ := exists_rat_btwn hpp
      obtain ⟨q', q3, q4⟩ := exists_rat_btwn q2
      by_cases h0 : q = 0
      · exact ⟨q', fun e => by rw [h0, e] at q3; exact lt_irrefl _ q3, hP.ordConnected.out hp hp' ⟨(q1.trans q3).le, q4.le⟩⟩
      · exact ⟨q, h0, hP.ordConnected.out hp hp' ⟨q1.le, q2.le⟩⟩
    rcases lt_or_gt_of_ne hne' with h2 | h2
    · exact key _ _ h2 ⟨x, hsub hx, rfl⟩ ⟨y, hsub hy, rfl⟩
    · exact key _ _ h2 ⟨y, hsub hy, rfl⟩ ⟨x, hsub hx, rfl⟩
  obtain ⟨q, hq, t, ht, e⟩ := hr
  have h2 := S.mem (t := t) ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩
  rw [← hX, hval t ht, show (value (X.run t)).re = q from e, N68_3Fin.ex_real (by exact_mod_cast hq)] at h2
  exact h.smp.no_real (x := ((-q⁻¹ : ℚ) : ℝ)) (h.once _ (neg_ne_zero.2 (inv_ne_zero hq))) i s (by push_cast; exact h2)

variable {G : ∀ i : N62_4.DiskRadii, Word × Fld (N62_4.diskRadiiNest i).middle.inside → Curve}
  {Q : N62_4.DiskRadii → (ℕ → ℝ) × Curve → Curve} {R : ∀ i : N62_4.DiskRadii, (ℕ → ℝ) × HField → Fld (N62_4.diskRadiiNest i).middle.inside}

/-- **The tails of two arms which run together.** -/
theorem coal' (hk : flowing (dual K)) (hL : Loaded (dual K) C G Q R) {i j : ℕ} {s : Side} {τ τ' : ℝ} (S : Stp C K (u i) g s τ) (S' : Stp C K (u j) g s τ')
    {a a' : ℝ} (ha : a ∈ Ico (0 : ℝ) τ) (ha' : a' ∈ Ico (0 : ℝ) τ') (hA : Ahead (outBank K .bare (u i) g s) (outBank K .bare (u j) g s) a a') :
    (outBank K .bare (u i) g s).part a τ = (outBank K .bare (u j) g s).part a' τ' :=
  coal hk hL h.host.rays (h.out_loc i s) (h.out_loc j s) S.stops S'.stops S.np S'.np ha ha' hA

/-- **Two arms off the image have the same tail.** -/
theorem merge (hk : flowing (dual K)) (hL : Loaded (dual K) C G Q R) {i j : ℕ} {s : Side} {τ τ' : ℝ} (S : Stp C K (u i) g s τ) (S' : Stp C K (u j) g s τ')
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ τ)
    (hI : ∀ t ∈ Ioo a b, exchange ((outBank K .bare (u i) g s).run t) ∉ (plainFill K g).run '' uIcc (tm K (u i) g) (tm K (u j) g)) :
    ∃ t ∈ Ioo a b, ∃ t' ∈ Ioo (0 : ℝ) τ', (outBank K .bare (u i) g s).part t τ = (outBank K .bare (u j) g s).part t' τ' := by
  set X := outBank K .bare (u i) g s with hX
  have τ1 := S.stops.time
  obtain ⟨t₀, ht₀, hh₀⟩ := h.some_half S ha hab hb
  have t₀I : t₀ ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_lt ht₀.1, (ht₀.2.trans_le hb).trans τ1.2⟩
  obtain ⟨-, -, -, -, δ, hδ, hcδ, hiδ⟩ := h.arc i s t₀I hh₀
  -- a small interval about `t₀`
  have h1 : ∀ᶠ t in 𝓝 t₀, X.run t ∈ half ∧ t ∈ Ioo a b ∧ t ∈ Icc (t₀ - δ) (t₀ + δ) :=
    ((N17_2Window.continuous_run X).continuousAt.eventually (N17_2Far.isOpen_half.mem_nhds hh₀)).and (Filter.Eventually.and (p := fun t => t ∈ Ioo a b) (Ioo_mem_nhds ht₀.1 ht₀.2) (Icc_mem_nhds (by linarith) (by linarith)))
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have hs : ∀ t ∈ Icc (t₀ - ε / 2) (t₀ + ε / 2), X.run t ∈ half ∧ t ∈ Ioo a b ∧ t ∈ Icc (t₀ - δ) (t₀ + δ) := fun t ht =>
    h2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  choose σ Sσ using fun r => h.stp j r
  set Y := fun r => outBank K .bare (u j) g r with hY
  -- the countable cover
  let J := {n : Side × ℚ × ℚ // 0 < (n.2.1 : ℝ) ∧ (n.2.2 : ℝ) < σ n.1 ∧ ∀ v ∈ Icc (n.2.1 : ℝ) n.2.2, (Y n.1).run v ∈ half ∧
    InjOn (fun v => value ((Y n.1).run v)) (Icc (n.2.1 : ℝ) n.2.2)}
  let F : Option J → Set ℝ := fun o => o.elim (X.run ⁻¹' {pt (-(u j)⁻¹)}) fun n => X.run ⁻¹' ((Y n.1.1).run '' Icc (n.1.2.1 : ℝ) n.1.2.2)
  have hF : ∀ o, IsClosed (F o) := fun o => by
    cases o with
    | none => exact isClosed_singleton.preimage (N17_2Window.continuous_run X)
    | some n => exact ((isCompact_Icc.image (N17_2Window.continuous_run _)).isClosed).preimage (N17_2Window.continuous_run X)
  have hcov : Icc (t₀ - ε / 2) (t₀ + ε / 2) ⊆ ⋃ o, F o := fun t ht => by
    obtain ⟨k1, k2, -⟩ := hs t ht
    obtain ⟨r, hr⟩ := h.smp.joint (S.mem ⟨ha.trans k2.1.le, k2.2.le.trans hb⟩) (hI t k2)
    obtain ⟨v, hv, e⟩ := (Sσ r).back hr
    rw [N3_2.exchange_exchange] at e
    rcases hv.1.eq_or_lt with h3 | h3
    · refine mem_iUnion.2 ⟨none, ?_⟩
      show X.run t = _
      rw [← e, ← h3]; exact (Sσ r).start
    have h4 : v < σ r := lt_of_le_of_ne hv.2 fun h4 => by
      obtain ⟨y, hy⟩ := (Sσ r).end_
      rw [h4, hy] at e; rw [show X.run t = _ from e.symm] at k1; exact N7_3Fin.realPt_not_half _ k1
    have hvh : (Y r).run v ∈ half := by show (outBank K .bare (u j) g r).run v ∈ half; rw [e]; exact k1
    obtain ⟨-, -, -, -, d, hd, -, hid⟩ := h.arc j r ⟨h3, h4.trans (Sσ r).stops.time.2⟩ hvh
    have h5 : ∀ᶠ x in 𝓝 v, (Y r).run x ∈ half ∧ x ∈ Ioo 0 (σ r) ∧ x ∈ Icc (v - d) (v + d) :=
      ((N17_2Window.continuous_run _).continuousAt.eventually (N17_2Far.isOpen_half.mem_nhds hvh)).and (Filter.Eventually.and (p := fun x => x ∈ Ioo 0 (σ r)) (Ioo_mem_nhds h3 h4) (Icc_mem_nhds (by linarith) (by linarith)))
    obtain ⟨ε', hε', h6⟩ := Metric.eventually_nhds_iff.1 h5
    obtain ⟨p, p1, p2⟩ := exists_rat_btwn (show v - ε' < v by linarith)
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show v < v + ε' by linarith)
    have h7 : ∀ x ∈ Icc (p : ℝ) q, (Y r).run x ∈ half ∧ x ∈ Ioo 0 (σ r) ∧ x ∈ Icc (v - d) (v + d) := fun x hx =>
      h6 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
    refine mem_iUnion.2 ⟨some ⟨(r, p, q), (h7 p ⟨le_rfl, (p2.trans q1).le⟩).2.1.1, (h7 q ⟨(p2.trans q1).le, le_rfl⟩).2.1.2, fun x hx => ⟨(h7 x hx).1, hid.mono fun y hy => (h7 y hy).2.2⟩⟩, ?_⟩
    exact ⟨v, ⟨p2.le, q1.le⟩, e⟩
  obtain ⟨o, c, d, hc, hcd, hd, hsub⟩ := baire (by linarith) hF hcov
  have hs' : ∀ t ∈ Icc c d, X.run t ∈ half ∧ t ∈ Ioo a b ∧ t ∈ Icc (t₀ - δ) (t₀ + δ) := fun t ht => hs t ⟨hc.le.trans ht.1, ht.2.trans hd.le⟩
  have ix : InjOn (fun t => value (X.run t)) (Icc c d) := hiδ.mono fun t ht => (hs' t ht).2.2
  have mc : c ∈ Icc c d := ⟨le_rfl, hcd.le⟩
  have md : d ∈ Icc c d := ⟨hcd.le, le_rfl⟩
  cases o with
  | none => exact absurd (ix mc md (congrArg value ((hsub mc : X.run c = _).trans (hsub md : X.run d = _).symm))) hcd.ne
  | some n =>
    obtain ⟨⟨r, p, q⟩, n1, n2, n3⟩ := n
    obtain ⟨-, v₀, hv₀, -⟩ : X.run c ∈ half ∧ X.run c ∈ (Y r).run '' Icc (p : ℝ) q := ⟨(hs' c mc).1, hsub mc⟩
    obtain ⟨v, hv, e, hco⟩ := arc_in (x := fun t => value (X.run t)) (y := fun v => value ((Y r).run v)) hcd (hcδ.mono fun t ht => (hs' t ht).2.2) ix
      (fun v hv => ((WindSwap.continuousAt_value fun e => by
        obtain ⟨w, -, e'⟩ := (n3 v hv).1; exact OnePoint.coe_ne_infty w (e'.trans e)).comp (N17_2Window.continuous_run _).continuousAt).continuousWithinAt) (n3 v₀ hv₀).2
      fun t ht => by
        obtain ⟨v, hv, e⟩ : X.run t ∈ (Y r).run '' Icc (p : ℝ) q := hsub ht
        exact ⟨v, hv, congrArg value e⟩
    have k2 := (hs' c mc).2.1
    have hv0 : v ∈ Ioo 0 (σ r) := ⟨lt_of_lt_of_le n1 hv.1, lt_of_le_of_lt hv.2 n2⟩
    obtain ⟨rfl, hA⟩ := h.ahead (i := i) (j := j) (s := s) (r := r) ⟨ha.trans_lt k2.1, (k2.2.trans_le hb).trans τ1.2⟩
      ⟨hv0.1, hv0.2.trans (Sσ r).stops.time.2⟩ (hs' c mc).1 (n3 v hv).1 hco
    have e2 : (outBank K .bare (u j) g s).part 0 (σ s) = (outBank K .bare (u j) g s).part 0 τ' := (Sσ s).arm.symm.trans S'.arm
    have hσ : σ s = τ' := by
      have m1 := Ioo_subset_Icc_self (Sσ s).stops.time
      have m2 := Ioo_subset_Icc_self S'.stops.time
      rcases le_total (σ s) τ' with h9 | h9
      · exact (N56_9Fin.part_mid m1 m2 h9 le_rfl (h.out_loc j s).len e2).symm
      · exact N56_9Fin.part_mid m2 m1 h9 le_rfl (h.out_loc j s).len e2.symm
    exact ⟨c, k2, v, hσ ▸ hv0, h.coal' hk hL S S' ⟨ha.trans k2.1.le, k2.2.trans_le hb⟩ ⟨hv0.1.le, hσ ▸ hv0.2⟩ hA⟩

end Whole

end MoT.Num.N24_9
