import MoT.S29N1C
import MoT.S29N1E
import MoT.S29N1A
import MoT.S29N1B

/-!
# Piece 29.N1, part F: the time change for one gluing, and points of the chord (deterministic)

`exists_time`: the time change exists. `no_shift`: a chord read on two clocks of one gluing has one clock. `Glue.inj`: when the chord is at an interior
point of a bead at two times, then the contour is at the same point at these times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal

namespace MoT.S29N1

open MoT.For MoT.Zip MoT.Sk28 MoT.S28C1 MoT.S33J1

variable {γ : ℝ} {x : HField × Curve} {d : CutData} {φ : Side → Pos → Pos}

theorem ends_ofFun {q : ℝ → Sph} (hq : ContinuousOn q unitInterval) : (Curve.ofFun q).start = q 0 ∧ (Curve.ofFun q).finish = q 1 := by
  obtain ⟨ψ, hψ⟩ := N17_3Fin.clocked_fun hq
  have i0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  constructor
  · have h3 := hψ.run 0 i0
    have h4 : ψ 0 = 0 := by
      obtain ⟨s, hs, e⟩ := hψ.surj i0
      exact le_antisymm (e ▸ hψ.mono i0 hs hs.1) (hψ.maps i0).1
    rwa [h4] at h3
  · have h3 := hψ.run 1 i1
    have h4 : ψ 1 = 1 := by
      obtain ⟨s, hs, e⟩ := hψ.surj i1
      exact le_antisymm (hψ.maps i1).2 (by have h5 := hψ.mono hs i1 hs.2; rwa [e] at h5)
    rwa [h4] at h3

theorem block_ends (c : Curve) (U : Region) : (c.inBlock U).start = c.run (c.firstIn U) ∧ (c.inBlock U).finish = c.run (c.lastIn U) := by
  have h := ends_ofFun (q := fun s => c.run (c.firstIn U + (c.lastIn U - c.firstIn U) * s))
    ((N17_2Window.continuous_run _).comp (by fun_prop)).continuousOn
  have h1 : c.inBlock U = Curve.ofFun (fun s => c.run (c.firstIn U + (c.lastIn U - c.firstIn U) * s)) := rfl
  rw [h1, h.1, h.2]; constructor <;> congr 1 <;> ring

/-- **All beads.** -/
theorem Pre.beads (W : Pre γ x d φ) (hO : ∀ v w : ℝ≥0, v < w → ∃ q ∈ Ioo v w, OneVisit (forestOf γ x) q) :
    ∃ (T : ℝ → ℝ≥0) (t : ℝ≥0 ≃o ℝ≥0) (I : ℕ → Set ℝ≥0) (f : ℕ → ℝ≥0 → ℝ≥0), StrictMonoOn T (Ico 0 1) ∧ T '' Ico 0 1 = univ ∧
      (∀ r ∈ Ico (0 : ℝ) 1, x.2.run r = pt ((capOf x.2).η (T r))) ∧
      (∀ n, (mid γ (one x) n).isSome →
        BeadTimes γ x φ (d.piece n).F n (I n) (T '' Ioo (x.2.firstIn (d.piece n).U) (x.2.lastIn (d.piece n).U)) (f n) ∧ ∀ v ∈ I n, t v = f n v) ∧
      ∀ v w : ℝ≥0, v < w → ∃ q ∈ Ioo v w, ∃ n, (mid γ (one x) n).isSome ∧ q ∈ I n := by
  classical
  obtain ⟨T, T1, T2, T3⟩ := clock_time W.drives
  have hB : ∀ n, ∃ I f, (mid γ (one x) n).isSome →
      BeadTimes γ x φ (d.piece n).F n I (T '' Ioo (x.2.firstIn (d.piece n).U) (x.2.lastIn (d.piece n).U)) f := fun n => by
    by_cases hn : (mid γ (one x) n).isSome
    · obtain ⟨I, f, h⟩ := bead_times W T1 T3 hn; exact ⟨I, f, fun _ => h⟩
    · exact ⟨∅, id, fun h => absurd h hn⟩
  choose I f hB using hB
  have dense : ∀ v w : ℝ≥0, v < w → ∃ q ∈ Ioo v w, ∃ n, (mid γ (one x) n).isSome ∧ q ∈ I n := by
    intro v w hvw
    by_contra hcon
    push Not at hcon
    obtain ⟨q, hq, hq1⟩ := hO v w hvw
    obtain ⟨q', hq', hne⟩ : ∃ q' ∈ Ioo v w, q < q' := by
      obtain ⟨q', h1, h2⟩ := exists_between hq.2; exact ⟨q', ⟨hq.1.trans h1, h2⟩, h1⟩
    have hy : ∀ n, yAt γ x φ n q = yAt γ x φ n q' := fun n => by
      by_cases hn : (mid γ (one x) n).isSome
      · have B := hB n hn
        obtain ⟨i, hi⟩ := B.ne
        rcases B.off q (hcon q hq n hn) with h | h <;> rcases B.off q' (hcon q' hq' n hn) with h' | h'
        · exact h.1.trans h'.1.symm
        · exact absurd (⟨hq.1.trans (h.2 i hi), (h'.2 i hi).trans hq'.2⟩ : i ∈ Ioo v w) fun hh => hcon i hh n hn hi
        · exact absurd ((h.2 i hi).trans (hne.trans (h'.2 i hi))) (lt_irrefl _)
        · exact h.1.trans h'.1.symm
      · have hn' : ¬ (forget (mid γ (one x)) n).isSome := by rw [forget, RawChain.map]; simpa using hn
        exact ((pts_form (W.mem q)).2.1 n hn').trans ((pts_form (W.mem q')).2.1 n hn').symm
    have h1 : φ .left (contourPt γ bare (forestOf γ x .left) q) = φ .left (contourPt γ bare (forestOf γ x .left) q') := by
      rw [(pts_form (W.mem q)).1, (pts_form (W.mem q')).1]
      have : (φ .left (contourPt γ bare (forestOf γ x .left) q)).2.1 = (φ .left (contourPt γ bare (forestOf γ x .left) q')).2.1 := funext hy
      rw [this]
    exact hne.ne' (hq1 q' (W.same h1))
  let R : ℝ≥0 → ℝ≥0 → Prop := fun v b => ∃ n, (mid γ (one x) n).isSome ∧ v ∈ I n ∧ b = f n v
  obtain ⟨t, ht⟩ := exists_iso (R := R) (by
      rintro a _ a' _ ⟨n, hn, ha, rfl⟩ ⟨m, hm, ha', rfl⟩
      by_cases hnm : n = m
      · subst hnm; exact ((hB n hn).mono.lt_iff_lt ha ha').symm
      · have im : ∀ k, (mid γ (one x) k).isSome → ∀ v ∈ I k, f k v ∈ T '' Ioo (x.2.firstIn (d.piece k).U) (x.2.lastIn (d.piece k).U) := fun k hk v hv =>
          (hB k hk).img ▸ mem_image_of_mem _ hv
        rcases W.lab_ne hn hm hnm with h | h
        · exact iff_of_true (BeadTimes.before W (hB n hn) (hB m hm) hn h a ha a' ha') (W.order T1 hn hm h _ (im n hn a ha) _ (im m hm a' ha'))
        · exact iff_of_false (BeadTimes.before W (hB m hm) (hB n hn) hm h a' ha' a ha).not_gt (W.order T1 hm hn h _ (im m hm a' ha') _ (im n hn a ha)).not_gt)
    (fun v w h => by obtain ⟨q, hq, n, hn, hqn⟩ := dense v w h; exact ⟨q, hq, f n q, n, hn, hqn, rfl⟩)
    (fun v w h => by
      obtain ⟨r, hr, rfl⟩ : v ∈ T '' Ico 0 1 := T2 ▸ mem_univ v
      obtain ⟨r', hr', rfl⟩ : w ∈ T '' Ico 0 1 := T2 ▸ mem_univ w
      have hrr : r < r' := (T1.lt_iff_lt hr hr').1 h
      obtain ⟨p, hp, ρ, h1, h2⟩ := W.shape.dense r r' hr.1 hrr hr'.2.le
      obtain ⟨m, h3, -, h4⟩ := W.list.2.2.1 0 0 x.1 (fun _ => x.2) (by simp [one, RawChain.single]) p hp
      have hm := (W.out_some m).1 h3
      have h5 : T ρ ∈ T '' Ioo (x.2.firstIn (d.piece m).U) (x.2.lastIn (d.piece m).U) := ⟨ρ, by rw [h4]; exact h2, rfl⟩
      rw [← (hB m hm).img] at h5
      obtain ⟨a, ha, e⟩ := h5
      have hρ : ρ ∈ Ico (0 : ℝ) 1 := ⟨hr.1.trans h1.1.le, h1.2.trans hr'.2⟩
      exact ⟨T ρ, ⟨T1 hr hρ h1.1, T1 hρ hr' h1.2⟩, a, m, hm, ha, e.symm⟩)
  exact ⟨T, t, I, f, T1, T2, T3, fun n hn => ⟨hB n hn, fun v hv => ht v _ ⟨n, hn, hv, rfl⟩⟩, dense⟩

/-- **Existence.** -/
theorem Pre.exists_time (W : Pre γ x d φ) (hO : ∀ v w : ℝ≥0, v < w → ∃ q ∈ Ioo v w, OneVisit (forestOf γ x) q) : ∃ t, ContourTime γ x t := by
  obtain ⟨T, t, I, f, -, -, -, h, -⟩ := W.beads hO
  refine ⟨t, t.continuous, t.strictMono, t.map_bot, t.tendsto_atTop, d, φ, W.list, W.out, W.weld, fun n l g b hn => ⟨W.cross n l g b hn, fun v => ?_⟩⟩
  intro y h0 h1
  have hs : (mid γ (one x) n).isSome := by rw [hn]; rfl
  obtain ⟨B, h2⟩ := h n hs
  have hv : v ∈ I n := by
    by_contra hv
    rcases B.off v hv with h | h
    · exact h0 h.1
    · exact h1 h.1
  rw [h2 v hv]; exact B.val v hv

/-- A chord does not look the same after a change of time. -/
theorem no_shift {a : Stage} {c : Curve} (h : Drives a c) (g : ℝ≥0 ≃o ℝ≥0) (hg : ∀ r, a.η (g r) = a.η r) (r : ℝ≥0) : g r = r := by
  have key : ∀ g : ℝ≥0 ≃o ℝ≥0, (∀ r, a.η (g r) = a.η r) → ∀ r, ¬ r < g r := by
    intro g hg r hr
    have hη := S29N0.eta_cont h
    have hit : ∀ k r', a.η (g^[k] r') = a.η r' := fun k => by
      induction k with
      | zero => intro r'; rfl
      | succ k ih => intro r'; rw [Function.iterate_succ_apply', hg, ih]
    have hm : Monotone fun k => g^[k] r := monotone_nat_of_le_succ fun k => by
      show g^[k] r ≤ g^[k + 1] r
      rw [Function.iterate_succ_apply]; exact (g.monotone.iterate k) hr.le
    have hsq : ∀ r' ∈ Icc r (g r), ∀ k, g^[k] r ≤ g^[k] r' ∧ g^[k] r' ≤ g^[k + 1] r := fun r' hr' k =>
      ⟨(g.monotone.iterate k) hr'.1, by rw [Function.iterate_succ_apply]; exact (g.monotone.iterate k) hr'.2⟩
    have hconst : ∀ r' ∈ Icc r (g r), a.η r' = a.η r := by
      rcases tendsto_atTop_of_monotone hm with h1 | ⟨l, h1⟩
      · exfalso
        have h2 := (h.gen.2.2.2 h.life).comp h1
        have h3 : (pt ∘ a.η) ∘ (fun k => g^[k] r) = fun _ => pt (a.η r) := funext fun k => congrArg pt (hit k r)
        rw [h3] at h2
        exact OnePoint.coe_ne_infty _ (tendsto_nhds_unique tendsto_const_nhds h2)
      · have hl : ∀ r' ∈ Icc r (g r), a.η r' = a.η l := fun r' hr' => by
          have h2 : Tendsto (fun k => g^[k] r') atTop (𝓝 l) :=
            tendsto_of_tendsto_of_tendsto_of_le_of_le h1 (h1.comp (tendsto_add_atTop_nat 1)) (fun k => (hsq r' hr' k).1) fun k => (hsq r' hr' k).2
          have h3 := (hη.tendsto l).comp h2
          have h4 : a.η ∘ (fun k => g^[k] r') = fun _ => a.η r' := funext fun k => hit k r'
          rw [h4] at h3
          exact tendsto_nhds_unique tendsto_const_nhds h3
        exact fun r' hr' => (hl r' hr').trans (hl r ⟨le_rfl, hr.le⟩).symm
    obtain ⟨v, hv, h1⟩ := no_stop h hr
    exact h1 (hconst v ⟨hv.1.le, hv.2.le⟩)
  refine le_antisymm (not_lt.1 (key g hg r)) (not_lt.1 fun h1 => key g.symm (fun s => ?_) r ?_)
  · have := hg (g.symm s); rw [g.apply_symm_apply] at this; exact this.symm
  · rw [← g.lt_iff_lt, g.apply_symm_apply]; exact h1

variable {t : ℝ≥0 → ℝ≥0}

theorem _root_.MoT.S33J1.Glue.pre (W : Glue γ x t d φ) (hs : NoSimplePiece x.2) : Pre γ x d φ :=
  ⟨W.drives, W.shape, hs, W.list, W.out, W.weld, fun n l g b h => (W.bead n l g b h).1⟩

/-- **Two visits of an interior point of a bead.** -/
theorem _root_.MoT.S33J1.Glue.inj (W : Glue γ x t d φ) (hs : NoSimplePiece x.2) (hO : ∀ v w : ℝ≥0, v < w → ∃ q ∈ Ioo v w, OneVisit (forestOf γ x) q)
    {n : ℕ} (hn : (mid γ (one x) n).isSome) {v v' : ℝ≥0} (h0 : yAt γ x φ n v ≠ pt 0) (h1 : yAt γ x φ n v ≠ pole)
    (e : (capOf x.2).η (t v') = (capOf x.2).η (t v)) : Relation.EqvGen (SameVisit (forestOf γ x)) v v' := by
  have P := W.pre hs
  obtain ⟨T, t0, I, f, T1, T2, T3, hB, hd⟩ := P.beads hO
  have inI : ∀ n, (mid γ (one x) n).isSome → ∀ v, yAt γ x φ n v ≠ pt 0 → yAt γ x φ n v ≠ pole → v ∈ I n := fun n hn v h0 h1 => by
    by_contra hv
    rcases (hB n hn).1.off v hv with h | h
    · exact h0 h.1
    · exact h1 h.1
  have hη := S29N0.eta_cont W.drives
  -- the two time changes are one
  have ht : ∀ v, t0 v = t v := by
    let t1 : ℝ≥0 ≃o ℝ≥0 := StrictMono.orderIsoOfSurjective t W.time.mono (W.time.cont.surjective W.time.top (by
      rw [show (atBot : Filter ℝ≥0) = pure 0 from OrderBot.atBot_eq ℝ≥0, tendsto_pure_left]
      intro s hs; rw [W.time.zero]; exact hs))
    have e1 : (capOf x.2).η ∘ t0 = (capOf x.2).η ∘ t := by
      refine Continuous.ext_on (s := {v | (capOf x.2).η (t0 v) = (capOf x.2).η (t v)}) ?_ (hη.comp t0.continuous) (hη.comp W.time.cont) fun v hv => hv
      refine dense_iff_exists_between.2 fun v w hvw => ?_
      obtain ⟨q, hq, n, hn, hqn⟩ := hd v w hvw
      obtain ⟨q', h1, -, h2, h3⟩ := (hB n hn).1.near isOpen_Ioo hqn hq
      refine ⟨q', ?_, h1.2⟩
      obtain ⟨⟨l, g, b⟩, hn'⟩ := Option.isSome_iff_exists.1 hn
      have h4 := (W.bead n l g b hn').2 q' h2 h3
      have h5 := (hB n hn).1.val q' h1.1
      rw [← (hB n hn).2 q' h1.1] at h5
      exact pt_inj (h5.trans h4.symm)
    have h2 := no_shift W.drives (t1.symm.trans t0) fun r => by
      have := congrFun e1 (t1.symm r)
      have h3 : t (t1.symm r) = r := t1.apply_symm_apply r
      simp only [Function.comp, h3] at this
      exact this
    intro v
    have h3 := h2 (t1 v)
    simp only [OrderIso.trans_apply, OrderIso.symm_apply_apply] at h3
    exact h3
  rw [← ht, ← ht] at e
  obtain ⟨B, hBt⟩ := hB n hn
  obtain ⟨⟨l, g, b⟩, hn'⟩ := Option.isSome_iff_exists.1 hn
  obtain ⟨hp, -⟩ := W.piece hn'
  have hi := S28C3.piece_inj W.shape hp
  have hv := inI n hn v h0 h1
  have hyc : ∀ v, yAt γ x φ n v ∈ closure half := fun v => by
    obtain ⟨θ, -, t2, t3, -, -, t6⟩ := W.weld.chord n l g b hn'
    have t0 : 0 ≤ θ v := by rw [← t3]; exact t2 zero_le
    rw [show yAt γ x φ n v = (b 0).run (θ v) from t6 v]
    rcases le_total (θ v) 1 with h' | h'
    · exact (P.cross n l g b hn').1.2.2 ⟨_, ⟨t0, h'⟩, rfl⟩
    · rw [run_ge h']; exact (P.cross n l g b hn').1.2.2 ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hval : pt ((capOf x.2).η (t0 v)) = (d.piece n).F (yAt γ x φ n v) := by rw [hBt v hv]; exact B.val v hv
  have hJ : t0 v ∈ T '' Ioo (x.2.firstIn (d.piece n).U) (x.2.lastIn (d.piece n).U) := by rw [hBt v hv, ← B.img]; exact mem_image_of_mem _ hv
  obtain ⟨r, hr, er⟩ := hJ
  obtain ⟨r', hr', er'⟩ : t0 v' ∈ T '' Ico 0 1 := T2 ▸ mem_univ _
  have hρ1 : ∀ ρ ∈ Ioo (x.2.firstIn (d.piece n).U) (x.2.lastIn (d.piece n).U), ρ ∈ Ico (0 : ℝ) 1 := fun r hr => by
    have hne : (x.2.inRegion (d.piece n).U).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      have := hr.1.trans hr.2
      simp only [Curve.firstIn, Curve.lastIn, h, Real.sInf_empty, Real.sSup_empty, lt_irrefl] at this
    exact ⟨(le_csInf hne fun r hr => hr.1.1).trans hr.1.le, hr.2.trans_le (csSup_le hne fun r hr => hr.1.2)⟩
  have hr1 := hρ1 r hr
  have hrun : x.2.run r' = x.2.run r := by rw [T3 r' hr', T3 r hr1, er, er', e]
  have hblock := visit_block W.shape hs P.ends hp hr ⟨hr'.1, hr'.2.le⟩ hrun
  obtain ⟨-, k1, k2, -⟩ := W.shape.through _ hp
  rw [(block_ends _ _).1] at k1
  rw [(block_ends _ _).2] at k2
  have hF0 : (d.piece n).F (yAt γ x φ n v) = x.2.run r' := by rw [hrun, T3 r hr1, er, hval]
  have hm0 : pt 0 ∈ closure half := by have := N9_8.realPt_mem_closure_half 0; rwa [realPt, Complex.ofReal_zero] at this
  have hm1 : pole ∈ closure half := N1_1.pole_mem_closure_half
  have hv' : v' ∈ I n := by
    by_contra hv'
    have hJr : ∀ ρ ∈ Ioo (x.2.firstIn (d.piece n).U) (x.2.lastIn (d.piece n).U), ∃ i ∈ I n, t0 i = T ρ := fun ρ hρ => by
      have : T ρ ∈ T '' Ioo (x.2.firstIn (d.piece n).U) (x.2.lastIn (d.piece n).U) := ⟨ρ, hρ, rfl⟩
      rw [← B.img] at this
      obtain ⟨i, hi, e⟩ := this; exact ⟨i, hi, by rw [hBt i hi, e]⟩
    rcases B.off v' hv' with h | h
    · have h2 : r' = x.2.firstIn (d.piece n).U := by
        refine le_antisymm (not_lt.1 fun hlt => ?_) hblock.1
        obtain ⟨ρ, k3, k4⟩ := exists_between (lt_min hlt (hr.1.trans hr.2))
        have hρ : ρ ∈ Ioo (x.2.firstIn (d.piece n).U) (x.2.lastIn (d.piece n).U) := ⟨k3, k4.trans_le (min_le_right _ _)⟩
        obtain ⟨i, hi', e2⟩ := hJr ρ hρ
        have k5 := t0.strictMono (h.2 i hi')
        rw [e2, ← er', T1.lt_iff_lt hr' (hρ1 ρ hρ)] at k5
        exact lt_asymm k5 (k4.trans_le (min_le_left _ _))
      rw [h2, k1] at hF0
      exact h0 (hi (hyc v) hm0 hF0)
    · have h2 : r' = x.2.lastIn (d.piece n).U := by
        refine le_antisymm hblock.2 (not_lt.1 fun hlt => ?_)
        obtain ⟨ρ, k3, k4⟩ := exists_between (max_lt hlt (hr.1.trans hr.2))
        have hρ : ρ ∈ Ioo (x.2.firstIn (d.piece n).U) (x.2.lastIn (d.piece n).U) := ⟨(le_max_right _ _).trans_lt k3, k4⟩
        obtain ⟨i, hi', e2⟩ := hJr ρ hρ
        have k5 := t0.strictMono (h.2 i hi')
        rw [e2, ← er', T1.lt_iff_lt (hρ1 ρ hρ) hr'] at k5
        exact lt_asymm k5 ((le_max_left _ _).trans_lt k3)
      rw [h2, k2] at hF0
      exact h1 (hi (hyc v) hm1 hF0)
  have hval' : pt ((capOf x.2).η (t0 v')) = (d.piece n).F (yAt γ x φ n v') := by rw [hBt v' hv']; exact B.val v' hv'
  have hy : yAt γ x φ n v' = yAt γ x φ n v := hi (hyc v') (hyc v) (by rw [← hval, ← hval', e])
  refine P.same (s := .left) (s' := .left) ?_
  rw [P.yAt_bead h0 h1, P.yAt_bead (hy ▸ h0) (hy ▸ h1), hy]

end MoT.S29N1
