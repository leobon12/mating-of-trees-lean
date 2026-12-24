import MoT.Pf.S20_N5a
import MoT.Pf.S21_F0
import MoT.SfcConeDef

/-!
# 20.N20.5: the coded tree

The one estimate: walks from marks, followed for a length that tends to zero, end at the image of the limit of the
marks. A mark `u` just after the limit time `σ` is fixed; the walk from `s_n` runs inside `η([s_n,u])` up to the merger
with the walk from `u` and then along the walk from `u`, from a length which converges. So `glue` follows with marks
tending to the two ends, `contMap` from `glue` by compactness, and `ray` with marks tending to the last time at the
level; `dist` and `net` are the minimum formula.

Inputs, as hypotheses: the quantum clock, Lemma 18.1, Theorem 19.3, 20.N20.1 and 20.N20.4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint

namespace MoT.Pf.S20_N5

open MoT.Sfc IGBlueprint.Lib

/-- What is used of the walks from the marks. -/
structure Walks (η : ℝ → ℂ) (Z : ℝ → ℝ) (S : Set ℝ) (A : ℝ → Curve) (ν : ℝ → Measure ℝ) : Prop where
  η_cont : Continuous η
  Z_cont : Continuous Z
  low : ∀ M T : ℝ, (∃ t, T < t ∧ Z t < M) ∧ (∃ t, t < T ∧ Z t < M)
  dense : ∀ a b : ℝ, a < b → ∃ u ∈ S, u ∈ Ioo a b
  good : ∀ t ∈ S, Good (ν t)
  start : ∀ t ∈ S, (A t).run 0 = pt (η t)
  finish : ∀ t ∈ S, (A t).run 1 = pole
  once : ∀ t ∈ S, ∀ x ∈ unitInterval, (A t).run x = pole → x = 1
  inj : ∀ s ∈ S, ∀ t ∈ S, η s = η t → s = t
  merge : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → IsLeast ((A s).tailPairs (A t)) ((A s).merger (A t))
  tails : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ∀ p ∈ (A s).tailPairs (A t),
    ν s (Icc ((A s).merger (A t)).1 p.1) = ν t (Icc ((A s).merger (A t)).2 p.2)
  contain : ∀ s ∈ S, ∀ t ∈ S, s < t → (A s).run '' Icc 0 ((A s).merger (A t)).1 ⊆ pt '' (η '' Icc s t)
  height : ∀ s ∈ S, ∀ t ∈ S, s < t →
    len (ν s) ((A s).merger (A t)).1 = Z s - sInf (Z '' Icc s t) ∧
      len (ν t) ((A s).merger (A t)).2 = Z t - sInf (Z '' Icc s t)

lemma cont_min {Z : ℝ → ℝ} (hZ : Continuous Z) : Continuous fun q : ℝ × ℝ => sInf (Z '' uIcc q.1 q.2) := by
  have e : ∀ q : ℝ × ℝ, Z '' uIcc q.1 q.2 = (fun x => Z (q.1 + x * (q.2 - q.1))) '' Icc 0 1 := fun q => by
    rw [← segment_eq_uIcc, segment_eq_image', image_image]
    simp only [smul_eq_mul]
  simp_rw [e]
  exact isCompact_Icc.continuous_sInf (f := fun (q : ℝ × ℝ) x => Z (q.1 + x * (q.2 - q.1)))
    (hZ.comp (by fun_prop))

lemma tendsto_min {Z : ℝ → ℝ} (hZ : Continuous Z) {a b : ℕ → ℝ} {s t : ℝ} (ha : Tendsto a atTop (𝓝 s))
    (hb : Tendsto b atTop (𝓝 t)) (hab : ∀ᶠ n in atTop, a n ≤ b n) (hst : s ≤ t) :
    Tendsto (fun n => sInf (Z '' Icc (a n) (b n))) atTop (𝓝 (sInf (Z '' Icc s t))) := by
  have := ((cont_min hZ).tendsto (s, t)).comp (ha.prodMk_nhds hb)
  rw [uIcc_of_le hst] at this
  refine this.congr' ?_
  filter_upwards [hab] with n hn
  simp [uIcc_of_le hn]

lemma min_le_at {Z : ℝ → ℝ} (hZ : Continuous Z) {a b x : ℝ} (hx : x ∈ Icc a b) : sInf (Z '' Icc a b) ≤ Z x :=
  csInf_le (isCompact_Icc.bddBelow_image hZ.continuousOn) (mem_image_of_mem Z hx)

lemma min_eq_at {Z : ℝ → ℝ} (hZ : Continuous Z) {a b x : ℝ} (hx : x ∈ Icc a b) (h : ∀ y ∈ Icc a b, Z x ≤ Z y) :
    sInf (Z '' Icc a b) = Z x :=
  le_antisymm (min_le_at hZ hx) (le_csInf ⟨_, mem_image_of_mem Z hx⟩ (by rintro _ ⟨y, hy, rfl⟩; exact h y hy))

lemma swap_merger {A B : Curve} (hA : IsLeast (A.tailPairs B) (A.merger B))
    (hB : IsLeast (B.tailPairs A) (B.merger A)) : B.merger A = (A.merger B).swap := by
  have sw : ∀ {C D : Curve} {p : ℝ × ℝ}, p ∈ C.tailPairs D → p.swap ∈ D.tailPairs C := fun h =>
    ⟨h.2.1, h.1, h.2.2.symm⟩
  refine le_antisymm (hB.2 (sw hA.1)) ?_
  have := hA.2 (sw hB.1)
  exact ⟨this.2, this.1⟩

lemma exists_pt {p : Sph} (h : p ≠ pole) : ∃ w : ℂ, pt w = p := by
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h
  exact ⟨w, hw⟩

lemma tendsto_pt {w : ℕ → ℂ} {v : ℂ} : Tendsto (fun n => pt (w n)) atTop (𝓝 (pt v)) ↔ Tendsto w atTop (𝓝 v) :=
  (OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff).symm

lemma pt_inj {v w : ℂ} (h : pt v = pt w) : v = w := OnePoint.coe_injective h

namespace Walks

variable {η : ℝ → ℂ} {Z : ℝ → ℝ} {S : Set ℝ} {A : ℝ → Curve} {ν : ℝ → Measure ℝ} (W : Walks η Z S A ν)
include W

/-- Marks tending to any time, from below. -/
lemma below (σ : ℝ) : ∃ s : ℕ → ℝ, (∀ n, s n ∈ S) ∧ (∀ n, s n < σ) ∧ Tendsto s atTop (𝓝 σ) := by
  have : ∀ n : ℕ, ∃ u ∈ S, u ∈ Ioo (σ - 1 / (n + 1)) σ := fun n =>
    W.dense _ _ (by have : (0 : ℝ) < 1 / (n + 1) := by positivity
                    linarith)
  choose s hs h using this
  refine ⟨s, hs, fun n => (h n).2, tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
    (fun n => (h n).1.le) fun n => (h n).2.le⟩
  simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

lemma above (σ : ℝ) : ∃ s : ℕ → ℝ, (∀ n, s n ∈ S) ∧ (∀ n, σ < s n) ∧ Tendsto s atTop (𝓝 σ) := by
  have : ∀ n : ℕ, ∃ u ∈ S, u ∈ Ioo σ (σ + 1 / (n + 1)) := fun n =>
    W.dense _ _ (by have : (0 : ℝ) < 1 / (n + 1) := by positivity
                    linarith)
  choose s hs h using this
  refine ⟨s, hs, fun n => (h n).1, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n => (h n).1.le) fun n => (h n).2.le⟩
  simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

lemma run_ne_pole {t x : ℝ} (ht : t ∈ S) (hx : x ∈ Ico (0 : ℝ) 1) : (A t).run x ≠ pole := fun e =>
  hx.2.ne (W.once t ht x ⟨hx.1, hx.2.le⟩ e)

lemma merger_in {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) (hne : s ≠ t) :
    ((A s).merger (A t)).1 ∈ Ioo (0 : ℝ) 1 ∧ ((A s).merger (A t)).2 ∈ Ioo (0 : ℝ) 1 ∧
      (A s).run ((A s).merger (A t)).1 = (A t).run ((A s).merger (A t)).2 ∧
      (A s).part ((A s).merger (A t)).1 1 = (A t).part ((A s).merger (A t)).2 1 :=
  have h := W.merge s hs t ht hne
  have m := N31_6.merger_mem h
  ⟨m.1, m.2.1, m.2.2, h.1.2.2⟩

/-- **The estimate**: walks from marks followed for a length tending to zero end at the image of the limit time. -/
theorem key (s : ℕ → ℝ) (hs : ∀ n, s n ∈ S) (σ : ℝ) (hsσ : Tendsto s atTop (𝓝 σ)) (p : ℕ → ℝ)
    (hp : ∀ n, p n ∈ Ico (0 : ℝ) 1) (hL : Tendsto (fun n => len (ν (s n)) (p n)) atTop (𝓝 0)) (w : ℕ → ℂ)
    (hw : ∀ n, (A (s n)).run (p n) = pt (w n)) : Tendsto w atTop (𝓝 (η σ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hη⟩ := Metric.continuousAt_iff.1 (W.η_cont.continuousAt (x := σ)) (ε / 3) (by positivity)
  obtain ⟨u, hu, hσu, hud⟩ := W.dense σ (σ + δ / 2) (by linarith)
  have hev : ∀ᶠ n in atTop, s n < u ∧ σ - δ / 2 < s n := by
    filter_upwards [hsσ.eventually_lt_const hσu, hsσ.eventually_const_lt (show σ - δ / 2 < σ by linarith)]
      with n h1 h2
    exact ⟨h1, h2⟩
  -- the images between `s n` and `u` are close to `η σ`
  have hball : ∀ᶠ n in atTop, η '' Icc (s n) u ⊆ Metric.closedBall (η σ) (ε / 3) := by
    filter_upwards [hev] with n hn
    rintro _ ⟨x, hx, rfl⟩
    refine (hη ?_).le
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2, hn.2]
  set m1 : ℕ → ℝ := fun n => ((A (s n)).merger (A u)).1 with hm1
  set m2 : ℕ → ℝ := fun n => ((A (s n)).merger (A u)).2 with hm2
  set l : ℝ := Z u - sInf (Z '' Icc σ u) with hl
  have hl0 : 0 ≤ l := sub_nonneg.2 (min_le_at W.Z_cont (right_mem_Icc.2 hσu.le))
  obtain ⟨q, hq, hql⟩ := (W.good u hu).exists_len hl0
  have hlm : Tendsto (fun n => len (ν u) (m2 n)) atTop (𝓝 l) := by
    have := tendsto_const_nhds (x := Z u) |>.sub
      (tendsto_min W.Z_cont hsσ (tendsto_const_nhds (x := u)) (hev.mono fun n h => h.1.le) hσu.le)
    refine this.congr' ?_
    filter_upwards [hev] with n hn
    exact (W.height (s n) (hs n) u hu hn.1).2.symm
  have hstep : ∀ n, ∃ q' ∈ Ico (0 : ℝ) 1, s n < u →
      (len (ν u) (m2 n) ≤ len (ν u) q' ∧ len (ν u) q' ≤ len (ν u) (m2 n) + len (ν (s n)) (p n)) ∧
      (p n ≤ m1 n → q' = m2 n) ∧ (m1 n < p n → (A u).run q' = pt (w n)) := by
    intro n
    by_cases hn : s n < u
    swap
    · exact ⟨q, hq, fun h => absurd h hn⟩
    obtain ⟨a1, a2, _, hpart⟩ := W.merger_in (hs n) hu hn.ne
    by_cases hpm : p n ≤ m1 n
    · exact ⟨m2 n, ⟨a2.1.le, a2.2⟩, fun _ => ⟨⟨le_rfl, le_add_of_nonneg_right ENNReal.toReal_nonneg⟩,
        fun _ => rfl, fun h => absurd hpm (not_le.2 h)⟩⟩
    have hpm' : m1 n ≤ p n := (not_le.1 hpm).le
    have hne : (A (s n)).run (p n) ≠ (A (s n)).run 1 := by
      rw [W.finish _ (hs n)]; exact W.run_ne_pole (hs n) (hp n)
    have hne0 : (A (s n)).run (m1 n) ≠ (A (s n)).run 1 := by
      rw [W.finish _ (hs n)]; exact W.run_ne_pole (hs n) ⟨a1.1.le, a1.2⟩
    obtain ⟨q', hq', hqp⟩ := tail_point hpart a1.2 a2.2 ⟨hpm', (hp n).2⟩ hne hne0
    have hmem : (p n, q') ∈ (A (s n)).tailPairs (A u) :=
      ⟨⟨a1.1.trans_le hpm', (hp n).2⟩, ⟨a2.1.trans_le hq'.1, hq'.2⟩, hqp⟩
    have ht := W.tails (s n) (hs n) u hu hn.ne _ hmem
    have e1 := (W.good u hu).split (m := m2 n) (q := q') a2.1.le hq'.1 hq'.2
    have e2 := (W.good _ (hs n)).split (m := m1 n) (q := p n) a1.1.le hpm' (hp n).2
    simp only [] at ht
    rw [← ht] at e1
    have h0 : 0 ≤ len (ν (s n)) (m1 n) := ENNReal.toReal_nonneg
    have h1 : 0 ≤ (ν (s n) (Icc (m1 n) (p n))).toReal := ENNReal.toReal_nonneg
    refine ⟨q', ⟨a2.1.le.trans hq'.1, hq'.2⟩, fun _ => ⟨⟨by rw [e1]; linarith, by rw [e1, e2]; linarith⟩,
      fun h => absurd h hpm, fun _ => ?_⟩⟩
    have := congrArg Curve.start hqp
    rw [N31_6.start_part, N31_6.start_part] at this
    rw [← this, hw n]
  choose q' hq' hstep using hstep
  have hlq : Tendsto (fun n => len (ν u) (q' n)) atTop (𝓝 l) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlm (by simpa using hlm.add hL) ?_ ?_
    · filter_upwards [hev] with n hn using (hstep n hn.1).1.1
    · filter_upwards [hev] with n hn using (hstep n hn.1).1.2
  have hm2q : Tendsto m2 atTop (𝓝 q) := by
    -- the merger times are not known to be in range before `s n < u`
    set m2' : ℕ → ℝ := fun n => if s n < u then m2 n else q with hm2'
    have hr : ∀ n, m2' n ∈ Ico (0 : ℝ) 1 := fun n => by
      simp only [hm2']
      split_ifs with h
      · obtain ⟨_, a2, _⟩ := W.merger_in (hs n) hu h.ne
        exact ⟨a2.1.le, a2.2⟩
      · exact hq
    have he : m2' =ᶠ[atTop] m2 := hev.mono fun n h => by simp only [hm2', if_pos h.1]
    refine ((W.good u hu).tendsto_time (fun n => (hr n).2) hq (fun n => (hr n).1) ?_).congr' he
    rw [hql]
    exact hlm.congr' (he.mono fun n h => by simp only [h])
  have hq'q : Tendsto q' atTop (𝓝 q) :=
    (W.good u hu).tendsto_time (fun n => (hq' n).2) hq (fun n => (hq' n).1) (hql.symm ▸ hlq)
  obtain ⟨v, hv⟩ := exists_pt (W.run_ne_pole hu hq)
  have hrunq : Tendsto (fun n => (A u).run (q' n)) atTop (𝓝 (pt v)) :=
    hv ▸ ((continuous_run (A u)).tendsto q).comp hq'q
  -- the merger points are within `ε / 3` of `η σ`, so `v` is
  have hx : ∀ n, ∃ x : ℂ, s n < u → pt x = (A u).run (m2 n) ∧ x ∈ η '' Icc (s n) u := by
    intro n
    by_cases hn : s n < u
    swap
    · exact ⟨0, fun h => absurd h hn⟩
    obtain ⟨a1, _, e, _⟩ := W.merger_in (hs n) hu hn.ne
    obtain ⟨x, hx, hxe⟩ := W.contain (s n) (hs n) u hu hn (mem_image_of_mem _ ⟨a1.1.le, le_rfl⟩)
    exact ⟨x, fun _ => ⟨hxe.trans e, hx⟩⟩
  choose x hx using hx
  have hxv : Tendsto x atTop (𝓝 v) := by
    rw [← tendsto_pt]
    refine (hv ▸ ((continuous_run (A u)).tendsto q).comp hm2q).congr' ?_
    filter_upwards [hev] with n hn using (hx n hn.1).1.symm
  have hvσ : dist v (η σ) ≤ ε / 3 := by
    refine Metric.isClosed_closedBall.mem_of_tendsto hxv ?_
    filter_upwards [hev, hball] with n hn hb using hb (hx n hn.1).2
  have hopen : IsOpen (pt '' Metric.ball v (ε / 3)) := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
  have hqv : ∀ᶠ n in atTop, (A u).run (q' n) ∈ pt '' Metric.ball v (ε / 3) :=
    hrunq.eventually (hopen.mem_nhds (mem_image_of_mem _ (Metric.mem_ball_self (by positivity))))
  filter_upwards [hev, hball, hqv] with n hn hb hbq
  rcases le_or_gt (p n) (m1 n) with hpm | hpm
  · obtain ⟨y, hy, hye⟩ := W.contain (s n) (hs n) u hu hn.1 (mem_image_of_mem _ ⟨(hp n).1, hpm⟩)
    have : y = w n := pt_inj (hye.trans (hw n))
    exact lt_of_le_of_lt (this ▸ hb hy) (by linarith)
  · obtain ⟨y, hy, hye⟩ := hbq
    have : y = w n := pt_inj (hye.trans ((hstep n hn.1).2.2 hpm))
    rw [this] at hy
    calc dist (w n) (η σ) ≤ dist (w n) v + dist v (η σ) := dist_triangle _ _ _
      _ < ε / 3 + ε / 3 := add_lt_add_of_lt_of_le hy hvσ
      _ < ε := by linarith

/-- Related times have equal images. -/
theorem glue_lt {s t : ℝ} (hst : s < t) (hZ : Z s = Z t) (hmin : ∀ x ∈ Icc s t, Z s ≤ Z x) : η s = η t := by
  obtain ⟨a, ha, has, hat⟩ := W.below s
  obtain ⟨b, hb, hbt, hbl⟩ := W.above t
  have hab : ∀ n, a n < b n := fun n => (has n).trans (hst.trans (hbt n))
  set m1 : ℕ → ℝ := fun n => ((A (a n)).merger (A (b n))).1 with hm1
  set m2 : ℕ → ℝ := fun n => ((A (a n)).merger (A (b n))).2 with hm2
  have hmin' : sInf (Z '' Icc s t) = Z s := min_eq_at W.Z_cont (left_mem_Icc.2 hst.le) hmin
  have hm : Tendsto (fun n => sInf (Z '' Icc (a n) (b n))) atTop (𝓝 (Z s)) :=
    hmin' ▸ tendsto_min W.Z_cont hat hbl (Eventually.of_forall fun n => (hab n).le) hst.le
  have hin := fun n => W.merger_in (ha n) (hb n) (hab n).ne
  have h1 : Tendsto (fun n => len (ν (a n)) (m1 n)) atTop (𝓝 0) := by
    have := ((W.Z_cont.tendsto s).comp hat).sub hm
    rw [sub_self] at this
    exact this.congr fun n => (W.height _ (ha n) _ (hb n) (hab n)).1.symm
  have h2 : Tendsto (fun n => len (ν (b n)) (m2 n)) atTop (𝓝 0) := by
    have := ((W.Z_cont.tendsto t).comp hbl).sub hm
    rw [← hZ, sub_self] at this
    exact this.congr fun n => (W.height _ (ha n) _ (hb n) (hab n)).2.symm
  have hx : ∀ n, ∃ x : ℂ, pt x = (A (a n)).run (m1 n) := fun n =>
    exists_pt (W.run_ne_pole (ha n) ⟨(hin n).1.1.le, (hin n).1.2⟩)
  choose x hx using hx
  have k1 := W.key a ha s hat m1 (fun n => ⟨(hin n).1.1.le, (hin n).1.2⟩) h1 x fun n => (hx n).symm
  have k2 := W.key b hb t hbl m2 (fun n => ⟨(hin n).2.1.1.le, (hin n).2.1.2⟩) h2 x
    fun n => (hin n).2.2.1.symm.trans (hx n).symm
  exact tendsto_nhds_unique k1 k2

theorem glue (s t : ℝ) (h : (s, t) ∈ treeRel Z) : η s = η t := by
  obtain ⟨hZ, hmin⟩ := h
  simp only [] at hZ hmin
  rcases lt_trichotomy s t with hst | rfl | hst
  · exact W.glue_lt hst hZ fun x hx => hmin x (by rwa [uIcc_of_le hst.le])
  · rfl
  · exact (W.glue_lt hst hZ.symm fun x hx => hZ ▸ hmin x (by rwa [uIcc_of_ge hst.le])).symm

theorem contMap (a b ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, treeDist Z s t < δ → ‖η s - η t‖ < ε := by
  by_contra hc
  push Not at hc
  have : ∀ n : ℕ, ∃ q : ℝ × ℝ, q ∈ Icc a b ×ˢ Icc a b ∧ treeDist Z q.1 q.2 < 1 / (n + 1) ∧
      ε ≤ ‖η q.1 - η q.2‖ := fun n => by
    obtain ⟨s, hs, t, ht, h1, h2⟩ := hc (1 / (n + 1)) (by positivity)
    exact ⟨(s, t), ⟨hs, ht⟩, h1, h2⟩
  choose q hq hd hf using this
  obtain ⟨l, _, φ, hφ, hl⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hq
  have hD : Continuous fun r : ℝ × ℝ => treeDist Z r.1 r.2 := by
    unfold treeDist
    exact ((W.Z_cont.comp continuous_fst).add (W.Z_cont.comp continuous_snd)).sub
      (continuous_const.mul (cont_min W.Z_cont))
  have hsq : ∀ s t : ℝ, sInf (Z '' uIcc s t) ≤ Z s ∧ sInf (Z '' uIcc s t) ≤ Z t := fun s t =>
    have hb : BddBelow (Z '' uIcc s t) := isCompact_uIcc.bddBelow_image W.Z_cont.continuousOn
    ⟨csInf_le hb (mem_image_of_mem Z left_mem_uIcc), csInf_le hb (mem_image_of_mem Z right_mem_uIcc)⟩
  have h0 : treeDist Z l.1 l.2 ≤ 0 :=
    le_of_tendsto_of_tendsto ((hD.tendsto l).comp hl)
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
      (Eventually.of_forall fun n => (hd (φ n)).le)
  have h0' : treeDist Z l.1 l.2 = 0 := by
    refine le_antisymm h0 ?_
    have := hsq l.1 l.2
    unfold treeDist
    linarith
  have hrel : (l.1, l.2) ∈ treeRel Z := (treeRel_iff_dist W.Z_cont l.1 l.2).2 h0'
  have he := W.glue _ _ hrel
  have hfl : ε ≤ ‖η l.1 - η l.2‖ := by
    have hF : Continuous fun r : ℝ × ℝ => ‖η r.1 - η r.2‖ :=
      ((W.η_cont.comp continuous_fst).sub (W.η_cont.comp continuous_snd)).norm
    exact ge_of_tendsto ((hF.tendsto l).comp hl) (Eventually.of_forall fun n => hf (φ n))
  rw [he, sub_self, norm_zero] at hfl
  exact absurd hfl (not_le.2 hε)

/-- The minimum formula in either order of the two marks. -/
theorem height_ne {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) (hne : s ≠ t) :
    len (ν s) ((A s).merger (A t)).1 = Z s - sInf (Z '' uIcc s t) ∧
      len (ν t) ((A s).merger (A t)).2 = Z t - sInf (Z '' uIcc s t) := by
  rcases hne.lt_or_gt with h | h
  · rw [uIcc_of_le h.le]
    exact W.height s hs t ht h
  · have e := swap_merger (W.merge t ht s hs hne.symm) (W.merge s hs t ht hne)
    have := W.height t ht s hs h
    rw [uIcc_of_ge h.le, e]
    exact ⟨this.2, this.1⟩

/-- At a mark the walk is read as the last times at the levels below. -/
theorem ray {t : ℝ} (ht : t ∈ S) {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) :
    (A t).run a = pt (lengthWalk η Z t (len (ν t) a)) := by
  set u := len (ν t) a with hu
  have hu0 : 0 ≤ u := ENNReal.toReal_nonneg
  set L : Set ℝ := {x | x ≤ t ∧ Z x ≤ Z t - u} with hL
  have hLc : IsClosed L := isClosed_Iic.inter (isClosed_le W.Z_cont continuous_const)
  have hLne : L.Nonempty := by
    obtain ⟨x, hxt, hx⟩ := (W.low (Z t - u) t).2
    exact ⟨x, hxt.le, hx.le⟩
  have hLb : BddAbove L := ⟨t, fun x hx => hx.1⟩
  set σ := sSup L with hσ
  have hσm : σ ∈ L := hLc.csSup_mem hLne hLb
  have hafter : ∀ x ∈ Ioc σ t, Z t - u < Z x := fun x hx => by
    by_contra h
    exact absurd (le_csSup hLb ⟨hx.2, not_lt.1 h⟩) (not_le.2 hx.1)
  have hZσ : Z σ = Z t - u := by
    refine le_antisymm hσm.2 (not_lt.1 fun h => ?_)
    have hσt : σ < t := lt_of_le_of_ne hσm.1 fun e => by
      rw [e] at h; linarith
    have hev : ∀ᶠ x in 𝓝[>] σ, x ∈ Ioc σ t ∧ Z x < Z t - u := by
      have h1 : ∀ᶠ x in 𝓝[>] σ, Z x < Z t - u :=
        nhdsWithin_le_nhds ((W.Z_cont.tendsto σ).eventually_lt_const h)
      filter_upwards [h1, Ioc_mem_nhdsGT hσt] with x h1 h2 using ⟨h2, h1⟩
    obtain ⟨x, hx, hxZ⟩ := hev.exists
    exact lt_asymm hxZ (hafter x hx)
  have hmin : sInf (Z '' Icc σ t) = Z σ := by
    refine min_eq_at W.Z_cont (left_mem_Icc.2 hσm.1) fun y hy => ?_
    rcases hy.1.eq_or_lt with rfl | h
    · exact le_rfl
    · rw [hZσ]; exact (hafter y ⟨h, hy.2⟩).le
  obtain ⟨s, hs, hsσ, hst⟩ := W.below σ
  have hlt : ∀ n, s n < t := fun n => (hsσ n).trans_le hσm.1
  set m1 : ℕ → ℝ := fun n => ((A (s n)).merger (A t)).1 with hm1
  set m2 : ℕ → ℝ := fun n => ((A (s n)).merger (A t)).2 with hm2
  have hm : Tendsto (fun n => sInf (Z '' Icc (s n) t)) atTop (𝓝 (Z σ)) :=
    hmin ▸ tendsto_min W.Z_cont hst tendsto_const_nhds (Eventually.of_forall fun n => (hlt n).le) hσm.1
  have hin := fun n => W.merger_in (hs n) ht (hlt n).ne
  have h1 : Tendsto (fun n => len (ν (s n)) (m1 n)) atTop (𝓝 0) := by
    have := ((W.Z_cont.tendsto σ).comp hst).sub hm
    rw [sub_self] at this
    exact this.congr fun n => (W.height _ (hs n) t ht (hlt n)).1.symm
  have h2 : Tendsto (fun n => len (ν t) (m2 n)) atTop (𝓝 u) := by
    have := (tendsto_const_nhds (x := Z t)).sub hm
    rw [hZσ, sub_sub_cancel] at this
    exact this.congr fun n => (W.height _ (hs n) t ht (hlt n)).2.symm
  have hx : ∀ n, ∃ x : ℂ, pt x = (A (s n)).run (m1 n) := fun n =>
    exists_pt (W.run_ne_pole (hs n) ⟨(hin n).1.1.le, (hin n).1.2⟩)
  choose x hx using hx
  have k := W.key s hs σ hst m1 (fun n => ⟨(hin n).1.1.le, (hin n).1.2⟩) h1 x fun n => (hx n).symm
  have hm2a : Tendsto m2 atTop (𝓝 a) :=
    (W.good t ht).tendsto_time (fun n => (hin n).2.1.2) ha (fun n => (hin n).2.1.1.le) h2
  have hr : Tendsto (fun n => pt (x n)) atTop (𝓝 ((A t).run a)) :=
    (((continuous_run (A t)).tendsto a).comp hm2a).congr fun n => (hin n).2.2.1.symm.trans (hx n).symm
  exact tendsto_nhds_unique hr (tendsto_pt.2 k)

end Walks

/-! ## The marks are dense in time -/

lemma marks_dense (μ : Measure ℂ) (c : Contour) (hmt : MeasureTime μ c) (hpr : c.proper)
    (hsur : Function.Surjective c.η) (z : ℕ → ℂ) (hz : DenseRange z) (a b : ℝ) (hab : a < b) :
    ∃ n, c.through (z n) ∈ Ioo a b := by
  obtain ⟨hcont, hbot, htop⟩ := hpr
  have hco : ∀ {f : Filter ℝ}, Tendsto (fun x => pt (c.η x)) f (𝓝 pole) → Tendsto c.η f (cocompact ℂ) :=
    fun hf => by
      rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
      exact tendsto_comap_iff.2 hf
  have hclosed : IsClosedMap c.η := by
    refine (isProperMap_iff_tendsto_cocompact.2 ⟨hcont, ?_⟩).isClosedMap
    rw [cocompact_eq_atBot_atTop]
    exact (hco hbot).sup (hco htop)
  have hmeas : ∀ s t : ℝ, MeasurableSet (c.η '' Icc s t) := fun s t => (isCompact_Icc.image hcont).measurableSet
  have hmass : ∀ s t : ℝ, s ≤ t → μ (c.η '' Icc s t) = ENNReal.ofReal (t - s) := hmt
  have hover : ∀ r s t : ℝ, r ≤ s → s ≤ t → μ (c.η '' Icc r s ∩ c.η '' Icc s t) = 0 := by
    intro r s t h1 h2
    have h := measure_union_add_inter (μ := μ) (c.η '' Icc r s) (hmeas s t)
    rw [← image_union, Icc_union_Icc_eq_Icc h1 h2, hmass _ _ (h1.trans h2), hmass _ _ h1, hmass _ _ h2,
      ← ENNReal.ofReal_add (sub_nonneg.2 h1) (sub_nonneg.2 h2), show s - r + (t - s) = t - r by ring] at h
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (by rw [add_zero]; exact h)
  have h1 : μ (c.η '' Icc a b ∩ c.η '' Iic a) = 0 := by
    have : c.η '' Iic a = ⋃ k : ℕ, c.η '' Icc (a - k) a := by
      rw [← image_iUnion]
      congr 1
      refine Set.Subset.antisymm (fun x hx => ?_) (iUnion_subset fun k => Icc_subset_Iic_self)
      obtain ⟨k, hk⟩ := exists_nat_ge (a - x)
      exact mem_iUnion.2 ⟨k, by linarith, hx⟩
    rw [this, inter_iUnion]
    refine measure_iUnion_null fun k => ?_
    rw [inter_comm]
    exact hover _ _ _ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hab.le
  have h2 : μ (c.η '' Icc a b ∩ c.η '' Ici b) = 0 := by
    have : c.η '' Ici b = ⋃ k : ℕ, c.η '' Icc b (b + k) := by
      rw [← image_iUnion]
      congr 1
      refine Set.Subset.antisymm (fun x hx => ?_) (iUnion_subset fun k => Icc_subset_Ici_self)
      obtain ⟨k, hk⟩ := exists_nat_ge (x - b)
      exact mem_iUnion.2 ⟨k, hx, by linarith⟩
    rw [this, inter_iUnion]
    refine measure_iUnion_null fun k => hover _ _ _ hab.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hU : IsOpen (c.η '' Iic a ∪ c.η '' Ici b)ᶜ :=
    ((hclosed _ isClosed_Iic).union (hclosed _ isClosed_Ici)).isOpen_compl
  have hne : ((c.η '' Iic a ∪ c.η '' Ici b)ᶜ).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    have : μ (c.η '' Icc a b) = 0 := by
      refine measure_mono_null (fun y hy => ?_) (measure_union_null h1 h2)
      rcases (h ▸ mem_univ y : y ∈ c.η '' Iic a ∪ c.η '' Ici b) with h' | h'
      · exact Or.inl ⟨hy, h'⟩
      · exact Or.inr ⟨hy, h'⟩
    rw [hmass _ _ hab.le, ENNReal.ofReal_eq_zero] at this
    linarith
  obtain ⟨n, hn⟩ := hz.exists_mem_open hU hne
  refine ⟨n, ?_⟩
  have hsub : c.η ⁻¹' {z n} ⊆ Ioo a b := fun x hx => by
    refine ⟨not_le.1 fun h => hn (Or.inl ⟨x, h, hx⟩), not_le.1 fun h => hn (Or.inr ⟨x, h, hx⟩)⟩
  have hmem : c.through (z n) ∈ c.η ⁻¹' {z n} :=
    (isClosed_singleton.preimage hcont).csInf_mem (hsur (z n)) ⟨a, fun x hx => (hsub hx).1.le⟩
  exact hsub hmem

/-! ## The statement -/

/-- **20.N20.5**, from the quantum clock, Lemma 18.1, Theorem 19.3, 20.N20.1 and 20.N20.4. -/
theorem n20_5_of {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (z : ℕ → ℂ) (hz : DenseRange z)
    (hclock : ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      MeasureTime (planeArea γ (h x)) η ∧ η.proper ∧ Function.Surjective η.η ∧ η.atMark 0 ∧ η.η 0 = 0 ∧
        ∃ τ : ℝ ≃o ℝ, (∀ t, τ t = clock (planeArea γ (h x)) (ξ x) t) ∧ τ 0 = 0 ∧ ξ x = retime η τ)
    (hwalk : ∀ᵐ x ∂P, ∀ᵐ s : Fin 0 → ℝ, GoodWalks γ (h x) (quantumCurve γ (h x) (ξ x))
      (markTimes (quantumCurve γ (h x) (ξ x)) z ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range s))
    (hB : ∃ σ r : ℝ, 0 < σ ∧ BrownianPair σ r
      (fun t x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) t) P)
    (hpair : ∀ᵐ x ∂P, IsPair γ (h x) (quantumCurve γ (h x) (ξ x))
      (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))))
    (h1 : ∀ᵐ x ∂P, ∀ᵐ u : Fin 0 → ℝ, let η := quantumCurve γ (h x) (ξ x)
      ∀ s ∈ markTimes η z ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range u,
        ∀ t ∈ markTimes η z ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range u, s < t → ∀ i,
          let A := walk (γ ^ 2) η s i
          let B := walk (γ ^ 2) η t i
          A.run '' Icc 0 (A.merger B).1 ⊆ pt '' η.interval s t ∧
          B.run '' Icc 0 (A.merger B).2 ⊆ pt '' η.interval s t)
    (h4 : ∀ᵐ x ∂P,
      let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      ∀ (n m : ℕ) (i : Side),
        let s := η.through (z n)
        let t := η.through (z m)
        let A := walk (γ ^ 2) η s i
        let B := walk (γ ^ 2) η t i
        s < t →
          IsLeast ((fun u => coord i (Z u)) '' Icc s t)
              (coord i (Z s) - (wallLen γ (h x) A (Icc 0 (A.merger B).1)).toReal) ∧
            coord i (Z s) - (wallLen γ (h x) A (Icc 0 (A.merger B).1)).toReal =
              coord i (Z t) - (wallLen γ (h x) B (Icc 0 (A.merger B).2)).toReal) :
    ∀ᵐ x ∂P,
      let η := quantumCurve γ (h x) (ξ x)
      let S := markTimes η z
      ∀ i : Side,
        let Z := fun t => coord i (lengthPair γ (h x) η t)
        Continuous Z ∧
        (Tendsto (fun t => sInf (Z '' Icc 0 t)) atTop atBot ∧
          Tendsto (fun t => sInf (Z '' Icc t 0)) atBot atBot) ∧
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → let A := walk (γ ^ 2) η s i; let B := walk (γ ^ 2) η t i
          treeDist Z s t = (wallLen γ (h x) A (Icc 0 (A.merger B).1)).toReal +
            (wallLen γ (h x) B (Icc 0 (A.merger B).2)).toReal) ∧
        (∀ s ∈ S, ∀ t ∈ S, increment γ (h x) η i s t = Z t - Z s) ∧
        (∀ s t, (s, t) ∈ treeRel Z → η.η s = η.η t) ∧
        (∀ a b, ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, treeDist Z s t < δ → ‖η.η s - η.η t‖ < ε) ∧
        ∀ t ∈ S, ∀ a ∈ Ico (0 : ℝ) 1, let A := walk (γ ^ 2) η t i
          A.run a = pt (lengthWalk η.η Z t (wallLen γ (h x) A (Icc 0 a)).toReal) := by
  obtain ⟨σ, r, hσ, hBM⟩ := hB
  filter_upwards [hclock, hwalk, hpair, h1, h4, MoT.Pf.S21_F0.classes_scalar hσ hBM]
    with x hc hw hp hx1 hx4 hcl
  intro η S i Z
  rw [Measure.volume_pi_eq_dirac (fun k : Fin 0 => isEmptyElim k), ae_dirac_eq, eventually_pure] at hw hx1
  obtain ⟨hmt, hpr, hsur, -, -, -⟩ := hc
  have hsub : ∀ {t : ℝ}, t ∈ S → t ∈ S ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range (fun k : Fin 0 => (isEmptyElim k : ℝ)) :=
    fun ht => Or.inl (Or.inl ht)
  have hZc : Continuous Z := by
    have := hp.1
    cases i
    · exact continuous_fst.comp this
    · exact continuous_snd.comp this
  have hlow : ∀ M T : ℝ, (∃ t, T < t ∧ Z t < M) ∧ (∃ t, t < T ∧ Z t < M) := (hcl i).2.2.2.1
  have W : Walks η.η Z S (fun t => walk (γ ^ 2) η t i) (fun t => wallLen γ (h x) (walk (γ ^ 2) η t i)) := by
    refine
      { η_cont := hpr.1
        Z_cont := hZc
        low := hlow
        dense := fun a b hab => ?_
        good := fun t ht => ?_
        start := fun t ht => (hw.ends t (hsub ht) i).1
        finish := fun t ht => (hw.ends t (hsub ht) i).2.1
        once := fun t ht y hy e => ?_
        inj := fun s hs t ht e => ?_
        merge := fun s hs t ht hne => hw.merge s (hsub hs) t (hsub ht) hne i
        tails := fun s hs t ht hne => hw.tails s (hsub hs) t (hsub ht) hne i
        contain := fun s hs t ht hst => (hx1 s (hsub hs) t (hsub ht) hst i).1
        height := ?_ }
    · obtain ⟨n, hn⟩ := marks_dense _ η hmt hpr hsur z hz a b hab
      exact ⟨_, ⟨n, rfl⟩, hn⟩
    · obtain ⟨hcom, hat, hpos, hfin, htot⟩ := hw.common t (hsub ht) i
      exact ⟨hat, hpos, hfin, htot, measure_mono_null (compl_subset_compl.2 (seen_subset _ _)) (hcom .left).1⟩
    · have : y ∈ (walk (γ ^ 2) η t i).times pole := ⟨hy, e⟩
      rwa [(hw.ends t (hsub ht) i).2.2] at this
    · have : s ∈ η.η ⁻¹' {η.η t} := e
      rwa [hw.single t (hsub ht)] at this
    · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ hst
      obtain ⟨hleast, heq⟩ := hx4 n m i hst
      have e := hleast.csInf_eq
      refine ⟨?_, ?_⟩
      · simp only [len, Z]; rw [e]; ring
      · simp only [len, Z]; rw [e, heq]; ring
  refine ⟨hZc, ⟨?_, ?_⟩, ?_, ?_, W.glue, fun a b ε hε => W.contMap a b ε hε, fun t ht a ha => W.ray ht ha⟩
  · refine tendsto_atBot.2 fun C => ?_
    obtain ⟨y, hy, hyC⟩ := (hlow C 0).1
    filter_upwards [eventually_ge_atTop y] with t ht
    exact (min_le_at hZc ⟨hy.le, ht⟩).trans hyC.le
  · refine tendsto_atBot.2 fun C => ?_
    obtain ⟨y, hy, hyC⟩ := (hlow C 0).2
    filter_upwards [eventually_le_atBot y] with t ht
    exact (min_le_at hZc ⟨ht, hy.le⟩).trans hyC.le
  · intro s hs t ht hne A B
    have := W.height_ne hs ht hne
    change treeDist Z s t = len (wallLen γ (h x) A) (A.merger B).1 + len (wallLen γ (h x) B) (A.merger B).2
    rw [this.1, this.2, treeDist]
    ring
  · intro s hs t ht
    unfold increment netLen
    split_ifs with he
    · have : η.η t = η.η s := by
        refine pt_inj ?_
        rw [← (hw.ends t (hsub ht) i).1, ← (hw.ends s (hsub hs) i).1, he]
      rw [W.inj t ht s hs this, sub_self]
    · have hne : t ≠ s := fun e => he (by rw [e])
      have := W.height_ne ht hs hne
      change len _ _ - len _ _ = _
      rw [this.1, this.2]
      ring

end MoT.Pf.S20_N5
