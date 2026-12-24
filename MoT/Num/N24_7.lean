import MoT.Num.N24_7Family
import MoT.Num.N24_7Nested

/-!
# 24.7: a common cap after a bank record

`paper/proof.tex`, lines 12015 to 12145 (label `l:buffer`). The proof is not the one of the text, and it uses no uniformization. Wedges around `x`
are put on infinitely many levels; the first hit of each one by the history is at a time `w n`; a limit of these times is in an open excursion, so
two of the wedges are hit first in the same excursion, which ends at `v`. They give the two caps.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open InteractingSLE.WangWu InteractingSLE.Foundations.ThetaCurve LQGMetric.JordanMap
open N11_4Tfe (Cut loop Bel mem_seg)

namespace MoT.Num

namespace N24_7

/-- A strictly increasing function on a compact set without interior omits a value in each interval. -/
theorem gap {Z : Set ℝ} {f : ℝ → ℝ} (hZ : IsCompact Z) (hm : StrictMonoOn f Z) (h0 : interior Z = ∅) {c d : ℝ} (hcd : c < d) :
    ∃ y ∈ Ioo c d, y ∉ f '' Z := by
  by_contra hn
  push Not at hn
  obtain ⟨y₁, h1, h1'⟩ := exists_between hcd
  obtain ⟨y₂, h2, h2'⟩ := exists_between h1'
  obtain ⟨t₁, z1, e1⟩ := hn y₁ ⟨h1, h1'⟩
  obtain ⟨t₂, z2, e2⟩ := hn y₂ ⟨h1.trans h2, h2'⟩
  have t12 : t₁ < t₂ := (hm.lt_iff_lt z1 z2).1 (by rw [e1, e2]; exact h2)
  have : Ioo t₁ t₂ ⊆ Z := fun t ht => by
    by_contra k
    obtain ⟨a, ⟨za, ha⟩, ua⟩ := (hZ.inter_right (isClosed_Icc (a := t₁) (b := t))).exists_isGreatest ⟨t₁, z1, le_rfl, ht.1.le⟩
    obtain ⟨b, ⟨zb, hb⟩, ub⟩ := (hZ.inter_right (isClosed_Icc (a := t) (b := t₂))).exists_isLeast ⟨t₂, z2, ht.2.le, le_rfl⟩
    have a1 : a < t := lt_of_le_of_ne ha.2 fun e => k (e ▸ za)
    have b1 : t < b := lt_of_le_of_ne hb.1 fun e => k (e ▸ zb)
    have fa := hm.monotoneOn z1 za ha.1
    have fb := hm.monotoneOn zb z2 hb.2
    rw [e1] at fa; rw [e2] at fb
    obtain ⟨m, m1, m2⟩ := exists_between (hm za zb (a1.trans b1))
    obtain ⟨g, zg, eg⟩ := hn m ⟨h1.trans_le (fa.trans m1.le), (m2.le.trans fb).trans_lt h2'⟩
    have g1 : a < g := (hm.lt_iff_lt za zg).1 (by rw [eg]; exact m1)
    have g2 : g < b := (hm.lt_iff_lt zg zb).1 (by rw [eg]; exact m2)
    rcases le_total g t with q | q
    · exact absurd (ua ⟨zg, ha.1.trans g1.le, q⟩) (not_le.2 g1)
    · exact absurd (ub ⟨zg, q, g2.le.trans hb.2⟩) (not_le.2 g2)
  have h := interior_maximal this isOpen_Ioo
  rw [h0] at h
  obtain ⟨m, m1, m2⟩ := exists_between t12
  exact h ⟨m1, m2⟩

/-- A small closed ball which misses a compact piece of a path. -/
theorem miss {p : ℝ → ℂ} {a u' u : ℝ} (hc : ContinuousOn p (Icc 0 u')) (hi : InjOn p (Icc 0 u')) (h0 : 0 ≤ u) (au : a < u) (uu : u ≤ u') :
    ∀ᶠ z in 𝓝 (p u), z ∉ p '' Icc 0 a := by
  have sb : Icc 0 a ⊆ Icc 0 u' := Icc_subset_Icc_right (au.le.trans uu)
  refine (isCompact_Icc.image_of_continuousOn (hc.mono sb)).isClosed.isOpen_compl.mem_nhds ?_
  rintro ⟨b, hb, e⟩
  have := hi (sb hb) ⟨h0, uu⟩ e
  rw [this] at hb; exact absurd hb.2 (not_le.2 au)

/-- **The two caps**, in the coordinate `ψ`, for one passage. -/
theorem two_caps {p : ℝ → ℂ} {x s u u' R : ℝ} (K : Ctx p x s u u' R) (R0 : 0 < R) (hno : interior {t ∈ Icc s u' | (p t).im = 0} = ∅) {ψ : ℂ → ℂ} (hψ : TestCoord ψ)
    {v₀ : ℝ} (hv₀ : v₀ < u) : ∃ v w w' ζ ζ' : ℝ, ∃ S S' : Set ℂ, v₀ < v ∧ w < w' ∧ CD p x s u R v w ζ S ∧ CD p x s u R v w' ζ' S' ∧ Disjoint S S' ∧
      RatCrosscut (ψ '' S) (ψ (p w)) (ψ ζ) ∧ RatCrosscut (ψ '' S') (ψ (p w')) (ψ ζ') := by
  have u0 : 0 < u := K.s0.trans_lt K.su
  have cu : ContinuousAt p u := K.c.continuousAt (Icc_mem_nhds u0 K.uu)
  -- a time after which the passage is near `x`
  obtain ⟨s₁, s1, s1u, s1R⟩ : ∃ s₁, max s v₀ < s₁ ∧ s₁ < u ∧ ∀ a ∈ Icc s₁ u, p a ∈ Metric.closedBall (x : ℂ) R := by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (cu.preimage_mem_nhds (Metric.closedBall_mem_nhds _ R0))
    obtain ⟨m, m1, m2⟩ := exists_between (max_lt (max_lt K.su hv₀) (by linarith : u - ε < u))
    refine ⟨m, (le_max_left _ _).trans_lt m1, m2, fun a ha => ?_⟩
    have := h (show a ∈ Metric.ball u ε by rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [ha.1, ha.2, (le_max_right (max s v₀) (u - ε)).trans_lt m1])
    rwa [mem_preimage, K.pu] at this
  have ss : s < s₁ := (le_max_left _ _).trans_lt s1
  have vs : v₀ < s₁ := (le_max_right _ _).trans_lt s1
  have s10 : 0 ≤ s₁ := K.s0.trans ss.le
  -- the ball of the wedges
  obtain ⟨R₁, R1, R1R, hR1⟩ : ∃ R₁ > 0, R₁ ≤ R ∧ ∀ a ∈ Icc 0 s₁, p a ∉ Metric.closedBall (x : ℂ) R₁ := by
    have h := miss K.c K.i u0.le s1u K.uu.le
    rw [K.pu] at h
    obtain ⟨ε, hε, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h
    exact ⟨min ε R, lt_min hε R0, min_le_right _ _, fun a ha k => h (Metric.closedBall_subset_closedBall (min_le_left _ _) k) ⟨a, ha, rfl⟩⟩
  have late : ∀ a ∈ Icc 0 u, p a ∈ Metric.closedBall (x : ℂ) R₁ → a ∈ Icc s₁ u := fun a ha k =>
    ⟨by by_contra m; exact hR1 a ⟨ha.1, (not_le.1 m).le⟩ k, ha.2⟩
  have Zm : ∀ a ∈ Icc s₁ u, (p a).im = 0 → a ∈ {t ∈ Icc s u' | (p t).im = 0} := fun a ha k => ⟨⟨ss.le.trans ha.1, ha.2.trans K.uu.le⟩, k⟩
  have im_u : (p u).im = 0 := by rw [K.pu]; exact Complex.ofReal_im _
  -- no bank point in front of `x`
  have front : ∀ m : ℝ, x < m → ∀ a ∈ Icc 0 u, p a ∈ Metric.closedBall (x : ℂ) R₁ → p a ≠ m := fun m hm a ha k e => by
    have ha' := late a ha k
    have := K.ord.monotoneOn (Zm a ha' (by rw [e]; exact Complex.ofReal_im _)) (Zm u ⟨s1u.le, le_rfl⟩ im_u) ha.2
    simp only [e, K.pu, Complex.ofReal_re] at this
    linarith
  -- the free level
  obtain ⟨δ, hδ, fam⟩ := exists_fam hψ x R1
  have hZ : IsCompact {t ∈ Icc s u' | (p t).im = 0} := by
    have : {t ∈ Icc s u' | (p t).im = 0} = Icc s u' ∩ (fun t => (p t).im) ⁻¹' {0} := rfl
    rw [this]
    exact isCompact_Icc.of_isClosed_subset ((Complex.continuous_im.comp_continuousOn (K.c.mono (Icc_subset_Icc_left K.s0))).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨y, hy, hyZ⟩ := gap (f := fun t => (p t).re) hZ K.ord hno (show max (x - δ) (x - R₁) < x from max_lt (by linarith) (by linarith))
  have yfree : ∀ a ∈ Icc 0 u, p a ≠ y := fun a ha e => by
    have hb : p a ∈ Metric.closedBall (x : ℂ) R₁ := by
      rw [e, Metric.mem_closedBall, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hy.2, (le_max_right (x - δ) (x - R₁)).trans_lt hy.1]
    exact hyZ ⟨a, Zm a (late a ha hb) (by rw [e]; exact Complex.ofReal_im _), by simp only [e, Complex.ofReal_re]⟩
  obtain ⟨θ, l, r, g, ρ, ρ₀, A⟩ := fam y ⟨(le_max_left _ _).trans_lt hy.1, hy.2⟩
  have c0 : ContinuousOn p (Icc 0 u) := K.c.mono (Icc_subset_Icc_right K.uu.le)
  have re_eq : ∀ z : ℂ, z.im = 0 → ((z.re : ℝ) : ℂ) = z := fun z h => Complex.ext rfl (by rw [Complex.ofReal_im, h])
  -- first hits
  have hit : ∀ n, ∃ t, IsGreatest {τ ∈ Icc (l n) (r n) | θ n τ ∈ p '' Icc 0 u} t := fun n => by
    have cl : IsCompact {τ ∈ Icc (l n) (r n) | θ n τ ∈ p '' Icc 0 u} :=
      isCompact_Icc.of_isClosed_subset ((A.cont n).preimage_isClosed_of_isClosed isClosed_Icc (isCompact_Icc.image_of_continuousOn c0).isClosed) inter_subset_left
    refine cl.exists_isGreatest ?_
    by_contra hn
    have uI : uIcc (l n) (r n) = Icc (l n) (r n) := uIcc_of_le (A.lr n).le
    obtain ⟨a1, a2⟩ := isArc_piece (f := θ n) (A.lr n).ne (by rw [uI]; exact A.cont n) (by rw [uI]; exact A.inj n)
    rw [uI] at a2
    rw [← re_eq _ (A.left n).1, ← re_eq _ (A.right n).1] at a1
    have C : Cut (fun s => θ n ((r n - l n) * s + l n)) (θ n (l n)).re (θ n (r n)).re := by
      have := A.lr n
      exact ⟨a1, fun s hs => A.pos n _ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, (A.left n).2.trans (A.right n).2⟩
    have h := sep' C (isPreconnected_Icc.image p c0) (by rintro _ ⟨a, ha, rfl⟩; exact K.H a ⟨ha.1, ha.2.trans K.uu.le⟩) (by
      rw [a2, disjoint_left]
      rintro _ k ⟨τ, hτ, rfl⟩
      exact hn ⟨τ, hτ, k⟩) ⟨p u, ⟨u, ⟨u0.le, le_rfl⟩, rfl⟩, Or.inr ⟨im_u, by rw [K.pu, Complex.ofReal_re]; exact ⟨(A.left n).2, (A.right n).2⟩⟩⟩
    refine hR1 0 ⟨le_rfl, s10⟩ ((bel_ball C ?_).2 (h ⟨0, ⟨le_rfl, u0.le⟩, rfl⟩))
    rw [a2]; rintro _ ⟨τ, hτ, rfl⟩; exact Metric.ball_subset_closedBall (A.ball n τ hτ)
  choose t ht using hit
  choose w hw ew using fun n => (ht n).1.2
  have hB : ∀ n, p (w n) ∈ Metric.closedBall (x : ℂ) R₁ := fun n => by rw [ew]; exact Metric.ball_subset_closedBall (A.ball n _ (ht n).1.1)
  have hw' : ∀ n, w n ∈ Icc s₁ u := fun n => late _ (hw n) (hB n)
  have tr : ∀ n, t n < r n := fun n => lt_of_le_of_ne (ht n).1.1.2 fun e => by
    refine front (θ n (r n)).re (A.right n).2 (w n) (hw n) (hB n) ?_
    rw [re_eq _ (A.right n).1, ew, e]
  -- a limit of the times
  obtain ⟨a, ha, φ, φm, lim⟩ := isCompact_Icc.tendsto_subseq hw'
  have ha0 : a ∈ Icc 0 u := ⟨s10.trans ha.1, ha.2⟩
  have limW : Tendsto (w ∘ φ) atTop (𝓝[Icc 0 u] a) := tendsto_nhdsWithin_iff.2 ⟨lim, Eventually.of_forall fun k => hw _⟩
  have limp : Tendsto (fun k => p (w (φ k))) atTop (𝓝 (p a)) := (c0 a ha0).tendsto.comp limW
  have gpa : g (p a) = ρ₀ := by
    have hh : 0 ≤ (p a).im := K.H a ⟨ha0.1, ha0.2.trans K.uu.le⟩
    have h1 : Tendsto (fun k => g (p (w (φ k)))) atTop (𝓝 (g (p a))) :=
      (A.gc (p a) hh).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨limp, Eventually.of_forall fun k => K.H _ ⟨(hw _).1, (hw _).2.trans K.uu.le⟩⟩)
    refine tendsto_nhds_unique h1 ((A.lim.comp φm.tendsto_atTop).congr fun k => ?_)
    rw [Function.comp, ew, A.level _ _ (ht _).1.1]
  have pa : 0 < (p a).im := by
    refine lt_of_le_of_ne (K.H a ⟨ha0.1, ha0.2.trans K.uu.le⟩) fun k => ?_
    have e := re_eq _ k.symm
    rcases A.bank (p a).re (by rw [e]; exact gpa) with q | q
    · exact yfree a ha0 (by rw [← q, e])
    · exact front _ q a ha0 (Metric.isClosed_closedBall.mem_of_tendsto limp (Eventually.of_forall fun k => hB _)) e.symm
  obtain ⟨ε, hε, near⟩ : ∃ ε > 0, ∀ b ∈ Icc 0 u, |b - a| < ε → 0 < (p b).im := by
    have := (Complex.continuous_im.comp_continuousOn c0 a ha0).preimage_mem_nhdsWithin (Ioi_mem_nhds pa)
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.1 this
    exact ⟨ε, hε, fun b hb k => h ⟨by rwa [Metric.mem_ball, Real.dist_eq], hb⟩⟩
  -- the end of the excursion
  obtain ⟨v, ⟨hv, v0⟩, vl⟩ : ∃ v, IsLeast {b ∈ Icc a u | (p b).im = 0} v :=
    (isCompact_Icc.of_isClosed_subset ((Complex.continuous_im.comp_continuousOn (c0.mono (Icc_subset_Icc_left ha0.1))).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left).exists_isLeast ⟨u, ⟨ha.2, le_rfl⟩, im_u⟩
  have av : a < v := lt_of_le_of_ne hv.1 fun e => by rw [e, v0] at pa; exact lt_irrefl _ pa
  have flank : ∀ n, |w n - a| < ε → w n < v ∧ ∀ b ∈ Ico (w n) v, 0 < (p b).im := fun n hn => by
    have wv : w n < v := by
      by_contra k
      have := near v ⟨ha0.1.trans hv.1, hv.2⟩ (by rw [abs_of_pos (sub_pos.2 av)]; linarith [(abs_lt.1 hn).2])
      rw [v0] at this; exact lt_irrefl _ this
    refine ⟨wv, fun b hb => ?_⟩
    rcases le_or_gt a b with k | k
    · refine lt_of_le_of_ne (K.H b ⟨ha0.1.trans k, (hb.2.le.trans hv.2).trans K.uu.le⟩) fun e => ?_
      exact absurd (vl ⟨⟨k, hb.2.le.trans hv.2⟩, e.symm⟩) (not_le.2 hb.2)
    · exact near b ⟨(hw n).1.trans hb.1, hb.2.le.trans hv.2⟩ (abs_lt.2 ⟨by linarith [(abs_lt.1 hn).1, hb.1], by linarith⟩)
  have B : ∀ n, |w n - a| < ε → CD p x s u R v (w n) (θ n (r n)).re (θ n '' Icc (t n) (r n)) := fun n hn => by
    obtain ⟨wv, fl⟩ := flank n hn
    have sI : Icc (t n) (r n) ⊆ Icc (l n) (r n) := Icc_subset_Icc_left (ht n).1.1.1
    have tp : ∀ τ ∈ Ico (t n) (r n), 0 < (θ n τ).im := fun τ hτ => by
      rcases hτ.1.eq_or_lt with k | k
      · rw [← k, ← ew]; exact fl _ ⟨le_rfl, wv⟩
      · exact A.pos n τ ⟨(ht n).1.1.1.trans_lt k, hτ.2⟩
    have hh : ∀ b ∈ Icc 0 u, ∀ τ ∈ Icc (t n) (r n), θ n τ = p b → τ = t n := fun b hb τ hτ e =>
      le_antisymm ((ht n).2 ⟨sI hτ, by rw [e]; exact mem_image_of_mem _ hb⟩) hτ.1
    have fs : Icc (w n) v ⊆ Icc 0 u := Icc_subset_Icc (hw n).1 hv.2
    have z1 := re_eq _ (A.right n).1
    refine ⟨ss.trans_le (hw' n).1, wv, hv.2, fl, v0, (A.right n).2, (isCompact_Icc.image_of_continuousOn ((A.cont n).mono sI)).isClosed, isPreconnected_Icc.image _ ((A.cont n).mono sI),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨τ, hτ, rfl⟩
      exact Metric.closedBall_subset_closedBall R1R (Metric.ball_subset_closedBall (A.ball n τ (sI hτ)))
    · rintro _ ⟨τ, hτ, rfl⟩
      rcases hτ.2.eq_or_lt with k | k
      · left; rw [z1, k]
      · right; exact tp τ ⟨hτ.1, k⟩
    · rw [z1]; exact mem_image_of_mem _ ⟨(tr n).le, le_rfl⟩
    · rw [ew]; exact mem_image_of_mem _ ⟨le_rfl, (tr n).le⟩
    · rintro b hb ⟨τ, hτ, e⟩
      rw [hh b hb τ hτ e, ← ew] at e
      exact (K.i ⟨(hw n).1, (hw n).2.trans K.uu.le⟩ ⟨hb.1, hb.2.trans K.uu.le⟩ e).symm
    · refine exists_cut wv (c0.mono fs) (K.i.mono (fs.trans (Icc_subset_Icc_right K.uu.le))) fl v0 (tr n) ((A.cont n).mono sI) ((A.inj n).mono sI) z1.symm (ew n).symm tp ?_ ?_
      · have := K.ord.monotoneOn (Zm v ⟨ha.1.trans hv.1, hv.2⟩ v0) (Zm u ⟨s1u.le, le_rfl⟩ im_u) hv.2
        simp only [K.pu, Complex.ofReal_re] at this
        exact this.trans_lt (A.right n).2
      · rintro τ hτ ⟨b, hb, e⟩; exact hh b (fs hb) τ hτ e.symm
    · rintro _ ⟨b, hb, rfl⟩; exact s1R b ⟨(hw' n).1.trans hb.1, hb.2.trans hv.2⟩
  have Rc : ∀ n, RatCrosscut (ψ '' (θ n '' Icc (t n) (r n))) (ψ (p (w n))) (ψ (θ n (r n)).re) := fun n => by
    rw [ew, re_eq _ (A.right n).1]; exact A.cross n _ ⟨(ht n).1.1.1, tr n⟩
  have Ds : ∀ m n, m ≠ n → Disjoint (θ m '' Icc (t m) (r m)) (θ n '' Icc (t n) (r n)) := fun m n hmn => by
    rw [disjoint_left]
    rintro _ ⟨τ, hτ, rfl⟩ ⟨τ', hτ', e⟩
    refine hmn (A.ρinj ?_)
    rw [← A.level m τ ⟨(ht m).1.1.1.trans hτ.1, hτ.2⟩, ← A.level n τ' ⟨(ht n).1.1.1.trans hτ'.1, hτ'.2⟩, e]
  obtain ⟨k, hk⟩ := eventually_atTop.1 (Metric.tendsto_atTop'.1 lim ε hε |>.elim fun k h => eventually_atTop.2 ⟨k + 1, fun n hn => h n hn⟩ : ∀ᶠ n in atTop, dist ((w ∘ φ) n) a < ε)
  have k1 := hk k le_rfl
  have k2 := hk (k + 1) (Nat.le_succ k)
  rw [Real.dist_eq] at k1 k2
  have ne : φ k ≠ φ (k + 1) := (φm (Nat.lt_succ_self k)).ne
  have vv : v₀ < v := vs.trans_le (ha.1.trans hv.1)
  have D1 := B _ k1
  have D2 := B _ k2
  rcases lt_trichotomy (w (φ k)) (w (φ (k + 1))) with q | q | q
  · exact ⟨v, _, _, _, _, _, _, vv, q, D1, D2, Ds _ _ ne, Rc _, Rc _⟩
  · exact absurd (q ▸ D2.wS) (disjoint_left.1 (Ds _ _ ne) D1.wS)
  · exact ⟨v, _, _, _, _, _, _, vv, q, D2, D1, Ds _ _ ne.symm, Rc _, Rc _⟩

end N24_7

open N24_7

set_option linter.unusedVariables false in -- `hH₂` is not used in the proof
/-- **24.7.** Two simple incoming passages `p₁`, `p₂` of the closed half-plane have the same directed arc on `[s, u]`, up to the point `x = p₁ u = p₂ u` of the bank (the common
arc is given by the same times: this is only a choice of the parameters). `B₁`, `B₂` are the other retained histories; `x` is not in them. The contacts of `p₁` with the
bank on `[s, u']`, `u < u'`, are strictly ordered and contain no time interval; from each excursion end in `(s, u]` the passage `p₁` goes on between the last flank and the
forward bank. Then arbitrarily near `u` there is an excursion end `v ≤ u` of the common arc (`v = u` is allowed), and there are nested caps `C' ⊆ C` at this access, in the
prescribed neighbourhood `N` of `x`, with their crosscuts in the open sides of **both** stopped domains, the crosscuts rational polygonal in the half-plane or in a round disk (`ψ`), so that the smaller one contains `p₁` from `v` through
`x` until some time after `u`, away from its crosscut. The passages play the same role up to `u`; nothing is supposed on `p₂` after `u`. -/
theorem n24_7 (p₁ p₂ : ℝ → ℂ) (B₁ B₂ : Set ℂ) (s u u' : ℝ) (hs : 0 ≤ s) (hsu : s < u) (huu : u < u')
    (hc₁ : ContinuousOn p₁ (Icc 0 u')) (hc₂ : ContinuousOn p₂ (Icc 0 u)) (hi₁ : InjOn p₁ (Icc 0 u')) (hi₂ : InjOn p₂ (Icc 0 u))
    (hH₁ : ∀ t ∈ Icc 0 u', 0 ≤ (p₁ t).im) (hH₂ : ∀ t ∈ Icc 0 u, 0 ≤ (p₂ t).im) (hsame : EqOn p₁ p₂ (Icc s u)) (hx : (p₁ u).im = 0)
    (hB₁ : IsClosed B₁ ∧ p₁ u ∉ B₁) (hB₂ : IsClosed B₂ ∧ p₁ u ∉ B₂)
    (hord : StrictMonoOn (fun t => (p₁ t).re) {t ∈ Icc s u' | (p₁ t).im = 0}) (hno : interior {t ∈ Icc s u' | (p₁ t).im = 0} = ∅)
    (hout : ∀ v ∈ Ioc s u, ExcursionEnd p₁ v → ∀ r > 0, ∀ᶠ t in 𝓝[>] v, p₁ t ∈ forwardSector p₁ v r ∨ (p₁ t).im = 0 ∧ (p₁ v).re < (p₁ t).re)
    (ψ : ℂ → ℂ) (hψ : TestCoord ψ) :
    ∀ N ∈ 𝓝 (p₁ u), ∀ v₀ < u, ∃ v ∈ Ioc v₀ u, s < v ∧ ExcursionEnd p₁ v ∧ ∃ (w w' ζ ζ' : ℝ) (S S' C C' : Set ℂ),
      s ≤ w ∧ w < w' ∧ ζ' < ζ ∧ IsCap ψ p₁ v w ζ S C ∧ IsCap ψ p₁ v w' ζ' S' C' ∧
      closure C ⊆ N ∧ C ∪ S \ {p₁ w, (ζ : ℂ)} ⊆ forwardSide p₁ B₁ v ∩ forwardSide p₂ B₂ v ∧ C' ⊆ C ∧ Disjoint (closure C') S ∧
      ∃ t₁ ∈ Ioo u u', p₁ '' Ioc v t₁ ⊆ C' ∪ (fun x : ℝ => (x : ℂ)) '' Ioo (p₁ v).re ζ' := by
  intro N hN v₀ hv₀
  have u0 : 0 ≤ u := hs.trans hsu.le
  have pu : p₁ u = ((p₁ u).re : ℂ) := Complex.ext rfl (by rw [hx, Complex.ofReal_im])
  have pu2 : p₂ u = p₁ u := (hsame ⟨hsu.le, le_rfl⟩).symm
  have m2 := miss hc₂ hi₂ u0 hsu le_rfl
  rw [pu2] at m2
  obtain ⟨R, R0, hR⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hN (inter_mem (hB₁.1.isOpen_compl.mem_nhds hB₁.2) (inter_mem (hB₂.1.isOpen_compl.mem_nhds hB₂.2)
    (inter_mem (miss hc₁ hi₁ u0 hsu huu.le) m2))))
  rw [pu] at hR
  have K : Ctx p₁ (p₁ u).re s u u' R := ⟨hs, hsu, huu, hc₁, hi₁, hH₁, pu, hord, fun t ht k => (hR k).2.2.2.1 ⟨t, ht, rfl⟩⟩
  obtain ⟨v, w, w', ζ, ζ', S, S', vv, ww, D, D', hd, c, c'⟩ := two_caps K R0 hno hψ hv₀
  have sv : s < v := D.sw.trans D.wv
  have he : ExcursionEnd p₁ v := ⟨D.p0, w, D.wv, fun t ht => D.pos t ⟨ht.1.le, ht.2⟩⟩
  obtain ⟨n1, n2, n3⟩ := nest K D D' ww hd
  have h1 : ∀ a ∈ Icc 0 v, p₁ a ∉ Cp p₁ v w ζ S ∪ S \ {p₁ w, (ζ : ℂ)} := by
    rintro a ha (k | k)
    · exact D.hist K ha k
    · exact k.2 (Or.inl (by rw [D.hit a ⟨ha.1, ha.2.trans D.vu⟩ k.1]))
  have h2 : ∀ a ∈ Icc 0 v, p₂ a ∉ Cp p₁ v w ζ S ∪ S \ {p₁ w, (ζ : ℂ)} := fun a ha => by
    rcases le_total a s with k | k
    · exact fun m => (hR (m.elim (fun m => D.ball K m) fun m => D.SB m.1)).2.2.2.2 ⟨a, ⟨ha.1, k⟩, rfl⟩
    · rw [← hsame ⟨k, ha.2.trans D.vu⟩]; exact h1 a ha
  refine ⟨v, ⟨vv, D.vu⟩, sv, he, w, w', ζ, ζ', S, S', _, _, D.sw.le, ww, n1, D.isCap K c, D'.isCap K c', ?_, subset_inter ?_ ?_, n2, n3, D'.goes K (hout v ⟨sv, D.vu⟩ he)⟩
  · exact (closure_minimal (D.ball K) Metric.isClosed_closedBall).trans fun z hz => (hR hz).1
  · exact D.side K rfl h1 (disjoint_left.2 fun z hz k => (hR k).2.1 hz)
  · exact D.side K (hsame ⟨sv.le, D.vu⟩).symm h2 (disjoint_left.2 fun z hz k => (hR k).2.2.1 hz)

end MoT.Num
