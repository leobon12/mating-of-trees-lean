import MoT.S25FL9A
import MoT.Sk25Def
import MoT.Pf.S25_Fl8
import MoT.Pf.S17_N17_3

/-!
# Piece 25.Fl9, part B: single visits are dense, the increments from `a`, and the crossing argument

`38-flats` 213-238.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S25FL9

open MoT.Sfc MoT.Lev MoT.Sec25Fl8

variable {Ω : Type} [MeasurableSpace Ω]

/-- Almost surely every interval contains a time whose point is visited once: a rational point of the interior of its image. -/
theorem ae_single_dense {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ s t, s < t → ∃ w ∈ Ioo s t, η.η ⁻¹' {η.η w} = {w} := by
  filter_upwards [MoT.Pf.S17_N17_3.n17_3_area γ hγ P h ξ hC, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC,
    ae_all_iff.2 fun n : ℕ => MoT.Pf.S17_N17_3.n17_3_once γ hγ P h ξ hC (TopologicalSpace.denseSeq ℂ n)] with x h1 h2 h3
  intro η s t hst
  obtain ⟨z, r, hr, hball⟩ := h1.2.1.balls s t hst
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open Metric.isOpen_ball ⟨z, Metric.mem_ball_self hr⟩
  obtain ⟨w, hw⟩ := h2.2.2.1 (TopologicalSpace.denseSeq ℂ n)
  have hwm : η.η w = TopologicalSpace.denseSeq ℂ n := hw
  refine ⟨w, hball (show η.η w ∈ _ from hwm ▸ hn), ?_⟩
  have h4 : η.η ⁻¹' {TopologicalSpace.denseSeq ℂ n} = {η.through (TopologicalSpace.denseSeq ℂ n)} := h3 n
  have h5 : w ∈ η.η ⁻¹' {TopologicalSpace.denseSeq ℂ n} := hwm
  rw [h4, mem_singleton_iff] at h5
  rw [hwm, h4, ← h5]

/-- The increments from a fixed time are again a pair of this kind. -/
theorem pair_from {P : Measure Ω} {σ r : ℝ} {Z : ℝ → Ω → ℝ × ℝ} (H : BrownianPair σ r Z P) (a : ℝ) :
    BrownianPair σ r (fun t x => Z (a + t) x - Z a x) P where
  prob := H.prob
  meas t := (H.meas _).sub (H.meas _)
  zero := ae_of_all _ fun x => by simp
  cont := H.cont.mono fun x hx => (hx.comp (continuous_const.add continuous_id)).sub continuous_const
  indep n t ht := by
    have := H.indep n (fun i => a + t i) fun i j hij => by simpa using ht hij
    simpa only [Pi.sub_def, sub_sub_sub_cancel_right] using this
  law s t hst u v := by
    have := H.law (a + s) (a + t) (by linarith) u v
    simpa only [sub_sub_sub_cancel_right, add_sub_add_left_eq_sub] using this

/-- **The crossing argument.** `O` is an open set of the sphere (the image of a component) which the curve meets only at times of
`(a + s₀, a + d)`, `s₀ ≥ 0`, and whose boundary points are visited at or after `a + d`. If it meets `O` before `a + t`, `t < d`, then `t` has a weak
ancestor in the path of increments from `a`. -/
theorem exists_weakAnc {c : Contour} (hcont : Continuous c.η) (hc : ContourFacts c)
    (hs : ∀ s t, s < t → ∃ w ∈ Ioo s t, c.η ⁻¹' {c.η w} = {w}) {Z : ℝ → ℝ × ℝ} (hZ : Continuous Z) (H : ∀ r : ℚ, PastRead c Z r)
    {a d : ℝ} {O : Set Sph} (hO : IsOpen O) (hin : ∀ s, pt (c.η s) ∈ O → a < s)
    (hfr : ∀ y ∈ frontier O, ∃ u, d ≤ u ∧ pt (c.η (a + u)) = y) {t : ℝ≥0} (htd : (t : ℝ) < d) {v₀ : ℝ} (hv₀ : v₀ < a + t)
    (hv₀O : pt (c.η v₀) ∈ O) : ∃ s, IsWeakAnc (Sk25.incrZ Z a) s t := by
  by_contra hno
  push Not at hno
  have hz : Continuous (Sk25.incrZ Z a) := by unfold Sk25.incrZ; fun_prop
  -- a single visit `q` of `O` before `a + t`
  have hopen : IsOpen ((fun s => pt (c.η s)) ⁻¹' O ∩ Iio (a + t)) :=
    (hO.preimage (OnePoint.continuous_coe.comp hcont)).inter isOpen_Iio
  obtain ⟨m, hm, hsub⟩ := exists_Ico_subset_of_mem_nhds (hopen.mem_nhds ⟨hv₀O, hv₀⟩) ⟨v₀ + 1, by simp⟩
  obtain ⟨q, hq, hq1⟩ := hs _ _ hm
  obtain ⟨hqO, hqt⟩ := hsub ⟨hq.1.le, hq.2⟩
  have hqt : q < a + t := hqt
  have haq : a < q := hin q hqO
  -- a rational cut `r` before `a + t` without weak ancestors up to `q`
  let v : ℝ≥0 := ⟨q - a, by linarith⟩
  have hvt : v < t := by show q - a < (t : ℝ); linarith
  have hev := fl8_b hz hvt fun s _ => hno s
  have ht0 : 0 < t := zero_le.trans_lt hvt
  obtain ⟨l, hl, hls⟩ := exists_Ioc_subset_of_mem_nhds hev ⟨0, ht0⟩
  have hlv : a + (max l v : ℝ≥0) < a + t := by
    have : ((max l v : ℝ≥0) : ℝ) < t := by exact_mod_cast max_lt hl hvt
    linarith
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlv
  have hlr : (l : ℝ) < r - a := by
    have : (l : ℝ) ≤ (max l v : ℝ≥0) := by exact_mod_cast le_max_left l v
    linarith
  have hqr : q < r := by
    have : (v : ℝ) ≤ (max l v : ℝ≥0) := by exact_mod_cast le_max_right l v
    have e : (v : ℝ) = q - a := rfl
    linarith
  let r' : ℝ≥0 := ⟨r - a, by linarith⟩
  have hr' : ∀ s ≤ v, ¬ IsWeakAnc (Sk25.incrZ Z a) s r' :=
    hls ⟨by show (l : ℝ) < r - a; exact hlr, by show (r : ℝ) - a ≤ t; linarith⟩
  -- in absolute time: no simultaneous minimum up to `r` at the times of `[a, q]`
  have habs : ∀ p ∈ Icc a q, ¬ ∀ p' ∈ Icc p r, (Z p).1 ≤ (Z p').1 ∧ (Z p).2 ≤ (Z p').2 := by
    intro p hp hmin
    obtain ⟨p₀, hp₀⟩ : ∃ p₀ : ℝ≥0, (p₀ : ℝ) = p - a := ⟨⟨p - a, by linarith [hp.1]⟩, rfl⟩
    have ev : (v : ℝ) = q - a := rfl
    have er : (r' : ℝ) = r - a := rfl
    refine hr' p₀ (by rw [← NNReal.coe_le_coe, hp₀, ev]; linarith [hp.2])
      ⟨by rw [← NNReal.coe_lt_coe, hp₀, er]; linarith [hp.2], fun u hu => ?_⟩
    have h1 : p - a ≤ u := hp₀ ▸ NNReal.coe_le_coe.2 hu.1
    have h2 : (u : ℝ) ≤ r - a := er ▸ NNReal.coe_le_coe.2 hu.2
    have e : a + (p₀ : ℝ) = p := by rw [hp₀]; ring
    simpa [Sk25.incrZ, e] using hmin (a + u) ⟨by linarith, by linarith⟩
  -- and at the times a little before `a`
  have hnear : ∀ᶠ p : ℝ in 𝓝 a, ¬ ∀ p' ∈ Icc p (r : ℝ), (Z p).1 ≤ (Z p').1 ∧ (Z p).2 ≤ (Z p').2 := by
    have h0 := habs a ⟨le_rfl, haq.le⟩
    push Not at h0
    obtain ⟨p', hp', hlt⟩ := h0
    have hap' : a < p' := lt_of_le_of_ne hp'.1 fun e => by subst e; exact (hlt le_rfl).ne rfl
    by_cases h1 : (Z a).1 ≤ (Z p').1
    · filter_upwards [(hZ.snd.tendsto a).eventually_const_lt (hlt h1), Iio_mem_nhds hap'] with p hp hpp hall
      exact ((hall p' ⟨hpp.le, hp'.2⟩).2.trans_lt hp).ne rfl
    · filter_upwards [(hZ.fst.tendsto a).eventually_const_lt (not_le.1 h1), Iio_mem_nhds hap'] with p hp hpp hall
      exact ((hall p' ⟨hpp.le, hp'.2⟩).1.trans_lt hp).ne rfl
  obtain ⟨b, hb, hbs⟩ := exists_Ioc_subset_of_mem_nhds hnear ⟨a - 1, by simp⟩
  obtain ⟨w, hw, hw1⟩ := hs _ _ hb
  -- the bead of the past at `r` which contains the points at `w` and `q`
  obtain ⟨E, hE, hwE, hqE⟩ := same_bead hcont hc (H r) (hw.2.trans haq).le hqr hw1 hq1 fun p hp => by
    rcases le_or_gt a p with h | h
    · exact habs p ⟨h, hp.2⟩
    · exact hbs ⟨hw.1.trans_le hp.1, h.le⟩
  obtain ⟨y, -, rfl⟩ := hE
  have hpre : IsPreconnected (connectedComponentIn (openPast c r) y) := isPreconnected_connectedComponentIn
  have hsubE : connectedComponentIn (openPast c r) y ⊆ openPast c r := connectedComponentIn_subset _ _
  have hdis : ∀ z ∈ connectedComponentIn (openPast c r) y, z ∉ frontier O := by
    intro z hz hzf
    obtain ⟨u, hu, rfl⟩ := hfr z hzf
    exact notMem_openPast hc (by linarith) (hsubE hz)
  have hall : connectedComponentIn (openPast c r) y ⊆ O := by
    refine hpre.subset_left_of_subset_union hO isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun z hz => ?_) ⟨_, hqE, hqO⟩
    by_cases h : z ∈ O
    · exact Or.inl h
    · refine Or.inr fun hzc => hdis z hz ?_
      rw [hO.frontier_eq]; exact ⟨hzc, h⟩
  exact absurd (hin w (hall hwE)) (not_lt.2 hw.2.le)

end MoT.S25FL9
