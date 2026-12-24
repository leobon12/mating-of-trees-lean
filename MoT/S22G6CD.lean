import MoT.S22G6CDef
import MoT.S22G6BB
import MoT.Pf.S19_N19_Uc
import MoT.Pf.S17_N1a
import MoT.Sec23Records

/-!
# 22.G6c, part D: the future at time one in the chart of the future at time zero

One sample, deterministic. `f₀`, `b₀` read the future at `0`, `f₁`, `b₁` the future at `1`; the chord `a` in capacity time is `b₀` in the clock of the area (`Timed`),
and `A` is its hull at the capacity time `s` of the quantum time `1`. Then `f₀` takes `ℍ ∖ A` onto the open future at `1` (`image_rest`), and `f₀ = f₁ ∘ (r φ)` there,
`φ` the centred map and `r > 0` (`chart_dil`): `f₁⁻¹ ∘ f₀ ∘ φ⁻¹` is an automorphism of `ℍ` which fixes `0`, because the tip goes to `0` under both maps, and `∞`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal
open MoT.Sfc MoT.S22G6B
open IGBlueprint.Lib.N33_1FinHo (Full gm gm_zero)
open MoT.S29N0 (rest)

local notation "𝓗" => QuantumZipper.H

namespace MoT.S22G6C

variable {γ : ℝ} {h₀ : HField} {a : Stage} {c : Contour} {F₀ F₁ : SphereMap} {f₀ f₁ : ℂ → ℂ} {b₀ b₁ : ℝ → Sph} {s : ℝ≥0}

/-- A later quantum time is a later capacity time. -/
theorem cap_lt (T : Timed γ h₀ a b₀) (h : Full a) (hs : b₀ '' Icc 0 1 = pt '' (gm a '' Icc 0 (s : ℝ))) {u : ℝ} (hu : 1 < u) :
    ∃ s' : ℝ≥0, s < s' ∧ b₀ '' Icc 0 u = pt '' (gm a '' Icc 0 (s' : ℝ)) := by
  obtain ⟨s', e⟩ := T.to_cap h.nice (zero_le_one.trans hu.le)
  refine ⟨s', ?_, e⟩
  by_contra hn
  have h1 := T.area_hull h (zero_le_one.trans hu.le) e
  have h2 := T.area_hull h zero_le_one hs
  have h3 : a.toDrive.hull s' ⊆ a.toDrive.hull s := QuantumZipper.fwdHull_mono.1 (NNReal.coe_le_coe.2 (not_lt.1 hn))
  have h4 := measure_mono (μ := qArea γ h₀) h3
  rw [h1, h2, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h4
  exact absurd hu (not_lt.2 h4)

theorem mem_hull (h : Full a) (hs : b₀ '' Icc 0 1 = pt '' (gm a '' Icc 0 (s : ℝ))) {z : ℂ} (hz : z ∈ 𝓗) :
    z ∈ a.toDrive.hull s ↔ pt z ∈ b₀ '' Icc 0 1 := by
  rw [hs, show (pt z ∈ pt '' (gm a '' Icc 0 (s : ℝ)) ↔ _) from OnePoint.coe_injective.mem_set_image]
  exact h.hull_iff s.2 hz

/-- Every point of the open half-plane is visited. -/
theorem visited (T : Timed γ h₀ a b₀) (h : Full a) {z : ℂ} (hz : z ∈ 𝓗) : ∃ u, 0 ≤ u ∧ b₀ u = pt z := by
  obtain ⟨r, hr, e⟩ := h.fill z hz
  obtain ⟨u, -, e'⟩ := T.of_cap h.nice ⟨r, hr⟩
  have h1 : pt z ∈ b₀ '' Icc 0 u := by
    rw [e']; exact ⟨z, ⟨r, ⟨hr, le_rfl⟩, e⟩, rfl⟩
  obtain ⟨v, hv, e''⟩ := h1
  exact ⟨v, hv.1, e''⟩

/-- The curve at a time when the lifted curve is at an interior point. -/
theorem HalfChart.at_pt {t : ℝ} {F : SphereMap} {f : ℂ → ℂ} {b : ℝ → Sph} (H : HalfChart c t F f b) {u : ℝ} (hu : 0 ≤ u) {z : ℂ} (hz : z ∈ 𝓗)
    (e : b u = pt z) : c.η (t + u) = f z := by
  have h1 := H.lies u hu
  rw [e, H.value z hz] at h1
  exact (OnePoint.coe_injective h1).symm

/-- **The rest of the half-plane is the open future at time one.** -/
theorem image_rest (T : Timed γ h₀ a b₀) (h : Full a) (hs : b₀ '' Icc 0 1 = pt '' (gm a '' Icc 0 (s : ℝ))) (H₀ : HalfChart c 0 F₀ f₀ b₀)
    (hc : ContourFacts c) : BijOn f₀ (rest a s) (interior (future c 1)) := by
  have hsub : future c 1 ⊆ future c 0 := image_mono (Ici_subset_Ici.2 zero_le_one)
  have hrest : rest a s ⊆ 𝓗 := fun z hz => hz.1
  have hopen : IsOpen (rest a s) := S29N0.rest_open (drives h.nice) s
  refine ⟨?_, H₀.conf.2.injOn.mono hrest, ?_⟩
  · -- the image is open and in the future
    have hinv := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H H₀.conf
    have e : f₀ '' rest a s = interior (future c 0) ∩ Function.invFunOn f₀ 𝓗 ⁻¹' rest a s := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨H₀.conf.2.mapsTo (hrest hz), ?_⟩
        show Function.invFunOn f₀ 𝓗 (f₀ z) ∈ rest a s
        rw [H₀.conf.2.injOn.leftInvOn_invFunOn (hrest hz)]; exact hz
      · rintro ⟨h1, h2⟩
        exact ⟨_, h2, Function.invFunOn_eq (H₀.conf.2.surjOn h1)⟩
    have ho : IsOpen (f₀ '' rest a s) := by
      rw [e]
      exact hinv.1.continuousOn.isOpen_inter_preimage isOpen_interior hopen
    refine mapsTo_iff_image_subset.2 (interior_maximal ?_ ho)
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨u, hu, eu⟩ := visited T h (hrest hz)
    have h1 : 1 < u := by
      by_contra hn
      exact hz.2 ((mem_hull h hs (hrest hz)).2 ⟨u, ⟨hu, not_lt.1 hn⟩, eu⟩)
    rw [← H₀.at_pt hu (hrest hz) eu, zero_add]
    exact ⟨u, h1.le, rfl⟩
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := H₀.conf.2.surjOn (interior_mono hsub hw)
    refine ⟨z, ⟨hz, fun hzA => ?_⟩, rfl⟩
    obtain ⟨u, hu, eu⟩ := (mem_hull h hs hz).1 hzA
    have h1 : f₀ z ∈ past c 1 := by
      rw [← H₀.at_pt hu.1 hz eu, zero_add]; exact ⟨u, hu.2, rfl⟩
    rw [hc.past_regular 1] at h1
    obtain ⟨w, h2, h3⟩ := mem_closure_iff.1 h1 _ isOpen_interior hw
    exact disjoint_left.1 (hc.disjoint 1) h3 h2

/-- The change of chart from the half at `0` to the half at `1`. -/
def trans (f₀ f₁ : ℂ → ℂ) : ℂ → ℂ := Function.invFunOn f₁ 𝓗 ∘ f₀

theorem trans_conf (T : Timed γ h₀ a b₀) (h : Full a) (hs : b₀ '' Icc 0 1 = pt '' (gm a '' Icc 0 (s : ℝ))) (H₀ : HalfChart c 0 F₀ f₀ b₀)
    (H₁ : HalfChart c 1 F₁ f₁ b₁) (hc : ContourFacts c) :
    SupercriticalConformalCovariance.IsConformalBijection (trans f₀ f₁) (rest a s) 𝓗 :=
  InteractingSLE.isConformalBijection_comp (InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H H₁.conf)
    ⟨H₀.conf.1.mono fun _ hz => hz.1, image_rest T h hs H₀ hc⟩

/-- The two lifted curves correspond under the change of chart. -/
theorem link (T : Timed γ h₀ a b₀) (h : Full a) (hs : b₀ '' Icc 0 1 = pt '' (gm a '' Icc 0 (s : ℝ))) (H₀ : HalfChart c 0 F₀ f₀ b₀)
    (H₁ : HalfChart c 1 F₁ f₁ b₁) (hc : ContourFacts c) {v : ℝ} (hv : 1 ≤ v) {z : ℂ} (hz : z ∈ rest a s) (e : b₀ v = pt z) :
    b₁ (v - 1) = pt (trans f₀ f₁ z) := by
  have h1 := H₀.at_pt (zero_le_one.trans hv) hz.1 e
  rw [zero_add] at h1
  have h2 := (image_rest T h hs H₀ hc).mapsTo hz
  have h3 : c.η (1 + (v - 1)) = f₀ z := by rw [← h1]; congr 1; ring
  obtain ⟨w, hw, ew⟩ := H₁.inner (v - 1) (by linarith) (h3 ▸ h2)
  have h4 := H₁.at_pt (by linarith) hw ew.symm
  rw [h3] at h4
  rw [← ew]
  show pt w = pt (Function.invFunOn f₁ 𝓗 (f₀ z))
  rw [h4, H₁.conf.2.injOn.leftInvOn_invFunOn hw]

/-- **The tip**: just after time one there are visits whose centred image is near `0`. -/
theorem near_tip (T : Timed γ h₀ a b₀) (h : Full a) (hs : b₀ '' Icc 0 1 = pt '' (gm a '' Icc 0 (s : ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ rest a s, ∃ v ∈ Ioc 1 (1 + ε), b₀ v = pt z ∧ ‖a.toDrive.centered s z‖ < ε := by
  have hd := drives h.nice
  obtain ⟨s', h1, e'⟩ := cap_lt T h hs (show 1 < 1 + ε by linarith)
  have hc := (S29N0.tail_eta_cont hd s).tendsto 0
  rw [S29N0.eta_zero (S29N0.drives_tail hd s)] at hc
  obtain ⟨δ, hδ, hb⟩ := Metric.tendsto_nhds_nhds.1 hc ε hε
  have h2 : s < min s' (s + ⟨δ / 2, by positivity⟩) := lt_min h1 (lt_add_of_pos_right _ (show (0 : ℝ) < δ / 2 by linarith))
  obtain ⟨v, hv, hr⟩ := S29N0.visit hd h2
  have hvs : s + (v - s) = v := add_tsub_cancel_of_le hv.1.le
  have hr' := hr
  rw [← hvs, ← S29N0.gBar_tail hd] at hr'
  have hH := S29N0.mem_H_of_gBar hd s (S29N0.tail_eta_im hd s _) hr'
  have e1 : a.toDrive.centered s (a.η v) = (S29N0.tail a s).η (v - s) := by
    conv_lhs => rw [← hvs, ← S29N0.gBar_tail hd, S29N0.gBar_eq hd s hH]
    exact S29N0.ctr_unzip hd s hH
  have h3 : pt (a.η v) ∈ b₀ '' Icc 0 (1 + ε) := by
    rw [e']
    refine ⟨_, ⟨v, ⟨v.2, NNReal.coe_le_coe.2 (hv.2.le.trans (min_le_left _ _))⟩, ?_⟩, rfl⟩
    unfold gm; rw [Real.toNNReal_coe]
  obtain ⟨u, hu, eu⟩ := h3
  refine ⟨a.η v, hr, u, ⟨?_, hu.2⟩, eu, ?_⟩
  · by_contra hn
    exact hr.2 ((mem_hull h hs hr.1).2 ⟨u, ⟨hu.1, not_lt.1 hn⟩, eu⟩)
  · rw [e1, ← dist_zero_right]
    refine hb ?_
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
    have h4 : v ≤ s + ⟨δ / 2, by positivity⟩ := hv.2.le.trans (min_le_right _ _)
    have h5 : ((v - s : ℝ≥0) : ℝ) ≤ δ / 2 := NNReal.coe_le_coe.2 (tsub_le_iff_left.2 h4)
    linarith

theorem tendsto_pole_iff {ι : Type} {l : Filter ι} {u : ι → ℂ} : Tendsto (fun i => pt (u i)) l (𝓝 pole) ↔ Tendsto u l (Bornology.cobounded ℂ) := by
  change Tendsto (((↑) : ℂ → OnePoint ℂ) ∘ u) l (𝓝 (OnePoint.infty : OnePoint ℂ)) ↔ _
  rw [← tendsto_comap_iff, OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact]

/-- **Far out**: at large times there are visits whose centred image is far away. -/
theorem near_infty (h : Full a) (H₀ : HalfChart c 0 F₀ f₀ b₀) (R : ℝ) :
    ∃ z ∈ rest a s, ∃ v, 1 ≤ v ∧ R ≤ v ∧ b₀ v = pt z ∧ R ≤ ‖a.toDrive.centered s z‖ := by
  have hd := drives h.nice
  obtain ⟨C, hC⟩ := S29N0.unzip_bound hd s
  have hbd : Bornology.IsBounded (a.toDrive.hull s) := (InteractingSLE.isHPHull_fwdHull (S29N0.drv_cont hd) s.coe_nonneg).2.1
  obtain ⟨M, hM⟩ := hbd.subset_closedBall 0
  set N := max M (R + C) with hN
  have hU : (pt '' Metric.closedBall (0 : ℂ) N)ᶜ ∈ 𝓝 pole := by
    refine (((isCompact_closedBall (0 : ℂ) N).image OnePoint.continuous_coe).isClosed.isOpen_compl).mem_nhds ?_
    rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z e
  obtain ⟨u₀, hu₀⟩ := eventually_atTop.1 (H₀.infty hU)
  set u₁ := max (max 1 R) u₀ with hu₁
  have h1 : (1 : ℝ) ≤ u₁ := (le_max_left _ _).trans (le_max_left _ _)
  have h2 := H₀.dense (show u₁ + 1 ∈ Ici (0 : ℝ) by show (0 : ℝ) ≤ u₁ + 1; linarith)
  obtain ⟨v, hv1, hv2⟩ := mem_closure_iff.1 h2 (Ioi u₁) isOpen_Ioi (by show u₁ < u₁ + 1; linarith)
  have hv1 : u₁ < v := hv1
  obtain ⟨z, hz, ez⟩ := H₀.inner v hv2.1 hv2.2
  have h3 : N < ‖z‖ := by
    have := hu₀ v ((le_max_right _ _).trans hv1.le)
    by_contra hn
    exact this ⟨z, mem_closedBall_zero_iff.2 (not_lt.1 hn), ez⟩
  have hzr : z ∈ rest a s := ⟨hz, fun hA => by
    have := mem_closedBall_zero_iff.1 (hM hA)
    linarith [le_max_left M (R + C)]⟩
  refine ⟨z, hzr, v, h1.trans hv1.le, ((le_max_right _ _).trans (le_max_left _ _)).trans hv1.le, ez.symm, ?_⟩
  have hw : a.toDrive.centered s z ∈ 𝓗 := by
    obtain ⟨w, hw, rfl⟩ := (S29N0.conf hd s).2.surjOn hzr
    rw [S29N0.ctr_unzip hd s hw]; exact hw
  have h4 := hC _ hw
  rw [S29N0.unzip_ctr hd s hzr] at h4
  have h5 := norm_sub_norm_le z (a.toDrive.centered s z)
  linarith [le_max_right M (R + C)]

/-- **The change of chart is the centred map up to a dilation.** -/
theorem chart_dil (T : Timed γ h₀ a b₀) (h : Full a) (hs : b₀ '' Icc 0 1 = pt '' (gm a '' Icc 0 (s : ℝ))) (H₀ : HalfChart c 0 F₀ f₀ b₀)
    (H₁ : HalfChart c 1 F₁ f₁ b₁) (hc : ContourFacts c) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ rest a s, trans f₀ f₁ z = r * a.toDrive.centered s z := by
  have hd := drives h.nice
  have hθ := InteractingSLE.isConformalBijection_comp (trans_conf T h hs H₀ H₁ hc) (S29N0.conf hd s)
  have hctr : ∀ z ∈ rest a s, a.toDrive.centered s z ∈ 𝓗 := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := (S29N0.conf hd s).2.surjOn hz
    rw [S29N0.ctr_unzip hd s hw]; exact hw
  have hval : ∀ z ∈ rest a s, (trans f₀ f₁ ∘ a.unzip s) (a.toDrive.centered s z) = trans f₀ f₁ z := fun z hz => by
    show trans f₀ f₁ (a.unzip s (a.centered s z)) = _
    rw [S29N0.unzip_ctr hd s hz]
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose z1 a1 v1 a2 a3 a4 using fun n : ℕ => near_tip T h hs (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  choose z2 c1 v2 c2 c3 c4 c5 using fun n : ℕ => near_infty (s := s) h H₀ (n : ℝ)
  have k1 : Tendsto (fun n => (trans f₀ f₁ ∘ a.unzip s) (a.toDrive.centered s (z1 n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => b₁ (v1 n - 1)) atTop (𝓝 (pt 0)) := by
      rw [← H₁.zero]
      refine ((H₁.cont 0 self_mem_Ici).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩)
      · refine squeeze_zero (fun n => by linarith [(a2 n).1]) (fun n => ?_) hε
        linarith [(a2 n).2]
      · show (0 : ℝ) ≤ v1 n - 1; linarith [(a2 n).1]
    have h2 : Tendsto (fun n => pt (trans f₀ f₁ (z1 n))) atTop (𝓝 (pt 0)) :=
      h1.congr fun n => link T h hs H₀ H₁ hc (a2 n).1.le (a1 n) (a3 n)
    have h3 := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.tendsto_nhds_iff.2 h2
    exact h3.congr fun n => (hval _ (a1 n)).symm
  have k2 : Tendsto (fun n => a.toDrive.centered s (z2 n)) atTop (Bornology.cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono c5 tendsto_natCast_atTop_atTop)
  have k3 : Tendsto (fun n => (trans f₀ f₁ ∘ a.unzip s) (a.toDrive.centered s (z2 n))) atTop (Bornology.cobounded ℂ) := by
    have h1 : Tendsto (fun n => b₁ (v2 n - 1)) atTop (𝓝 pole) :=
      H₁.infty.comp ((tendsto_atTop_mono c3 tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
    have h2 := tendsto_pole_iff.1 (h1.congr fun n => link T h hs H₀ H₁ hc (c2 n) (c1 n) (c4 n))
    exact h2.congr fun n => (hval _ (c1 n)).symm
  obtain ⟨r, hr, e⟩ := Pf.S19_N19_U.dilation_of_aut hθ (fun n => hctr _ (a1 n)) (fun n => hctr _ (c1 n))
    (squeeze_zero_norm (fun n => (a4 n).le) hε) k1 k2 k3
  refine ⟨r, hr, fun z hz => ?_⟩
  rw [← hval z hz]; exact e _ (hctr z hz)

end MoT.S22G6C
