import MoT.Num.N24_10Thin

/-!
# 24.10: thin intervals, jointly in the chart and in the path

`Gj δ r`: the pairs of a point `u` of the half-plane and a path `p` so that in the round chart with centre `u` every time interval of `p` with an image larger than `δ`
covers a disk of radius `r`. It is a Borel set (`measurable_Gj`), and for each `u` the filling is outside it with small probability only (`gj_small`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open scoped Real ENNReal NNReal

namespace MoT.Num.N24_10

local notation "I" => unitInterval

local instance : SecondCountableTopology Sph := Lib.CurveBorel.sph_secondCountable

theorem rd_pt {u : ℂ} (hu : u ∈ H) {z : ℂ} (hz : 0 ≤ z.im) : rd u (pt z) = (z - u) / (z - star u) := by
  unfold rd; rw [N47_2Fin.roundIn_pt hu hz]; rfl

/-- The round chart from that of `i`. -/
theorem rd_swing {u : ℂ} (hu : u ∈ H) {x : Sph} (hx : x ∈ closure half) :
    (Complex.I - star u) + (Complex.I + star u) * rd Complex.I x ≠ 0 ∧
      rd u x = ((Complex.I - u) + (Complex.I + u) * rd Complex.I x) / ((Complex.I - star u) + (Complex.I + star u) * rd Complex.I x) := by
  have hu' : (0 : ℝ) < u.im := hu
  have hne : (Complex.I - star u) + (Complex.I + star u) * rd Complex.I x ≠ 0 := fun h => by
    have h1 : Complex.I - star u = -((Complex.I + star u) * rd Complex.I x) := eq_neg_of_add_eq_zero_left h
    have h2 : ‖Complex.I - star u‖ ≤ ‖Complex.I + star u‖ := by
      rw [h1, norm_neg, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (rd_spec N49_2Fin.I_mem hx).2.1
    have h3 : ‖Complex.I - star u‖ ^ 2 ≤ ‖Complex.I + star u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply] at h3
    simp at h3
    nlinarith
  refine ⟨hne, ?_⟩
  induction x using OnePoint.rec with
  | infty =>
    have e1 : ∀ {v : ℂ}, v ∈ H → rd v OnePoint.infty = 1 := fun hv => rd_pole hv
    rw [e1 N49_2Fin.I_mem] at hne ⊢
    rw [e1 hu, eq_div_iff hne]; ring
  | coe z =>
    have hz : 0 ≤ z.im := N47_2Fin.mem_chalf.1 hx
    have e1 : ∀ {v : ℂ}, v ∈ H → rd v (z : Sph) = (z - v) / (z - star v) := fun hv => rd_pt hv hz
    have hd : ∀ {v : ℂ}, v ∈ H → z - star v ≠ 0 := fun {v} hv h => by
      have h1 := congrArg Complex.im h
      have h2 : (0 : ℝ) < v.im := hv
      simp at h1; linarith
    rw [e1 N49_2Fin.I_mem] at hne ⊢
    rw [e1 hu, div_eq_div_iff (hd hu) hne]
    have h1 := hd N49_2Fin.I_mem
    have h2 : star Complex.I = -Complex.I := by simp
    rw [h2] at h1 ⊢
    field_simp
    ring

/-- The round chart is continuous in the centre and in the point together. -/
theorem rd_joint : ContinuousOn (fun q : ℂ × Sph => rd q.1 q.2) (H ×ˢ closure half) := by
  have h3 : ContinuousOn (fun q : ℂ × Sph => rd Complex.I q.2) (H ×ˢ closure half) := (rd_cont N49_2Fin.I_mem).comp continuousOn_snd fun q hq => hq.2
  have h4 : ContinuousOn (fun q : ℂ × Sph => star q.1) (H ×ˢ closure half) := (continuous_star.comp continuous_fst).continuousOn
  refine ContinuousOn.congr (f := fun q : ℂ × Sph => ((Complex.I - q.1) + (Complex.I + q.1) * rd Complex.I q.2) /
    ((Complex.I - star q.1) + (Complex.I + star q.1) * rd Complex.I q.2)) ?_ fun q hq => (rd_swing hq.1 hq.2).2
  refine ContinuousOn.div ?_ ?_ fun q hq => (rd_swing hq.1 hq.2).1
  · exact (continuousOn_const.sub continuousOn_fst).add ((continuousOn_const.add continuousOn_fst).mul h3)
  · exact (continuousOn_const.sub h4).add ((continuousOn_const.add h4).mul h3)

/-- The pairs of a centre `u` and a path in the closed half-plane so that in the round chart of `u` every time interval with an image larger than `δ` covers a disk of radius `r`. -/
def Gj (δ r : ℝ) : Set (ℂ × RawCurve) := {q | q.1 ∈ H ∧ (∀ u, q.2 u ∈ closure half) ∧ ∀ s t : I, ∀ u ∈ Icc s t, ∀ w ∈ Icc s t,
  δ < dist (rd q.1 (q.2 u)) (rd q.1 (q.2 w)) → ∃ z ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall z r, ∃ x ∈ Icc s t, rd q.1 (q.2 x) = y}

theorem rd_tendsto {ι : Type*} {l : Filter ι} {a : ι → ℂ} {b : ι → Sph} {v : ℂ} {x : Sph} (hv : v ∈ H) (hx : x ∈ closure half)
    (ha : Tendsto a l (𝓝 v)) (hb : Tendsto b l (𝓝 x)) (h : ∀ᶠ i in l, a i ∈ H ∧ b i ∈ closure half) :
    Tendsto (fun i => rd (a i) (b i)) l (𝓝 (rd v x)) := by
  have h1 : ContinuousWithinAt (fun q : ℂ × Sph => rd q.1 q.2) (H ×ˢ closure half) (v, x) := rd_joint (v, x) (mk_mem_prod hv hx)
  have h2 : Tendsto (fun i => (a i, b i)) l (𝓝[H ×ˢ closure half] (v, x)) :=
    tendsto_nhdsWithin_iff.2 ⟨ha.prodMk_nhds hb, h.mono fun i hi => mk_mem_prod hi.1 hi.2⟩
  exact Tendsto.comp (g := fun q : ℂ × Sph => rd q.1 q.2) (f := fun i => (a i, b i)) h1 h2

/-- `Gj` is closed in the open set of all pairs with `u` in the half-plane. -/
theorem Gj_closed (δ r : ℝ) : closure (Gj δ r) ∩ {q | q.1 ∈ H} ⊆ Gj δ r := by
  rintro ⟨u₀, p⟩ ⟨hcl, hu₀⟩
  obtain ⟨f, hm, hf⟩ := mem_closure_iff_ultrafilter.1 hcl
  replace hu₀ : u₀ ∈ H := hu₀
  have hf1 : Tendsto (fun q : ℂ × RawCurve => q.1) f (𝓝 u₀) := (continuous_fst.tendsto (u₀, p)).comp (show Tendsto id (f : Filter (ℂ × RawCurve)) _ from hf)
  have hf2 : Tendsto (fun q : ℂ × RawCurve => q.2) f (𝓝 p) := (continuous_snd.tendsto (u₀, p)).comp (show Tendsto id (f : Filter (ℂ × RawCurve)) _ from hf)
  have hev : ∀ {τ : ℂ × RawCurve → I} {x : I}, Tendsto τ f (𝓝 x) → Tendsto (fun q : ℂ × RawCurve => q.2 (τ q)) f (𝓝 (p x)) := fun {τ x} hτ =>
    (continuous_eval.tendsto (p, x)).comp (hf2.prodMk_nhds hτ)
  have hm' : ∀ᶠ q in (f : Filter (ℂ × RawCurve)), q ∈ Gj δ r := hm
  have hcl : ∀ u, p u ∈ closure half := fun u => isClosed_closure.mem_of_tendsto (hev (τ := fun _ => u) tendsto_const_nhds) (by
    filter_upwards [hm'] with q hq using hq.2.1 u)
  have hH : ∀ {τ : ℂ × RawCurve → I} {x : I}, Tendsto τ f (𝓝 x) → Tendsto (fun q : ℂ × RawCurve => rd q.1 (q.2 (τ q))) f (𝓝 (rd u₀ (p x))) := by
    intro τ x hτ
    refine rd_tendsto hu₀ (hcl x) hf1 (hev hτ) ?_
    filter_upwards [hm'] with q hq using ⟨hq.1, hq.2.1 _⟩
  refine ⟨hu₀, hcl, fun s t u hu w hw hd => ?_⟩
  have h1 : ∀ᶠ q : ℂ × RawCurve in f, δ < dist (rd q.1 (q.2 u)) (rd q.1 (q.2 w)) :=
    ((hH (τ := fun _ => u) tendsto_const_nhds).dist (hH (τ := fun _ => w) tendsto_const_nhds)).eventually (lt_mem_nhds hd)
  have h2 : ∀ᶠ q : ℂ × RawCurve in f, ∃ z ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall z r, ∃ x ∈ Icc s t, rd q.1 (q.2 x) = y := by
    filter_upwards [hm', h1] with q hq hq1 using hq.2.2 s t u hu w hw hq1
  obtain ⟨Z, hZ⟩ := h2.choice
  obtain ⟨z, hz, hzl⟩ := ult_lim (isCompact_closedBall (0 : ℂ) 1) f (hZ.mono fun q hq => hq.1)
  refine ⟨z, hz, fun y hy => ?_⟩
  have h3 : ∀ᶠ q : ℂ × RawCurve in f, ∃ x ∈ Icc s t, rd q.1 (q.2 x) = y + (Z q - z) := hZ.mono fun q hq => hq.2 _ (by
    rw [mem_closedBall, dist_eq_norm] at hy ⊢
    rwa [show y + (Z q - z) - Z q = y - z by ring])
  obtain ⟨τ, hτ⟩ := h3.choice
  obtain ⟨x, hx, hxl⟩ := ult_lim (isCompact_Icc (a := s) (b := t)) f (hτ.mono fun q hq => hq.1)
  refine ⟨x, hx, tendsto_nhds_unique (hH (τ := τ) hxl) ?_⟩
  have h4 : Tendsto (fun q => y + (Z q - z)) f (𝓝 (y + (z - z))) := tendsto_const_nhds.add ((show Tendsto Z f (𝓝 z) from hzl).sub_const z)
  rw [sub_self, add_zero] at h4
  exact h4.congr' (hτ.mono fun q hq => hq.2.symm)

theorem measurable_Gj (δ r : ℝ) : MeasurableSet (Gj δ r) := by
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have e : Gj δ r = closure (Gj δ r) ∩ {q | q.1 ∈ H} := Subset.antisymm (fun q hq => ⟨subset_closure hq, hq.1⟩) (Gj_closed δ r)
  rw [e]
  exact isClosed_closure.measurableSet.inter (hHo.preimage continuous_fst).measurableSet

variable {K : ℝ}

/-- A path which is not in `Gj` has a thin interval. -/
theorem thin_of_not {δ r : ℝ} {A : Curve} (hA : ∀ u, A.rep u ∈ closure half) {u : ℂ} (hu : u ∈ H) (hn : (u, A.rep) ∉ Gj δ r) :
    ThinInterval (A.map (roundIn u)) δ r := by
  have htr : A.trace ⊆ closure half := by
    rintro _ ⟨x, hx, rfl⟩
    have := hA ⟨x, hx⟩
    rwa [rep_run] at this
  have hn' : ∃ s t : I, ∃ x ∈ Icc s t, ∃ w ∈ Icc s t, δ < dist (rd u (A.rep x)) (rd u (A.rep w)) ∧
      ¬ ∃ z ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall z r, ∃ x ∈ Icc s t, rd u (A.rep x) = y := by
    by_contra! h
    exact hn ⟨hu, hA, fun s t x hx w hw hd => by
      obtain ⟨z, hz, h3⟩ := h s t x hx w hw hd
      exact ⟨z, hz, h3⟩⟩
  obtain ⟨s, t, x, hx, w, hw, hd, hb⟩ := hn'
  have e : pt ⁻¹' (roundIn u '' (A.run '' Icc (s : ℝ) t)) = (fun x : I => rd u (A.rep x)) '' Icc s t := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
      have hxI : x ∈ I := ⟨s.2.1.trans hx.1, hx.2.trans t.2.2⟩
      refine ⟨⟨x, hxI⟩, hx, ?_⟩
      rw [(rd_spec hu (htr ⟨x, hxI, rfl⟩)).1] at e
      have := OnePoint.coe_injective e
      show rd u (A.rep _) = y
      rw [rep_run]; exact this
    · rintro ⟨x, hx, rfl⟩
      refine ⟨A.run x, ⟨x, hx, rfl⟩, ?_⟩
      rw [(rd_spec hu (htr ⟨x, x.2, rfl⟩)).1]
      show _ = pt (rd u (A.rep x))
      rw [rep_run]
  have hbd : ∀ x : I, ‖rd u (A.rep x)‖ ≤ 1 := fun x => (rd_spec hu (hA x)).2.1
  refine thin_iff.2 ⟨roundIn u '' (A.run '' Icc (s : ℝ) t), (arc_map ((N47_2Fin.continuousOn_roundIn hu).mono htr)).2
    ⟨_, ⟨s, s.2, t, t.2, hx.1.trans hx.2, rfl⟩, rfl⟩, ?_, fun z hz => ?_⟩
  · rw [e]
    refine hd.le.trans (dist_le_diam_of_mem ?_ (mem_image_of_mem _ hx) (mem_image_of_mem _ hw))
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset ?_
    rintro _ ⟨x, -, rfl⟩
    exact mem_closedBall_zero_iff.2 (hbd x)
  · rw [e] at hz
    rcases lt_or_ge r 0 with hr | hr
    · exact hb ⟨0, by simp, fun y hy => by rw [closedBall_eq_empty.2 hr] at hy; exact hy.elim⟩
    · refine hb ⟨z, ?_, fun y hy => hz hy⟩
      obtain ⟨x, -, hx⟩ := hz (mem_closedBall_self hr)
      rw [← hx]; exact mem_closedBall_zero_iff.2 (hbd x)

/-- For each centre `u` the filling is in `Gj δ r₀`, up to an event of probability `ε`; `r₀` does not depend on `u`. -/
theorem gj_small (hK : K ∈ Ioo (4 : ℝ) 8) {δ : ℝ} (hδ : 0 < δ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r₀ > 0, ∀ u ∈ H, Word.bare.field K {g | (u, (plainFill K g).rep) ∉ Gj δ r₀} ≤ ε := by
  obtain ⟨r₀, h0, h⟩ := thin_round hK hδ hε
  refine ⟨r₀, h0, fun u hu => (measure_mono_ae ?_).trans (h u hu 1 norm_one (roundIn u) fun y hy => by rw [one_mul]; exact (rd_spec hu hy).1)⟩
  filter_upwards [ae_fat hK] with g hg hn
  exact thin_of_not hg.1 hu hn

end MoT.Num.N24_10
