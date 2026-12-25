import MoT.Num.N23_ray_piecelen

/-! # The length of a piece of a curve is unique

The length of a piece is read by every part of a shore chart which maps the half-plane into the window. Near each time of
the piece which is seen from the left there is such a part: the half-plane is mapped conformally onto a small half-disk at
the point of the edge. Countably many of the times covered in this way fill the seen part of the piece. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT MoT.Sfc MoT.Anc

namespace MoT.N23.Piece

open MoT.N23

/-- The conformal map of the upper half-plane onto the half-disk of radius `r` at the real point `a`. The edge `(0, ∞)`
goes to the diameter. -/
private def halfDiskMap (a r : ℝ) (z : ℂ) : ℂ :=
  a + r * ((z ^ (2 : ℂ)⁻¹ - 1) / (z ^ (2 : ℂ)⁻¹ + 1))

/-- The boundary values of `halfDiskMap` on `(0, ∞)`. -/
private def halfDiskEdge (a r x : ℝ) : ℝ := a + r * ((Real.sqrt x - 1) / (Real.sqrt x + 1))

private lemma root_quadrant {z : ℂ} (hz : 0 < z.im) : 0 < (z ^ (2 : ℂ)⁻¹).re ∧ 0 < (z ^ (2 : ℂ)⁻¹).im := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have h1 : z.arg < Real.pi := Complex.arg_lt_pi_iff.2 (Or.inr hz.ne')
  have h2 : 0 ≤ z.arg := Complex.arg_nonneg_iff.2 hz.le
  have h3 : z.arg ≠ 0 := fun h => hz.ne' (Complex.arg_eq_zero_iff.1 h).2
  have h4 : 0 < z.arg := lt_of_le_of_ne h2 h3.symm
  have him : (Complex.log z * (2 : ℂ)⁻¹).im = z.arg / 2 := by
    rw [← div_eq_mul_inv, Complex.div_ofNat_im, Complex.log_im]
  rw [Complex.cpow_def_of_ne_zero hz0, Complex.exp_re, Complex.exp_im, him]
  exact ⟨mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩),
    mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))⟩

private lemma add_one_ne {s : ℂ} (hs : 0 < s.re) : s + 1 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

private lemma halfDiskMap_mem (a : ℝ) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : 0 < z.im) :
    0 < (halfDiskMap a r z).im ∧ dist (halfDiskMap a r z) a < r := by
  obtain ⟨hre, him⟩ := root_quadrant hz
  unfold halfDiskMap
  generalize z ^ (2 : ℂ)⁻¹ = s at hre him
  have hne := add_one_ne hre
  have hN : 0 < Complex.normSq (s + 1) := Complex.normSq_pos.2 hne
  constructor
  · have : ((s - 1) / (s + 1)).im = 2 * s.im / Complex.normSq (s + 1) := by
      rw [Complex.div_im, ← sub_div]
      congr 1
      simp
      ring
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, this]
    exact mul_pos hr (div_pos (by linarith) hN)
  · have hlt : ‖s - 1‖ < ‖s + 1‖ := by
      rw [Complex.norm_def, Complex.norm_def]
      refine Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) ?_
      simp [Complex.normSq_apply]
      nlinarith
    have hq : ‖(s - 1) / (s + 1)‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 hne)]
      exact hlt
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr hq

private lemma halfDiskMap_ofReal (a r : ℝ) {x : ℝ} (hx : 0 ≤ x) : halfDiskMap a r x = halfDiskEdge a r x := by
  have h : (x : ℂ) ^ (2 : ℂ)⁻¹ = (Real.sqrt x : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]
    norm_num
  unfold halfDiskMap halfDiskEdge
  rw [h]
  push_cast
  ring

private lemma halfDiskEdge_image (a : ℝ) {r : ℝ} (hr : 0 < r) : halfDiskEdge a r '' Ioi 0 = Ioo (a - r) (a + r) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
    have h1 : (Real.sqrt x - 1) / (Real.sqrt x + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have h2 : -1 < (Real.sqrt x - 1) / (Real.sqrt x + 1) := by rw [lt_div_iff₀ (by linarith)]; linarith
    unfold halfDiskEdge
    constructor <;> nlinarith
  · intro y hy
    set v := (y - a) / r with hv
    have hv1 : v < 1 := by rw [hv, div_lt_one hr]; linarith [hy.2]
    have hv2 : -1 < v := by rw [hv, lt_div_iff₀ hr]; linarith [hy.1]
    have hs : 0 < (1 + v) / (1 - v) := div_pos (by linarith) (by linarith)
    refine ⟨((1 + v) / (1 - v)) ^ 2, mem_Ioi.2 (by positivity), ?_⟩
    have h1 : 1 - v ≠ 0 := by linarith
    have h2 : ((1 + v) / (1 - v) - 1) / ((1 + v) / (1 - v) + 1) = v := by
      field_simp
      ring
    unfold halfDiskEdge
    rw [Real.sqrt_sq hs.le, h2, hv]
    field_simp
    ring

private lemma halfDisk_edgeChart (a : ℝ) {r : ℝ} (hr : 0 < r) {J : Set ℝ} (hJ : Ioo (a - r) (a + r) ⊆ J) :
    EdgeChart (halfDiskMap a r) hWin hWin (Ioi 0) J (halfDiskEdge a r) := by
  have hslit : ∀ z : ℂ, 0 < z.im → z ∈ Complex.slitPlane := fun z hz => Or.inr hz.ne'
  have hdiff : ∀ z : ℂ, z ∈ Complex.slitPlane → 0 < (z ^ (2 : ℂ)⁻¹).re → DifferentiableAt ℂ (halfDiskMap a r) z := by
    intro z hz hre
    have h : DifferentiableAt ℂ (fun w : ℂ => w ^ (2 : ℂ)⁻¹) z := differentiableAt_id.cpow_const hz
    exact (differentiableAt_const _).add
      ((differentiableAt_const _).mul ((h.sub_const 1).div (h.add_const 1) (add_one_ne hre)))
  refine ⟨⟨fun z hz => (hdiff z (hslit z hz) (root_quadrant hz).1).differentiableWithinAt, ?_, ?_⟩, ⟨isOpen_Ioi, ?_⟩, ?_⟩
  · intro z hz w hw h
    have hz' := add_one_ne (root_quadrant (z := z) hz).1
    have hw' := add_one_ne (root_quadrant (z := w) hw).1
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    have h1 := mul_left_cancel₀ hr' (add_left_cancel h)
    rw [div_eq_div_iff hz' hw'] at h1
    have h2 : z ^ (2 : ℂ)⁻¹ = w ^ (2 : ℂ)⁻¹ := by linear_combination h1 / 2
    have h3 := congrArg (fun s : ℂ => s ^ 2) h2
    simpa only [Complex.cpow_ofNat_inv_pow] using h3
  · exact fun z hz => (halfDiskMap_mem a hr hz).1
  · intro x _
    exact ⟨1, one_pos, by rw [inter_comm]; rfl⟩
  · intro x hx
    have hx0 : (0 : ℝ) < x := hx
    refine ⟨hJ (halfDiskEdge_image a hr ▸ mem_image_of_mem _ hx), ?_⟩
    have hre : 0 < ((x : ℂ) ^ (2 : ℂ)⁻¹).re := by
      have h : (x : ℂ) ^ (2 : ℂ)⁻¹ = (Real.sqrt x : ℂ) := by
        rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx0.le]
        norm_num
      rw [h, Complex.ofReal_re]
      exact Real.sqrt_pos.2 hx0
    have h := (hdiff x (Complex.ofReal_mem_slitPlane.2 hx0) hre).continuousAt.tendsto
    rw [halfDiskMap_ofReal a r hx0.le] at h
    exact h.mono_left nhdsWithin_le_nhds

/-- Near a time of the piece which is seen from the left, every length of the piece is read by one edge chart. -/
private lemma pieceLen_local (γ : ℝ) {U : Window} (k : Fld U) (C : Curve) (x y : ℝ)
    (hC : ∀ u ∈ Ioo x y, C.run u = pt (point C u) ∧ point C u ∈ points U) (t : ℝ) (ht : t ∈ Ioo x y)
    (hs : t ∈ seen C Side.left) :
    ∃ V ∈ 𝓝 t, ∀ ν ν' : Measure ℝ, IsPieceLen γ k C (Ioo x y) ν → IsPieceLen γ k C (Ioo x y) ν' →
      ν.restrict V = ν'.restrict V := by
  obtain ⟨F, J, u, hF, a, ha, hat⟩ := hs
  obtain ⟨W, -, hW⟩ := hF.comp
  have hmono : StrictMonoOn u J := by simpa [Side.select] using hF.mono
  have hhalf : ∀ z : ℂ, 0 < z.im → pt z ∈ half := fun z hz => ⟨z, hz, rfl⟩
  have hcl : (a : ℂ) ∈ closure {z : ℂ | 0 < z.im} := by
    rw [Complex.closure_setOfPred_lt_im]
    simp
  have hcont : Continuous pt := OnePoint.continuous_coe
  have hacl : pt (a : ℂ) ∈ closure half := by
    have := mem_closure_image hcont.continuousAt hcl
    exact this
  have hFa : F (pt (a : ℂ)) = pt (point C t) := by
    have := hF.value a ha
    rw [hat, (hC t ht).1] at this
    exact this
  have hopen : IsOpen (pt '' points U) := OnePoint.isOpenEmbedding_coe.isOpenMap _ U.isOpen
  have hlim : Tendsto (fun z : ℂ => F (pt z)) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 (pt (point C t))) := by
    have h1 : Tendsto F (𝓝[closure half] (pt (a : ℂ))) (𝓝 (pt (point C t))) := hFa ▸ hW.2 _ hacl
    refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact hcont.continuousAt.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun z hz => subset_closure (hhalf z hz)
  have hev := hlim (hopen.mem_nhds (mem_image_of_mem pt (hC t ht).2))
  obtain ⟨r₁, hr₁, h₁⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hJa : J ∈ 𝓝 a := hF.isOpen.mem_nhds ha
  have huT : u ⁻¹' Ioo x y ∈ 𝓝 a :=
    (hF.cont.continuousAt hJa).preimage_mem_nhds (isOpen_Ioo.mem_nhds (hat ▸ ht))
  obtain ⟨r₂, hr₂, h₂⟩ := Metric.mem_nhds_iff.1 (inter_mem hJa huT)
  obtain ⟨r, hr, hrr₁, hrr₂⟩ : ∃ r > 0, r ≤ r₁ ∧ r ≤ r₂ :=
    ⟨min r₁ r₂, lt_min hr₁ hr₂, min_le_left _ _, min_le_right _ _⟩
  have hsub : Ioo (a - r) (a + r) ⊆ J ∩ u ⁻¹' Ioo x y := by
    intro b hb
    refine h₂ (Metric.ball_subset_ball hrr₂ ?_)
    rw [Real.ball_eq_Ioo]
    exact hb
  have hchart := halfDisk_edgeChart a hr (fun b hb => (hsub hb).1)
  have hmapsU : MapsTo (localCoord F ∘ halfDiskMap a r) (points hWin) (points U) := by
    intro z hz
    obtain ⟨him, hdist⟩ := halfDiskMap_mem a hr (z := z) hz
    obtain ⟨v, hv, hve⟩ := h₁ ⟨Metric.mem_ball.2 (hdist.trans_le hrr₁), him⟩
    have : localCoord F (halfDiskMap a r z) = v := by
      show value (F (pt (halfDiskMap a r z))) = v
      have hve' : pt v = F (pt (halfDiskMap a r z)) := hve
      rw [← hve']
      rfl
    rw [Function.comp_apply, this]
    exact hv
  have hmapsT : MapsTo (u ∘ halfDiskEdge a r) (Ioi 0) (Ioo x y) := fun b hb =>
    (hsub (halfDiskEdge_image a hr ▸ mem_image_of_mem _ hb)).2
  refine ⟨(u ∘ halfDiskEdge a r) '' Ioi 0, ?_, fun ν ν' h h' => ?_⟩
  · have hmem : ∀ b : ℝ, |b - a| ≤ r / 2 → b ∈ Ioo (a - r) (a + r) := fun b hb => by
      obtain ⟨h3, h4⟩ := abs_le.1 hb
      exact ⟨by linarith, by linarith⟩
    have hl : a - r / 2 ∈ J := (hsub (hmem _ (by rw [abs_le]; constructor <;> linarith))).1
    have hr' : a + r / 2 ∈ J := (hsub (hmem _ (by rw [abs_le]; constructor <;> linarith))).1
    have hIcc : Icc (a - r / 2) (a + r / 2) ⊆ Ioo (a - r) (a + r) := fun b hb =>
      ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have h3 : u (a - r / 2) < t := hat ▸ hmono hl ha (by linarith)
    have h4 : t < u (a + r / 2) := hat ▸ hmono ha hr' (by linarith)
    refine mem_of_superset (Ioo_mem_nhds h3 h4) ?_
    have hivt := intermediate_value_Icc (show a - r / 2 ≤ a + r / 2 by linarith)
      (hF.cont.mono fun b hb => (hsub (hIcc hb)).1)
    rw [image_comp, halfDiskEdge_image a hr]
    exact Ioo_subset_Icc_self.trans (hivt.trans (image_mono hIcc))
  · exact (h.2.2 Side.left F J u hF _ _ _ hchart hmapsU hmapsT).trans
      (h'.2.2 Side.left F J u hF _ _ _ hchart hmapsU hmapsT).symm

set_option linter.unusedVariables false in
/-- The length of a piece is unique. -/
theorem pieceLen_unique (γ : ℝ) {U : Window} (k : Fld U) (C : Curve) (x y : ℝ) (h0 : 0 < x) (h1 : y < 1)
    (hC : ∀ u ∈ Ioo x y, C.run u = pt (point C u) ∧ point C u ∈ points U) (ν ν' : Measure ℝ)
    (h : IsPieceLen γ k C (Ioo x y) ν) (h' : IsPieceLen γ k C (Ioo x y) ν') : ν = ν' := by
  set S := Ioo x y ∩ seen C Side.left with hS
  have key : ∀ t, ∃ V : Set ℝ, t ∈ S → V ∈ 𝓝 t ∧ ν.restrict V = ν'.restrict V := by
    intro t
    by_cases ht : t ∈ S
    · obtain ⟨V, hV, hVν⟩ := pieceLen_local γ k C x y hC t ht.1 ht.2
      exact ⟨V, fun _ => ⟨hV, hVν ν ν' h h'⟩⟩
    · exact ⟨∅, fun h => absurd h ht⟩
  choose V hV using key
  obtain ⟨s, hsS, hsc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := S) (f := V)
    fun t ht => mem_nhdsWithin_of_mem_nhds (hV t ht).1
  set W := ⋃ t ∈ s, V t with hW
  have heq : ν.restrict W = ν'.restrict W :=
    (Measure.restrict_biUnion_congr hsc).2 fun t ht => (hV t (hsS ht)).2
  have hfull : ∀ m : Measure ℝ, IsPieceLen γ k C (Ioo x y) m → m.restrict W = m := by
    intro m hm
    refine Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 ?_)
    refine measure_mono_null (t := (Ioo x y)ᶜ ∪ (Ioo x y \ seen C Side.left)) ?_
      (measure_union_null hm.1 (hm.2.1 Side.left))
    intro t ht
    by_cases h1 : t ∈ Ioo x y
    · exact Or.inr ⟨h1, fun h2 => ht (hcov ⟨h1, h2⟩)⟩
    · exact Or.inl h1
  rw [← hfull ν h, ← hfull ν' h', heq]

end MoT.N23.Piece
