import MoT.Num.N24_10Curve
import MoT.Num.N24_10Areas

/-!
# 24.10: an interval of time which covers a disk is long

`cover`: a large step of the curve in the round chart covers a disk of the given radius. `area_le`: what is covered during a time interval has at most the
area of its length. `net`: finitely many small disks, one in each disk of radius `r`. `exists_bump`: a test function for each of them. `ob_le`,
`ob_one`: the integrals of the test functions and the total area.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open scoped Real ENNReal NNReal

namespace MoT.Num.N24_10

open MoT.Sfc MoT.Sk24 MoT.Sk24t MoT.Sk26 MoT.Sk26t
open MoT.S26B (Lift)

local notation "I" => unitInterval

/-- A step larger than `δ` of a path without thin intervals covers a disk of radius `r`. -/
theorem cover {u : ℂ} {p : ℝ → Sph} (hp : ContinuousOn p I) {δ r : ℝ} (hG : (u, (Curve.ofFun p).rep) ∈ Gj δ r) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (hst : s ≤ t) (hd : δ < dist (rd u (p s)) (rd u (p t))) : ∃ z ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall z r, ∃ τ ∈ Icc s t, rd u (p τ) = y := by
  obtain ⟨s', hs', t', ht', hst', e⟩ := (arc_fun hp (S := p '' Icc s t)).2 ⟨s, hs, t, ht, hst, rfl⟩
  have hsub : ∀ {w : ℝ}, w ∈ Icc s' t' → w ∈ I := fun hw => ⟨hs'.1.trans hw.1, hw.2.trans ht'.2⟩
  obtain ⟨a, ha, ea⟩ : p s ∈ (Curve.ofFun p).run '' Icc s' t' := e ▸ mem_image_of_mem _ ⟨le_rfl, hst⟩
  obtain ⟨b, hb, eb⟩ : p t ∈ (Curve.ofFun p).run '' Icc s' t' := e ▸ mem_image_of_mem _ ⟨hst, le_rfl⟩
  obtain ⟨z, hz, h⟩ := hG.2.2 ⟨s', hs'⟩ ⟨t', ht'⟩ ⟨a, hsub ha⟩ ha ⟨b, hsub hb⟩ hb (by
    show δ < dist (rd u ((Curve.ofFun p).rep _)) (rd u ((Curve.ofFun p).rep _))
    rw [rep_run, rep_run]
    show δ < dist (rd u ((Curve.ofFun p).run a)) (rd u ((Curve.ofFun p).run b))
    rw [ea, eb]; exact hd)
  refine ⟨z, hz, fun y hy => ?_⟩
  obtain ⟨w, hw, ew⟩ := h y hy
  obtain ⟨τ, hτ, eτ⟩ : (Curve.ofFun p).run w ∈ p '' Icc s t := e ▸ mem_image_of_mem _ (show (w : ℝ) ∈ Icc s' t' from hw)
  refine ⟨τ, hτ, ?_⟩
  rw [eτ, ← ew]
  show _ = rd u ((Curve.ofFun p).rep w)
  rw [rep_run]

/-- What the lift covers during `[a, b]` has at most the area `b - a`, because the time of the curve is the area and almost no time is repeated. -/
theorem area_le {γ : ℝ} {h : PlaneField} {η : Contour} {A B : ℝ} {F : SphereMap} {k : HField} {β : ℝ → Sph} (L : Lift γ h η A B F k β)
    (ho : ∀ᵐ t : ℝ, η.η ⁻¹' {η.η t} = {t}) {S : Set ℂ} (hS : S ⊆ points hWin) (hm : MeasurableSet S) {a b : ℝ} (ha : A ≤ a) (hb : b ≤ B)
    (hc : pt '' S ⊆ β '' Icc a b) : qArea γ k S ≤ ENNReal.ofReal (b - a) := by
  rw [← L.occ S hS hm, ← Real.volume_Icc]
  refine measure_mono_ae ?_
  filter_upwards [ho] with t ht hu
  obtain ⟨τ, hτ, e⟩ := hc hu.2
  have h1 := L.lift τ ⟨ha.trans hτ.1, hτ.2.trans hb⟩
  rw [e, L.lift t hu.1] at h1
  have h2 : τ ∈ η.η ⁻¹' {η.η t} := (OnePoint.coe_injective h1).symm
  rw [ht] at h2
  rw [← mem_singleton_iff.1 h2]; exact hτ

/-- Finitely many disks in the open unit disk, one of them in each disk of radius `r` with its centre in the closed unit disk. -/
theorem net {r : ℝ} (hr : 0 < r) : ∃ (s : Finset ℂ), ∃ ρ > 0, (∀ w ∈ s, ‖w‖ + ρ < 1) ∧ ∀ z ∈ closedBall (0 : ℂ) 1, ∃ w ∈ s, closedBall w ρ ⊆ closedBall z r := by
  set r' := min r 1 with hr'
  have h0 : 0 < r' := lt_min hr one_pos
  have h1 : r' ≤ 1 := min_le_right _ _
  obtain ⟨s, hs, hc⟩ := (isCompact_closedBall (0 : ℂ) (1 - r' / 2)).elim_nhds_subcover (fun w => ball w (r' / 8)) fun w _ => ball_mem_nhds w (by positivity)
  refine ⟨s, r' / 8, by positivity, fun w hw => ?_, fun z hz => ?_⟩
  · have := mem_closedBall_zero_iff.1 (hs w hw)
    linarith
  · have hz1 := mem_closedBall_zero_iff.1 hz
    have h2 : ((1 - r' / 2 : ℝ) : ℂ) * z ∈ closedBall (0 : ℂ) (1 - r' / 2) := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      exact mul_le_of_le_one_right (by linarith) hz1
    obtain ⟨w, hw, h3⟩ := mem_iUnion₂.1 (hc h2)
    refine ⟨w, hw, fun y hy => ?_⟩
    rw [mem_ball, dist_eq_norm] at h3
    rw [mem_closedBall, dist_eq_norm] at hy ⊢
    have h4 : ‖((1 - r' / 2 : ℝ) : ℂ) * z - z‖ ≤ r' / 2 := by
      have e : ((1 - r' / 2 : ℝ) : ℂ) * z - z = ((-(r' / 2) : ℝ) : ℂ) * z := by push_cast; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) hz1
    have e : y - z = (y - w) + (-(((1 - r' / 2 : ℝ) : ℂ) * z - w)) + (((1 - r' / 2 : ℝ) : ℂ) * z - z) := by ring
    rw [e]
    refine (norm_add₃_le).trans ?_
    rw [norm_neg]
    linarith [min_le_left r 1]

/-- A test function carried by the points of the half-plane which go to a given disk. -/
theorem exists_bump {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hw : ‖w‖ + ρ < 1) : ∃ (φ : C(Sph, ℝ)) (V : Set ℂ), (∀ p, 0 ≤ φ p ∧ φ p ≤ 1) ∧ IsOpen V ∧ V.Nonempty ∧
    V ⊆ points hWin ∧ (∀ z ∈ V, φ (pt z) = 1) ∧ ∃ G : Set ℂ, IsOpen G ∧ G ⊆ points hWin ∧ (∀ z ∈ G, cayley (pt z) ∈ closedBall w ρ) ∧
      ∀ z ∉ G, φ (pt z) = 0 := by
  have hwD : w ∈ D := mem_ball_zero_iff.2 (by linarith)
  obtain ⟨⟨y₀, hy₀, e₀⟩, e₁⟩ := dth_half N49_2Fin.I_mem hwD
  rw [← e₀] at e₁
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hc : ContinuousOn (fun z : ℂ => rd Complex.I (pt z)) H :=
    (rd_cont N49_2Fin.I_mem).comp OnePoint.continuous_coe.continuousOn fun z hz => subset_closure ⟨z, hz, rfl⟩
  have hVo : IsOpen (H ∩ (fun z : ℂ => rd Complex.I (pt z)) ⁻¹' ball w ρ) := hc.isOpen_inter_preimage hHo isOpen_ball
  obtain ⟨s, hs, hsub⟩ := isOpen_iff.1 hVo y₀ ⟨hy₀, by show rd Complex.I (pt y₀) ∈ ball w ρ; rw [e₁]; exact mem_ball_self hρ⟩
  have hc1 : IsClosed (pt '' ball y₀ s)ᶜ := (OnePoint.isOpenMap_coe _ isOpen_ball).isClosed_compl
  have hc2 : IsClosed (pt '' closedBall y₀ (s / 2)) := ((isCompact_closedBall y₀ (s / 2)).image OnePoint.continuous_coe).isClosed
  have hdis : Disjoint (pt '' ball y₀ s)ᶜ (pt '' closedBall y₀ (s / 2)) := by
    refine disjoint_left.2 fun p hp hp' => hp (image_mono (closedBall_subset_ball (by linarith)) hp')
  obtain ⟨φ, f0, f1, f2⟩ := exists_continuous_zero_one_of_isClosed hc1 hc2 hdis
  refine ⟨φ, ball y₀ (s / 2), fun p => ⟨(f2 p).1, (f2 p).2⟩, isOpen_ball, ⟨y₀, mem_ball_self (by positivity)⟩,
    fun z hz => (hsub (ball_subset_ball (by linarith) hz)).1, fun z hz => f1 (mem_image_of_mem _ (ball_subset_closedBall hz)), ball y₀ s, isOpen_ball,
    fun z hz => (hsub hz).1, fun z hz => ?_, fun z hz => f0 ?_⟩
  · have h1 := hsub hz
    rw [cay_rd (le_of_lt h1.1)]
    exact ball_subset_closedBall h1.2
  · rintro ⟨z', hz', e⟩
    rw [OnePoint.coe_injective e] at hz'
    exact hz hz'

variable {γ : ℝ} {k : HField} {H : HField → ℝ}

/-- The coordinate `e^H (z - e)` after the dilation. -/
theorem coord_eq {E t : ℝ} (ht : 0 < t) (z : ℂ) :
    ((E * Real.exp 1 / t : ℝ) : ℂ) * (((t * Real.exp (-1) : ℝ) : ℂ) * z) + ((-(E * Real.exp 1) : ℝ) : ℂ) = (E : ℂ) * (z - ((Real.exp 1 : ℝ) : ℂ)) := by
  have h1 : (E * Real.exp 1 / t) * (t * Real.exp (-1)) = E := by
    rw [Real.exp_neg]; field_simp
  rw [← mul_assoc, ← Complex.ofReal_mul, h1]
  push_cast; ring

/-- The integral of a test function is at most the area of the points of its carrier. -/
theorem ob_le (hγ : γ ∈ Ioo 0 2) (hk : Sk03.AreaGood γ k) (hf : IsFiniteMeasure (qArea γ k)) {t : ℝ} (ht : 0 < t) {φ : C(Sph, ℝ)}
    (hφ : ∀ p, 0 ≤ φ p ∧ φ p ≤ 1) {G : Set ℂ} (hG : IsOpen G) (hGH : G ⊆ points hWin) (h0 : ∀ z ∉ G, φ (pt z) = 0) :
    ∃ S : Set ℂ, IsOpen S ∧ S ⊆ points hWin ∧ (∀ y ∈ S, ∃ z ∈ G, rd (Upt γ H (k, t)) (pt y) = cayley (pt z)) ∧
      ob γ H φ (atTag γ 1 (k, t)) ≤ (qArea γ k S).toReal := by
  set E := Real.exp (H (atTag γ 1 (k, t))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have ha : 0 < E * Real.exp 1 := mul_pos hE0 (Real.exp_pos _)
  let g : ℂ → ℂ := fun y => ((E * Real.exp 1 / t : ℝ) : ℂ) * y + ((-(E * Real.exp 1) : ℝ) : ℂ)
  have hg : Continuous g := by fun_prop
  have hgi : ∀ y, (g y).im = E * Real.exp 1 / t * y.im := fun y => by
    show (((E * Real.exp 1 / t : ℝ) : ℂ) * y + ((-(E * Real.exp 1) : ℝ) : ℂ)).im = _
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
  have hSH : g ⁻¹' G ⊆ points hWin := fun y hy => by
    have h1 : 0 < (g y).im := hGH hy
    rw [hgi] at h1
    exact (mul_pos_iff_of_pos_left (div_pos ha ht)).1 h1
  refine ⟨g ⁻¹' G, hG.preimage hg, hSH, fun y hy => ⟨g y, hy, ?_⟩, ?_⟩
  · rw [Upt_eq (x := (k, t)) ht, ← chart_rd ha ht (subset_closure ⟨y, hSH hy, rfl⟩)]
    rfl
  · have hs : 0 < t * Real.exp (-1) := mul_pos ht (Real.exp_pos _)
    obtain ⟨a1, a2⟩ := S03A4.area_chart hγ hk (conf_mul_half hs)
    set B : Set ℂ := {z | (E : ℂ) * (z - ((Real.exp 1 : ℝ) : ℂ)) ∈ G} with hB
    have hBo : IsOpen B := hG.preimage (by fun_prop)
    have hBH : B ⊆ points hWin := fun z hz => by
      have h1 : 0 < ((E : ℂ) * (z - ((Real.exp 1 : ℝ) : ℂ))).im := hGH hz
      rw [Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
      exact (mul_pos_iff_of_pos_left hE0).1 h1
    have h1 : qArea γ (atTag γ 1 (k, t)) B ≤ qArea γ k (g ⁻¹' G) := by
      rw [show qArea γ (atTag γ 1 (k, t)) B = _ from a2 B hBH hBo.measurableSet]
      refine measure_mono ?_
      rintro _ ⟨z, hz, rfl⟩
      show ((E * Real.exp 1 / t : ℝ) : ℂ) * (((t * Real.exp (-1) : ℝ) : ℂ) * z) + ((-(E * Real.exp 1) : ℝ) : ℂ) ∈ G
      rw [coord_eq ht]; exact hz
    have hfB : qArea γ (atTag γ 1 (k, t)) B ≠ ⊤ := (h1.trans_lt (measure_lt_top _ _)).ne
    refine le_trans ?_ (ENNReal.toReal_mono (measure_ne_top _ _) h1)
    have h2 : ∀ z, φ (pt ((E : ℂ) * (z - ((Real.exp 1 : ℝ) : ℂ)))) ≤ B.indicator 1 z := fun z => by
      by_cases hz : z ∈ B
      · rw [indicator_of_mem hz]; exact (hφ _).2
      · rw [indicator_of_notMem hz]; exact (h0 _ hz).le
    calc _ ≤ ∫ z, B.indicator (1 : ℂ → ℝ) z ∂qArea γ (atTag γ 1 (k, t)) :=
          integral_mono_of_nonneg (ae_of_all _ fun z => (hφ _).1) ((integrable_indicator_iff hBo.measurableSet).2
            (integrableOn_const (C := (1 : ℝ)) hfB)) (ae_of_all _ h2)
      _ = _ := integral_indicator_one hBo.measurableSet

/-- The total area. -/
theorem ob_one (hγ : γ ∈ Ioo 0 2) {h : PlaneField} {η : Contour} {A B : ℝ} {F : SphereMap} {β : ℝ → Sph} (L : Lift γ h η A B F k β) {t : ℝ} (ht : 0 < t) :
    ob γ H 1 (atTag γ 1 (k, t)) = B - A := by
  have hs : 0 < t * Real.exp (-1) := mul_pos ht (Real.exp_pos _)
  obtain ⟨a1, a2⟩ := S03A4.area_chart hγ L.good (conf_mul_half hs)
  have e : (mulChart ((t * Real.exp (-1) : ℝ) : ℂ)) '' points hWin = points hWin := by
    refine Subset.antisymm (conf_mul_half hs).maps.image_subset fun y hy => ⟨(((t * Real.exp (-1))⁻¹ : ℝ) : ℂ) * y, ?_, ?_⟩
    · show 0 < ((((t * Real.exp (-1))⁻¹ : ℝ) : ℂ) * y).im
      rw [Complex.im_ofReal_mul]; exact mul_pos (inv_pos.2 hs) hy
    · show ((t * Real.exp (-1) : ℝ) : ℂ) * ((((t * Real.exp (-1))⁻¹ : ℝ) : ℂ) * y) = y
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne', Complex.ofReal_one, one_mul]
  have h1 : qArea γ (atTag γ 1 (k, t)) univ = ENNReal.ofReal (B - A) := by
    show qArea γ (chg γ hWin (mulChart ((t * Real.exp (-1) : ℝ) : ℂ)) k) univ = _
    rw [← measure_inter_conull (s := univ) (t := points hWin) a1.lim.1, univ_inter,
      a2 _ subset_rfl hWin.isOpen.measurableSet, e,
      ← L.occ _ subset_rfl hWin.isOpen.measurableSet, ← Real.volume_Icc]
    refine le_antisymm (measure_mono fun u hu => hu.1) ?_
    refine (measure_mono (t := {u | u ∈ Icc A B ∧ β u ∈ pt '' points hWin} ∪ {u | u ∈ Icc A B ∧ β u ∉ half}) fun u hu => ?_).trans
      ((measure_union_le _ _).trans (by rw [L.bdry, add_zero]))
    by_cases h : β u ∈ half
    · exact Or.inl ⟨hu, h⟩
    · exact Or.inr ⟨hu, h⟩
  show ∫ _, (1 : ℝ) ∂qArea γ (atTag γ 1 (k, t)) = _
  rw [integral_const, smul_eq_mul, mul_one, Measure.real, h1, ENNReal.toReal_ofReal (sub_pos.2 L.lt).le]

end MoT.Num.N24_10
