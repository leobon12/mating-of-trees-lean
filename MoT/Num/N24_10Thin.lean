import MoT.Num.N24_10Cut
import IGBlueprint.S49Separated

/-!
# 24.10: no thin intervals, uniformly for all pairs of ends

`thin_round`, `thin_all`: the probability that the filling of a disk with two distinct ends has a thin interval tends to `0` with the radius, uniformly for all
pairs of ends. If the ends are far apart, a scaling of the half-plane brings the centre of the chart into a compact set (`thin_far`). If they are near to each other, the
branch towards the centre is cut at the time of `cut_exists`: the rest is a filling with ends far apart (`thin_cut`, and node 49.1 of *Imaginary Geometry*).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open scoped Real ENNReal NNReal

namespace MoT.Num.N24_10

open IGBlueprint.Lib.N49_1Fin (Fine RT gp)

/-- A turned round chart has the same thin intervals. -/
theorem thin_rot {A : Curve} (hA : A.trace = closure half) {v κ : ℂ} (hv : v ∈ H) (hκ : ‖κ‖ = 1) {f : SphereMap} (hf : ∀ x ∈ closure half, f x = pt (κ * rd v x))
    {δ ρ : ℝ} (h : ThinInterval (A.map f) δ ρ) : ThinInterval (A.map (roundIn v)) δ ρ := by
  have hκ0 : κ ≠ 0 := norm_pos_iff.1 (by rw [hκ]; exact one_pos)
  have hfc : ContinuousOn f A.trace := by
    rw [hA]
    exact (OnePoint.continuous_coe.comp_continuousOn (continuousOn_const.mul (rd_cont hv))).congr hf
  obtain ⟨S, hSa, hd, hb⟩ := thin_iff.1 h
  obtain ⟨S₁, hS₁, rfl⟩ := (arc_map hfc).1 hSa
  have hS₁c : S₁ ⊆ closure half := (arc_sub hS₁).trans hA.le
  have e1 : pt ⁻¹' (f '' S₁) = (fun y => κ * y) '' (rd v '' S₁) := by
    ext y
    constructor
    · rintro ⟨x, hx, e⟩
      rw [hf x (hS₁c hx)] at e
      exact ⟨_, ⟨x, hx, rfl⟩, OnePoint.coe_injective e⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, hf x (hS₁c hx)⟩
  have e2 : pt ⁻¹' (roundIn v '' S₁) = rd v '' S₁ := by
    ext y
    constructor
    · rintro ⟨x, hx, e⟩
      rw [(rd_spec hv (hS₁c hx)).1] at e
      exact ⟨x, hx, OnePoint.coe_injective e⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (rd_spec hv (hS₁c hx)).1⟩
  have hiso : Isometry fun y : ℂ => κ * y := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hκ, one_mul]
  refine thin_iff.2 ⟨_, (arc_map ((N47_2Fin.continuousOn_roundIn hv).mono hA.le)).2 ⟨S₁, hS₁, rfl⟩, ?_, fun z hz => ?_⟩
  · rw [e2, ← hiso.diam_image, ← e1]; exact hd
  · refine hb (κ * z) fun w hw => ?_
    rw [e1]
    refine ⟨κ⁻¹ * w, e2 ▸ hz ?_, mul_inv_cancel_left₀ hκ0 w⟩
    rw [mem_closedBall_iff_norm] at hw ⊢
    rwa [show κ⁻¹ * w - z = κ⁻¹ * (w - κ * z) by rw [mul_sub, inv_mul_cancel_left₀ hκ0], norm_mul, norm_inv, hκ, inv_one, one_mul]

/-- A dilation of the half-plane changes only the centre of the round chart. -/
theorem rd_dil {u : ℂ} (hu : u ∈ H) {t : ℝ} (ht : 0 < t) {v : ℂ} (hv : v ∈ H) (e : u = t * v) {x : Sph} (hx : x ∈ closure half) :
    dilation t x ∈ closure half ∧ rd u (dilation t x) = rd v x := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  induction x using OnePoint.rec with
  | infty =>
    refine ⟨N1_1.pole_mem_closure_half, ?_⟩
    show rd u pole = rd v pole
    rw [rd_pole hu, rd_pole hv]
  | coe y =>
    have hy : 0 ≤ y.im := N47_2Fin.mem_chalf.1 hx
    have hy' : 0 ≤ ((t : ℂ) * y).im := by rw [Complex.im_ofReal_mul]; positivity
    refine ⟨N47_2Fin.mem_chalf.2 hy', ?_⟩
    show value (roundIn u (pt ((t : ℂ) * y))) = value (roundIn v (pt y))
    rw [N47_2Fin.roundIn_pt hu hy', N47_2Fin.roundIn_pt hv hy]
    show N33_1Fin.hd u (t * y) = N33_1Fin.hd v y
    unfold N33_1Fin.hd
    rw [e, star_mul', Complex.star_def, Complex.conj_ofReal, ← mul_sub, ← Complex.star_def, ← mul_sub, mul_div_mul_left _ _ ht0]

variable {K : ℝ}

/-- Almost every filling covers the closed half-plane. -/
theorem ae_trace (hK : K ∈ Ioo (4 : ℝ) 8) : ∀ᵐ g ∂Word.bare.field K, (plainFill K g).trace = closure half :=
  (n36_2 K hK.1).1.1.2.2.1.mono fun _ hg => hg.2.2.2.1

/-- **The bound for ends which are far apart.** -/
theorem thin_far (hK : K ∈ Ioo (4 : ℝ) 8) {x δ : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hδ : 0 < δ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r₀ > 0, ∀ u ∈ H, x ≤ 2 * u.arg → x ≤ 2 * π - 2 * u.arg → ∀ κ : ℂ, ‖κ‖ = 1 → ∀ f : SphereMap, (∀ y ∈ closure half, f y = pt (κ * rd u y)) →
      Word.bare.field K {g | ThinInterval ((plainFill K g).map f) δ r₀} ≤ ε := by
  have hc : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])
  obtain ⟨r₀, hr₀, B, hB, hBε, hno⟩ := fix_unif hK hc hδ hε
  refine ⟨r₀, hr₀, fun u hu h1 h2 κ hκ f hf => ?_⟩
  have hu0 : u ≠ 0 := fun h => by rw [h] at hu; exact lt_irrefl (0 : ℝ) hu
  have ht : 0 < ‖u‖ := norm_pos_iff.2 hu0
  set v : ℂ := ((‖u‖⁻¹ : ℝ) : ℂ) * u with hvd
  have huv : u = (‖u‖ : ℂ) * v := by
    rw [hvd, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ht.ne', Complex.ofReal_one, one_mul]
  have hvn : ‖v‖ = 1 := by rw [hvd, norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ ht.ne']
  have hvi : v.im = Real.sin u.arg := by
    rw [hvd, Complex.im_ofReal_mul, Complex.sin_arg, inv_mul_eq_div]
  have hvK : v ∈ Kc (Real.sin (x / 2)) := by
    refine ⟨hvn, ?_⟩
    rw [hvi]
    rcases le_total u.arg (π / 2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h (by linarith)
    · rw [← Real.sin_pi_sub u.arg]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hv : v ∈ H := Kc_mem hc hvK
  obtain ⟨hsm, hsl⟩ := IGBlueprint.Lib.N36_2Fin.Scl.law_scale K ht
  have hsc := (n36_2 K hK.1).1.2.2.1 ‖u‖ ht
  have htr : ∀ᵐ g ∂Word.bare.field K, (plainFill K (scaleField ‖u‖ g)).trace = closure half := by
    have h3 := ae_trace hK
    rw [show Word.bare.field K = (Word.bare.field K).map (scaleField ‖u‖) from hsl.symm] at h3
    exact ae_of_ae_map hsm.aemeasurable h3
  have hle : ∀ᵐ g ∂Word.bare.field K, g ∈ {g | ThinInterval ((plainFill K g).map f) δ r₀} → g ∈ scaleField ‖u‖ ⁻¹' B := by
    filter_upwards [hsc, htr] with g hg htg h
    by_contra hgB
    refine hno (scaleField ‖u‖ g) hgB v hvK ?_
    have h4 : ThinInterval ((plainFill K g).map f) δ r₀ := h
    have hdc : ContinuousOn (dilation ‖u‖) (plainFill K (scaleField ‖u‖ g)).trace := (N17_2Rev.continuous_dilation ht).continuousOn
    have hfc : ContinuousOn f (closure half) :=
      (OnePoint.continuous_coe.comp_continuousOn (continuousOn_const.mul (rd_cont hu))).congr hf
    rw [← hg, N67_1Fin.map_map' hdc (hfc.mono (by
      rw [htg]; rintro _ ⟨y, hy, rfl⟩; exact (rd_dil hu ht hv huv hy).1))] at h4
    refine thin_rot htg hv hκ (fun y hy => ?_) h4
    have h5 := rd_dil hu ht hv huv hy
    show f (dilation ‖u‖ y) = _
    rw [hf _ h5.1, h5.2]
  refine (measure_mono_ae hle).trans ?_
  rw [← Measure.map_apply hsm hB]
  exact (le_of_eq (congrArg (fun μ : Measure HField => μ B) hsl)).trans hBε

/-- **No thin intervals, uniformly for all round charts** with the centre `u` in the half-plane, turned by `κ`. -/
theorem thin_round (hK : K ∈ Ioo (4 : ℝ) 8) {δ : ℝ} (hδ : 0 < δ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r₀ > 0, ∀ u ∈ H, ∀ κ : ℂ, ‖κ‖ = 1 → ∀ f : SphereMap, (∀ y ∈ closure half, f y = pt (κ * rd u y)) →
      Word.bare.field K {g | ThinInterval ((plainFill K g).map f) δ r₀} ≤ ε := by
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  set s := min 1 (δ / 100) with hs
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hsδ : 100 * s ≤ δ := by linarith [min_le_right 1 (δ / 100)]
  obtain ⟨x, hx, hx1, hcut⟩ := cut_exists hK hs0 (min_le_left _ _) hε2
  obtain ⟨ra, hra, hfar⟩ := thin_far hK hx hx1 hδ hε
  have hπ := Real.pi_gt_three
  have hc : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  obtain ⟨rb, hrb, B, hB, hBε, hno⟩ := fix_unif hK hc (by positivity : 0 < δ / 9) hε2
  set r₁ := min rb s with hr₁
  have hr₁0 : 0 < r₁ := lt_min hrb hs0
  refine ⟨min ra (r₁ ^ 2 / 3), lt_min hra (by positivity), fun u hu κ hκ f hf => ?_⟩
  have hnear : ∀ b : Bool, sgap b (2 * u.arg) (2 * π) < x → Word.bare.field K {g | ThinInterval ((plainFill K g).map f) δ (min ra (r₁ ^ 2 / 3))} ≤ ε := fun b hb => by
    obtain ⟨T, hT, hbad⟩ := hcut b u hu hb
    obtain ⟨hG, hres⟩ := n49_1 K u T hK hu hT
    set Sep : Set HField := {g | (cc u (RT K u g) (T g)).separated} with hSep
    let Z : HField → HField := fun g => (cc u (RT K u g) (T g)).field K g
    have hZB : (Word.bare.field K).restrict Sep (Z ⁻¹' B) ≤ ε / 2 := by
      have h1 := hG.2.2.2.2 univ B MeasurableSet.univ hB
      simp only [mem_univ, true_and, preimage_univ, Measure.restrict_univ, lintegral_const] at h1
      have h2 : (Word.bare.field K).restrict Sep univ ≤ 1 := (Measure.restrict_apply_le Sep univ).trans prob_le_one
      calc _ = Word.bare.field K B * (Word.bare.field K).restrict Sep univ := h1
        _ ≤ ε / 2 * 1 := mul_le_mul' hBε h2
        _ = _ := mul_one _
    have hae : ∀ᵐ g ∂(Word.bare.field K).restrict Sep, (cc u (RT K u g) (T g)).resolves K g (plainFill K g) ∧ (plainFill K (Z g)).trace = closure half :=
      hres.and (N49_1Fin.given_ac hG (ae_trace hK))
    have hnull : Word.bare.field K ({g | ¬ ((cc u (RT K u g) (T g)).resolves K g (plainFill K g) ∧ (plainFill K (Z g)).trace = closure half)} ∩ Sep) = 0 :=
      le_antisymm ((Measure.le_restrict_apply _ _).trans (ae_iff.1 hae).le) zero_le
    have hsub : {g | ThinInterval ((plainFill K g).map f) δ (min ra (r₁ ^ 2 / 3))} ⊆
        ({g | ¬ (Fine u (RT K u g) ∧ Short (RT K u g).W (T g) s ∧ gp (RT K u g) (T g) = sgap b 0 x)} ∪ (Z ⁻¹' B ∩ Sep)) ∪
          (({g | ¬ ((cc u (RT K u g) (T g)).resolves K g (plainFill K g) ∧ (plainFill K (Z g)).trace = closure half)} ∩ Sep) ∪
          {g | ¬ ((plainFill K g).trace = closure half ∧ Fat (plainFill K g).rep)}) := fun g hg => by
      by_contra hn
      simp only [mem_union, not_or] at hn
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hn
      have h1 : Fine u (RT K u g) ∧ Short (RT K u g).W (T g) s ∧ gp (RT K u g) (T g) = sgap b 0 x := not_not.1 h1
      have h4 : (plainFill K g).trace = closure half ∧ Fat (plainFill K g).rep := not_not.1 h4
      have hgap : (cc u (RT K u g) (T g)).gap = sgap b 0 x := h1.2.2
      have hsep : g ∈ Sep := by
        show (cc u (RT K u g) (T g)).gap ∈ Ioo 0 (2 * π)
        rw [hgap]
        cases b
        · show 2 * π - (x - 0) ∈ _; exact ⟨by linarith, by linarith⟩
        · show x - 0 ∈ _; exact ⟨by linarith, by linarith⟩
      have h5 := not_not.1 fun h => h3 ⟨h, hsep⟩
      have h6 : Z g ∉ B := fun h => h2 ⟨h, hsep⟩
      have hvK : (cc u (RT K u g) (T g)).v ∈ Kc (Real.sin (x / 2)) := by
        have e : (cc u (RT K u g) (T g)).v = cis ((2 * π - sgap b 0 x) / 2) := by rw [← hgap]; rfl
        rw [e]
        refine ⟨norm_cis _, le_of_eq ?_⟩
        have e' : (cis ((2 * π - sgap b 0 x) / 2)).im = Real.sin ((2 * π - sgap b 0 x) / 2) := Complex.exp_ofReal_mul_I_im _
        rw [e']
        cases b
        · congr 1; show x / 2 = (2 * π - (2 * π - (x - 0))) / 2; ring
        · rw [← Real.sin_pi_sub]; congr 1; show π - x / 2 = (2 * π - (x - 0)) / 2; ring
      refine hno (Z g) h6 _ hvK (thin_mono le_rfl (min_le_left rb s) ?_)
      exact thin_cut hu hκ h1.1 h1.2.1 hsep h4.1 h4.2 h5.2 h5.1.2.2.2.2.2.2.1 h5.1.2.2.2.2.2.2.2 hsδ hr₁0 (min_le_right _ _) (min_le_right _ _) hf hg
    have hfat : Word.bare.field K {g | ¬ ((plainFill K g).trace = closure half ∧ Fat (plainFill K g).rep)} = 0 :=
      ae_iff.1 ((ae_trace hK).and ((ae_fat hK).mono fun g hg => hg.2))
    calc _ ≤ _ := measure_mono hsub
      _ ≤ (ε / 2 + ε / 2) + (0 + 0) := by
        refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add hbad ?_)) ((measure_union_le _ _).trans (add_le_add hnull.le hfat.le)))
        exact (Measure.le_restrict_apply _ _).trans hZB
      _ = ε := by rw [add_zero, add_zero, ENNReal.add_halves]
  by_cases h1 : x ≤ 2 * u.arg
  · by_cases h2 : x ≤ 2 * π - 2 * u.arg
    · exact (measure_mono fun g hg => thin_mono le_rfl (min_le_left _ _) hg).trans (hfar u hu h1 h2 κ hκ f hf)
    · exact hnear true (by show 2 * π - 2 * u.arg < x; exact not_le.1 h2)
  · exact hnear false (by show 2 * π - (2 * π - 2 * u.arg) < x; linarith [not_le.1 h1])

/-- **No thin intervals, uniformly for all disks with two distinct ends.** -/
theorem thin_all (hK : K ∈ Ioo (4 : ℝ) 8) {δ : ℝ} (hδ : 0 < δ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r₀ > 0, ∀ E : DiskHost, E.Valid → Word.bare.field K {g | ThinInterval (E.fill K g) δ r₀} ≤ ε := by
  obtain ⟨r₀, h0, h⟩ := thin_round hK hδ hε
  refine ⟨r₀, h0, fun E hE => ?_⟩
  obtain ⟨u, hu, κ, hκ, hf⟩ := host_round E hE
  exact h u hu κ hκ E.f hf

end MoT.Num.N24_10
