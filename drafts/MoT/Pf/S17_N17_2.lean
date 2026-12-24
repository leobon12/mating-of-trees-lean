import MoT.Pf.S23_P1
import IGBlueprint.Lib.N34_4BandLiftProof
import IGBlueprint.Lib.N36_2FinWidSwp
import IGBlueprint.Lib.N50_2FinYSim

/-!
# Symmetries of the contour law

Similarities `z ↦ a z`, the translation to a mark with re-rooting at its visit, and time reversal.

The translation is the case `n = 0` of `planeContour_zoom`. For a complex factor the rays move by the covariance of the field under
`z ↦ a z`; the order of the seeds is carried along because the lifts of the rays move by a complex translation. Time reversal is
realized by adding half a period to the field, which exchanges the two families of rays. In each case the two curves go through the
seeds in one order, are parametrized by area and are at `0` at time `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace MoT.Pf.S17_N17_2

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin IGBlueprint.Lib.N32_2Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N50_2Fin.LowY (va va_eta fa fa_law va_ae ca chart_reduce)
open IGBlueprint.Lib.N36_2Fin (swp measurable_swp law_swp ray_swp)
open IGBlueprint.Lib.N32_3Fin (Gd meas_gd fst meas_fst cur meas_cur full_of_realizes)
open IGBlueprint.Lib.N34_4 (rcontour full_reverse)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N31_6Fin
open MoT.Pf.S23_P1

variable {k : ℝ}

/-! ## Two families of rays from a list of seeds -/

theorem trees (hk : flowing k) {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F) (z : ℕ → ℂ)
    (hzi : Function.Injective z) (hzd : Dense (range z)) :
    ∃ L R : PlaneField → Tree, WholeTrees k (plaw (sd k)) z id L R ∧
      (∀ᵐ h ∂plaw (sd k), ∀ i, ∃ j : ℤ, L h i = ((ray F (π / 2) (z i) h).addIndex j).sequence) ∧
      (∀ᵐ h ∂plaw (sd k), ∀ i, ∃ j : ℤ, R h i = ((ray F (-π / 2) (z i) h).addIndex j).sequence) := by
  have hper : (sd k).r = period k := N29_11Fin.sd_r hk
  choose L _ hL hL' using fun i => exists_ray_sample hk hF (π / 2) (z i)
  choose R _ hR hR' using fun i => exists_ray_sample hk hF (-π / 2) (z i)
  have fam : ∀ (θ : ℝ) (A : ℕ → PlaneField → Ray),
      (∀ i, RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) (z i) θ id (A i)) →
      planeSamples k θ (plaw (sd k)) z id fun h i => A i h := fun θ A hA => by
    have : SameField (.plane (sd k).r) k (plaw (sd k)) z (fun _ => θ) id fun h i => A i h :=
      ⟨hk, fits_plane hk, isProb_plaw (good hk), ⟨aemeasurable_id, Measure.map_id⟩, hA⟩
    rw [hper] at this
    exact this
  exact ⟨fun h i => L i h, fun h i => R i h, ⟨⟨hzd, hzi⟩, fam _ L hL, fam _ R hR⟩, ae_all_iff.2 hL',
    ae_all_iff.2 hR'⟩

/-! ## Two curves through the seeds in one order -/

theorem zero_of_marks {c : Contour} {q : ℕ → ℂ} {i₀ : ℕ} (hi₀ : q i₀ = 0) (h1 : c.centered)
    (h2 : c.atMark (q i₀)) : c.η 0 = 0 := by
  have h3 : c.η ⁻¹' {0} = {c.through 0} := by rw [hi₀] at h2; exact h2
  have h4 : c.through 0 = 0 := h1
  rw [h4] at h3
  have h5 : (0 : ℝ) ∈ c.η ⁻¹' {0} := by rw [h3]; rfl
  exact h5

theorem eq_of_realizes {c cc : Contour} {q : ℕ → ℂ} {L R : ℕ → Ray} {i₀ : ℕ} (hi₀ : q i₀ = 0)
    (h : c.realizes k q L R) (hord : cc.ordered q (leftOrder k q L)) (harea : cc.areaTime) (h0 : cc.η 0 = 0) :
    c = cc := by
  obtain ⟨-, hzero, hu, hmark, -⟩ := h
  obtain ⟨u, hu0⟩ := (hu.2.2 cc hord).2 harea
  have hu00 : u = 0 := by
    have h1 := hmark i₀
    rw [hi₀] at h1
    have h2 : u ∈ c.η ⁻¹' {0} := by
      have h3 := hu0 0
      rw [zero_add, h0] at h3
      exact h3.symm
    rw [h1, hzero] at h2
    exact h2
  have : c.η = cc.η := funext fun t => by rw [hu0 t, hu00, add_zero]
  calc c = ⟨c.η⟩ := rfl
    _ = ⟨cc.η⟩ := by rw [this]
    _ = cc := rfl

/-! ## The order under a complex similarity -/

/-- The lifts of a ray moved by `z ↦ e^σ z`. -/
theorem line_cscale {E G : PlaneRay} (hE : Nice E) (hG : Nice G) {σ v : ℂ}
    (h : ∀ t, Complex.exp σ * pos G v t = pos E (Complex.exp σ * v) (t + σ.re)) :
    ∃ n : ℤ, ∀ (m : ℤ) (z : ℂ), (z + σ ∈ upSet (line E (m + n)) ↔ z ∈ upSet (line G m)) ∧
      (z + σ ∈ downSet (line E (m + n)) ↔ z ∈ downSet (line G m)) := by
  obtain ⟨n, hn⟩ := lifts_differ (f := fun t : ℝ => line G 0 t + σ) (g := fun t : ℝ => line E 0 (t + σ.re))
    ((properLine hG 0).cont.add continuous_const) ((properLine hE 0).cont.comp (continuous_id.add continuous_const))
    (fun t => by
      have h1 := exp_line (v := v) hG 0 t
      have h2 := exp_line (v := Complex.exp σ * v) hE 0 (t + σ.re)
      have h3 := h t
      rw [← h1, ← h2, mul_add] at h3
      rw [Complex.exp_add, mul_comm]
      exact add_right_cancel h3) 0
  refine ⟨n, fun m z => N29_1.sides_translate (properLine hG m) (properLine hE (m + n)) ?_ z⟩
  have h4 : ∀ t, line E (m + n) (t + σ.re) = line G m t + σ := fun t => by
    have h5 := hn t
    have h6 := line_turn E 0 (m + n) (t + σ.re)
    have h7 := line_turn G 0 m t
    rw [zero_add] at h6 h7
    have h8 : turn (m + n) = turn m + turn n := by unfold turn; push_cast; ring
    rw [h6, h7, h8, add_right_comm, h5]; ring
  ext w
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨t - σ.re, rfl⟩, by have := h4 (t - σ.re); rw [sub_add_cancel] at this; exact this.symm⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t + σ.re, h4 t⟩

/-- **A complex similarity carries the order along.** -/
theorem lt_cscale {k k' : ℝ} {σ z₀ u v : ℂ} {e e' g g' : ℂ → PlaneRay} {S S' : Set ℂ}
    (W : World k e e' S) (W' : World k' g g' S') (hS : ∀ u ∈ S', Complex.exp σ * u + z₀ ∈ S)
    (hu : u ∈ S') (hv : v ∈ S')
    (h : ∀ t, Complex.exp σ * pth g v t + z₀ = pth e (Complex.exp σ * v + z₀) (t + σ.re))
    (h' : ∀ t, Complex.exp σ * pth g' v t + z₀ = pth e' (Complex.exp σ * v + z₀) (t + σ.re)) :
    Lt g u v ↔ Lt e (Complex.exp σ * u + z₀) (Complex.exp σ * v + z₀) := by
  by_cases huv : u = v
  · subst huv; exact ⟨fun h => absurd rfl h.1, fun h => absurd rfl h.1⟩
  have hne : Complex.exp σ * u + z₀ ≠ Complex.exp σ * v + z₀ := fun hc =>
    huv (mul_right_injective₀ (Complex.exp_ne_zero σ) (add_right_cancel hc))
  have relative : ∀ {g e : ℂ → PlaneRay},
      (∀ t, Complex.exp σ * pth g v t + z₀ = pth e (Complex.exp σ * v + z₀) (t + σ.re)) →
      ∀ t, Complex.exp σ * pos (g v) v t =
        pos (e (Complex.exp σ * v + z₀)) (Complex.exp σ * v) (t + σ.re) := fun {g e} h t => by
    have h1 := h t
    unfold pth pos at h1
    unfold pos
    linear_combination h1
  refine and_congr (iff_of_true huv hne) ?_
  obtain ⟨m₀, hd⟩ := W'.alt v hv
  obtain ⟨n, hn⟩ := line_cscale (W.nL _ (hS v hv)) (W'.nL v hv) (relative h)
  obtain ⟨n', hn'⟩ := line_cscale (W.nR _ (hS v hv)) (W'.nR v hv) (relative h')
  have hD : Alt (e (Complex.exp σ * v + z₀)) (e' (Complex.exp σ * v + z₀)) (m₀ + n - n') := fun m => by
    have e1 : m + (m₀ + n - n') = m - n' + m₀ + n := by ring
    have e2 : m + 1 = m - n' + 1 + n' := by ring
    obtain ⟨h1, h2⟩ := hd (m - n')
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · have h3 := (hn' (m - n') (z - σ)).2
      rw [sub_add_cancel, sub_add_cancel] at h3
      have h4 := (hn (m - n' + m₀) (z - σ)).2.2 (h1 (h3.1 hz))
      rwa [sub_add_cancel, ← e1] at h4
    · have h3 := (hn (m - n' + m₀) (z - σ)).2
      rw [sub_add_cancel, ← e1] at h3
      have h4 := (hn' (m - n' + 1) (z - σ)).2.2 (h2 (h3.1 hz))
      rwa [sub_add_cancel, ← e2] at h4
  rw [idx_shift_iff W (hS v hv) 0 n, (region W (hS u hu) (hS v hv) hne hD n).1, (region W' hu hv huv hd 0).1,
    show n + 1 - (m₀ + n - n') = 0 + 1 - m₀ + n' by ring]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, h3⟩
    refine ⟨a + σ, ⟨?_, (hn' _ a).2.2 h2⟩, ?_⟩
    · have := (hn 0 a).1.2 h1; rwa [zero_add] at this
    · rw [← h3, Complex.exp_add]; ring
  · rintro ⟨a, ⟨h1, h2⟩, h3⟩
    have e3 : a = a - σ + σ := (sub_add_cancel _ _).symm
    refine ⟨a - σ, ⟨(hn 0 _).1.1 ?_, (hn' _ _).2.1 ?_⟩, ?_⟩
    · rwa [zero_add, ← e3]
    · rwa [← e3]
    · refine mul_right_injective₀ (Complex.exp_ne_zero σ) ?_
      have h4 : Complex.exp (a - σ) * Complex.exp σ = Complex.exp a := by
        rw [← Complex.exp_add, sub_add_cancel]
      show Complex.exp σ * (Complex.exp (a - σ) + v) = Complex.exp σ * u
      linear_combination h4 + h3

/-! ## The contour of a field moved by a similarity -/

theorem contour_moved (hk : flowing k) {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F) (σ z₀ : ℂ)
    (Q : PlaneField → PlaneField) (hQ : MeasurePreserving Q (plaw (sd k)) (plaw (sd k)))
    (hln : ∀ θ u, ∀ᵐ h ∂plaw (sd k), ∀ t, Complex.exp σ * ln F θ u (Q h) t + z₀ =
      ln F θ (Complex.exp σ * u + z₀) h (t + σ.re)) :
    ∀ᵐ h ∂plaw (sd k), planeContour k (reduceField (period k) (Q h)) =
      MoT.Sfc.retime (MoT.Sfc.dilate (Complex.exp σ)⁻¹ (MoT.Sfc.reroot (planeContour k (reduceField (period k) h))
        ((planeContour k (reduceField (period k) h)).through z₀))) (fun t => ‖Complex.exp σ‖ ^ 2 * t) := by
  set a : ℂ := Complex.exp σ with ha0
  have ha : a ≠ 0 := Complex.exp_ne_zero σ
  have key : ContourVersion k (planeContour k) := (IGBlueprint.n32_2 k hk).1
  obtain ⟨q, hqi, hq⟩ := N31_7Fin.exists_enum_inj
  obtain ⟨i₀, hi₀⟩ : (0 : ℂ) ∈ range q := by rw [hq]; exact N31_2Fin.zero_mem_dy
  set w : ℕ → ℂ := fun i => a * q i + z₀ with hw
  have hwi : Function.Injective w := fun i j h => hqi (mul_right_injective₀ ha (add_right_cancel h))
  have hw0 : w i₀ = z₀ := by rw [hw]; simp [hi₀]
  have hqd : Dense (range q) := by rw [hq]; exact N32_1Fin.dense_dy
  have hwd : Dense (range w) := by
    have hsur : Function.Surjective fun u => a * u + z₀ := fun y =>
      ⟨a⁻¹ * (y - z₀), show a * (a⁻¹ * (y - z₀)) + z₀ = y by rw [mul_inv_cancel_left₀ ha, sub_add_cancel]⟩
    exact DenseRange.comp hsur.denseRange hqd (by fun_prop)
  obtain ⟨L, R, ht, hL, -⟩ := trees hk hF q hqi hqd
  obtain ⟨Lw, Rw, htw, hLw, -⟩ := trees hk hF w hwi hwd
  have hmove := hQ.quasiMeasurePreserving
  have W0 := worldStep hk hF (range w) (countable_range w)
  have W1 := worldStep hk hF (range q) (countable_range q)
  filter_upwards [key.2 (plaw (sd k)) w id Lw Rw htw, hmove.ae (key.2 (plaw (sd k)) q id L R ht), W0, hmove.ae W1,
    hLw, hmove.ae hL,
    (ae_ball_iff (countable_range q)).2 fun u _ => hln (π / 2) u,
    (ae_ball_iff (countable_range q)).2 fun u _ => hln (-π / 2) u] with h R0 R1 W W' jw jq e1 e2
  rw [id_eq] at R0 R1
  set c := planeContour k (reduceField (period k) h) with hc
  set t₀ := c.through z₀ with ht₀
  set cc := MoT.Sfc.retime (MoT.Sfc.dilate a⁻¹ (MoT.Sfc.reroot c t₀)) (fun t => ‖a‖ ^ 2 * t) with hcc
  have horder : leftOrder k q (L (Q h)) = leftOrder k w (Lw h) := by
    choose J hJ using jw
    choose J' hJ' using jq
    rw [leftOrder_eq shiftStep W' hqi Subset.rfl hJ', leftOrder_eq shiftStep W hwi Subset.rfl hJ]
    funext i j
    exact propext (lt_cscale W W' (σ := σ) (z₀ := z₀) (fun u hu => by
      obtain ⟨m, rfl⟩ := hu
      exact mem_range_self m) (mem_range_self i) (mem_range_self j)
      (e1 _ (mem_range_self j)) (e2 _ (mem_range_self j)))
  obtain ⟨⟨-, -, hcarea⟩, -, hu, hmark, -⟩ := R0
  have h0 : c.η t₀ = z₀ := by
    have h1 := hmark i₀
    rw [hw0] at h1
    have : t₀ ∈ c.η ⁻¹' {z₀} := by rw [h1]; rfl
    exact this
  have hcc_eta : ∀ t, cc.η t = a⁻¹ * (c.η (t₀ + ‖a‖ ^ 2 * t) - c.η t₀) := fun t => rfl
  have hl : (0 : ℝ) < ‖a‖ ^ 2 := pow_pos (norm_pos_iff.2 ha) 2
  have hccarea : cc.areaTime := areaTime_moved (l := ‖a‖ ^ 2) hcarea ha rfl h0
  have hccord : cc.ordered q (leftOrder k q (L (Q h))) := by
    obtain ⟨hcont, T, hTd, hTi, hTr, hTv⟩ := hu.1
    refine ⟨?_, fun i => (T i - t₀) / ‖a‖ ^ 2, ?_, fun i j hij => ?_, fun i j => ?_, fun i => ?_⟩
    · exact continuous_const.mul ((hcont.comp (continuous_const.add continuous_id)).sub continuous_const) |>.comp
        (continuous_const.mul continuous_id)
    · have hsur : Function.Surjective fun x : ℝ => (x - t₀) / ‖a‖ ^ 2 := fun y =>
        ⟨‖a‖ ^ 2 * y + t₀,
          show (‖a‖ ^ 2 * y + t₀ - t₀) / ‖a‖ ^ 2 = y by rw [add_sub_cancel_right]; field_simp⟩
      exact DenseRange.comp hsur.denseRange hTd (by fun_prop)
    · exact hTi (sub_left_injective ((div_left_inj' hl.ne').1 hij))
    · rw [horder, hTr, div_lt_div_iff_of_pos_right hl, sub_lt_sub_iff_right]
    · rw [hcc_eta, mul_div_cancel₀ _ hl.ne', add_sub_cancel, hTv, h0]
      show a⁻¹ * (a * q i + z₀ - z₀) = q i
      rw [add_sub_cancel_right, inv_mul_cancel_left₀ ha]
  have hcc0 : cc.η 0 = 0 := by rw [hcc_eta, mul_zero, add_zero, sub_self, mul_zero]
  exact eq_of_realizes hi₀ R1 hccord hccarea hcc0

/-! ## The contour of the field with half a period added -/

theorem contour_swp (hk : flowing k) : ∀ᵐ h ∂plaw (sd k),
    planeContour k (reduceField (period k) (swp k h)) = rcontour (planeContour k (reduceField (period k) h)) := by
  have key : ContourVersion k (planeContour k) := (IGBlueprint.n32_2 k hk).1
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  obtain ⟨q, hqi, hq⟩ := N31_7Fin.exists_enum_inj
  obtain ⟨i₀, hi₀⟩ : (0 : ℂ) ∈ range q := by rw [hq]; exact N31_2Fin.zero_mem_dy
  have hqd : Dense (range q) := by rw [hq]; exact N32_1Fin.dense_dy
  obtain ⟨L, R, ht, hL, hR⟩ := trees hk hF q hqi hqd
  have hmove : MeasurePreserving (swp k) (plaw (sd k)) (plaw (sd k)) := ⟨measurable_swp hk, law_swp hk⟩
  have hm := hmove.quasiMeasurePreserving
  have R0 := key.2 (plaw (sd k)) q id L R ht
  have W1 := worldStep hk hF (range q) (countable_range q)
  filter_upwards [R0, hm.ae R0, W1, hm.ae W1, hL, hR, hm.ae hL] with h R0 R1 W W' jl jr jl'
  rw [id_eq] at R0 R1
  set c := planeContour k (reduceField (period k) h) with hc
  choose J hJ using jl
  choose J' hJ' using jr
  choose J'' hJ'' using jl'
  have F0 := full_of_realizes W (z := q) ⟨hqd, hqi⟩ rfl hJ hJ' R0
  have F1 := full_reverse W F0
  have hzero : c.η 0 = 0 := by
    obtain ⟨-, h1, -, h2, -⟩ := R0
    exact zero_of_marks hi₀ h1 (h2 i₀)
  have hord : (rcontour c).ordered q (leftOrder k q (L (swp k h))) := by
    refine ⟨F1.thru.cont, fun i => -c.through (q i), ?_, fun i j hij => ?_, fun i j => ?_,
      fun i => F1.thru.val _ (mem_range_self i)⟩
    · have h1 := F1.thru.dense
      rw [← range_comp] at h1
      exact h1
    · have h1 := F1.thru.val _ (mem_range_self i)
      have h2 := F1.thru.val _ (mem_range_self j)
      simp only at hij
      rw [hij] at h1
      exact hqi (h1.symm.trans h2)
    · rw [leftOrder_eq shiftStep W' hqi Subset.rfl hJ'', (ray_swp (F := F) hk h).1]
      exact F1.thru.lt _ (mem_range_self i) _ (mem_range_self j)
  have h0 : (rcontour c).η 0 = 0 := by
    show c.η (-0) = 0
    rw [neg_zero]; exact hzero
  exact eq_of_realizes hi₀ R1 hord F1.area.2.2 h0

/-! ## From plane fields to fields modulo the period -/

theorem wp_preserving (hk : flowing k) {r : ℝ} (hr : (sd k).r = r) {Q : PlaneField → PlaneField}
    (hQ : MeasurePreserving Q (plaw (sd k)) (plaw (sd k))) :
    MeasurePreserving (fun H : WPField r => reduceField r (Q H.rep)) (wpField r) (wpField r) := by
  subst hr
  have hr := N21_2.seed_r_pos (good hk)
  have h1 : MeasurePreserving (reduceField (sd k).r) (plaw (sd k)) (wpField (sd k).r) :=
    ⟨N21_2.measurable_reduce _, reduce_law hk⟩
  have h2 : MeasurePreserving ModField.rep (wpField (sd k).r) (plaw (sd k)) :=
    ⟨N21_2.measurable_rep hr, (N28_3.plane_background_law (good hk)).symm⟩
  exact h1.comp (hQ.comp h2)

theorem wp_ae (hk : flowing k) {r : ℝ} (hr : (sd k).r = r) {P : PlaneField → Prop} (h : ∀ᵐ h ∂plaw (sd k), P h) :
    ∀ᵐ H ∂wpField r, P H.rep ∧ reduceField r H.rep = H := by
  subst hr
  have hr := N21_2.seed_r_pos (good hk)
  have hlaw : plaw (sd k) = (wpField (sd k).r).map ModField.rep := N28_3.plane_background_law (good hk)
  rw [hlaw] at h
  filter_upwards [ae_of_ae_map (N21_2.measurable_rep hr).aemeasurable h] with H hH
  exact ⟨hH, N21_2.reduce_rep hr H⟩

/-! ## Laws -/

theorem law_of (hk : flowing k) {Φ : WPField (period k) → WPField (period k)}
    (hΦ : MeasurePreserving Φ (wpField (period k)) (wpField (period k))) {f g : Contour → Contour}
    (hg : Measurable g) (hfg : ∀ᵐ c ∂contourLaw k, f c = g c)
    (h : ∀ᵐ H ∂wpField (period k), planeContour k (Φ H) = f (planeContour k H)) :
    HasLawOn (contourLaw k) f (contourLaw k) := by
  have hpc : Measurable (planeContour k) := (IGBlueprint.n32_2 k hk).1.1
  refine ⟨⟨g, hg, hfg⟩, ?_⟩
  rw [Measure.map_congr hfg]
  unfold contourLaw at hfg ⊢
  rw [Measure.map_map hg hpc]
  have e : g ∘ planeContour k =ᵐ[wpField (period k)] planeContour k ∘ Φ := by
    filter_upwards [h, ae_of_ae_map hpc.aemeasurable hfg] with H h1 h2
    show g (planeContour k H) = planeContour k (Φ H)
    rw [h1, h2]
  rw [Measure.map_congr e, ← Measure.map_map hpc hΦ.measurable, hΦ.map_eq]

theorem meas_contour {X : Type} [MeasurableSpace X] (g : X → Contour) (h1 : ∀ t, Measurable fun x => (g x).η t)
    (h2 : Measurable fun x => decide (Continuous (g x).η)) : Measurable g :=
  measurable_comap_iff.2 ((measurable_pi_iff.2 h1).prodMk h2)

/-- The contours which are proper, onto, in area time and first at `0` at time `0`. -/
def Md : Set Contour := (Gd ∩ {c | c.η 0 = 0 ∧ fst 0 c = 0}) ∩
  ⋂ (a : ℚ) (b : ℚ) (_ : a < b), {c | volume {z | Hit c.η a b z} = ENNReal.ofReal ((b : ℝ) - a)}

theorem meas_md : MeasurableSet Md := by
  refine (meas_gd.inter ((measurableSet_eq_fun (meas_eval 0) measurable_const).inter
    (measurableSet_eq_fun (meas_fst 0) measurable_const))).inter ?_
  exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
    measurableSet_eq_fun (meas_area a b) measurable_const

theorem hit_set {c : Contour} (hc : Continuous c.η) {a b : ℝ} (hab : a < b) :
    {z | Hit c.η a b z} = c.interval a b := by
  ext z
  exact hit_iff hc hab z

theorem area_of_md {c : Contour} (hc : c ∈ Md) : c.areaTime := by
  have hcont : Continuous c.η := hc.1.1.1.1
  have hq : ∀ a b : ℚ, a < b → volume (c.interval a b) = ENNReal.ofReal ((b : ℝ) - a) := fun a b hab => by
    have h := mem_iInter.1 (mem_iInter.1 (mem_iInter.1 hc.2 a) b) hab
    rw [← hit_set hcont (by exact_mod_cast hab)]
    exact h
  have hmono : ∀ {a b s t : ℝ}, s ≤ a → b ≤ t → volume (c.interval a b) ≤ volume (c.interval s t) :=
    fun h1 h2 => measure_mono (image_mono (Icc_subset_Icc h1 h2))
  intro s t hst
  have upper : volume (c.interval s t) ≤ ENNReal.ofReal (t - s) := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show s - (ε : ℝ) / 2 < s by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show t < t + (ε : ℝ) / 2 by linarith)
    have hab : a < b := by exact_mod_cast (show (a : ℝ) < b by linarith)
    calc volume (c.interval s t) ≤ volume (c.interval a b) := hmono ha2.le hb1.le
      _ = ENNReal.ofReal ((b : ℝ) - a) := hq a b hab
      _ ≤ ENNReal.ofReal (t - s + ε) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal (t - s) + ε := by
          rw [ENNReal.ofReal_add (by linarith) hε'.le, ENNReal.ofReal_coe_nnreal]
  refine le_antisymm upper ?_
  refine ENNReal.ofReal_le_of_le_toReal ?_
  have hfin : volume (c.interval s t) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top upper
  refine le_of_forall_pos_le_add fun ε hε => ?_
  by_cases hsmall : t - s ≤ ε
  · exact hsmall.trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show s < s + ε / 2 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show t - ε / 2 < t by linarith)
  have hab : a < b := by exact_mod_cast (show (a : ℝ) < b by linarith)
  have h1 : ENNReal.ofReal ((b : ℝ) - a) ≤ volume (c.interval s t) := hq a b hab ▸ hmono ha1.le hb2.le
  have h2 := (ENNReal.ofReal_le_iff_le_toReal hfin).1 h1
  linarith

theorem ae_md (hk : flowing k) : ∀ᵐ c ∂contourLaw k, c ∈ Md := by
  have hpc : Measurable (planeContour k) := (IGBlueprint.n32_2 k hk).1.1
  have hper : (sd k).r = period k := N29_11Fin.sd_r hk
  have key : ContourVersion k (planeContour k) := (IGBlueprint.n32_2 k hk).1
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  obtain ⟨q, hqi, hq⟩ := N31_7Fin.exists_enum_inj
  obtain ⟨i₀, hi₀⟩ : (0 : ℂ) ∈ range q := by rw [hq]; exact N31_2Fin.zero_mem_dy
  have hqd : Dense (range q) := by rw [hq]; exact N32_1Fin.dense_dy
  obtain ⟨L, R, ht, -⟩ := trees hk hF q hqi hqd
  have main : ∀ᵐ h ∂plaw (sd k), planeContour k (reduceField (period k) h) ∈ Md := by
    filter_upwards [key.2 (plaw (sd k)) q id L R ht] with h R0
    rw [id_eq] at R0
    set c := planeContour k (reduceField (period k) h) with hc
    obtain ⟨⟨hprop, hsurj, harea⟩, h1, -, h2, -⟩ := R0
    have hG : c ∈ Gd := ⟨hprop, hsurj⟩
    have hfst : fst 0 c = 0 := (ite_eq_left hG).trans h1
    refine ⟨⟨hG, zero_of_marks hi₀ h1 (h2 i₀), hfst⟩,
      mem_iInter.2 fun a => mem_iInter.2 fun b => mem_iInter.2 fun hab => ?_⟩
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    show volume {z | Hit c.η a b z} = _
    rw [hit_set hprop.1 hab']
    exact harea _ _ hab'.le
  have h2 : ∀ᵐ H ∂wpField (period k), planeContour k H ∈ Md := by
    filter_upwards [wp_ae hk hper main] with H hH
    have h3 := hH.1
    rwa [hH.2] at h3
  unfold contourLaw
  exact (ae_map_iff hpc.aemeasurable meas_md).2 h2

/-! ## The three symmetries -/

/-- "including translation with reanchoring of time at a prescribed spatial mark". -/
theorem curveLaw_mark (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (z : ℂ) :
    HasLawOn (MoT.Sfc.curveLaw γ) (fun c => MoT.Sfc.reroot c (c.through z)) (MoT.Sfc.curveLaw γ) := by
  have hk : flowing (γ ^ 2) := MoT.Sfc.flowing_sq hγ
  have hper : (sd (γ ^ 2)).r = period (γ ^ 2) := N29_11Fin.sd_r hk
  have hΦ : MeasurePreserving (zoom (γ ^ 2) z 0) (wpField (period (γ ^ 2))) (wpField (period (γ ^ 2))) := by
    have h := affH_law hk (((0 : ℤ) : ℝ) * Real.log 2) z
    have e : zoom (γ ^ 2) z 0 = fun H => H.inChart ⊤
        (fun w => z + (Real.exp (((0 : ℤ) : ℝ) * Real.log 2) : ℂ) * w) (fun _ => 0) :=
      funext fun H => zoom_eq _ _ _ _
    rw [e]
    unfold affH at h
    rw [hper] at h
    exact h
  refine law_of hk hΦ (g := fun c => ⟨fun s => cur (fst z c + s) c - cur (fst z c) c⟩) ?_ ?_ ?_
  · have hc : ∀ t (f : Contour → ℝ), Measurable f → Measurable fun c : Contour => cur (f c + t) c := fun t f hf =>
      meas_cur.comp ((hf.add_const t).prodMk measurable_id)
    refine meas_contour _ (fun s => (hc s _ (meas_fst z)).sub ?_) ?_
    · exact meas_cur.comp ((meas_fst z).prodMk measurable_id)
    · have e : ∀ c : Contour, Continuous (fun s => cur (fst z c + s) c - cur (fst z c) c) := fun c => by
        refine Continuous.sub ?_ continuous_const
        have h1 : Continuous fun t => cur t c := by
          by_cases hc : c ∈ Gd
          · simpa only [cur, ite_eq_left hc] using hc.1.1
          · simpa only [cur, ite_eq_right hc] using continuous_const
        exact h1.comp (continuous_const.add continuous_id)
      simp only [e, decide_true]
      exact measurable_const
  · filter_upwards [ae_md (k := γ ^ 2) hk] with c hc
    have hG : c ∈ Gd := hc.1.1
    have h1 : fst z c = c.through z := ite_eq_left hG
    have h2 : ∀ t, cur t c = c.η t := fun t => ite_eq_left hG
    show (⟨_⟩ : Contour) = ⟨_⟩
    congr 1
    funext s
    rw [h1, h2, h2]
  · filter_upwards [planeContour_zoom hγ z 0] with H hH
    rw [hH]
    simp [MoT.Sfc.retime, MoT.Sfc.dilate, Function.comp_def]

/-- "Adding `P/2` to `H` reverses the order": the reversed curve has the same law. -/
theorem curveLaw_reverse (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    HasLawOn (MoT.Sfc.curveLaw γ) (fun c => MoT.Sfc.retime c fun t => -t) (MoT.Sfc.curveLaw γ) := by
  have hk : flowing (γ ^ 2) := MoT.Sfc.flowing_sq hγ
  have hper : (sd (γ ^ 2)).r = period (γ ^ 2) := N29_11Fin.sd_r hk
  have hΦ := wp_preserving hk hper (Q := swp (γ ^ 2)) ⟨measurable_swp hk, law_swp hk⟩
  have hg : Measurable fun c : Contour => MoT.Sfc.retime c fun t => -t := by
    refine meas_contour _ (fun s => meas_eval (-s)) ?_
    have e : ∀ c : Contour, Continuous (c.η ∘ fun t => -t) ↔ Continuous c.η := fun c => by
      refine ⟨fun h => ?_, fun h => h.comp continuous_neg⟩
      have h1 := h.comp continuous_neg
      simpa [Function.comp_def] using h1
    have h2 : Measurable fun c : Contour => (c.η, decide (Continuous c.η)) := comap_measurable _
    have h3 : (fun c : Contour => decide (Continuous (MoT.Sfc.retime c fun t => -t).η)) =
        fun c => decide (Continuous c.η) := funext fun c => decide_eq_decide.2 (e c)
    rw [h3]
    exact h2.snd
  refine law_of hk hΦ hg (ae_of_all _ fun _ => rfl) ?_
  filter_upwards [wp_ae hk hper (contour_swp hk)] with H hH
  have h1 := hH.1
  rw [hH.2] at h1
  exact h1

/-! ### Similarities -/

/-- The plane field `h(b ·)`, with the constant of the change of coordinates. -/
def fbP (k : ℝ) (b : ℂ) (h : PlaneField) : PlaneField := (fa (sd k) b (reduceField (sd k).r h)).rep

theorem fbP_law (hk : flowing k) {b : ℂ} (hb : b ≠ 0) : MeasurePreserving (fbP k b) (plaw (sd k)) (plaw (sd k)) := by
  have hr := N21_2.seed_r_pos (good hk)
  have h1 : MeasurePreserving (reduceField (sd k).r) (plaw (sd k)) (wpField (sd k).r) :=
    ⟨N21_2.measurable_reduce _, reduce_law hk⟩
  have h2 : MeasurePreserving ModField.rep (wpField (sd k).r) (plaw (sd k)) :=
    ⟨N21_2.measurable_rep hr, (N28_3.plane_background_law (good hk)).symm⟩
  exact h2.comp ((fa_law (good hk) hb).comp h1)

theorem nf_fbP (hk : flowing k) {b : ℂ} (hb : b ≠ 0) (u : ℂ) (c : ℝ) (h : PlaneField) :
    nf (sd k).r u c (fbP k b h) = fa (sd k) b (nf (sd k).r (b * u) c h) := by
  have hr := N21_2.seed_r_pos (good hk)
  set r := (sd k).r with hr0
  set e := ca (sd k) b
  obtain ⟨m, hm⟩ : ∃ m : ℤ, fbP k b h = shift (pullAdd ⊤ (fun z => b * z) (fun _ => e) h) (m * r) := by
    obtain ⟨m, hm⟩ := rep_reduce_ex hr (pullAdd ⊤ (fun z => b * z) (fun _ => e) h)
    refine ⟨m, ?_⟩
    show ((reduceField r h).inChart ⊤ (fun z => b * z) (fun _ => e)).rep = _
    rw [chart_reduce hr hb]
    exact hm
  have e1 : moveField (⊤ : Window) u c (shift (pullAdd ⊤ (fun z => b * z) (fun _ => e) h) (m * r)) =
      shift (moveField ⊤ u c (pullAdd ⊤ (fun z => b * z) (fun _ => e) h)) (m * r) := by
    refine N25_2.fld_ext fun φ => ?_
    rw [N25_2Pin.shift_apply, moveField_apply (maps_top u), moveField_apply (maps_top u),
      N25_2Pin.shift_apply, mass_bk]
    ring
  have e2 : pullAdd ⊤ (fun z => b * z) (fun _ => e) (moveField (⊤ : Window) (b * u) c h) =
      moveField ⊤ u c (pullAdd ⊤ (fun z => b * z) (fun _ => e) h) := by
    refine N25_2.fld_ext fun φ => ?_
    rw [N24_5.pullAdd_scale_apply hb, moveField_apply (maps_top u), moveField_apply (maps_top (b * u)),
      N24_5.pullAdd_scale_apply hb, N24_5.mass_push hb, mass_bk]
    have : bk (b * u) (maps_top _) (N24_5.push hb φ) = N24_5.push hb (bk u (maps_top u) φ) := by
      ext w
      rw [bk_apply, N24_5.push_apply, N24_5.push_apply, bk_apply]
      congr 2
      field_simp
    rw [this]; ring
  show nf r u c (fbP k b h) = (nf r (b * u) c h).inChart ⊤ (fun z => b * z) (fun _ => e)
  unfold nf
  rw [chart_reduce hr hb, e2, hm, e1, reduce_shift_int]

/-- The rays of the moved field are the images of the rays of the field. -/
theorem ln_cscale (hk : flowing k) {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F) (θ : ℝ) {b : ℂ}
    (hb : b ≠ 0) (u : ℂ) : ∀ᵐ h ∂plaw (sd k), ∀ t, Complex.exp (Complex.log b) * ln F θ u (fbP k b h) t + 0 =
      ln F θ (Complex.exp (Complex.log b) * u + 0) h (t + (Complex.log b).re) := by
  rw [Complex.exp_log hb, Complex.log_re]
  simp only [add_zero]
  have h1 := va_ae hk hF hb
  rw [← law_nf (good hk) (b * u) (θ * (sd k).σ)] at h1
  filter_upwards [ae_of_ae_map (measurable_nf _ _ _).aemeasurable h1] with h h2 t
  unfold ln ray pos
  rw [nf_fbP hk hb, h2]
  show b * ((va b _).η t + u) = _ + b * u
  rw [mul_add, va_eta hb]

theorem clocked_dilate {c : Contour} (hc : c ∈ Md) {a : ℂ} (ha : a ≠ 0) :
    MoT.Sfc.clocked volume (MoT.Sfc.dilate a c) =
      MoT.Sfc.retime (MoT.Sfc.dilate a c) (fun t => (‖a‖ ^ 2)⁻¹ * t) := by
  have hl : (0 : ℝ) < ‖a‖ ^ 2 := pow_pos (norm_pos_iff.2 ha) 2
  have h0 : c.η 0 = 0 := hc.1.2.1
  have harea : (MoT.Sfc.retime (MoT.Sfc.dilate a c) fun t => (‖a‖ ^ 2)⁻¹ * t).areaTime := by
    have := areaTime_moved (area_of_md hc) (a := a⁻¹) (inv_ne_zero ha) (l := (‖a‖ ^ 2)⁻¹) (z₀ := 0) (t₀ := 0)
      (by rw [norm_inv, inv_pow]) h0
    rwa [inv_inv, MoT.Sfc.reroot_zero h0] at this
  refine MoT.Sfc.clocked_unique harea (OrderIso.mulLeft₀ _ hl) (mul_zero _) ?_
  refine congrArg Contour.mk (funext fun t => ?_)
  show a * c.η t = a * c.η ((‖a‖ ^ 2)⁻¹ * (‖a‖ ^ 2 * t))
  rw [inv_mul_cancel_left₀ hl.ne']

/-- "It is equivariant in law for similarities": rotation and dilation, back in area time. -/
theorem curveLaw_dilate (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (a : ℂ) (ha : a ≠ 0) :
    HasLawOn (MoT.Sfc.curveLaw γ) (fun c => MoT.Sfc.clocked volume (MoT.Sfc.dilate a c)) (MoT.Sfc.curveLaw γ) := by
  have hk : flowing (γ ^ 2) := MoT.Sfc.flowing_sq hγ
  have hper : (sd (γ ^ 2)).r = period (γ ^ 2) := N29_11Fin.sd_r hk
  have hb : a⁻¹ ≠ 0 := inv_ne_zero ha
  have hΦ := wp_preserving hk hper (fbP_law hk hb)
  have hl : (0 : ℝ) < ‖a‖ ^ 2 := pow_pos (norm_pos_iff.2 ha) 2
  have hg : Measurable fun c : Contour => MoT.Sfc.retime (MoT.Sfc.dilate a c) fun t => (‖a‖ ^ 2)⁻¹ * t := by
    refine meas_contour _ (fun s => (meas_eval _).const_mul a) ?_
    have e : ∀ c : Contour, Continuous (MoT.Sfc.retime (MoT.Sfc.dilate a c) fun t => (‖a‖ ^ 2)⁻¹ * t).η ↔
        Continuous c.η := fun c => by
      refine ⟨fun h => ?_, fun h => continuous_const.mul (h.comp (continuous_const.mul continuous_id))⟩
      have h1 : Continuous fun t => a⁻¹ * (a * c.η ((‖a‖ ^ 2)⁻¹ * (‖a‖ ^ 2 * t))) :=
        continuous_const.mul (h.comp (continuous_const.mul continuous_id))
      simpa only [inv_mul_cancel_left₀ ha, inv_mul_cancel_left₀ hl.ne'] using h1
    have h2 : Measurable fun c : Contour => (c.η, decide (Continuous c.η)) := comap_measurable _
    have h3 : (fun c : Contour => decide (Continuous (MoT.Sfc.retime (MoT.Sfc.dilate a c)
        fun t => (‖a‖ ^ 2)⁻¹ * t).η)) = fun c => decide (Continuous c.η) := funext fun c => decide_eq_decide.2 (e c)
    rw [h3]
    exact h2.snd
  have hfg : ∀ᵐ c ∂contourLaw (γ ^ 2), MoT.Sfc.clocked volume (MoT.Sfc.dilate a c) =
      MoT.Sfc.retime (MoT.Sfc.dilate a c) fun t => (‖a‖ ^ 2)⁻¹ * t :=
    (ae_md hk).mono fun c hc => clocked_dilate hc ha
  refine law_of hk hΦ hg hfg ?_
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  have main := contour_moved hk hF (Complex.log a⁻¹) 0 (fbP (γ ^ 2) a⁻¹) (fbP_law hk hb)
    (fun θ u => ln_cscale hk hF θ hb u)
  have hmd : ∀ᵐ H ∂wpField (period (γ ^ 2)), planeContour (γ ^ 2) H ∈ Md := by
    have h := ae_md hk
    unfold contourLaw at h
    exact ae_of_ae_map (IGBlueprint.n32_2 _ hk).1.1.aemeasurable h
  filter_upwards [wp_ae hk hper main, hmd] with H hH hc
  have h1 := hH.1
  rw [hH.2] at h1
  have ht : (planeContour (γ ^ 2) H).through 0 = 0 := (ite_eq_left hc.1.1).symm.trans hc.1.2.2
  rw [h1, clocked_dilate hc ha, ht, MoT.Sfc.reroot_zero hc.1.2.1, Complex.exp_log hb, inv_inv, norm_inv, inv_pow]

end MoT.Pf.S17_N17_2
