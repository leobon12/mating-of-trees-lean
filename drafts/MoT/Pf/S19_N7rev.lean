import MoT.Pf.S17_N17_2b
import MoT.Pf.S17_N17_3
import MoT.Pf.S17_N17W
import MoT.SfcCone
import MoT.SrfOpen

/-!
# 19.N19.7: reversed walks at a fixed quantum time

`n19_7_rev` is 17.N17.2 (b) at a fixed quantum time `t`. The walks of an area-timed curve are an arbitrary version, so
17.N17.2 (b) at time zero applies to the curve re-rooted at the quantum time `t` only if the law of that curve charges no
null set of `curveLaw`. This is proved by adding `C b` to the field, `b` a bump and `0 < C < 1`: in quantum time the new
time of the quantum time `t` is the solution `v` of `∫₀ᵛ exp (γ C b (η u)) du = t`, which moves at a speed bounded below
in `C`, so it avoids a given Lebesgue-null set for almost every `C` (`line_null`), and the law of the field is absolutely
continuous with respect to the law of the shifted one (17.N17.W).

Reduced to the open statements used by `quantum_clock` and `ac_shift`, and to `ae_cone_area`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical Pointwise

namespace MoT.Pf.S19_N7rev

open IGBlueprint.Lib.N32_3Fin (Gd meas_gd cur meas_cur)
open MoT.Pf.S17_N17_3b

/-! ## The estimate on the line -/

theorem line_null_pos {γ : ℝ} (hγ : 0 < γ) {φ : ℝ → ℝ} (hφ : Continuous φ) (h0 : ∀ u, 0 ≤ φ u) (h1 : ∀ u, φ u ≤ 1)
    {t : ℝ} (ht : 0 < t) {B : Set ℝ} (hB : volume B = 0) :
    volume {C | C ∈ Ioo (0 : ℝ) 1 ∧ ∃ v ∈ B, ∫ u in (0 : ℝ)..v, Real.exp (γ * (C * φ u)) = t ∧
      ∫ u in (0 : ℝ)..v, φ u ≠ 0} = 0 := by
  set G : ℝ → ℝ → ℝ := fun C v => ∫ u in (0 : ℝ)..v, Real.exp (γ * (C * φ u)) with hG
  have hc : ∀ C, Continuous fun u => Real.exp (γ * (C * φ u)) := fun C => by fun_prop
  have hi : ∀ C a b, IntervalIntegrable (fun u => Real.exp (γ * (C * φ u))) volume a b := fun C a b =>
    (hc C).intervalIntegrable a b
  have hsub : ∀ C a b, G C b - G C a = ∫ u in a..b, Real.exp (γ * (C * φ u)) := fun C a b =>
    intervalIntegral.integral_interval_sub_left (hi C 0 b) (hi C 0 a)
  have hmono : ∀ C, Monotone (G C) := fun C a b hab => by
    rw [← sub_nonneg, hsub]
    exact intervalIntegral.integral_nonneg hab fun u _ => (Real.exp_pos _).le
  have hpos : ∀ C v, G C v = t → 0 < v := fun C v h => by
    by_contra hv
    have : G C v ≤ G C 0 := hmono C (not_lt.1 hv)
    rw [h, show G C 0 = 0 from intervalIntegral.integral_same] at this
    exact ht.not_ge this
  set D : ℕ → Set ℝ := fun k => {C | C ∈ Ioo (0 : ℝ) 1 ∧ ∃ v ∈ B, G C v = t ∧
    1 / ((k : ℝ) + 1) ≤ ∫ u in (0 : ℝ)..v, φ u} with hD
  have hcover : {C | C ∈ Ioo (0 : ℝ) 1 ∧ ∃ v ∈ B, G C v = t ∧ ∫ u in (0 : ℝ)..v, φ u ≠ 0} ⊆ ⋃ k, D k := by
    rintro C ⟨hC, v, hv, hGv, hP⟩
    have hP' : 0 < ∫ u in (0 : ℝ)..v, φ u :=
      lt_of_le_of_ne (intervalIntegral.integral_nonneg (hpos C v hGv).le fun u _ => h0 u) hP.symm
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hP'
    exact mem_iUnion.2 ⟨k, hC, v, hv, hGv, hk.le⟩
  refine measure_mono_null hcover (measure_iUnion_null fun k => ?_)
  have hex : ∀ C, ∃ v, C ∈ D k → v ∈ B ∧ G C v = t ∧ 1 / ((k : ℝ) + 1) ≤ ∫ u in (0 : ℝ)..v, φ u := fun C => by
    by_cases h : C ∈ D k
    · obtain ⟨v, hv⟩ := h.2
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose v hv using hex
  set c : ℝ := γ * (1 / ((k : ℝ) + 1)) / Real.exp γ with hc'
  have hc0 : 0 < c := by positivity
  have key : ∀ C1 ∈ D k, ∀ C2 ∈ D k, C1 ≤ C2 → c * (C2 - C1) ≤ v C1 - v C2 := by
    intro C1 m1 C2 m2 h12
    obtain ⟨-, e1, p1⟩ := hv C1 m1
    obtain ⟨-, e2, -⟩ := hv C2 m2
    have hv1 := hpos _ _ e1
    have hlow : γ * (C2 - C1) * (1 / ((k : ℝ) + 1)) ≤ G C2 (v C1) - t := by
      have h : ∫ u in (0 : ℝ)..v C1, γ * (C2 - C1) * φ u ≤
          ∫ u in (0 : ℝ)..v C1, (Real.exp (γ * (C2 * φ u)) - Real.exp (γ * (C1 * φ u))) := by
        refine intervalIntegral.integral_mono_on hv1.le ((continuous_const.mul hφ).intervalIntegrable _ _)
          ((hi C2 _ _).sub (hi C1 _ _)) fun u _ => ?_
        have ha : 0 ≤ γ * (C1 * φ u) := mul_nonneg hγ.le (mul_nonneg m1.1.1.le (h0 u))
        have hd : 0 ≤ γ * (C2 - C1) * φ u := mul_nonneg (mul_nonneg hγ.le (sub_nonneg.2 h12)) (h0 u)
        have e : γ * (C2 * φ u) = γ * (C1 * φ u) + γ * (C2 - C1) * φ u := by ring
        rw [e, Real.exp_add]
        have h3 := Real.add_one_le_exp (γ * (C2 - C1) * φ u)
        have h4 := Real.one_le_exp ha
        nlinarith
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hi C2 _ _) (hi C1 _ _)] at h
      have e1' : ∫ u in (0 : ℝ)..v C1, Real.exp (γ * (C1 * φ u)) = t := e1
      rw [e1'] at h
      refine le_trans ?_ h
      exact mul_le_mul_of_nonneg_left p1 (mul_nonneg hγ.le (sub_nonneg.2 h12))
    have h21 : v C2 ≤ v C1 := by
      by_contra h
      have h3 : G C2 (v C1) ≤ G C2 (v C2) := hmono C2 (le_of_not_ge h)
      rw [e2] at h3
      have h4 : G C2 (v C1) = t := by
        refine le_antisymm h3 (sub_nonneg.1 (le_trans ?_ hlow))
        exact mul_nonneg (mul_nonneg hγ.le (sub_nonneg.2 h12)) (by positivity)
      have h5 : ∫ u in v C1..v C2, Real.exp (γ * (C2 * φ u)) = 0 := by rw [← hsub, e2, h4, sub_self]
      have h6 := intervalIntegral.intervalIntegral_pos_of_pos (hi C2 (v C1) (v C2)) (fun u => Real.exp_pos _)
        (not_le.1 h)
      exact h6.ne' h5
    have hup : G C2 (v C1) - t ≤ Real.exp γ * (v C1 - v C2) := by
      rw [← e2, hsub]
      have h : ∫ u in v C2..v C1, Real.exp (γ * (C2 * φ u)) ≤ ∫ _ in v C2..v C1, Real.exp γ := by
        refine intervalIntegral.integral_mono_on h21 (hi C2 _ _) intervalIntegrable_const fun u _ => ?_
        refine Real.exp_le_exp.2 (mul_le_of_le_one_right hγ.le ?_)
        exact mul_le_one₀ m2.1.2.le (h0 u) (h1 u)
      rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h
    rw [hc', div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos γ)]
    nlinarith [hlow.trans hup]
  have key' : ∀ C1 ∈ D k, ∀ C2 ∈ D k, c * |C1 - C2| ≤ |v C1 - v C2| := by
    intro C1 m1 C2 m2
    rcases le_total C1 C2 with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
      exact (key C1 m1 C2 m2 h).trans (le_abs_self _)
    · rw [abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm]
      exact (key C2 m2 C1 m1 h).trans (le_abs_self _)
  have hinj : InjOn v (D k) := fun C1 m1 C2 m2 h => by
    have h2 := key' C1 m1 C2 m2
    rw [h, sub_self, abs_zero] at h2
    have h3 : |C1 - C2| ≤ 0 := nonpos_of_mul_nonpos_right h2 hc0
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h3)
  set g := Function.invFunOn v (D k) with hg
  have hgv : ∀ C ∈ D k, g (v C) = C := fun C hC => hinj.leftInvOn_invFunOn hC
  have hlip : LipschitzOnWith (Real.toNNReal c⁻¹) g (v '' D k) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨C1, m1, rfl⟩ _ ⟨C2, m2, rfl⟩
    rw [hgv C1 m1, hgv C2 m2, Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.2 hc0.le),
      inv_mul_eq_div, le_div_iff₀ hc0, mul_comm]
    exact key' C1 m1 C2 m2
  have himg : g '' (v '' D k) = D k := by
    rw [image_image]
    exact (image_congr hgv).trans (image_id' _)
  have hnull : volume (v '' D k) = 0 :=
    measure_mono_null (image_subset_iff.2 fun C hC => (hv C hC).1) hB
  have h := hlip.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [himg, hausdorffMeasure_real, hnull, mul_zero] at h
  exact nonpos_iff_eq_zero.1 h

theorem line_null {γ : ℝ} (hγ : 0 < γ) {φ : ℝ → ℝ} (hφ : Continuous φ) (h0 : ∀ u, 0 ≤ φ u) (h1 : ∀ u, φ u ≤ 1)
    {t : ℝ} (ht : t ≠ 0) {B : Set ℝ} (hB : volume B = 0) :
    volume {C | C ∈ Ioo (0 : ℝ) 1 ∧ ∃ v ∈ B, ∫ u in (0 : ℝ)..v, Real.exp (γ * (C * φ u)) = t ∧
      ∫ u in (0 : ℝ)..v, φ u ≠ 0} = 0 := by
  rcases ht.lt_or_gt with h | h
  swap
  · exact line_null_pos hγ hφ h0 h1 h hB
  have hB' : volume (-B) = 0 := by rw [Measure.measure_neg]; exact hB
  refine measure_mono_null ?_ (line_null_pos hγ (φ := fun u => φ (-u)) (hφ.comp continuous_neg) (fun u => h0 _)
    (fun u => h1 _) (neg_pos.2 h) hB')
  have e : ∀ (f : ℝ → ℝ) (v : ℝ), ∫ u in (0 : ℝ)..(-v), f (-u) = -∫ u in (0 : ℝ)..v, f u := fun f v => by
    rw [intervalIntegral.integral_comp_neg, neg_neg, neg_zero, intervalIntegral.integral_symm]
  rintro C ⟨hC, v, hv, hG, hP⟩
  refine ⟨hC, -v, by simpa using hv, ?_, ?_⟩
  · rw [e (fun u => Real.exp (γ * (C * φ u))), hG]
  · rw [e φ]
    exact neg_ne_zero.2 hP

/-! ## The first visit and the re-rooted curve, jointly -/

def thr (p : ℂ × Contour) : ℝ := if p.2 ∈ Gd then p.2.through p.1 else 0

theorem through_le {c : Contour} (hc : c ∈ Gd) (z : ℂ) (a : ℝ) : c.through z ≤ a ↔ z ∈ c.η '' Iic a := by
  obtain ⟨⟨hη, h1, -⟩, h3⟩ := hc
  have hbd : BddBelow (c.η ⁻¹' {z}) := by
    have hev : ∀ᶠ t in atBot, c.η t ∈ ({z} : Set ℂ)ᶜ :=
      (IGBlueprint.Lib.N32_2Fin.pole_iff.1 h1) isCompact_singleton.compl_mem_cocompact
    obtain ⟨a, ha⟩ := hev.exists_forall_of_atBot
    exact ⟨a, fun t ht => le_of_not_ge fun hta => ha t hta ht⟩
  constructor
  · intro h
    have hmem : c.through z ∈ c.η ⁻¹' {z} := (isClosed_singleton.preimage hη).csInf_mem (h3 z) hbd
    exact ⟨_, h, hmem⟩
  · rintro ⟨t, ht, h0⟩
    exact (csInf_le hbd h0).trans ht

theorem meas_thr : Measurable thr := by
  refine measurable_of_Iic fun a => ?_
  have e : thr ⁻¹' Iic a = {p | p.2 ∈ Gd ∧ p.1 ∈ Hs p.2 (Iic a)} ∪ {p | p.2 ∉ Gd ∧ (0 : ℝ) ≤ a} := by
    ext p
    by_cases hc : p.2 ∈ Gd
    · have h := Hs_eq hc.1 isClosed_Iic (sub_Iic a)
      simp [thr, hc, h, through_le hc]
    · simp [thr, hc]
  rw [e]
  have h1 : MeasurableSet {p : ℂ × Contour | p.2 ∈ Gd} := measurable_snd meas_gd
  have h2 : MeasurableSet {p : ℂ × Contour | p.1 ∈ Hs p.2 (Iic a)} :=
    (meas_Hs (Iic a)).preimage (measurable_snd.prodMk measurable_fst)
  exact (h1.inter h2).union (h1.compl.inter (MeasurableSet.const _))

def rr (p : ℝ × Contour) : Contour := ⟨fun u => cur (p.1 + u) p.2 - cur p.1 p.2⟩

theorem meas_rr : Measurable rr := by
  have hm : ∀ u : ℝ, Measurable fun p : ℝ × Contour => cur (p.1 + u) p.2 := fun u =>
    meas_cur.comp ((measurable_fst.add_const u).prodMk measurable_snd)
  have h0 : Measurable fun p : ℝ × Contour => cur p.1 p.2 := meas_cur
  refine MoT.Pf.S17_N17_2.meas_contour _ (fun u => (hm u).sub h0) ?_
  have e : ∀ p : ℝ × Contour, Continuous (rr p).η := fun p => by
    have h1 : Continuous fun s => cur s p.2 := by
      by_cases hc : p.2 ∈ Gd
      · simpa only [cur, ite_eq_left hc] using hc.1.1
      · simpa only [cur, ite_eq_right hc] using continuous_const
    exact (h1.comp (continuous_const.add continuous_id)).sub continuous_const
  simp only [e, decide_true]
  exact measurable_const

theorem rr_eq {c : Contour} (hc : c ∈ Gd) (s : ℝ) : rr (s, c) = reroot c s := by
  have h : ∀ u, cur u c = c.η u := fun u => ite_eq_left hc
  unfold rr reroot
  simp only [h]

/-! ## The inverse of the clock, measurably -/

theorem inf_rat (s : ℝ) : (⨅ q : ℚ, if s ≤ (q : ℝ) then ((q : ℝ) : EReal) else ⊤) = (s : EReal) := by
  refine le_antisymm (le_of_not_gt fun h => ?_) (le_iInf fun q => ?_)
  · obtain ⟨q, h1, h2⟩ := EReal.exists_rat_btwn_of_lt h
    have hq : s ≤ (q : ℝ) := (EReal.coe_lt_coe_iff.1 h1).le
    have h3 := (iInf_le (fun q : ℚ => if s ≤ (q : ℝ) then ((q : ℝ) : EReal) else ⊤) q)
    rw [ite_eq_left hq] at h3
    exact h2.not_ge h3
  · split_ifs with h
    · exact EReal.coe_le_coe_iff.2 h
    · exact le_top

/-- The signed mass of the curve between `0` and `q`, the area given by a kernel. -/
def clk (κ : Kernel PlaneField ℂ) (q : ℝ) (p : PlaneField × Contour) : ℝ :=
  if 0 ≤ q then (κ p.1 (Hs p.2 (Icc 0 q))).toReal else -(κ p.1 (Hs p.2 (Icc q 0))).toReal

theorem meas_clk (κ : Kernel PlaneField ℂ) [IsSFiniteKernel κ] (q : ℝ) : Measurable (clk κ q) := by
  have h : ∀ I : Set ℝ, Measurable fun p : PlaneField × Contour => κ p.1 (Hs p.2 I) := fun I => by
    have hs : MeasurableSet {x : (PlaneField × Contour) × ℂ | x.2 ∈ Hs x.1.2 I} :=
      (meas_Hs I).preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.fst measurable_fst) hs
  unfold clk
  split_ifs
  · exact (h _).ennreal_toReal
  · exact (h _).ennreal_toReal.neg

def inv (κ : Kernel PlaneField ℂ) (t : ℝ) (p : PlaneField × Contour) : ℝ :=
  (⨅ q : ℚ, if t ≤ clk κ q p then ((q : ℝ) : EReal) else ⊤).toReal

theorem meas_inv (κ : Kernel PlaneField ℂ) [IsSFiniteKernel κ] (t : ℝ) : Measurable (inv κ t) :=
  measurable_ereal_toReal.comp (Measurable.iInf fun q =>
    Measurable.ite (measurableSet_le measurable_const (meas_clk κ q)) measurable_const measurable_const)

theorem inv_eq {κ : Kernel PlaneField ℂ} {t : ℝ} {p : PlaneField × Contour} {s : ℝ}
    (h : ∀ q : ℚ, t ≤ clk κ q p ↔ s ≤ q) : inv κ t p = s := by
  unfold inv
  simp only [h]
  rw [inf_rat, EReal.toReal_coe]

theorem iso_uIcc (e : ℝ ≃o ℝ) (he0 : e 0 = 0) (x s : ℝ) : e x ∈ uIcc 0 (e s) ↔ x ∈ uIcc 0 s := by
  have h : ∀ a b : ℝ, e a ≤ e b ↔ a ≤ b := fun a b => e.le_iff_le
  have h1 : e x ≤ 0 ↔ x ≤ 0 := by have := h x 0; rwa [he0] at this
  have h2 : 0 ≤ e x ↔ 0 ≤ x := by have := h 0 x; rwa [he0] at this
  rw [mem_uIcc, mem_uIcc, h1, h2, h, h]

theorem sub_Icc {a : ℝ} (ha : a ∈ range ((↑) : ℚ → ℝ)) (b : ℝ) :
    Icc a b ⊆ closure (Icc a b ∩ range ((↑) : ℚ → ℝ)) := by
  rcases lt_or_ge a b with hab | hab
  · have h := Rat.denseRange_cast.open_subset_closure_inter (isOpen_Ioo (a := a) (b := b))
    conv_lhs => rw [← closure_Ioo hab.ne]
    exact closure_minimal (h.trans (closure_mono (inter_subset_inter_left _ Ioo_subset_Icc_self))) isClosed_closure
  · intro x hx
    obtain rfl : x = a := le_antisymm (hx.2.trans hab) hx.1
    exact subset_closure ⟨hx, ha⟩

/-! ## The bumps -/

def cen (n : ℕ) : ℂ := TopologicalSpace.denseSeq ℂ n

def rad (n : ℕ) : ℝ := min ‖cen n‖ |‖cen n‖ - 1| / 2

theorem cover {z : ℂ} (h0 : z ≠ 0) (h1 : ‖z‖ ≠ 1) : ∃ n, 0 < rad n ∧ dist z (cen n) < rad n / 2 := by
  set δ := min ‖z‖ |‖z‖ - 1| with hδ
  have hδ0 : 0 < δ := lt_min (norm_pos_iff.2 h0) (abs_pos.2 (sub_ne_zero.2 h1))
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt z (show 0 < δ / 10 by positivity)
  have hd : |‖z‖ - ‖cen n‖| < δ / 10 := by
    refine lt_of_le_of_lt (abs_norm_sub_norm_le z (cen n)) ?_
    rw [← dist_eq_norm]
    exact hn
  have h2 := abs_lt.1 hd
  have h3 : δ ≤ ‖z‖ := min_le_left _ _
  have h4 : δ ≤ |‖z‖ - 1| := min_le_right _ _
  have h5 : 9 * δ / 10 ≤ min ‖cen n‖ |‖cen n‖ - 1| := by
    refine le_min (by linarith) ?_
    have h6 := abs_sub_abs_le_abs_sub (‖z‖ - 1) (‖cen n‖ - 1)
    rw [sub_sub_sub_cancel_right] at h6
    linarith
  have h6 : 9 * δ / 20 ≤ rad n := by unfold rad; linarith
  exact ⟨n, by linarith, lt_of_lt_of_le hn (by linarith)⟩

theorem bump {n : ℕ} (hn : 0 < rad n) : ∃ b : PlaneTest, (∀ z, 0 ≤ b z) ∧ (∀ z, b z ≤ 1) ∧
    (∀ z, dist z (cen n) < rad n / 2 → b z = 1) ∧ tsupport b ⊆ {z : ℂ | z ≠ 0 ∧ ‖z‖ ≠ 1} := by
  let f : ContDiffBump (cen n) := ⟨rad n / 2, rad n, half_pos hn, half_lt_self hn⟩
  have hsub : tsupport f ⊆ {z : ℂ | z ≠ 0 ∧ ‖z‖ ≠ 1} := by
    rw [f.tsupport_eq]
    intro z hz
    have hz' : dist z (cen n) ≤ min ‖cen n‖ |‖cen n‖ - 1| / 2 := hz
    have h3 := min_le_left ‖cen n‖ |‖cen n‖ - 1|
    have h4 := min_le_right ‖cen n‖ |‖cen n‖ - 1|
    have h5 : 0 < min ‖cen n‖ |‖cen n‖ - 1| := by unfold rad at hn; linarith
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h, dist_zero_left] at hz'
      linarith
    · have h6 := abs_norm_sub_norm_le z (cen n)
      rw [← dist_eq_norm, h, abs_sub_comm] at h6
      linarith
  refine ⟨⟨f, f.contDiff, f.hasCompactSupport, fun _ _ => trivial⟩, fun z => f.nonneg, fun z => f.le_one,
    fun z hz => ?_, hsub⟩
  exact f.one_of_mem_closedBall (Metric.mem_closedBall.2 hz.le)

/-! ## The field -/

theorem coneF_area {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {Z : Set ℂ} (hZ : MeasurableSet Z) (hv : volume Z = 0) :
    ∀ᵐ h ∂coneField γ (4 - γ ^ 2), planeArea γ h Z = 0 := by
  have hI := MoT.Pf.S17_N17_3c.inputs hγ
  have : IsProbabilityMeasure (fieldSample ⊤ latC) := by infer_instance
  obtain ⟨F, hF, heq⟩ := MoT.Pf.S17_N17_3.aemeas_coneF γ
  obtain ⟨κ, hκ, hκe⟩ := sfinite hI.meas
  rw [coneField_eq, Measure.map_congr heq]
  have hS : MeasurableSet {h : PlaneField | planeArea γ h Z = 0} := by
    have e : {h : PlaneField | planeArea γ h Z = 0} = {h | κ h Z = 0} := by
      ext h
      rw [mem_ofPred_eq, mem_ofPred_eq, hκe]
      rfl
    rw [e]
    exact measurableSet_eq_fun (κ.measurable_coe hZ) measurable_const
  refine (ae_map_iff hF.aemeasurable hS).2 ?_
  have hD : MeasurableSet (points deletedPlane) := deletedPlane.isOpen.measurableSet
  have h0 : ∀ᵐ Y ∂gaussField ⊤ latC, A0 γ Y Z = 0 := by
    have hv' : volume (Z ∩ points deletedPlane) = 0 := measure_mono_null inter_subset_left hv
    filter_upwards [hI.null _ (hZ.inter hD) inter_subset_right hv'] with Y hY
    have h1 : A0 γ Y (points deletedPlane)ᶜ = 0 := by
      unfold A0; exact qArea_compl γ _
    rw [← measure_inter_conull h1]
    exact hY
  have h0' : ∀ᵐ p ∂fieldSample ⊤ latC, A0 γ p.2 Z = 0 := by
    unfold fieldSample
    exact Measure.quasiMeasurePreserving_snd.ae h0
  filter_upwards [heq, ae_sample hI, h0'] with p he hp hz
  rw [← he]
  obtain ⟨e1, -⟩ := plane_eq γ (cont_R γ hp.start) hp.loc p.2 hp.rule
  show planeArea γ (radField γ (R γ p.1) p.2) Z = 0
  rw [e1]
  exact withDensity_absolutelyContinuous _ _ hz

def Tb (b : PlaneTest) (C : ℝ) (p : PlaneField × Contour) : PlaneField × Contour :=
  (p.1 + regular ⊤ (fun z => C * b z), p.2)

theorem bint (b : PlaneTest) (C : ℝ) : LocallyIntegrableOn (fun z => C * b z) (points (⊤ : Window)) :=
  (continuous_const.mul b.contDiff.continuous).locallyIntegrable.locallyIntegrableOn _

theorem Tb_app (b : PlaneTest) (C : ℝ) (h : PlaneField) (φ : PlaneTest) :
    (h + regular ⊤ (fun z => C * b z)) φ = h φ + C * ∫ z, b z * φ z := by
  rw [ContinuousLinearMap.add_apply, IGBlueprint.Lib.N25_2.regular_apply (bint b C), ← integral_const_mul]
  congr 2
  funext z
  ring

theorem meas_Tb (b : PlaneTest) :
    Measurable fun x : ℝ × (PlaneField × Contour) => Tb b x.1 x.2 := by
  refine Measurable.prodMk ?_ (measurable_snd.comp measurable_snd)
  refine IGBlueprint.Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  simp only [Tb_app]
  have h : Measurable fun h : PlaneField => h φ := IGBlueprint.Lib.N2_3R.measurable_fld_iff.1 measurable_id φ
  exact (h.comp (measurable_fst.comp measurable_snd)).add (measurable_fst.mul_const _)

theorem Tb_zero (b : PlaneTest) (p : PlaneField × Contour) : Tb b 0 p = p := by
  refine Prod.ext (ContinuousLinearMap.ext fun φ => ?_) rfl
  show (p.1 + regular ⊤ (fun z => 0 * b z)) φ = p.1 φ
  rw [Tb_app, zero_mul, add_zero]

/-- A set which the shifts by `C b` avoid is avoided by the pair itself. -/
theorem unshift {γ : ℝ} (hγ : γ ∈ Ioo 0 2) [IsProbabilityMeasure (coneField γ (4 - γ ^ 2))]
    [IsProbabilityMeasure (curveLaw γ)] (b : PlaneTest) (h0 : ∀ z, 0 ≤ b z)
    (hsupp : tsupport b ⊆ {z : ℂ | z ≠ 0 ∧ ‖z‖ ≠ 1}) {M : Set (PlaneField × Contour)} (hM : MeasurableSet M)
    (hsec : ∀ᵐ p ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ), ∀ᵐ C ∂volume.restrict (Ioo (0 : ℝ) 1), Tb b C p ∉ M) :
    ∀ᵐ p ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ), p ∉ M := by
  set ρ := (coneField γ (4 - γ ^ 2)).prod (curveLaw γ) with hρ
  have hE : MeasurableSet {x : (PlaneField × Contour) × ℝ | Tb b x.2 x.1 ∉ M} :=
    (((meas_Tb b).comp measurable_swap) hM).compl
  have h2 := (Measure.ae_ae_comm (μ := ρ) (ν := volume.restrict (Ioo (0 : ℝ) 1))
    (p := fun p C => Tb b C p ∉ M) hE).1 hsec
  have : NeZero (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]; simp⟩
  obtain ⟨C, hC, hCm⟩ := (h2.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hW : 0 < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  set T : ℝ → PlaneField → PlaneField := fun C h => h + regular ⊤ (fun z => C * b z) with hT
  have hTm : ∀ C, Measurable (T C) := fun C => meas_add_const _
  have hac : coneField γ (4 - γ ^ 2) ≪ (coneField γ (4 - γ ^ 2)).map (T C) := by
    have h := MoT.Pf.S17_N17W.ac_shift γ (4 - γ ^ 2) hγ hW ((-C) • b) ?_ ?_
    swap
    · exact (tsupport_smul_subset_right (fun _ : ℂ => -C) b).trans hsupp
    swap
    · intro r _
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
      refine integral_nonpos fun θ => ?_
      show -C * b (circleMap 0 r θ) ≤ 0
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hCm.1.le) (h0 _)
    have e : (fun h : PlaneField => h + regular ⊤ ((-C) • b : PlaneTest)) = T (-C) := rfl
    rw [e] at h
    have h' := h.map (hTm C)
    have e2 : T C ∘ T (-C) = id := by
      funext g
      refine ContinuousLinearMap.ext fun φ => ?_
      show (g + regular ⊤ (fun z => -C * b z) + regular ⊤ (fun z => C * b z)) φ = g φ
      rw [Tb_app, Tb_app]
      ring
    rwa [Measure.map_map (hTm C) (hTm (-C)), e2, Measure.map_id] at h'
  have hac2 : ρ ≪ ρ.map (Tb b C) := by
    have e : ρ.map (Tb b C) = ((coneField γ (4 - γ ^ 2)).map (T C)).prod (curveLaw γ) := by
      have h := Measure.map_prod_map (coneField γ (4 - γ ^ 2)) (curveLaw γ) (hTm C) measurable_id
      rw [Measure.map_id] at h
      exact h.symm
    rw [e]
    exact hac.prod Measure.AbsolutelyContinuous.rfl
  have hm : Measurable (Tb b C) := (meas_Tb b).comp measurable_prodMk_left
  exact hac2.ae_le ((ae_map_iff hm.aemeasurable (show MeasurableSet {p | p ∉ M} from hM.compl)).2 hC)

/-! ## The re-rooted curve in quantum time -/

/-- What is used of a pair. -/
structure Good (γ : ℝ) (N : Set Contour) (p : PlaneField × Contour) : Prop where
  area : MoT.Pf.S17_N17_3a.GoodArea p.2 (planeArea γ p.1)
  atArea : p.2.atArea
  centered : p.2.centered
  facts : ContourFacts p.2
  mark : p.2.atMark 0
  read : AreaReadings γ (restrictField deletedPlane p.1)
  circle : planeArea γ p.1 (Metric.sphere 0 1) = 0
  null : planeArea γ p.1 {z | rr (thr (z, p.2), p.2) ∈ N} = 0

theorem ae_Good {γ : ℝ} (hγ : γ ∈ Ioo 0 2) [IsProbabilityMeasure (coneField γ (4 - γ ^ 2))]
    [IsProbabilityMeasure (curveLaw γ)] {N : Set Contour} (hN : MeasurableSet N) (hN0 : curveLaw γ N = 0) :
    ∀ᵐ p ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ), Good γ N p := by
  set ρ := (coneField γ (4 - γ ^ 2)).prod (curveLaw γ) with hρ
  have hW : 0 < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  have hC : Coupled γ ρ Prod.fst Prod.snd :=
    { prob := by rw [hρ]; infer_instance
      field := ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
      curve := ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
      indep := by
        rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
        rw [show (fun x : PlaneField × Contour => (x.1, x.2)) = id from rfl, Measure.map_id]
        exact congrArg₂ Measure.prod Measure.fst_prod.symm Measure.snd_prod.symm }
  have h1 := MoT.Pf.S17_N17_3.ae_coupled hγ hC
  have hfst : Measure.QuasiMeasurePreserving Prod.fst ρ (coneField γ (4 - γ ^ 2)) := Measure.quasiMeasurePreserving_fst
  have h2 := hfst.ae (MoT.ae_cone_area (γ := γ) (W := 4 - γ ^ 2) hγ hW)
  have h3 := hfst.ae (coneF_area hγ (Z := Metric.sphere 0 1) Metric.isClosed_sphere.measurableSet
    (Measure.addHaar_sphere volume 0 1))
  have h4 : ∀ᵐ p ∂ρ, planeArea γ p.1 {z | rr (thr (z, p.2), p.2) ∈ N} = 0 := by
    obtain ⟨A, hA⟩ : ∃ A : Set (ℂ × Contour), A = {q | rr (thr q, q.2) ∈ N} := ⟨_, rfl⟩
    have hAm : MeasurableSet A := by
      rw [hA]
      exact (meas_rr.comp (meas_thr.prodMk measurable_snd)) hN
    have hz : ∀ z : ℂ, ∀ᵐ c ∂curveLaw γ, (z, c) ∉ A := fun z => by
      have h := MoT.Pf.S17_N17_2.curveLaw_mark γ hγ z
      have h' : ∀ᵐ c ∂curveLaw γ, reroot c (c.through z) ∉ N := by
        refine ae_of_ae_map (p := fun a => a ∉ N) h.1 ?_
        rw [h.2]
        exact measure_eq_zero_iff_ae_notMem.1 hN0
      filter_upwards [h', MoT.Sfc.curveLaw_good hγ] with c hc hg hmem
      have hG : c ∈ Gd := ⟨hg.1.1, hg.1.2.1⟩
      have e : thr (z, c) = c.through z := ite_eq_left hG
      have hmem' : rr (thr (z, c), c) ∈ N := by rwa [hA] at hmem
      rw [e, rr_eq hG] at hmem'
      exact hc hmem'
    have hvol : ∀ᵐ c ∂curveLaw γ, volume {z | (z, c) ∈ A} = 0 := by
      have h : ∀ᵐ z : ℂ, ∀ᵐ c ∂curveLaw γ, (z, c) ∉ A := Eventually.of_forall hz
      have h' := (Measure.ae_ae_comm (μ := volume) (ν := curveLaw γ) (p := fun z c => (z, c) ∉ A) hAm.compl).1 h
      exact h'.mono fun c hc => measure_eq_zero_iff_ae_notMem.2 hc
    obtain ⟨κ, hκ, hκe⟩ := sfinite (MoT.Pf.S17_N17_3c.inputs hγ).meas
    have hS : MeasurableSet {p : PlaneField × Contour | planeArea γ p.1 {z | (z, p.2) ∈ A} = 0} := by
      have hs : MeasurableSet {x : (PlaneField × Contour) × ℂ | (x.2, x.1.2) ∈ A} :=
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)) hAm
      have hm := Kernel.measurable_kernel_prodMk_left (κ := κ.comap (Prod.fst : PlaneField × Contour → PlaneField)
        measurable_fst) hs
      have e : {p : PlaneField × Contour | planeArea γ p.1 {z | (z, p.2) ∈ A} = 0} =
          {p | κ p.1 {z | (z, p.2) ∈ A} = 0} := by
        ext p
        rw [mem_ofPred_eq, mem_ofPred_eq, hκe]
        rfl
      rw [e]
      exact measurableSet_eq_fun hm measurable_const
    have h : ∀ᵐ c ∂curveLaw γ, ∀ᵐ h ∂coneField γ (4 - γ ^ 2), planeArea γ h {z | (z, c) ∈ A} = 0 := by
      filter_upwards [hvol] with c hc
      exact coneF_area hγ (measurable_prodMk_right hAm) hc
    have h' := (Measure.ae_ae_comm (μ := coneField γ (4 - γ ^ 2)) (ν := curveLaw γ)
      (p := fun h c => planeArea γ h {z | (z, c) ∈ A} = 0) hS).2 h
    have h'' : ∀ᵐ p ∂ρ, planeArea γ p.1 {z | (z, p.2) ∈ A} = 0 := (Measure.ae_prod_iff_ae_ae hS).2 h'
    rw [hA] at h''
    exact h''
  filter_upwards [h1, h2, h3, h4] with p a b c d
  exact ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2, b.1, c, d⟩

theorem main {γ : ℝ} (hγ : γ ∈ Ioo 0 2) [IsProbabilityMeasure (coneField γ (4 - γ ^ 2))]
    [IsProbabilityMeasure (curveLaw γ)] {N : Set Contour} (hN : MeasurableSet N) (hN0 : curveLaw γ N = 0)
    {t : ℝ} (ht : t ≠ 0) :
    ∀ᵐ p ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ),
      ∀ s, clock (planeArea γ p.1) p.2 s = t → reroot p.2 s ∉ N := by
  set ρ := (coneField γ (4 - γ ^ 2)).prod (curveLaw γ) with hρ
  obtain ⟨κ, hκ, hκe⟩ := sfinite (MoT.Pf.S17_N17_3c.inputs hγ).meas
  have hκp : ∀ h, κ h = planeArea γ h := fun h => hκe h
  set S := inv κ t with hS
  set W : ℕ → PlaneField × Contour → Set ℂ := fun n p =>
    {z | thr (z, p.2) ∈ uIcc 0 (S p) ∧ z ∈ Metric.ball (cen n) (rad n / 2)} with hW
  set M : ℕ → Set (PlaneField × Contour) := fun n =>
    {p | rr (S p, p.2) ∈ N ∧ planeArea γ p.1 (W n p) ≠ 0} with hM
  have hMm : ∀ n, MeasurableSet (M n) := fun n => by
    have h1 : MeasurableSet {p : PlaneField × Contour | rr (S p, p.2) ∈ N} :=
      (meas_rr.comp ((meas_inv κ t).prodMk measurable_snd)) hN
    have hs : MeasurableSet {x : (PlaneField × Contour) × ℂ | x.2 ∈ W n x.1} := by
      have h3 : Measurable fun x : (PlaneField × Contour) × ℂ => thr (x.2, x.1.2) :=
        meas_thr.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
      have h4 : Measurable fun x : (PlaneField × Contour) × ℂ => S x.1 := (meas_inv κ t).comp measurable_fst
      have h5 : MeasurableSet {x : (PlaneField × Contour) × ℂ | thr (x.2, x.1.2) ∈ uIcc 0 (S x.1)} :=
        (measurableSet_le (measurable_const.min h4) h3).inter (measurableSet_le h3 (measurable_const.max h4))
      exact h5.inter (measurable_snd Metric.isOpen_ball.measurableSet)
    have hm := Kernel.measurable_kernel_prodMk_left (κ := κ.comap (Prod.fst : PlaneField × Contour → PlaneField)
      measurable_fst) hs
    have e : M n = {p | rr (S p, p.2) ∈ N} ∩ {p | κ p.1 (W n p) ≠ 0} := by
      ext p
      rw [hM, mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq, mem_ofPred_eq, hκp]
    rw [e]
    exact h1.inter (measurableSet_eq_fun hm measurable_const).compl
  have hgood := ae_Good hγ hN hN0
  -- the description of a good pair in quantum time
  have hline : ∀ p, Good γ N p → ∃ (η : Contour) (e : ℝ ≃o ℝ), Continuous η.η ∧ MeasureTime (planeArea γ p.1) η ∧
      e 0 = 0 ∧ (∀ s, e s = clock (planeArea γ p.1) p.2 s) ∧ planeArea γ p.1 = volume.map η.η ∧
      (∀ s, p.2.η s = η.η (e s)) ∧ ∀ᵐ u : ℝ, thr (η.η u, p.2) = e.symm u := by
    intro p hp
    have H := MoT.Pf.S17_N17_3a.clock_main hp.atArea hp.facts hp.mark hp.centered hp.area
    obtain ⟨hmt, hpr, -, -, -, ⟨e, he, he0, hce⟩, hmap, -⟩ := H
    set η := clocked (planeArea γ p.1) p.2 with hη
    have hcs : ∀ s, p.2.η s = η.η (e s) := fun s => by
      conv_lhs => rw [hce]
      rfl
    refine ⟨η, e, hpr.1, hmt, he0, he, hmap, hcs, ?_⟩
    have h1 : ∀ᵐ z ∂planeArea γ p.1, ¬(p.2.η ⁻¹' {z}).Nontrivial :=
      measure_eq_zero_iff_ae_notMem.1 hp.area.multiple
    rw [hmap] at h1
    filter_upwards [ae_of_ae_map hpr.1.measurable.aemeasurable h1] with u hu
    have hG : p.2 ∈ Gd := ⟨hp.atArea.1, hp.atArea.2.1⟩
    have h2 : p.2.η (e.symm u) = η.η u := by rw [hcs, e.apply_symm_apply]
    have h3 : p.2.η ⁻¹' {η.η u} = {e.symm u} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨h2, fun x hx => ?_⟩
      by_contra hne
      exact hu ⟨x, hx, e.symm u, h2, hne⟩
    show (if p.2 ∈ Gd then p.2.through (η.η u) else 0) = _
    rw [ite_eq_left hG, Contour.through, h3, csInf_singleton]
  -- the time of the quantum time `t` after a shift of the field
  have hshift : ∀ p, Good γ N p → ∀ (n : ℕ) (b : PlaneTest), (∀ z, 0 ≤ b z) →
      ∀ (η : Contour) (e : ℝ ≃o ℝ), Continuous η.η → MeasureTime (planeArea γ p.1) η → e 0 = 0 →
      (∀ s, p.2.η s = η.η (e s)) → ∀ C : ℝ, 0 ≤ C →
      planeArea γ (Tb b C p).1 = (planeArea γ p.1).withDensity (fun z => ENNReal.ofReal (Real.exp (γ * (C * b z)))) ∧
      ∃ v, ∫ u in (0 : ℝ)..v, Real.exp (γ * (C * b (η.η u))) = t ∧ S (Tb b C p) = e.symm v := by
    intro p hp n b hb0 η e hη hmt he0 hcs C hC
    have hbc : Continuous fun z => C * b z := continuous_const.mul b.contDiff.continuous
    have harea : planeArea γ (Tb b C p).1 =
        (planeArea γ p.1).withDensity (fun z => ENNReal.ofReal (Real.exp (γ * (C * b z)))) :=
      MoT.Pf.S17_N17W.planeArea_add γ p.1 hp.read _ hbc (b.hasCompactSupport.mul_left)
    refine ⟨harea, ?_⟩
    set w : ℂ → ℝ := fun z => Real.exp (γ * (C * b z)) with hw
    have hwc : Continuous w := Real.continuous_exp.comp (continuous_const.mul hbc)
    set G : ℝ → ℝ := fun v => ∫ u in (0 : ℝ)..v, w (η.η u) with hG
    have hwη : Continuous fun u => w (η.η u) := hwc.comp hη
    have hGc : Continuous G := intervalIntegral.continuous_primitive (fun a b => hwη.intervalIntegrable a b) 0
    have hsub : ∀ a c, G c - G a = ∫ u in a..c, w (η.η u) := fun a c =>
      intervalIntegral.integral_interval_sub_left (hwη.intervalIntegrable _ _) (hwη.intervalIntegrable _ _)
    have hGm : StrictMono G := fun a c hac => by
      rw [← sub_pos, hsub]
      exact intervalIntegral.intervalIntegral_pos_of_pos (hwη.intervalIntegrable _ _) (fun _ => Real.exp_pos _) hac
    have hone : ∀ u, (1 : ℝ) ≤ w (η.η u) := fun u =>
      Real.one_le_exp (mul_nonneg hγ.1.le (mul_nonneg hC (hb0 _)))
    have hG0 : G 0 = 0 := intervalIntegral.integral_same
    have hlen : ∀ a c : ℝ, a ≤ c → c - a ≤ G c - G a := fun a c hac => by
      rw [hsub]
      have h := intervalIntegral.integral_mono_on (μ := volume) hac intervalIntegrable_const
        (hwη.intervalIntegrable a c) (fun u _ => hone u)
      rwa [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
    have hsurj : Function.Surjective G := by
      refine hGc.surjective ?_ ?_
      · refine tendsto_atTop_mono' atTop ?_ tendsto_id
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
        have h := hlen 0 v hv
        rw [hG0, sub_zero, sub_zero] at h
        exact h
      · refine tendsto_atBot_mono' atBot ?_ tendsto_id
        filter_upwards [eventually_le_atBot (0 : ℝ)] with v hv
        have h := hlen v 0 hv
        rw [hG0, zero_sub, zero_sub, neg_le_neg_iff] at h
        exact h
    obtain ⟨v, hv⟩ := hsurj t
    refine ⟨v, hv, inv_eq fun q' => ?_⟩
    obtain ⟨q, hq'⟩ : ∃ q : ℝ, q = (q' : ℝ) := ⟨_, rfl⟩
    have hqr : q ∈ range ((↑) : ℚ → ℝ) := ⟨q', hq'.symm⟩
    rw [← hq']
    have hint : ∀ a c : ℝ, a ≤ c → ((planeArea γ (Tb b C p).1) (η.η '' Icc a c)).toReal = G c - G a := fun a c hac => by
      have hm : MeasurableSet (η.η '' Icc a c) := (isCompact_Icc.image hη).measurableSet
      rw [harea, withDensity_apply _ hm,
        ← integral_eq_lintegral_of_nonneg_ae (f := w) (Eventually.of_forall fun _ => (Real.exp_pos _).le)
          hwc.aestronglyMeasurable,
        MoT.Pf.S17_N17W.integral_interval _ η hη hmt w hwc a c hac, hsub]
    have himg : ∀ a c : ℝ, a ∈ range ((↑) : ℚ → ℝ) → Hs p.2 (Icc a c) = η.η '' Icc (e a) (e c) := fun a c ha => by
      rw [Hs_eq hp.atArea.1 isClosed_Icc (sub_Icc ha c), ← e.image_Icc, image_image]
      exact image_congr fun s _ => hcs s
    have hclk : clk κ q (Tb b C p) = G (e q) := by
      have h2 : (Tb b C p).2 = p.2 := rfl
      unfold clk
      rw [h2, hκp, himg 0 q ⟨0, Rat.cast_zero⟩, himg q 0 hqr, he0]
      by_cases hq : 0 ≤ (q : ℝ)
      · have h0 : (0 : ℝ) ≤ e q := by rw [← he0]; exact e.monotone hq
        rw [ite_eq_left hq, hint _ _ h0, hG0, sub_zero]
      · have h0 : e q ≤ 0 := by rw [← he0]; exact e.monotone (le_of_not_ge hq)
        rw [ite_eq_right hq, hint _ _ h0, hG0, zero_sub, neg_neg]
    rw [hclk, ← hv, hGm.le_iff_le]
    exact e.symm_apply_le.symm
  -- each `M n` is avoided
  have havoid : ∀ n, ∀ᵐ p ∂ρ, p ∉ M n := by
    intro n
    by_cases hn : 0 < rad n
    swap
    · refine Eventually.of_forall fun p hp => hp.2 ?_
      have : W n p = ∅ := by
        refine eq_empty_of_forall_notMem fun z hz => ?_
        have := Metric.pos_of_mem_ball hz.2
        exact hn (by linarith)
      rw [this, measure_empty]
    obtain ⟨b, hb0, hb1, hbone, hsupp⟩ := bump hn
    refine unshift hγ b hb0 hsupp (hMm n) ?_
    filter_upwards [hgood] with p hp
    obtain ⟨η, e, hη, hmt, he0, he, hmap, hcs, hthr⟩ := hline p hp
    set B : Set ℝ := {u | rr (e.symm u, p.2) ∈ N} with hB
    have hB0 : volume B = 0 := by
      have h1 : ∀ᵐ u : ℝ, η.η u ∉ {z | rr (thr (z, p.2), p.2) ∈ N} := by
        have h := measure_eq_zero_iff_ae_notMem.1 hp.null
        rw [hmap] at h
        exact ae_of_ae_map hη.measurable.aemeasurable h
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [h1, hthr] with u hu hu' hmem
      refine hu ?_
      show rr (thr (η.η u, p.2), p.2) ∈ N
      rw [hu']
      exact hmem
    have hφ : Continuous fun u => b (η.η u) := b.contDiff.continuous.comp hη
    have hnull := line_null hγ.1 hφ (fun u => hb0 _) (fun u => hb1 _) ht hB0
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine (measure_eq_zero_iff_ae_notMem.1 hnull).mono fun C hC hCm hmem => hC ?_
    obtain ⟨harea, v, hv, hSv⟩ := hshift p hp n b hb0 η e hη hmt he0 hcs C hCm.1.le
    have h2 : (Tb b C p).2 = p.2 := rfl
    obtain ⟨hN', hpos⟩ := hmem
    rw [h2, hSv] at hN'
    refine ⟨hCm, v, hN', hv, ?_⟩
    have hpos' : planeArea γ p.1 (W n (Tb b C p)) ≠ 0 := fun h => by
      refine hpos ?_
      rw [harea]
      exact withDensity_absolutelyContinuous _ _ h
    intro hzero
    refine hpos' ?_
    have hWm : MeasurableSet (W n (Tb b C p)) := by
      have h3 : Measurable fun z : ℂ => thr (z, p.2) := meas_thr.comp measurable_prodMk_right
      exact (h3 measurableSet_Icc).inter Metric.isOpen_ball.measurableSet
    rw [hmap, Measure.map_apply hη.measurable hWm]
    have h4 : ∀ᵐ u : ℝ, u ∈ uIoc 0 v → b (η.η u) = 0 := by
      have h5 : ∫ u in uIoc 0 v, b (η.η u) = 0 := by
        rcases le_total 0 v with h | h
        · rw [uIoc_of_le h, ← intervalIntegral.integral_of_le h, hzero]
        · rw [uIoc_of_ge h, ← intervalIntegral.integral_of_le h, intervalIntegral.integral_symm, hzero, neg_zero]
      have h6 := (integral_eq_zero_iff_of_nonneg (μ := volume.restrict (uIoc 0 v)) (f := fun u => b (η.η u))
        (fun u => hb0 _) (hφ.integrableOn_uIoc)).1 h5
      exact (ae_restrict_iff' measurableSet_uIoc).1 h6
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    have h0 : ∀ a : ℝ, ∀ᵐ u : ℝ, u ≠ a := fun a =>
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton a)
    filter_upwards [h4, hthr, h0 0, h0 v] with u hu hu' hu0 huv hmemW
    obtain ⟨hI, hball⟩ := hmemW
    rw [h2, hu', hSv] at hI
    have hI' : u ∈ uIcc 0 v := by
      have h7 := (iso_uIcc e he0 (e.symm u) (e.symm v)).2 hI
      rwa [e.apply_symm_apply, e.apply_symm_apply] at h7
    have h8 : u ∈ uIoc 0 v := by
      rcases le_total 0 v with h | h
      · rw [uIcc_of_le h] at hI'
        rw [uIoc_of_le h]
        exact ⟨lt_of_le_of_ne hI'.1 hu0.symm, hI'.2⟩
      · rw [uIcc_of_ge h] at hI'
        rw [uIoc_of_ge h]
        exact ⟨lt_of_le_of_ne hI'.1 huv.symm, hI'.2⟩
    have h11 := hbone (η.η u) (Metric.mem_ball.1 hball)
    rw [hu h8] at h11
    exact one_ne_zero h11.symm
  -- conclusion
  filter_upwards [hgood, ae_all_iff.2 havoid] with p hp hav s hs hmem
  obtain ⟨η, e, hη, hmt, he0, he, hmap, hcs, hthr⟩ := hline p hp
  obtain ⟨b0, hb0⟩ : ∃ b : PlaneTest, ∀ z, 0 ≤ b z := ⟨0, fun _ => le_rfl⟩
  obtain ⟨-, v, hv, hSv⟩ := hshift p hp 0 b0 hb0 η e hη hmt he0 hcs 0 le_rfl
  have hvt : v = t := by
    simpa [mul_zero, Real.exp_zero, intervalIntegral.integral_const] using hv
  have hes : e.symm t = s := by rw [← hs, ← he, e.symm_apply_apply]
  rw [Tb_zero, hvt, hes] at hSv
  have hG : p.2 ∈ Gd := ⟨hp.atArea.1, hp.atArea.2.1⟩
  have hmass : planeArea γ p.1 {z | thr (z, p.2) ∈ uIcc 0 s} ≠ 0 := by
    have hm : MeasurableSet {z : ℂ | thr (z, p.2) ∈ uIcc 0 s} :=
      (meas_thr.comp measurable_prodMk_right) measurableSet_Icc
    have h1 : (η.η ⁻¹' {z | thr (z, p.2) ∈ uIcc 0 s} : Set ℝ) =ᵐ[volume] uIcc 0 t := by
      refine eventuallyEq_set.2 (hthr.mono fun u hu => ?_)
      show thr (η.η u, p.2) ∈ uIcc 0 s ↔ u ∈ uIcc 0 t
      rw [hu, ← iso_uIcc e he0, e.apply_symm_apply, he, hs]
    rw [hmap, Measure.map_apply hη.measurable hm, measure_congr h1, Real.volume_interval, sub_zero]
    exact (ENNReal.ofReal_pos.2 (abs_pos.2 ht)).ne'
  obtain ⟨n, hn⟩ : ∃ n, planeArea γ p.1 (W n p) ≠ 0 := by
    by_contra h
    push Not at h
    refine hmass (measure_mono_null (t := {0} ∪ Metric.sphere 0 1 ∪ ⋃ n, W n p) (fun z hz => ?_) ?_)
    · by_cases h0 : z = 0
      · exact Or.inl (Or.inl h0)
      by_cases h1 : ‖z‖ = 1
      · exact Or.inl (Or.inr (mem_sphere_zero_iff_norm.2 h1))
      obtain ⟨n, -, hn⟩ := cover h0 h1
      refine Or.inr (mem_iUnion.2 ⟨n, ?_, Metric.mem_ball.2 hn⟩)
      rw [hSv]
      exact hz
    · exact measure_union_null (measure_union_null (hp.area.noAtom 0) hp.circle) (measure_iUnion_null h)
  refine hav n ⟨?_, hn⟩
  rw [hSv, rr_eq hG]
  exact hmem

end MoT.Pf.S19_N7rev

namespace MoT.Pf.S19_N7o

/-- **17.N17.2 (b) at a fixed quantum time.** The walks of the reversed curve at the time `-t` are the walks of the curve at
the time `t`, the colours exchanged. -/
theorem n19_7_rev (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (t : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ i : Side, walk (γ ^ 2) (retime η fun s => -s) (-t) i = walk (γ ^ 2) η t i.opp := by
  have := hC.prob
  have hcurve : IsProbabilityMeasure (curveLaw γ) := MoT.Pf.S17_N17_3b.curve_prob hγ
  have hfield : IsProbabilityMeasure (coneField γ (4 - γ ^ 2)) := by
    rw [← hC.field.2]
    exact (Measure.isProbabilityMeasure_map_iff hC.field.1).2 inferInstance
  set N : Set Contour := toMeasurable (curveLaw γ)
    {a | rootWalks (γ ^ 2) (retime a fun s => -s) ≠ ((rootWalks (γ ^ 2) a).2, (rootWalks (γ ^ 2) a).1)} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : curveLaw γ N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 (MoT.Pf.S17_N17_2b.walks_reverse γ hγ)
  have hbad : ∀ a ∉ N, rootWalks (γ ^ 2) (retime a fun s => -s) =
      ((rootWalks (γ ^ 2) a).2, (rootWalks (γ ^ 2) a).1) := fun a ha => by
    by_contra h
    exact ha (subset_toMeasurable _ _ h)
  have hmain : ∀ᵐ x ∂P, ∀ s, clock (planeArea γ (h x)) (ξ x) s = t → reroot (ξ x) s ∉ N := by
    by_cases ht : t = 0
    · have h1 : ∀ᵐ x ∂P, ξ x ∉ N := by
        refine ae_of_ae_map (p := fun a => a ∉ N) hC.curve.1 ?_
        rw [hC.curve.2]
        exact measure_eq_zero_iff_ae_notMem.1 hN0
      filter_upwards [h1, MoT.Pf.S17_N17_3.ae_coupled hγ hC] with x hx hg s hs
      obtain ⟨harea, hat, hcen, hfacts, -⟩ := hg
      have hs0 : s = 0 := by
        refine (MoT.Pf.S17_N17_3a.clock_strictMono harea hat hfacts).injective ?_
        rw [hs, ht, MoT.Pf.S17_N17_3a.clock_zero harea]
      have h0 : (ξ x).η 0 = 0 := by
        have hmem : (ξ x).through 0 ∈ (ξ x).η ⁻¹' {0} :=
          (isClosed_singleton.preimage hat.1.1).csInf_mem (hat.2.1 0) (by
            have hev : ∀ᶠ u in atBot, (ξ x).η u ∈ ({0} : Set ℂ)ᶜ :=
              (IGBlueprint.Lib.N32_2Fin.pole_iff.1 hat.1.2.1) isCompact_singleton.compl_mem_cocompact
            obtain ⟨a, ha⟩ := hev.exists_forall_of_atBot
            exact ⟨a, fun u hu => le_of_not_ge fun hua => ha u hua hu⟩)
        rw [show (ξ x).through 0 = 0 from hcen] at hmem
        exact hmem
      rw [hs0, reroot_zero h0]
      exact hx
    · have hm := MoT.Pf.S19_N7rev.main hγ hNm hN0 ht
      have hXm : AEMeasurable (fun x => (h x, ξ x)) P := hC.field.1.prodMk hC.curve.1
      have hlaw : P.map (fun x => (h x, ξ x)) = (coneField γ (4 - γ ^ 2)).prod (curveLaw γ) := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map hC.field.1 hC.curve.1).1 hC.indep, hC.field.2, hC.curve.2]
      rw [← hlaw] at hm
      exact ae_of_ae_map hXm hm
  filter_upwards [hmain, MoT.Pf.S17_N17_3.ae_coupled hγ hC] with x hx hg
  obtain ⟨harea, hat, hcen, hfacts, hmark⟩ := hg
  intro η i
  obtain ⟨-, -, -, -, -, ⟨e, he, -, hce⟩, -⟩ :=
    MoT.Pf.S17_N17_3a.clock_main hat hfacts hmark hcen harea
  have hη : η = retime (ξ x) e.symm := by
    show η = retime (ξ x) e.symm
    conv_rhs => rw [hce]
    show (⟨η.η⟩ : Contour) = ⟨(η.η ∘ e) ∘ e.symm⟩
    congr 1
    funext u
    simp
  set s := e.symm t with hs
  have hclk : clock (planeArea γ (h x)) (ξ x) s = t := by rw [← he, hs, e.apply_symm_apply]
  set a := reroot (ξ x) s with ha
  have haN : a ∉ N := hx s hclk
  have haT : a.areaTime := areaTime_reroot hat.2.2 s
  obtain ⟨τ, hτ0, hτ⟩ := reroot_retime (ξ x) e.symm t
  rw [← hη, ← hs, ← ha] at hτ
  set b := retime a fun s => -s with hb
  have hbT : b.areaTime := by
    intro u v huv
    have e1 : b.interval u v = a.interval (-v) (-u) := by
      show (a.η ∘ fun s => -s) '' Icc u v = a.η '' Icc (-v) (-u)
      rw [image_comp, image_neg_eq_neg, neg_Icc]
    rw [e1, haT _ _ (neg_le_neg huv)]
    congr 1
    ring
  let τ' : ℝ ≃o ℝ :=
    { toFun := fun u => -τ (-u)
      invFun := fun u => -τ.symm (-u)
      left_inv := fun u => by simp
      right_inv := fun u => by simp
      map_rel_iff' := by
        intro u v
        show -τ (-u) ≤ -τ (-v) ↔ u ≤ v
        rw [neg_le_neg_iff, τ.le_iff_le, neg_le_neg_iff] }
  have h1 : clocked volume (reroot η t) = a := by
    rw [hτ]
    exact clocked_unique ((measureTime_volume a).2 haT) τ hτ0 rfl
  have h2 : reroot (retime η fun s => -s) (-t) = retime b τ' := by
    have e1 : reroot (retime η fun s => -s) (-t) = retime (reroot η t) fun s => -s := by
      unfold reroot retime
      congr 1
      funext u
      simp only [Function.comp_apply, neg_add, neg_neg]
    rw [e1, hτ]
    show (⟨(a.η ∘ τ) ∘ fun s => -s⟩ : Contour) = ⟨(a.η ∘ fun s => -s) ∘ τ'⟩
    congr 1
    funext u
    show a.η (τ (-u)) = a.η (- -τ (-u))
    rw [neg_neg]
  have h3 : clocked volume (reroot (retime η fun s => -s) (-t)) = b := by
    rw [h2]
    refine clocked_unique ((measureTime_volume b).2 hbT) τ' ?_ rfl
    show -τ (-0) = 0
    rw [neg_zero, hτ0, neg_zero]
  have h4 : (retime η fun s => -s).η (-t) = η.η t := by
    show η.η (- -t) = η.η t
    rw [neg_neg]
  unfold walk
  rw [h1, h3, h4, hbad a haN]
  cases i <;> rfl

end MoT.Pf.S19_N7o
