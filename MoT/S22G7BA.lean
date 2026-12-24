import MoT.Sk22Def
import MoT.Pf.S22_G2a

/-!
# 22.G7b, part A: the deterministic step

At a time `T ≤ c²` the two gaps have sum `c` and are at least `L`; the driver restarted at `T` stays in `[-M, M]`, `M < L`, up to a time after `N`,
and its hull at `N` contains the disk `D(i, 1/2)`. Then `±x` are alive at `T + N`, and the hull at `T + N` contains a disk of radius
`rad c` with centre in the compact set `ctr c` (`fills`). Only the Loewner equation is used: along `[0,T]` the points near the preimage of `i` have
imaginary part at least `1/2`, so the map at time `T` expands distances at most by `exp (4 T)` (`near_image`). This replaces the
exterior maps, Koebe's theorem and the normal families of the text.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open QuantumZipper QuantumZipper.RS InteractingSLE
open scoped NNReal ENNReal

namespace MoT.S22G7B

variable {W : ℝ → ℝ}

/-- The radius of the filled disk. -/
def rad (c : ℝ) : ℝ := Real.exp (-(4 * c ^ 2)) / 4

/-- The compact set of centres. -/
def ctr (c : ℝ) : Set ℂ := {z | 1 ≤ z.im} ∩ Metric.closedBall 0 (1 + c + 2 * c ^ 2)

theorem rad_pos (c : ℝ) : 0 < rad c := by unfold rad; positivity

theorem rad_le (c : ℝ) : rad c ≤ 1 / 4 := by
  unfold rad
  have : Real.exp (-(4 * c ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg c])
  linarith

theorem isCompact_ctr (c : ℝ) : IsCompact (ctr c) :=
  (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_im)

theorem ctr_ball {c : ℝ} {z : ℂ} (hz : z ∈ ctr c) : Metric.closedBall z (rad c) ⊆ H := by
  intro w hw
  rw [Metric.mem_closedBall, Complex.dist_eq] at hw
  have h1 := (abs_le.1 ((Complex.abs_im_le_norm (w - z)).trans hw)).1
  rw [Complex.sub_im] at h1
  have h2 : 1 ≤ z.im := hz.1
  have := rad_le c
  show 0 < w.im
  linarith

/-- The value of the flow stays above its value at the end. -/
theorem im_ge (hW : Continuous W) {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : z ∈ H \ fwdHull W T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (fwdMap W T z).im ≤ (fwdMap W t z).im := by
  obtain ⟨u, hu⟩ := exists_isForwardSol_of_not_mem_fwdHull hT hz.1 hz.2
  rw [fwdMap_eq hW hz.1 hu ht, fwdMap_eq hW hz.1 hu ⟨hT, le_rfl⟩]
  exact (im_isForwardSol_le hW hz.1 hu).1 ht ⟨hT, le_rfl⟩ ht.2

/-- **Points near the preimage of a point of imaginary part one** are swallowed or land near it. -/
theorem near_image (hW : Continuous W) {T c : ℝ} (hT : 0 ≤ T) (hTc : T ≤ c ^ 2) {z w : ℂ} (hz : z ∈ H \ fwdHull W T)
    (h1 : 1 ≤ (fwdMap W T z).im) (hw : w ∈ H \ fwdHull W T) (hwz : ‖w - z‖ ≤ rad c) : ‖fwdMap W T w - fwdMap W T z‖ ≤ 1 / 2 := by
  set φ : ℝ → ℝ := fun t => ‖fwdMap W t w - fwdMap W t z‖ with hφ
  have hcw := FwdHolo.continuousOn_fwdMap_time hW hT hw
  have hcz := FwdHolo.continuousOn_fwdMap_time hW hT hz
  have hc : ContinuousOn φ (Icc 0 T) := (hcw.sub hcz).norm
  -- as long as the distance is at most `1/2` it is at most `1/4`
  have step : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, φ s ≤ 1 / 2) → φ t ≤ 1 / 4 := by
    intro t ht hs
    have e := FwdHolo.fwdMap_sub_eq hW hT hz hw ht
    have hb : ‖-∫ s in (0 : ℝ)..t, 2 / (fwdMap W s w * fwdMap W s z)‖ ≤ 4 * c ^ 2 := by
      rw [norm_neg]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4) fun s hs' => ?_).trans ?_
      · rw [uIoc_of_le ht.1] at hs'
        have hsT : s ∈ Icc 0 T := ⟨hs'.1.le, hs'.2.trans ht.2⟩
        have a1 : 1 ≤ (fwdMap W s z).im := h1.trans (im_ge hW hT hz hsT)
        have a2 : 1 / 2 ≤ (fwdMap W s w).im := by
          have := (abs_le.1 ((Complex.abs_im_le_norm _).trans (hs s ⟨hs'.1.le, hs'.2⟩))).1
          rw [Complex.sub_im] at this; linarith
        have b1 : 1 ≤ ‖fwdMap W s z‖ := a1.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
        have b2 : 1 / 2 ≤ ‖fwdMap W s w‖ := a2.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
        rw [norm_div, norm_mul, Complex.norm_ofNat, div_le_iff₀ (by positivity)]
        nlinarith
      · rw [sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
    show ‖fwdMap W t w - fwdMap W t z‖ ≤ 1 / 4
    rw [e, norm_mul, Complex.norm_exp]
    have hre := (Complex.re_le_norm _).trans hb
    calc ‖w - z‖ * Real.exp _ ≤ rad c * Real.exp (4 * c ^ 2) :=
          mul_le_mul hwz (Real.exp_le_exp.2 hre) (Real.exp_pos _).le (rad_pos c).le
      _ = 1 / 4 := by
          unfold rad
          rw [div_mul_eq_mul_div, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have key : Icc 0 T ⊆ {t | ∀ s ∈ Icc 0 t, φ s ≤ 1 / 2} := by
    have h00 : φ 0 ≤ 1 / 4 := by
      have e := FwdHolo.fwdMap_sub_eq hW hT hz hw (t := 0) ⟨le_rfl, hT⟩
      show ‖fwdMap W 0 w - fwdMap W 0 z‖ ≤ 1 / 4
      rw [e, intervalIntegral.integral_same, neg_zero, Complex.exp_zero, mul_one]
      exact hwz.trans (rad_le c)
    intro t ht
    by_contra hcon
    simp only [mem_ofPred_eq, not_forall, not_le] at hcon
    obtain ⟨s, hs, hgt⟩ := hcon
    have hsT : s ≤ T := hs.2.trans ht.2
    set A : Set ℝ := Icc 0 s ∩ φ ⁻¹' Ici (1 / 2) with hA
    have hcs : ContinuousOn φ (Icc 0 s) := hc.mono (Icc_subset_Icc_right hsT)
    have hAc : IsCompact A := isCompact_Icc.of_isClosed_subset (hcs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    have hAn : A.Nonempty := ⟨s, ⟨hs.1, le_rfl⟩, hgt.le⟩
    obtain ⟨m1, m2⟩ := hAc.sInf_mem hAn
    set r := sInf A with hr
    have hbel : ∀ q ∈ Ico 0 r, φ q < 1 / 2 := fun q hq => by
      by_contra h
      exact absurd (csInf_le hAc.bddBelow (show q ∈ A from ⟨⟨hq.1, hq.2.le.trans m1.2⟩, not_lt.1 h⟩)) (not_le.2 hq.2)
    have hr0 : 0 < r := lt_of_le_of_ne m1.1 fun h => by
      have : (1 : ℝ) / 2 ≤ φ r := m2
      rw [← h] at this; linarith
    have hrle : φ r ≤ 1 / 2 := by
      have hcl : r ∈ closure (Ico 0 r) := by rw [closure_Ico hr0.ne]; exact ⟨hr0.le, le_rfl⟩
      have hcr : ContinuousWithinAt φ (Ico 0 r) r :=
        (hcs r m1).mono fun q hq => ⟨hq.1, hq.2.le.trans m1.2⟩
      exact hcr.closure_le hcl continuousWithinAt_const fun q hq => (hbel q hq).le
    have := step r ⟨m1.1, m1.2.trans hsT⟩ fun q hq => by
      rcases hq.2.eq_or_lt with h | h
      · rw [h]; exact hrle
      · exact (hbel q ⟨hq.1, h⟩).le
    have h2 : (1 : ℝ) / 2 ≤ φ r := m2
    linarith
  exact key ⟨hT, le_rfl⟩ T ⟨hT, le_rfl⟩

/-- The preimage of `i` lies in the compact set `ctr c`. -/
theorem exists_centre (hW : Continuous W) (hW0 : W 0 = 0) {T c : ℝ} (hT : 0 ≤ T) (hTc : T ≤ c ^ 2) (hWT : |W T| ≤ c) :
    ∃ z ∈ ctr c, z ∈ H \ fwdHull W T ∧ fwdMap W T z = Complex.I := by
  have hI : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  have hz : ∃ z ∈ H \ fwdHull W T, fwdMap W T z = Complex.I := by
    refine ⟨fwdMapInv W T Complex.I, fwdMapInv_mem_compl_fwdHull hW hW0 hT hI, ?_⟩
    exact fwdMap_fwdMapInv hW hW0 hT hI
  obtain ⟨z, hz, e⟩ := hz
  obtain ⟨u, hu⟩ := exists_isForwardSol_of_not_mem_fwdHull hT hz.1 hz.2
  have huT : u T = Complex.I := by rw [← fwdMap_eq hW hz.1 hu ⟨hT, le_rfl⟩, e]
  have him : ∀ s ∈ Icc 0 T, 1 ≤ (u s).im := fun s hs => by
    have := (im_isForwardSol_le hW hz.1 hu).1 hs ⟨hT, le_rfl⟩ hs.2
    simpa [huT] using this
  have eq := (hu.2 T ⟨hT, le_rfl⟩).2
  have hint : ‖∫ s in (0 : ℝ)..T, 2 / u s‖ ≤ 2 * c ^ 2 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2) fun s hs => ?_).trans ?_
    · rw [uIoc_of_le hT] at hs
      have h1 : 1 ≤ ‖u s‖ := (him s ⟨hs.1.le, hs.2⟩).trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
      rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by linarith)]; linarith
    · rw [sub_zero, abs_of_nonneg hT]; linarith
  refine ⟨z, ⟨?_, ?_⟩, hz, e⟩
  · have h0 := him 0 ⟨le_rfl, hT⟩
    have := FwdHolo.sol_zero hu hT
    rw [this] at h0
    simpa using h0
  · rw [mem_closedBall_zero_iff]
    have ez : z = Complex.I + W T - ∫ s in (0 : ℝ)..T, 2 / u s := by rw [← huT, eq]; ring
    calc ‖z‖ ≤ ‖Complex.I + (W T : ℂ)‖ + ‖∫ s in (0 : ℝ)..T, 2 / u s‖ := by rw [ez]; exact norm_sub_le _ _
      _ ≤ (1 + c) + 2 * c ^ 2 := add_le_add ((norm_add_le _ _).trans (by
          rw [Complex.norm_I, Complex.norm_real]; exact add_le_add le_rfl hWT)) hint

/-- The restarted driver. -/
def shiftD (W : ℝ → ℝ) (T : ℝ) : ℝ → ℝ := fun r => W (T + r) - W T

/-- **The deterministic step.** -/
theorem fills (hW : Continuous W) (hW0 : W 0 = 0) {x c L M T N : ℝ} (hx : 0 < x) (hT : 0 ≤ T) (hTc : T ≤ c ^ 2) (hN : 0 ≤ N) (hML : M < L)
    (hL : 0 ≤ L) (a1 : ENNReal.ofReal T < swallowTime W (x : ℂ)) (a2 : ENNReal.ofReal T < swallowTime W ((-x : ℝ) : ℂ))
    (g1 : L ≤ (fwdMap W T (x : ℂ)).re) (g2 : (fwdMap W T ((-x : ℝ) : ℂ)).re ≤ -L)
    (g : (fwdMap W T (x : ℂ)).re - (fwdMap W T ((-x : ℝ) : ℂ)).re = c)
    (hM : ∀ r ∈ Icc 0 (N + 1), |shiftD W T r| ≤ M) (hfill : Metric.closedBall Complex.I (1 / 2) ⊆ fwdHull (shiftD W T) N) :
    Sk22.alive W (T + N) x ∧ ∃ z ∈ ctr c, Metric.closedBall z (rad c) ⊆ fwdHull W (T + N) := by
  have hsh : Continuous (shiftD W T) := (hW.comp (continuous_const.add continuous_id)).sub continuous_const
  obtain ⟨T1, hT1, u1, hu1⟩ := Pf.S22_G2a.exists_sol_of_lt_swallow a1
  obtain ⟨T2, hT2, u2, hu2⟩ := Pf.S22_G2a.exists_sol_of_lt_swallow a2
  have v1 := QuantumZipper.isForwardSol_restrict hu1 hT hT1.le
  have v2 := QuantumZipper.isForwardSol_restrict hu2 hT hT2.le
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have e1 := InteractingSLE.fwdMap_eq_of_isForwardSol hW v1 hTT
  have e2 := InteractingSLE.fwdMap_eq_of_isForwardSol hW v2 hTT
  have r1 : u1 T = (((u1 T).re : ℝ) : ℂ) := by rw [← e1]; exact fwdMap_eq_ofReal_re hW v1 hTT
  have r2 : u2 T = (((u2 T).re : ℝ) : ℂ) := by rw [← e2]; exact fwdMap_eq_ofReal_re hW v2 hTT
  rw [e1] at g1 g
  rw [e2] at g2 g
  have hm : 0 < L - M := by linarith
  have hN1 : (0 : ℝ) ≤ N + 1 := by linarith
  -- the driver at time `T`
  obtain ⟨m1, hm1, hm1'⟩ := exists_pos_le_re_of_isForwardSol hW hW0 hx hT v1
  have w1 := (LP.LP3.re_le_of_isForwardSol hW hW0 hm1 v1 hm1' T hTT).1
  have v2' : IsForwardSol (fun t => -W t) (x : ℂ) T (fun t => -u2 t) := by
    have := Pf.S22_G2a.isForwardSol_neg_real v2
    rwa [neg_neg] at this
  have hW' : Continuous fun t => -W t := hW.neg
  have hW0' : -W 0 = 0 := by rw [hW0, neg_zero]
  obtain ⟨m2, hm2, hm2'⟩ := exists_pos_le_re_of_isForwardSol hW' hW0' hx hT v2'
  have w2 := (LP.LP3.re_le_of_isForwardSol hW' hW0' hm2 v2' hm2' T hTT).1
  rw [Complex.neg_re] at w2
  have hWT : |W T| ≤ c := abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨v, hv, -⟩ := LP.LP3.exists_isForwardSol_of_forall_add_le hsh hN1 hm (x := (u1 T).re) fun t ht => by
      have := (abs_le.1 (hM t ht)).2; linarith
    rw [← r1] at hv
    exact Pf.S22_G2a.ofReal_lt_swallowTime' (by linarith) (by linarith) (QuantumZipper.isForwardSol_glue hT hN1 v1 hv)
  · obtain ⟨v, hv, -⟩ := LP.LP3.exists_isForwardSol_of_forall_add_le hsh.neg hN1 hm (x := -(u2 T).re) fun t ht => by
      have := (abs_le.1 (hM t ht)).1
      show -shiftD W T t + (L - M) ≤ _
      linarith
    have hv' := Pf.S22_G2a.isForwardSol_neg_real hv
    have en : (fun t => -(-shiftD W T) t) = shiftD W T := by funext t; simp
    rw [en, neg_neg, ← r2] at hv'
    exact Pf.S22_G2a.ofReal_lt_swallowTime' (by linarith) (by linarith) (QuantumZipper.isForwardSol_glue hT hN1 v2 hv')
  · obtain ⟨z, hzc, hz, hzI⟩ := exists_centre hW hW0 hT hTc hWT
    refine ⟨z, hzc, fun w hw => ?_⟩
    have hwH : w ∈ H := ctr_ball hzc hw
    by_cases hwT : w ∈ fwdHull W T
    · exact QuantumZipper.fwdHull_mono.1 (by linarith) hwT
    have hn := near_image hW hT hTc hz (by rw [hzI]; simp) ⟨hwH, hwT⟩ (by rwa [← Complex.dist_eq])
    rw [hzI, ← Complex.dist_eq] at hn
    have : w ∈ fwdHull W (T + N) \ fwdHull W T := by
      rw [fwdHull_add_diff hW hT hN]
      exact ⟨⟨hwH, hwT⟩, hfill hn⟩
    exact this.1

end MoT.S22G7B
