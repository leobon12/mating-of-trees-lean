import MoT.Num.N11_7Prob
import MoT.Num.N11_7Geom
import InteractingSLE.Foundations.Loewner.YuanCorollary13
import InteractingSLE.Spec.Supplement.GW2BmTip
import InteractingSLE.Spec.Sec5.CrossRestartKernelSlitBase
import InteractingSLE.Spec.Sec7.A136BdryCont
import InteractingSLE.Spec.Sec7.R5LfCur
import InteractingSLE.Spec.RealContact.TermEntryChart

/-!
# The curve does not come back to the origin

A simple Loewner curve whose force points behave well after time one, and are small at small times, stays away from
the origin after time one. The point is that the real points which the inverse map at time one sends near the origin
are all near one of the two force points. This is seen by splitting that map at a small time.
-/

set_option autoImplicit false

open Set Filter Topology Metric InteractingSLE QuantumZipper
open QuantumZipper.RS (shiftDrive)
open scoped NNReal ENNReal

noncomputable section

namespace MoT.Num.N11_7

variable {U : ℝ → ℝ} {η : ℝ → ℂ}

/-- A later point of a simple curve which goes to infinity is not in the filled earlier curve. -/
theorem notMem_fillH_image (hc : ContinuousOn η (Ici 0)) (hinj : InjOn η (Ici 0))
    (hH : ∀ s, 0 < s → η s ∈ H) (hinf : Tendsto (fun s => ‖η s‖) atTop atTop) {T s : ℝ} (hT : 0 ≤ T)
    (hs : T < s) : η s ∉ fillH (η '' Icc 0 T) := by
  have hs0 : 0 < s := hT.trans_lt hs
  have hA : IsCompact (η '' Icc 0 T) := isCompact_Icc.image_of_continuousOn (hc.mono Icc_subset_Ici_self)
  have hfar : ∀ r, s ≤ r → η r ∉ η '' Icc 0 T := by
    rintro r hr ⟨q, hq, hqr⟩
    have h := hinj hq.1 (show (0 : ℝ) ≤ r from hs0.le.trans hr) hqr
    linarith [hq.2]
  rintro ⟨-, hcl | hbd⟩
  · rw [hA.isClosed.closure_eq] at hcl
    exact hfar s le_rfl hcl
  · rw [hA.isClosed.closure_eq] at hbd
    have hsub : η '' Ici s ⊆ H \ η '' Icc 0 T := by
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨hH r (hs0.trans_le hr), hfar r hr⟩
    have h1 : η '' Ici s ⊆ connectedComponentIn (H \ η '' Icc 0 T) (η s) :=
      (isPreconnected_Ici.image η (hc.mono (Ici_subset_Ici.2 hs0.le))).subset_connectedComponentIn
        (mem_image_of_mem _ self_mem_Ici) hsub
    obtain ⟨C, hC⟩ := (hbd.subset h1).exists_norm_le
    obtain ⟨r, hr1, hr2⟩ := ((hinf.eventually_gt_atTop C).and (eventually_ge_atTop s)).exists
    exact absurd (hC _ (mem_image_of_mem _ hr2)) (not_le.2 hr1)

/-- A point of the filled curve which is a limit of points outside it lies on the curve. -/
theorem mem_of_mem_fillH_of_mem_closure {A : Set ℂ} (hA : IsClosed A) {q : ℂ} (hq : q ∈ fillH A)
    (hcl : q ∈ closure (H \ fillH A)) : q ∈ A := by
  by_contra hqA
  obtain ⟨hqH, h | hbd⟩ := hq
  · rw [hA.closure_eq] at h
    exact hqA h
  rw [hA.closure_eq] at hbd
  have hHo : IsOpen (H \ A) := isOpen_H.sdiff hA
  set Ω := connectedComponentIn (H \ A) q with hΩ
  have hΩo : IsOpen Ω := hHo.connectedComponentIn
  have hqΩ : q ∈ Ω := mem_connectedComponentIn ⟨hqH, hqA⟩
  have hsub : Ω ⊆ fillH A := fun z hz => by
    have hzA := connectedComponentIn_subset _ _ hz
    refine ⟨hzA.1, Or.inr ?_⟩
    rw [hA.closure_eq, ← connectedComponentIn_eq hz]
    exact hbd
  obtain ⟨w, hwΩ, hw⟩ := mem_closure_iff.1 hcl Ω hΩo hqΩ
  exact hw.2 (hsub hwΩ)

/-- A real solution stays at least as near to another one on the same side as it started. -/
theorem abs_sub_le_of_same_side {T : ℝ} (hT : 0 ≤ T) {Z Y W : ℝ → ℝ}
    (hZ : ∀ s ∈ Icc 0 T, HasDerivWithinAt Z (2 / (Z s - W s)) (Icc 0 T) s)
    (hY : ∀ s ∈ Icc 0 T, HasDerivWithinAt Y (2 / (Y s - W s)) (Icc 0 T) s)
    (hsame : ∀ s ∈ Icc 0 T, 0 < (Z s - W s) * (Y s - W s)) : |Z T - Y T| ≤ |Z 0 - Y 0| := by
  set D : ℝ → ℝ := fun s => (Z s - Y s) ^ 2 with hD
  have hder : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt D (-(4 * (Z s - Y s) ^ 2 / ((Z s - W s) * (Y s - W s)))) (Icc 0 T) s := by
    intro s hs
    have h := ((hZ s hs).sub (hY s hs)).pow 2
    refine h.congr_deriv ?_
    have h1 : Z s - W s ≠ 0 := left_ne_zero_of_mul (hsame s hs).ne'
    have h2 : Y s - W s ≠ 0 := right_ne_zero_of_mul (hsame s hs).ne'
    simp only [Pi.sub_apply, Nat.cast_ofNat]
    field_simp
    ring
  have hanti : AntitoneOn D (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun s hs => (hder s hs).continuousWithinAt)
      (fun s hs => (hder s (interior_subset hs)).mono interior_subset) fun s hs => ?_
    have h := hsame s (interior_subset hs)
    exact neg_nonpos.2 (div_nonneg (by positivity) h.le)
  have h := hanti (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
  exact abs_le_abs_of_sq h
where
  abs_le_abs_of_sq {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) : |a| ≤ |b| := sq_le_sq.1 h

/-- A real point which survives the flow of the driver restarted at `τ` ends up as near to a force point as it was
at time `τ`. -/
theorem dist_force_of_alive (hU : Continuous U) {σ : ℝ} (hσ : σ ^ 2 = 1) {F : ℝ → ℝ} (hF : Force σ U F)
    {τ T a : ℝ} (hτ : 0 < τ) (hT : 0 ≤ T) (ha : σ * a < 0) {u : ℝ → ℂ}
    (hu : IsForwardSol (shiftDrive U τ) (a : ℂ) T u) :
    |(fwdMap (shiftDrive U τ) T a).re - (F (τ + T) - U (τ + T))| ≤ |a - (F τ - U τ)| := by
  set V := shiftDrive U τ with hVdef
  have hV : Continuous V := QuantumZipper.RS.continuous_shiftDrive hU τ
  have hV0 : V 0 = 0 := by simp [hVdef, shiftDrive]
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hres : ∀ s ∈ Icc 0 T, IsForwardSol V (a : ℂ) s u := fun s hs =>
    ⟨hu.1.mono (Icc_subset_Icc_right hs.2), fun r hr => hu.2 r ⟨hr.1, hr.2.trans hs.2⟩⟩
  have hval : ∀ s ∈ Icc 0 T, (u s).im = 0 ∧ ((u s).re < 0 ↔ a < 0) ∧ (u s).re ≠ 0 := by
    intro s hs
    have h := Sec7.R5Lift.fwdMap_real_side hV hV0 hs.1 ha0 (hres s hs)
    rw [InteractingSLE.fwdMap_eq_of_isForwardSol hV (hres s hs) ⟨hs.1, le_rfl⟩] at h
    refine ⟨h.1, h.2, fun h0 => ?_⟩
    exact (hu.2 s hs).1 (Complex.ext (by simpa using h0) (by simpa using h.1))
  have hureal : ∀ s ∈ Icc 0 T, u s = ((u s).re : ℂ) := fun s hs =>
    Complex.ext (by simp) (by simpa using (hval s hs).1)
  set r : ℝ → ℝ := fun s => (u s).re with hr
  have hrc : ContinuousOn r (Icc 0 T) := Complex.continuous_re.comp_continuousOn hu.1
  have hr0 : ∀ s ∈ Icc 0 T, r s ≠ 0 := fun s hs => (hval s hs).2.2
  set Z : ℝ → ℝ := fun s => r s + V s with hZdef
  have hgc : ContinuousOn (fun s => 2 / r s) (Icc 0 T) := continuousOn_const.div hrc hr0
  have hZeq : ∀ s ∈ Icc 0 T, Z s = a + ∫ q in (0 : ℝ)..s, 2 / r q := by
    intro s hs
    have h := (hu.2 s hs).2
    have h1 : ∫ q in (0 : ℝ)..s, 2 / u q = ((∫ q in (0 : ℝ)..s, 2 / r q : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun q hq => ?_
      rw [uIcc_of_le hs.1] at hq
      have hq' : q ∈ Icc 0 T := ⟨hq.1, hq.2.trans hs.2⟩
      show 2 / u q = ((2 / r q : ℝ) : ℂ)
      rw [hureal q hq']
      push_cast [hr]
      rfl
    rw [h1] at h
    have h2 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at h2
    simp only [hZdef, hr] at h2 ⊢
    linarith
  have hZd : ∀ s ∈ Icc 0 T, HasDerivWithinAt Z (2 / (Z s - V s)) (Icc 0 T) s := by
    intro s hs
    have e : Z s - V s = r s := by simp [hZdef]
    rw [e]
    have hint : IntervalIntegrable (fun q => 2 / r q) MeasureTheory.volume 0 s := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hs.1]
      exact hgc.mono (Icc_subset_Icc_right hs.2)
    haveI : Fact (s ∈ Icc 0 T) := ⟨hs⟩
    have h := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 T) (t := Icc 0 T) hint
      (hgc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (hgc s hs)
    exact (h.const_add a).congr_of_mem hZeq hs
  set Y : ℝ → ℝ := fun s => F (τ + s) - U τ with hY
  have hYV : ∀ s, Y s - V s = F (τ + s) - U (τ + s) := fun s => by
    simp only [hY, hVdef, shiftDrive]; ring
  have hYd : ∀ s ∈ Icc 0 T, HasDerivWithinAt Y (2 / (Y s - V s)) (Icc 0 T) s := by
    intro s hs
    rw [hYV]
    exact (((hF.deriv (τ + s) (by linarith [hs.1])).comp_const_add τ s).sub_const (U τ)).hasDerivWithinAt
  have hsame : ∀ s ∈ Icc 0 T, 0 < (Z s - V s) * (Y s - V s) := by
    intro s hs
    rw [hYV, show Z s - V s = r s by simp [hZdef]]
    have h1 := hF.pos (τ + s) (by linarith [hs.1])
    have h2 : σ * r s < 0 := by
      have h3 := (hval s hs).2.1
      have h4 := hr0 s hs
      have h5 : σ = 1 ∨ σ = -1 := by
        have : (σ - 1) * (σ + 1) = 0 := by linear_combination hσ
        rcases mul_eq_zero.1 this with h | h
        · left; linarith
        · right; linarith
      rcases h5 with rfl | rfl
      · rw [one_mul] at ha ⊢
        exact h3.2 ha
      · have ha' : 0 < a := by linarith
        have : ¬ r s < 0 := fun h => absurd (h3.1 h) (not_lt.2 ha'.le)
        have := lt_of_le_of_ne (not_lt.1 this) h4.symm
        linarith
    have h6 := mul_neg_of_neg_of_pos h2 h1
    have h7 : σ * r s * (σ * (U (τ + s) - F (τ + s))) = -(r s * (F (τ + s) - U (τ + s))) := by
      linear_combination (r s * (U (τ + s) - F (τ + s))) * hσ
    linarith
  have h := abs_sub_le_of_same_side hT hZd hYd hsame
  have e0 : Z 0 = a := by rw [hZeq 0 (left_mem_Icc.2 hT), intervalIntegral.integral_same, add_zero]
  have e1 : Z T - Y T = (fwdMap V T a).re - (F (τ + T) - U (τ + T)) := by
    rw [InteractingSLE.fwdMap_eq_of_isForwardSol hV hu ⟨hT, le_rfl⟩]
    simp only [hZdef, hY, hVdef, shiftDrive, hr]; ring
  have e2 : Z 0 - Y 0 = a - (F τ - U τ) := by
    rw [e0]; simp only [hY, add_zero]
  rwa [e1, e2] at h

/-- **The real points which the inverse map at time one sends near the origin are near a force point.** -/
theorem boundary_near (hU : Continuous U) (hU0 : U 0 = 0) (hη : IsLoewnerTrace U η) (hinj : InjOn η (Ici 0))
    (hH : ∀ s, 0 < s → η s ∈ H) (hinf : Tendsto (fun s => ‖η s‖) atTop atTop)
    {v p : ℝ → ℝ} (hv : Force 1 U v) (hp : Force (-1) U p) {τ d ρ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    (hsmall : ∀ t ∈ Icc 0 τ, |U t| ≤ d ∧ |v t| ≤ d ∧ |p t| ≤ d) (hfar : ∀ s ∈ Icc τ 1, ρ < ‖η s‖)
    {x : ℝ} (hx : ‖extendFrom H (fwdMapInv U 1) x‖ ≤ ρ) :
    |x - (v 1 - U 1)| ≤ ρ + 26 * d + 8 * √τ ∨ |x - (p 1 - U 1)| ≤ ρ + 26 * d + 8 * √τ := by
  have hτ0 := hτ.le
  have h1τ : (0 : ℝ) ≤ 1 - τ := by linarith
  have hd0 : 0 ≤ d := (abs_nonneg _).trans (hsmall 0 ⟨le_rfl, hτ0⟩).1
  set V := shiftDrive U τ with hVdef
  have hV : Continuous V := QuantumZipper.RS.continuous_shiftDrive hU τ
  have hV0 : V 0 = 0 := by simp [hVdef, shiftDrive]
  obtain ⟨htr, hlift⟩ := hη.isLoewnerTrace_shift_and_extendFrom hU hU0 hτ0
  set ζ := loewnerTip V with hζ
  set G := extendFrom H (fwdMapInv U τ) with hG
  set q := extendFrom H (fwdMapInv U 1) x with hq
  have hxbar : (x : ℂ) ∈ Hbar := mem_Hbar_of_im_eq_zero (Complex.ofReal_im x)
  have hxne : (𝓝[H] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_H]; exact hxbar)
  obtain ⟨y, hy, hGy, hlim⟩ := hη.exists_tendsto_shift hU hU0 hτ0 h1τ hxbar
  rw [show τ + (1 - τ) = 1 by ring] at hGy
  rw [← hG, ← hq] at hGy
  -- the boundary extension at time `τ`
  obtain ⟨Fτ, hFτeq, hFτc, hFτb⟩ := hη.exists_extension hU hU0 hτ0
  have hGF : ∀ z ∈ Hbar, G z = Fτ z := fun z hz => by
    refine extendFrom_eq (by rw [closure_H]; exact hz) ?_
    exact ((hFτc z hz).mono QuantumZipper.H_subset_Hbar).tendsto.congr' (eventuallyEq_nhdsWithin_of_eqOn hFτeq)
  have hGreal : ∀ z : ℂ, z.im = 0 → G z ∉ H \ fwdHull U τ := fun z hz => by
    rw [hGF z (mem_Hbar_of_im_eq_zero hz)]; exact hFτb z hz
  have hfill : ∀ t, 0 ≤ t → fwdHull U t = fillH (η '' Icc 0 t) := fun t ht => hη.2.2 t ht
  have hcpt : ∀ t : ℝ, IsClosed (η '' Icc 0 t) := fun t => (hη.isCompact_image t).isClosed
  have hlater : ∀ t s, 0 ≤ t → t < s → η s ∈ H \ fwdHull U t := fun t s ht hs => by
    refine ⟨hH s (ht.trans_lt hs), ?_⟩
    rw [hfill t ht]
    exact notMem_fillH_image hη.2.1 hinj hH hinf ht hs
  -- `y` is real
  have hyim : y.im = 0 := by
    by_contra h
    have hyH : y ∈ H := lt_of_le_of_ne (show 0 ≤ y.im from hy) (Ne.symm h)
    have hqτ : q ∈ H \ fwdHull U τ := by
      rw [← hGy, hGF y hy, hFτeq hyH]
      exact (isConformalBijection_fwdMapInv hU hU0 hτ0).2.mapsTo hyH
    have hcl : q ∈ closure (H \ fillH (η '' Icc 0 1)) := by
      have ht := (hη.hasBdryLimits hU hU0 zero_le_one).tendsto hxbar
      refine mem_closure_of_tendsto ht (eventually_nhdsWithin_of_forall fun w hw => ?_)
      rw [← hfill 1 zero_le_one]
      exact (isConformalBijection_fwdMapInv hU hU0 zero_le_one).2.mapsTo hw
    have hq1 : q ∈ fillH (η '' Icc 0 1) := by
      by_contra hn
      obtain ⟨F1, hF1eq, hF1c, hF1b⟩ := hη.exists_extension hU hU0 zero_le_one
      have e : q = F1 x := by
        refine extendFrom_eq (by rw [closure_H]; exact hxbar) ?_
        exact ((hF1c _ hxbar).mono QuantumZipper.H_subset_Hbar).tendsto.congr' (eventuallyEq_nhdsWithin_of_eqOn hF1eq)
      refine hF1b x (Complex.ofReal_im x) ?_
      rw [← e, hfill 1 zero_le_one]
      exact ⟨hqτ.1, hn⟩
    obtain ⟨t, ht, htq⟩ := mem_of_mem_fillH_of_mem_closure (hcpt 1) hq1 hcl
    rcases le_or_gt τ t with h | h
    · have := hfar t ⟨h, ht.2⟩
      rw [htq] at this
      exact absurd hx (not_le.2 this)
    · refine hqτ.2 ?_
      rw [hfill τ hτ0]
      refine ⟨hqτ.1, Or.inl (subset_closure ⟨t, ⟨ht.1, h.le⟩, htq⟩)⟩
  set a : ℝ := y.re with ha
  have hya : y = (a : ℂ) := Complex.ext (by simp [ha]) (by simpa using hyim)
  have hGtip : G 0 = η τ := by
    have h := hη.loewnerTip_eq hU hU0 hτ0
    exact h
  have ha0 : a ≠ 0 := by
    intro h
    have hy0 : y = 0 := by rw [hya, h, Complex.ofReal_zero]
    rw [hy0, hGtip] at hGy
    have := hfar τ ⟨le_rfl, hτ1.le⟩
    rw [hGy] at this
    exact absurd hx (not_le.2 this)
  have habs : |a| ≤ ρ + 24 * d + 8 * √τ := by
    have h := Sec7.A136.norm_extendFrom_fwdMapInv_sub_le hU hU0 hτ0 (M := d) (fun r hr => (hsmall r hr).1)
      (hη.hasBdryLimits hU hU0 hτ0) hy
    rw [← hG, hGy] at h
    have h2 : ‖y‖ ≤ ‖q‖ + ‖q - y‖ := by
      have := norm_sub_le q (q - y)
      rwa [sub_sub_cancel] at this
    have h3 : ‖y‖ = |a| := by rw [hya, Complex.norm_real, Real.norm_eq_abs]
    linarith
  -- the trace of the shifted driver misses the real axis away from zero
  have hoff : ∀ s, 0 ≤ s → ∀ r : ℝ, r ≠ 0 → ζ s ≠ (r : ℂ) := by
    intro s hs r hr h
    rcases hs.eq_or_lt with rfl | hs'
    · rw [htr.1] at h
      exact hr (by exact_mod_cast h.symm)
    · have h1 := hlift s hs
      rw [h] at h1
      refine hGreal r (Complex.ofReal_im r) ?_
      rw [h1]
      exact hlater τ (τ + s) hτ0 (by linarith)
  -- `y` survives
  have halive : ∃ u, IsForwardSol V (a : ℂ) (1 - τ) u := by
    rcases lt_or_gt_of_ne ha0 with hneg | hpos
    · have hrtr := Sec5.CrossRestart.isLoewnerTrace_reflect_of_isLoewnerTrace htr
      have hrlt : IsLoewnerTraceLT (-V) 2 (fun t => LP.reflectC (ζ t)) :=
        ⟨hrtr.1, hrtr.2.1.mono fun s hs => hs.1, fun t ht _ => hrtr.2.2 t ht⟩
      obtain ⟨w, hw⟩ := Theorem14.GW2Bh.alive_of_traceLT_off (U := -V) hV.neg (by simp [hV0]) hrlt h1τ
        (by linarith) (y := -a) (neg_pos.2 hneg) (fun s hs r hr h => by
          refine hoff s hs.1 (-r) (by linarith) ?_
          have h2 := congrArg LP.reflectC h
          rw [LP.reflectC_reflectC] at h2
          rw [h2]
          simp [LP.reflectC])
      refine ⟨fun t => -((w t : ℝ) : ℂ), (Complex.continuous_ofReal.comp_continuousOn hw.1).neg,
        fun t ht => ⟨neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (hw.2 t ht).1.ne'), ?_⟩⟩
      have h := (hw.2 t ht).2
      have e : (∫ s in (0 : ℝ)..t, 2 / -((w s : ℝ) : ℂ)) = -((∫ s in (0 : ℝ)..t, 2 / w s : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun s _ => by simp [div_neg]
      rw [e]
      beta_reduce
      conv_lhs => rw [h]
      simp only [Pi.neg_apply]
      push_cast
      ring
    · have hlt : IsLoewnerTraceLT V 2 ζ :=
        ⟨htr.1, htr.2.1.mono fun s hs => hs.1, fun t ht _ => htr.2.2 t ht⟩
      obtain ⟨w, hw⟩ := Theorem14.GW2Bh.alive_of_traceLT_off hV hV0 hlt h1τ (by linarith) hpos
        (fun s hs r hr => hoff s hs.1 r (hpos.trans_le hr).ne')
      refine ⟨fun t => ((w t : ℝ) : ℂ), Complex.continuous_ofReal.comp_continuousOn hw.1,
        fun t ht => ⟨Complex.ofReal_ne_zero.2 (hw.2 t ht).1.ne', ?_⟩⟩
      have h := (hw.2 t ht).2
      have e : (∫ s in (0 : ℝ)..t, 2 / ((w s : ℝ) : ℂ)) = ((∫ s in (0 : ℝ)..t, 2 / w s : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_ofReal]
        exact intervalIntegral.integral_congr fun s _ => by simp
      rw [e]
      beta_reduce
      conv_lhs => rw [h]
      push_cast
      ring
  obtain ⟨u, hu⟩ := halive
  have hxval : fwdMap V (1 - τ) a = (x : ℂ) := by
    have hc := RealContact.Term.continuousAt_fwdMap_of_alive hV h1τ hu
    have h1 : Tendsto (fun w => fwdMap V (1 - τ) (fwdMapInv V (1 - τ) w)) (𝓝[H] (x : ℂ))
        (𝓝 (fwdMap V (1 - τ) a)) := hc.tendsto.comp (hya ▸ hlim)
    have h2 : Tendsto (fun w => fwdMap V (1 - τ) (fwdMapInv V (1 - τ) w)) (𝓝[H] (x : ℂ)) (𝓝 (x : ℂ)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun w hw =>
        (QuantumZipper.RS.fwdMap_fwdMapInv hV hV0 h1τ hw).symm)
    exact tendsto_nhds_unique h1 h2
  have key : ∀ (σ : ℝ), σ ^ 2 = 1 → ∀ F : ℝ → ℝ, Force σ U F → σ * a < 0 → (∀ t ∈ Icc 0 τ, |U t| ≤ d ∧ |F t| ≤ d) →
      |x - (F 1 - U 1)| ≤ ρ + 26 * d + 8 * √τ := by
    intro σ hσ F hF hσa hFd
    have h := dist_force_of_alive hU hσ hF hτ h1τ hσa hu
    rw [← hVdef, hxval, Complex.ofReal_re, show τ + (1 - τ) = 1 by ring] at h
    have hσ1 : σ = 1 ∨ σ = -1 := by
      have : (σ - 1) * (σ + 1) = 0 := by linear_combination hσ
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    have hb := hF.pos τ hτ
    have hFτ := (hFd τ ⟨hτ0, le_rfl⟩).2
    have hUτ := (hFd τ ⟨hτ0, le_rfl⟩).1
    have h2 : |F τ - U τ| ≤ 2 * d := (abs_sub _ _).trans (by linarith)
    have h3 : |a - (F τ - U τ)| ≤ ρ + 26 * d + 8 * √τ := by
      have h4 := abs_le.1 habs
      have h5 := abs_le.1 h2
      have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hx
      have hs0 : 0 ≤ √τ := Real.sqrt_nonneg _
      rw [abs_le]
      rcases hσ1 with rfl | rfl
      · constructor <;> nlinarith
      · constructor <;> nlinarith
    exact h.trans h3
  rcases lt_or_gt_of_ne ha0 with hneg | hpos
  · exact Or.inl (key 1 (by norm_num) v hv (by linarith) fun t ht => ⟨(hsmall t ht).1, (hsmall t ht).2.1⟩)
  · exact Or.inr (key (-1) (by norm_num) p hp (by linarith) fun t ht => ⟨(hsmall t ht).1, (hsmall t ht).2.2⟩)

/-- **The curve stays away from the origin after time one.** -/
theorem far_after_one (hU : Continuous U) (hU0 : U 0 = 0) (hη : IsLoewnerTrace U η) (hinj : InjOn η (Ici 0))
    (hH : ∀ s, 0 < s → η s ∈ H) (hinf : Tendsto (fun s => ‖η s‖) atTop atTop)
    {v p : ℝ → ℝ} (hvc : Continuous v) (hpc : Continuous p) (hv : Force 1 U v) (hp : Force (-1) U p)
    {x R c τ d ρ : ℝ} (hx : 0 < x) (hR : 1 ≤ R) (hc : 0 < c) (gv : Gap 1 x R c U v) (gp : Gap (-1) x R c U p)
    (hτ : 0 < τ) (hτ1 : τ < 1) (hsmall : ∀ t ∈ Icc 0 τ, |U t| ≤ d ∧ |v t| ≤ d ∧ |p t| ≤ d)
    (hfar : ∀ s ∈ Icc τ 1, ρ < ‖η s‖) (hρ : 0 < ρ)
    (hbound : ρ + 26 * d + 8 * √τ ≤ x / (54 * (R * (1 + 2 / c)))) :
    ∀ s, 1 ≤ s → ρ / 12 < ‖η s‖ := by
  intro s hs
  rcases hs.eq_or_lt with rfl | hs1
  · have := hfar 1 ⟨hτ1.le, le_rfl⟩
    linarith
  by_contra hcon
  rw [not_lt] at hcon
  set M : ℝ := R * (1 + 2 / c) with hM
  have hM1 : 1 ≤ M := by
    have h2 : (0 : ℝ) ≤ 2 / c := (div_pos two_pos hc).le
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ R * (1 + 2 / c) := mul_le_mul hR (by linarith) zero_le_one (zero_le_one.trans hR)
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  set α : ℝ := x / (54 * M) with hα
  have hα0 : 0 < α := div_pos hx (by positivity)
  set z := η s with hz
  have hzK : z ∈ H \ fwdHull U 1 := by
    refine ⟨hH s (zero_lt_one.trans hs1), ?_⟩
    rw [hη.2.2 1 zero_le_one]
    exact notMem_fillH_image hη.2.1 hinj hH hinf zero_le_one hs1
  set w := fwdMap U 1 z with hw
  have hwH : w ∈ H := QuantumZipper.FwdHolo.mapsTo_fwdMap hU zero_le_one hzK
  set F := extendFrom H (fwdMapInv U 1) with hF
  obtain ⟨hFd, hFc, -, -⟩ := hη.fiber_hyps hU hU0 zero_le_one
  rw [← hF] at hFd hFc
  have hFeq : ∀ y ∈ H, F y = fwdMapInv U 1 y := fun y hy => by
    obtain ⟨F1, hF1eq, hF1c, -⟩ := hη.exists_extension hU hU0 zero_le_one
    rw [← hF1eq hy]
    refine extendFrom_eq (subset_closure hy) ?_
    exact ((hF1c y (QuantumZipper.H_subset_Hbar hy)).mono QuantumZipper.H_subset_Hbar).tendsto.congr'
      (eventuallyEq_nhdsWithin_of_eqOn hF1eq)
  have hFw : F w = z := by
    rw [hFeq w hwH]
    exact QuantumZipper.RS.fwdMapInv_fwdMap hU hU0 zero_le_one hzK
  have hFim : ∀ y : ℂ, 0 < y.im → 0 ≤ (F y).im := fun y hy => by
    rw [hFeq y hy]
    have h := (isConformalBijection_fwdMapInv hU hU0 zero_le_one).2.mapsTo (show y ∈ H from hy)
    exact (show 0 < (fwdMapInv U 1 y).im from h.1).le
  have hbd : Bornology.IsBounded {y : ℂ | 0 ≤ y.im ∧ ‖F y‖ ≤ ρ} := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hU.continuousOn
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := ρ + (24 * C + 8 * √1))).subset fun y hy => ?_
    have h := Sec7.A136.norm_extendFrom_fwdMapInv_sub_le hU hU0 zero_le_one (M := C)
      (fun r hr => by rw [← Real.norm_eq_abs]; exact hC r hr) (hη.hasBdryLimits hU hU0 zero_le_one) hy.1
    rw [← hF] at h
    have h2 : ‖y‖ ≤ ‖F y‖ + ‖F y - y‖ := by
      have := norm_sub_le (F y) (F y - y)
      rwa [sub_sub_cancel] at this
    rw [mem_closedBall_zero_iff]
    linarith [hy.2]
  have hv1 : x ≤ U 1 - v 1 := by simpa using gv.start
  have hp1 : x ≤ p 1 - U 1 := by
    have := gp.start
    linarith
  have hsep : 4 * α < (p 1 - U 1) - (v 1 - U 1) := by
    have h1 : α ≤ x / 54 := div_le_div_of_nonneg_left hx.le (by norm_num) (by linarith)
    linarith
  have hreal : ∀ y : ℝ, ‖F y‖ ≤ ρ → |y - (v 1 - U 1)| ≤ α ∨ |y - (p 1 - U 1)| ≤ α := fun y hy => by
    rcases boundary_near hU hU0 hη hinj hH hinf hv hp hτ hτ1 hsmall hfar hy with h | h
    · exact Or.inl (h.trans hbound)
    · exact Or.inr (h.trans hbound)
  have hnear := near_marks (F := F) (v := v 1 - U 1) (p := p 1 - U 1) (a := α) (ρ := ρ) (r := ρ / 12)
    (fun y hy => hFd.differentiableAt (isOpen_H.mem_nhds hy)) hFc hFim hbd hα0 hsep hρ (by linarith) hreal
    (w := w) hwH (by rw [hFw]; exact hcon)
  obtain ⟨u, hu⟩ := Ito.exists_isForwardSol_of_mem zero_le_one hzK
  have hu1 : u 1 = w := (InteractingSLE.fwdMap_eq_of_isForwardSol hU hu ⟨zero_le_one, le_rfl⟩).symm
  have h18 : 18 * α = x / (3 * M) := by rw [hα]; field_simp; ring
  have hfinal : ∀ (σ : ℝ), σ ^ 2 = 1 → ∀ P : ℝ → ℝ, Continuous P → Gap σ x R c U P →
      ‖w - ((P 1 - U 1 : ℝ) : ℂ)‖ < 18 * α → False := by
    intro σ hσ P hPc g hn
    have htop := not_swallowed (W := U) (F := P) hU hPc hσ g.pos g.deriv
      (X := fun t => σ * (U (1 + max t 0) - P (1 + max t 0))) (fun t => rfl) (R := R) (c := c) hR hc
      g.bound g.total (z := z) (hH s (zero_lt_one.trans hs1)) hu (by
        rw [hu1]
        have e : w + ((U 1 - P 1 : ℝ) : ℂ) = w - ((P 1 - U 1 : ℝ) : ℂ) := by push_cast; ring
        rw [e]
        refine hn.le.trans (h18.le.trans ?_)
        rw [← hM]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        simpa using g.start)
    have hzs : z ∈ fwdHull U s := by
      rw [hη.2.2 s (zero_le_one.trans hs)]
      exact ⟨hH s (zero_lt_one.trans hs1), Or.inl (subset_closure ⟨s, ⟨zero_le_one.trans hs, le_rfl⟩, rfl⟩)⟩
    have h := hzs.2
    rw [htop] at h
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h)
  rcases hnear with h | h
  · exact hfinal 1 (by norm_num) v hvc gv h
  · exact hfinal (-1) (by norm_num) p hpc gp h

end MoT.Num.N11_7
