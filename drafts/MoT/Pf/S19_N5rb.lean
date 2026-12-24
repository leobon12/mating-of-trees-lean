/-
19.N19.5: a block of a half seen in its chart.  The part of the filling up to a parameter is the part of the block which
the curve has filled up to a time of the half, and its area in the field of the chart is the filled area.  So a point of
the filling at which the chart area equals the filled area at the time `q` is the point of the curve at the time `q`.
-/
import MoT.Pf.S19_N5ra
import MoT.Pf.S19_N19_3c
import IGBlueprint.Lib.N1_1Link

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical unitInterval

namespace MoT.Pf.S19_N5rb

open MoT MoT.Sfc
open MoT.Pf.S19_N19_3 (outRaw outRaw_lt outRaw_par run_phi clock_outRaw outward_eq par par_coe par_mono)
open IGBlueprint.Lib.N4_3Rep (Phi)

/-- A point of the closed half plane whose value under the chart lies in the block is a point of the open half plane. -/
theorem mem_half_of_mem {f : SphereMap} {V : Region} (hV : pole ∉ V) (hf : Extended f half V) {z : Sph}
    (hz : z ∈ closure half) (hfz : f z ∈ V) : z ∈ half := by
  have hbij := hf.1.2.2.1
  obtain ⟨w, hw, hwz⟩ := hbij.surjOn hfz
  by_contra hzh
  have hne : w ≠ z := fun h => hzh (h ▸ hw)
  obtain ⟨Nw, Nz, hNw, hNz, hwN, hzN, hdisj⟩ := t2_separation hne
  have hfin (k : ℂ) (hk : k ∈ H) : f (pt k) ≠ pole := fun h =>
    hV (h ▸ hbij.mapsTo (Lib.N14_2Fin.mem_half_iff.2 hk))
  have hF : DifferentiableOn ℂ (localCoord f) H := fun k hk =>
    (hf.1.2.2.2.2 k (Lib.N14_2Fin.mem_half_iff.2 hk) (hfin k hk)).differentiableWithinAt
  have hi : InjOn (localCoord f) H := fun k hk l hl h => by
    have h' : f (pt k) = f (pt l) := by
      rw [← Lib.N14_2Fin.pt_value_eq (hfin k hk), ← Lib.N14_2Fin.pt_value_eq (hfin l hl)]
      exact congrArg pt h
    exact OnePoint.coe_injective (hbij.injOn (Lib.N14_2Fin.mem_half_iff.2 hk) (Lib.N14_2Fin.mem_half_iff.2 hl) h')
  set B : Set ℂ := H ∩ pt ⁻¹' Nw with hB
  have hBo : IsOpen B := QuantumZipper.isOpen_H.inter (hNw.preimage OnePoint.continuous_coe)
  have hO : IsOpen (pt '' (localCoord f '' B)) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _
      (QuantumZipper.CA.isOpen_image_of_injOn QuantumZipper.isOpen_H hF hi hBo inter_subset_left)
  have hmem : f z ∈ pt '' (localCoord f '' B) := by
    obtain ⟨k, hk, hkw⟩ := hw
    have hkH : k ∈ H := hk
    refine ⟨localCoord f k, ⟨k, ⟨hkH, by rw [mem_preimage, hkw]; exact hwN⟩, rfl⟩, ?_⟩
    rw [← hwz, ← hkw]
    exact Lib.N14_2Fin.pt_value_eq (hfin k hkH)
  have : (𝓝[half] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
  have hcont : ContinuousWithinAt f half z := (hf.2 z hz).mono subset_closure
  have hev : ∀ᶠ k in 𝓝[half] z, f k ∈ pt '' (localCoord f '' B) ∧ k ∈ half ∧ k ∈ Nz :=
    (hcont.eventually (hO.mem_nhds hmem)).and
      (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (hNz.mem_nhds hzN)))
  obtain ⟨k, ⟨_, ⟨l, ⟨hlH, hlN⟩, rfl⟩, hlk⟩, hkh, hkN⟩ := hev.exists
  have hfl : f (pt l) = f k := by
    rw [← hlk]
    exact (Lib.N14_2Fin.pt_value_eq (hfin l hlH)).symm
  have : pt l = k := hbij.injOn (Lib.N14_2Fin.mem_half_iff.2 hlH) hkh hfl
  exact Set.disjoint_left.1 hdisj (this ▸ hlN) hkN

/-! ### The area filled by a half up to a time -/

/-- The times of the half `e` from `a`. -/
def times (c : Contour) (a : ℝ) (e : Side) (s : ℝ) : ℂ := c.η (a + e.sign * s)

theorem measure_times {μ : Measure ℂ} {c : Contour} (hm : MeasureTime μ c) (a : ℝ) (e : Side) {s t : ℝ}
    (h : s ≤ t) : μ (times c a e '' Icc s t) = ENNReal.ofReal (t - s) := by
  have himg : times c a e '' Icc s t = c.η '' ((fun r => a + e.sign * r) '' Icc s t) := by
    rw [image_image]
    rfl
  cases e
  · have : (fun r : ℝ => a + Side.left.sign * r) '' Icc s t = Icc (a - t) (a - s) := by
      simp only [Side.sign, neg_one_mul, ← sub_eq_add_neg]
      exact image_const_sub_Icc a s t
    rw [himg, this]
    exact (hm _ _ (by linarith)).trans (by congr 1; ring)
  · have : (fun r : ℝ => a + Side.right.sign * r) '' Icc s t = Icc (a + s) (a + t) := by
      simp only [Side.sign, one_mul]
      exact image_const_add_Icc a s t
    rw [himg, this]
    exact (hm _ _ (by linarith)).trans (by congr 1; ring)

/-- The area of the block grows at least at unit speed while the curve is in it. -/
theorem measure_grow {μ : Measure ℂ} {c : Contour} (hm : MeasureTime μ c) (hc : c.proper) (a : ℝ) (e : Side)
    {O : Set ℂ} {q' q'' : ℝ} (h0 : 0 ≤ q') (h : q' ≤ q'') (hO : ∀ s ∈ Icc q' q'', times c a e s ∈ O) :
    μ (O ∩ times c a e '' Icc 0 q') + ENNReal.ofReal (q'' - q') ≤ μ (O ∩ times c a e '' Icc 0 q'') := by
  have hcont : Continuous (times c a e) := hc.1.comp (by fun_prop)
  set A := times c a e '' Icc 0 q' with hA
  set B := times c a e '' Icc q' q'' with hB
  have hBm : MeasurableSet B := (isCompact_Icc.image hcont).isClosed.measurableSet
  have hAB : A ∪ B = times c a e '' Icc 0 q'' := by
    rw [hA, hB, ← image_union, Icc_union_Icc_eq_Icc h0 h]
  have hA' : μ A = ENNReal.ofReal q' := by simpa using measure_times hm a e h0
  have hB' : μ B = ENNReal.ofReal (q'' - q') := measure_times hm a e h
  have hz : μ (A ∩ B) = 0 := by
    have hsum := measure_union_add_inter (μ := μ) A hBm
    have hall : μ (A ∪ B) = ENNReal.ofReal q'' := by
      rw [hAB]
      simpa using measure_times hm a e (h0.trans h)
    have hq : ENNReal.ofReal q' + ENNReal.ofReal (q'' - q') = ENNReal.ofReal q'' := by
      rw [← ENNReal.ofReal_add h0 (by linarith)]
      congr 1
      ring
    rw [hall, hA', hB', hq] at hsum
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (hsum.trans (add_zero _).symm)
  have hdisj : AEDisjoint μ (O ∩ A) B :=
    measure_mono_null (inter_subset_inter_left _ inter_subset_right) hz
  rw [← hB', ← measure_union₀ hBm.nullMeasurableSet hdisj]
  refine measure_mono (union_subset (inter_subset_inter_right _ ?_) ?_)
  · rw [← hAB]
    exact subset_union_left
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨hO s hs, ⟨s, ⟨h0.trans hs.1, hs.2⟩, rfl⟩⟩

theorem image_outRaw {c : Contour} (hc : c.proper) (a : ℝ) (e : Side) {s : ℝ} (hs : 0 ≤ s) :
    (fun u : I => outRaw c hc a e u) '' Iic (par s) = pt '' (times c a e '' Icc 0 s) := by
  rw [image_image]
  apply Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    have hus : (u : ℝ) ≤ s / (1 + s) := by
      rw [← par_coe hs]
      exact hu
    have h1 : (u : ℝ) < 1 := hus.trans_lt ((div_lt_one (by linarith)).2 (by linarith))
    have h1' : (0 : ℝ) < 1 - u := by linarith
    refine ⟨(u : ℝ) / (1 - u), ⟨div_nonneg u.2.1 h1'.le, ?_⟩, (outRaw_lt hc a e h1).symm⟩
    rw [div_le_iff₀ h1']
    rw [le_div_iff₀ (by linarith)] at hus
    nlinarith
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨par r, par_mono hr.1 hr.2, outRaw_par hc a e hr.1⟩

/-- The area of the block filled up to the parameter `p` of the outward curve. -/
def filled (μ : Measure ℂ) {c : Contour} (hc : c.proper) (a : ℝ) (e : Side) (V : Region) (p : I) : ℝ≥0∞ :=
  μ (pt ⁻¹' (V ∩ (fun u : I => outRaw c hc a e u) '' Iic p))

theorem filled_par (μ : Measure ℂ) {c : Contour} (hc : c.proper) (a : ℝ) (e : Side) (V : Region) {s : ℝ}
    (hs : 0 ≤ s) : filled μ hc a e V (par s) = μ (pt ⁻¹' V ∩ times c a e '' Icc 0 s) := by
  unfold filled
  rw [image_outRaw hc a e hs, preimage_inter, preimage_image_eq _ (show Function.Injective pt from fun _ _ h => OnePoint.coe_injective h)]

/-- At a time `q` at which the curve is in the block, the filled area is attained at this time only. -/
theorem eq_par_of_filled {μ : Measure ℂ} {c : Contour} (hm : MeasureTime μ c) (hc : c.proper) (a : ℝ) (e : Side)
    {V : Region} (hVo : IsOpen V) {q : ℝ} (hq : 0 < q) (hqV : pt (times c a e q) ∈ V) {p : I}
    (hp : (filled μ hc a e V p).toReal = (filled μ hc a e V (par q)).toReal) : p = par q := by
  have hcont : Continuous (times c a e) := hc.1.comp (by fun_prop)
  set O : Set ℂ := pt ⁻¹' V with hOdef
  have hOo : IsOpen O := hVo.preimage OnePoint.continuous_coe
  obtain ⟨δ, hδ0, hδq, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < q ∧ ∀ s ∈ Icc (q - δ) (q + δ), times c a e s ∈ O := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hOo.preimage hcont) q hqV
    refine ⟨min (ε / 2) (q / 2), lt_min (by linarith) (by linarith),
      lt_of_le_of_lt (min_le_right _ _) (by linarith), fun s hs => hball ?_⟩
    have h1 := min_le_left (ε / 2) (q / 2)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have hMq : filled μ hc a e V (par q) = μ (O ∩ times c a e '' Icc 0 q) := filled_par μ hc a e V hq.le
  have hfin : ∀ s, 0 ≤ s → μ (O ∩ times c a e '' Icc 0 s) ≠ ⊤ := fun s hs =>
    ne_top_of_le_ne_top (by rw [measure_times hm a e hs]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)
  have hlow : ENNReal.ofReal δ ≤ μ (O ∩ times c a e '' Icc 0 q) := by
    have := measure_grow hm hc a e (O := O) (q' := q - δ) (q'' := q) (by linarith) (by linarith)
      fun s hs => hδ s ⟨hs.1, hs.2.trans (by linarith)⟩
    rw [sub_sub_cancel] at this
    exact le_add_self.trans this
  have hpos : 0 < (μ (O ∩ times c a e '' Icc 0 q)).toReal :=
    ENNReal.toReal_pos (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hδ0) hlow).ne' (hfin q hq.le)
  rw [hMq] at hp
  rcases lt_trichotomy p (par q) with hlt | heq | hgt
  · exfalso
    have hlt' : (p : ℝ) < q / (1 + q) := by
      rw [← par_coe hq.le]
      exact hlt
    have h1 : (p : ℝ) < 1 := hlt'.trans ((div_lt_one (by linarith)).2 (by linarith))
    have h1' : (0 : ℝ) < 1 - p := by linarith
    set q' : ℝ := (p : ℝ) / (1 - p) with hq'
    have hq'0 : 0 ≤ q' := div_nonneg p.2.1 h1'.le
    have hpq' : p = par q' := by
      apply Subtype.ext
      rw [par_coe hq'0, hq']
      field_simp
      ring
    have hq'q : q' < q := by
      rw [hq', div_lt_iff₀ h1']
      rw [lt_div_iff₀ (by linarith)] at hlt'
      nlinarith
    set q₀ := max q' (q - δ) with hq₀
    have h00 : 0 ≤ q₀ := hq'0.trans (le_max_left _ _)
    have h0q : q₀ < q := max_lt hq'q (by linarith)
    have hg := measure_grow hm hc a e (O := O) (q' := q₀) (q'' := q) h00 h0q.le
      fun s hs => hδ s ⟨(le_max_right _ _).trans hs.1, hs.2.trans (by linarith)⟩
    have hle : filled μ hc a e V p ≤ μ (O ∩ times c a e '' Icc 0 q₀) := by
      rw [hpq', filled_par μ hc a e V hq'0]
      exact measure_mono (inter_subset_inter_right _ (image_mono (Icc_subset_Icc_right (le_max_left _ _))))
    have hg' := ENNReal.toReal_mono (hfin q hq.le) ((add_le_add_left hle _).trans hg)
    rw [ENNReal.toReal_add (ne_top_of_le_ne_top (hfin q₀ h00) hle) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by linarith)] at hg'
    linarith
  · exact heq
  · exfalso
    obtain ⟨q'', hq1, hq2, hq3⟩ : ∃ q'', q < q'' ∧ q'' ≤ q + δ ∧ par q'' ≤ p := by
      rcases p.2.2.lt_or_eq with h1 | h1
      · have h1' : (0 : ℝ) < 1 - p := by linarith
        set r : ℝ := (p : ℝ) / (1 - p) with hr
        have hr0 : 0 ≤ r := div_nonneg p.2.1 h1'.le
        have hpr : p = par r := by
          apply Subtype.ext
          rw [par_coe hr0, hr]
          field_simp
          ring
        have hqr : q < r := by
          have hgt' : q / (1 + q) < (p : ℝ) := by
            rw [← par_coe hq.le]
            exact hgt
          rw [hr, lt_div_iff₀ h1']
          rw [div_lt_iff₀ (by linarith)] at hgt'
          nlinarith
        have hle : min (q + δ) r ≤ r := min_le_right _ _
        refine ⟨min (q + δ) r, lt_min (by linarith) hqr, min_le_left _ _, ?_⟩
        exact (par_mono (le_min (by linarith) hr0) hle).trans_eq hpr.symm
      · refine ⟨q + δ, by linarith, le_rfl, ?_⟩
        show (par (q + δ) : ℝ) ≤ p
        rw [h1]
        exact (par (q + δ)).2.2
    have hg := measure_grow hm hc a e (O := O) (q' := q) (q'' := q'') hq.le hq1.le
      fun s hs => hδ s ⟨(by linarith [hs.1]), hs.2.trans hq2⟩
    have hle : μ (O ∩ times c a e '' Icc 0 q'') ≤ filled μ hc a e V p := by
      rw [← filled_par μ hc a e V (hq.le.trans hq1.le)]
      exact measure_mono (preimage_mono (inter_subset_inter_right _ (image_mono (Iic_subset_Iic.2 hq3))))
    have hg' := hg.trans hle
    by_cases htop : filled μ hc a e V p = ⊤
    · rw [htop, ENNReal.toReal_top] at hp
      linarith
    · have := ENNReal.toReal_mono htop hg'
      rw [ENNReal.toReal_add (hfin q hq.le) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith)] at this
      linarith

/-! ### The filling -/

/-- **The block in its chart.**  At a time `q` of the half at which the curve is in the block there is a point of the
filling which the chart sends to the curve, the area of the filling up to it, in the field of the chart, is the filled
area, and every parameter with this area gives the same point. -/
theorem fill {γ : ℝ} {h : PlaneField} {c : Contour} (hm : MeasureTime (planeArea γ h) c) (hc : c.proper)
    (hr : AreaReadings γ h) {V : Region} (hV : pole ∉ V) {f : SphereMap} {x y : Sph} (hf : ChordChart f V x y)
    {b : Curve} (hb : b.trace = closure half) {a : ℝ} {e : Side} (hmap : b.map f = (outward c a e).inBlock V)
    {q : ℝ} (hq : 0 < q) (hqV : pt (c.η (a + e.sign * q)) ∈ V) :
    ∃ u ∈ unitInterval, b.run u ∈ half ∧ f (b.run u) = pt (c.η (a + e.sign * q)) ∧
      (qArea γ (chg γ hWin (localCoord f) h) (pt ⁻¹' (b.run '' Icc 0 u))).toReal = filledIn γ h c a e V q ∧
      ∀ u' ∈ unitInterval, (qArea γ (chg γ hWin (localCoord f) h) (pt ⁻¹' (b.run '' Icc 0 u'))).toReal
          = filledIn γ h c a e V q → b.run u' = b.run u := by
  have hE : Extended f half V := hf.1
  have hVo : IsOpen V := hE.1.2.1.1
  have hbij := hE.1.2.2.1
  have hbc : Continuous b.run := Lib.N17_2Window.continuous_run b
  have hbt : ∀ s : I, b.run s ∈ closure half := fun s => hb ▸ mem_image_of_mem _ s.2
  -- the two parametrisations of the block
  set q1 : RawCurve := ⟨fun s : I => f (b.run s),
    hE.2.comp_continuous (hbc.comp continuous_subtype_val) hbt⟩ with hq1def
  set A := outward c a e with hAdef
  have hA : A = Curve.ofRaw (outRaw c hc a e) := outward_eq hc a e
  have hAc : Continuous A.run := Lib.N17_2Window.continuous_run A
  set α := A.firstIn V with hα
  set β := A.lastIn V with hβ
  set q2 : RawCurve := ⟨fun s : I => A.run (α + (β - α) * s), hAc.comp (by fun_prop)⟩ with hq2def
  have h12 : Curve.ofRaw q1 = Curve.ofRaw q2 := by
    have h1 : b.map f = Curve.ofRaw q1 := Lib.N17_2Chart.ofFun_eq fun _ => rfl
    have h2 : A.inBlock V = Curve.ofRaw q2 := by
      show Curve.ofFun (fun t => A.run (α + (β - α) * t)) = Curve.ofRaw q2
      exact Lib.N17_2Chart.ofFun_eq fun _ => rfl
    rw [← h1, ← h2]
    exact hmap
  -- the first parameter at the time `q`
  set w : ℝ := (Phi (outRaw c hc a e) (par q) : ℝ) with hw
  have hAw : A.run w = pt (c.η (a + e.sign * q)) := by
    rw [hw, hAdef]
    exact (run_phi hc a e (par q)).trans (outRaw_par hc a e hq.le)
  have hwS : w ∈ A.inRegion V := ⟨(Phi (outRaw c hc a e) (par q)).2, show A.run w ∈ V by rw [hAw]; exact hqV⟩
  have hbdd : BddBelow (A.inRegion V) := ⟨0, fun s hs => hs.1.1⟩
  have hbdd' : BddAbove (A.inRegion V) := ⟨1, fun s hs => hs.1.2⟩
  have hαw : α ≤ w := csInf_le hbdd hwS
  have hwβ : w ≤ β := le_csSup hbdd' hwS
  have hα0 : 0 ≤ α := le_csInf ⟨w, hwS⟩ fun s hs => hs.1.1
  have hβ1 : β ≤ 1 := csSup_le ⟨w, hwS⟩ fun s hs => hs.1.2
  -- neither is constant
  have htwo : ∃ s t : I, q1 s ≠ q1 t := by
    have hk : ∀ k : ℂ, k ∈ H → ∃ s : I, b.run s = pt k := by
      intro k hk
      have : pt k ∈ b.trace := by
        rw [hb]
        exact subset_closure (Lib.N14_2Fin.mem_half_iff.2 hk)
      obtain ⟨s, hs, h⟩ := this
      exact ⟨⟨s, hs⟩, h⟩
    have h1 : Complex.I ∈ H := show (0 : ℝ) < Complex.I.im by simp
    have h2 : 2 * Complex.I ∈ H := show (0 : ℝ) < (2 * Complex.I).im by simp
    obtain ⟨s, hs⟩ := hk _ h1
    obtain ⟨t, ht⟩ := hk _ h2
    refine ⟨s, t, fun h => ?_⟩
    have h' : f (pt Complex.I) = f (pt (2 * Complex.I)) := by
      rw [← hs, ← ht]
      exact h
    have := OnePoint.coe_injective
      (hbij.injOn (Lib.N14_2Fin.mem_half_iff.2 h1) (Lib.N14_2Fin.mem_half_iff.2 h2) h')
    have := congrArg Complex.im this
    norm_num at this
  have hne : ∀ p : RawCurve, (∃ s t : I, p s ≠ p t) → 0 < Curve.clock p 1 := by
    rintro p ⟨s, t, h⟩
    by_cases h0 : p s = p 0
    · exact Lib.N6_3.clock_pos_of_ne (u := t) fun h' => h (h0.trans h'.symm)
    · exact Lib.N6_3.clock_pos_of_ne (u := s) h0
  have htr : range q1 = range q2 := by
    have t1 := Lib.N15_3G1Cut.trace_ofRaw q1
    have t2 := Lib.N15_3G1Cut.trace_ofRaw q2
    rw [← t1, ← t2, h12]
  have htwo2 : ∃ s t : I, q2 s ≠ q2 t := by
    obtain ⟨s, t, h⟩ := htwo
    obtain ⟨s', hs'⟩ : q1 s ∈ range q2 := htr ▸ mem_range_self s
    obtain ⟨t', ht'⟩ : q1 t ∈ range q2 := htr ▸ mem_range_self t
    exact ⟨s', t', by rw [hs', ht']; exact h⟩
  have hαβ : α < β := by
    refine lt_of_le_of_ne (hαw.trans hwβ) fun h => ?_
    obtain ⟨s, t, hst⟩ := htwo2
    apply hst
    show A.run (α + (β - α) * s) = A.run (α + (β - α) * t)
    rw [← h]
    simp
  have hL1 := hne q1 htwo
  have hL2 := hne q2 htwo2
  have hrep : ∀ (u s : I), Phi q1 u = Phi q2 s → q1 u = q2 s := by
    intro u s h
    rw [← Lib.N1_1.rep_ofRaw_Phi hL1 u, ← Lib.N1_1.rep_ofRaw_Phi hL2 s, h12, h]
  have hβα : 0 < β - α := by linarith
  have hr01 : ∀ s : I, α + (β - α) * s ∈ Icc α β := fun s =>
    ⟨le_add_of_nonneg_right (mul_nonneg hβα.le s.2.1), by
      have := mul_le_mul_of_nonneg_left s.2.2 hβα.le
      linarith⟩
  -- the area of an initial piece of the filling
  have harea : ∀ u s : I, Phi q1 u = Phi q2 s →
      qArea γ (chg γ hWin (localCoord f) h) (pt ⁻¹' (b.run '' Icc 0 (u : ℝ)))
        = planeArea γ h (pt ⁻¹' (V ∩ A.run '' Icc 0 (α + (β - α) * s))) := by
    intro u s hus
    set w' := α + (β - α) * (s : ℝ) with hw'
    have himg : f '' (b.run '' Icc 0 (u : ℝ)) = A.run '' Icc α w' := by
      have h1 : f '' (b.run '' Icc 0 (u : ℝ)) = (fun t => q1 t) '' Iic u := by
        apply Subset.antisymm
        · rintro _ ⟨_, ⟨r, hr', rfl⟩, rfl⟩
          exact ⟨⟨r, hr'.1, hr'.2.trans u.2.2⟩, hr'.2, rfl⟩
        · rintro _ ⟨t, ht, rfl⟩
          exact ⟨_, ⟨(t : ℝ), ⟨t.2.1, ht⟩, rfl⟩, rfl⟩
      have h2 : (fun t => q2 t) '' Iic s = A.run '' Icc α w' := by
        apply Subset.antisymm
        · rintro _ ⟨t, ht, rfl⟩
          refine ⟨α + (β - α) * t, ⟨(hr01 t).1, ?_⟩, rfl⟩
          have := mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ s from ht) hβα.le
          linarith
        · rintro _ ⟨r, hr', rfl⟩
          have ht0 : 0 ≤ (r - α) / (β - α) := div_nonneg (by linarith [hr'.1]) hβα.le
          have hts : (r - α) / (β - α) ≤ s := by
            rw [div_le_iff₀ hβα]
            have := hr'.2
            rw [hw'] at this
            linarith
          refine ⟨⟨(r - α) / (β - α), ht0, hts.trans s.2.2⟩, hts, ?_⟩
          show A.run (α + (β - α) * ((r - α) / (β - α))) = A.run r
          rw [mul_div_cancel₀ _ hβα.ne', add_sub_cancel]
      rw [h1, ← h2, ← Lib.N1_1.image_run_ofRaw hL1, ← Lib.N1_1.image_run_ofRaw hL2, h12, hus]
    obtain ⟨hconf, -⟩ := MoT.Pf.S19_N5ra.chart_conf hf hV
    set K : Set Sph := b.run '' Icc 0 (u : ℝ) with hK
    have hKm : MeasurableSet (pt ⁻¹' K) :=
      ((isCompact_Icc.image hbc).isClosed.preimage OnePoint.continuous_coe).measurableSet
    have hKcl : K ⊆ closure half := by
      rintro _ ⟨r, hr', rfl⟩
      exact hbt ⟨r, hr'.1, hr'.2.trans u.2.2⟩
    have hfin (z : ℂ) (hz : z ∈ points hWin) : f (pt z) ≠ pole := fun h' =>
      hV (h' ▸ hbij.mapsTo (Lib.N14_2Fin.mem_half_iff.2 hz))
    have hloc : localCoord f '' (pt ⁻¹' K ∩ points hWin) = pt ⁻¹' (V ∩ A.run '' Icc α w') := by
      rw [← himg]
      apply Subset.antisymm
      · rintro _ ⟨z, ⟨hzK, hzH⟩, rfl⟩
        have he : pt (localCoord f z) = f (pt z) := Lib.N14_2Fin.pt_value_eq (hfin z hzH)
        rw [mem_preimage, he]
        exact ⟨hbij.mapsTo (Lib.N14_2Fin.mem_half_iff.2 hzH), mem_image_of_mem _ hzK⟩
      · rintro v ⟨hvV, k, hkK, hkv⟩
        have hkh : k ∈ half := mem_half_of_mem hV hE (hKcl hkK) (hkv ▸ hvV)
        obtain ⟨z, hz, rfl⟩ := hkh
        refine ⟨z, ⟨hkK, hz⟩, ?_⟩
        show value (f (pt z)) = v
        rw [hkv]
        rfl
    have key := hr.chart hWin (localCoord f) hconf (pt ⁻¹' K ∩ points hWin) inter_subset_right
      (hKm.inter hWin.isOpen.measurableSet)
    rw [← measure_inter_conull (MoT.Pf.S17_N17_3b.qArea_compl γ (chg γ hWin (localCoord f) h)), key, hloc,
      ← MoT.Pf.S19_N5ra.planeArea_eq_of_rule hr _
        (show MeasurableSet (pt ⁻¹' (V ∩ A.run '' Icc α w')) from
          (hVo.preimage OnePoint.continuous_coe).measurableSet.inter
            ((isCompact_Icc.image hAc).isClosed.preimage OnePoint.continuous_coe).measurableSet)]
    have hcut : V ∩ A.run '' Icc α w' = V ∩ A.run '' Icc 0 w' := by
      apply Subset.antisymm (inter_subset_inter_right _ (image_mono (Icc_subset_Icc_left hα0)))
      rintro v ⟨hvV, r, hr', rfl⟩
      refine ⟨hvV, r, ⟨csInf_le hbdd ⟨⟨hr'.1, hr'.2.trans ?_⟩, hvV⟩, hr'.2⟩, rfl⟩
      exact (hr01 s).2.trans hβ1
    rw [hcut]
  -- in terms of the parameter of the outward curve
  have hfill : ∀ p : I, planeArea γ h (pt ⁻¹' (V ∩ A.run '' Icc 0 (Phi (outRaw c hc a e) p : ℝ)))
      = filled (planeArea γ h) hc a e V p := by
    intro p
    rw [hA, Lib.N1_1.image_run_ofRaw (clock_outRaw hc a e)]
    rfl
  have hfq : (filled (planeArea γ h) hc a e V (par q)).toReal = filledIn γ h c a e V q := by
    rw [filled_par _ hc a e V hq.le]
    rfl
  -- the point
  set s2 : I := ⟨(w - α) / (β - α), div_nonneg (by linarith) hβα.le, (div_le_one hβα).2 (by linarith)⟩ with hs2
  have hs2w : α + (β - α) * (s2 : ℝ) = w := by
    show α + (β - α) * ((w - α) / (β - α)) = w
    rw [mul_div_cancel₀ _ hβα.ne', add_sub_cancel]
  obtain ⟨u, hu⟩ := Lib.N4_3Rep.Phi_surj q1 hL1 (Phi q2 s2)
  have hq2w : q2 s2 = pt (c.η (a + e.sign * q)) := by
    show A.run (α + (β - α) * s2) = _
    rw [hs2w, hAw]
  have hfu : f (b.run u) = pt (c.η (a + e.sign * q)) := (hrep u s2 hu).trans hq2w
  have huh : b.run u ∈ half := mem_half_of_mem hV hE (hbt u) (hfu ▸ hqV)
  refine ⟨u, u.2, huh, hfu, ?_, fun u' hu' harea' => ?_⟩
  · rw [harea u s2 hu, hs2w, hw, hfill, hfq]
  · obtain ⟨s', hs'⟩ := Lib.N4_3Rep.Phi_surj q2 hL2 (Phi q1 ⟨u', hu'⟩)
    obtain ⟨p, hp⟩ := Lib.N4_3Rep.Phi_surj (outRaw c hc a e) (clock_outRaw hc a e)
      ⟨α + (β - α) * s', hα0.trans (hr01 s').1, (hr01 s').2.trans hβ1⟩
    have hp' : (Phi (outRaw c hc a e) p : ℝ) = α + (β - α) * s' := congrArg Subtype.val hp
    have h1 := harea ⟨u', hu'⟩ s' hs'.symm
    rw [← hp', hfill] at h1
    have h2 : p = par q := by
      refine eq_par_of_filled hm hc a e hVo hq hqV ?_
      rw [hfq, ← h1]
      exact harea'
    have h3 : α + (β - α) * (s' : ℝ) = w := by rw [← hp', h2]
    have hfu' : f (b.run u') = pt (c.η (a + e.sign * q)) := by
      refine (hrep ⟨u', hu'⟩ s' hs'.symm).trans ?_
      show A.run (α + (β - α) * s') = _
      rw [h3, hAw]
    have huh' : b.run u' ∈ half := mem_half_of_mem hV hE (hbt ⟨u', hu'⟩) (hfu' ▸ hqV)
    exact hbij.injOn huh' huh (hfu'.trans hfu.symm)

end MoT.Pf.S19_N5rb
