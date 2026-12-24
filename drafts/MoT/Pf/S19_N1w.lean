import MoT.Pf.S19_N1a
import MoT.Pf.S19_N1c
import MoT.Pf.S19_N1wa
import MoT.Anc3Def
import IGBlueprint.Lib.N77_3FinChart
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_2GffLaw

/-!
The length of the chart field of a piece on a bank is the length of the wall on the piece's interval.

A chart of a piece is a chart of a component off both walls, not of a component off one wall. Near
a point of the bank one takes a chart of the component off the one wall which contains the piece.
The change between the two charts becomes real on the axis, so it extends by reflection, and the
rule of the length on a flat edge, applied to the chart of the component off the wall, carries over.

The two inputs are the good walks at the root and the rule of the length in all shore charts of
the walks at the root.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N1

open MoT MoT.Sfc MoT.Anc MoT.S19 QuantumZipper.CA

variable {Ω : Type} [MeasurableSpace Ω]

local notation "QH" => QuantumZipper.H

/-! ## Reading lengths of a half plane field in a half disk -/

lemma test_atScale {x r s t : ℝ} (ht : |t - x| < r / 2) (hs : Real.exp (-s) < r / 4) :
    ∃ φ : Test (halfBallW x r), ∀ z, φ z = atScale edgeBump t s z := by
  set Kc : Set ℂ := move (s, t) '' Metric.closedBall (Complex.I / 2) (1 / 4) with hKc
  have hK : IsCompact Kc := by
    refine (isCompact_closedBall _ _).image ?_
    unfold move
    fun_prop
  have hKW : Kc ⊆ (halfBallW x r : Set ℂ) := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨?_, move_mem hz⟩
    have hz1 : ‖z‖ ≤ 3 / 4 := by
      have h1 : ‖z - Complex.I / 2‖ ≤ 1 / 4 := by simpa [dist_eq_norm] using hz
      have h2 : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by simp
      have := norm_le_norm_add_norm_sub' z (Complex.I / 2)
      linarith
    show move (s, t) z ∈ Metric.ball (x : ℂ) r
    rw [Metric.mem_ball, dist_eq_norm]
    have e : move (s, t) z - (x : ℂ) = ((t - x : ℝ) : ℂ) + (Real.exp (-s) : ℂ) * z := by
      unfold move
      push_cast
      ring
    rw [e]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have := mul_le_mul_of_nonneg_left hz1 (Real.exp_pos (-s)).le
    have := Real.exp_pos (-s)
    linarith
  have hsup : Function.support (atScale edgeBump t s) ⊆ Kc := fun w hw => move_of_ne (p := (s, t)) hw
  have hts : tsupport (atScale edgeBump t s) ⊆ Kc := closure_minimal hsup hK.isClosed
  exact ⟨⟨atScale edgeBump t s, contDiff_atScale (s, t),
    HasCompactSupport.of_support_subset_isCompact hK hsup, hts.trans hKW⟩, fun _ => rfl⟩

lemma edgeDens_halfBall (γ : ℝ) {x r s t : ℝ} (ht : |t - x| < r / 2)
    (hs : Real.exp (-s) < r / 4) (K : HField) :
    edgeDens γ (restrictField (halfBallW x r) K) s t = lenDens γ K s t := by
  have hε : 0 < Real.exp (-s) := Real.exp_pos _
  have hball : Metric.closedBall ((t : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I) (Real.exp (-s) / 3) ⊆
      points (halfBallW x r) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hzim : 0 < z.im := by
      have h1 := (Complex.abs_im_le_norm (z - ((t : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I))).trans hz
      have h2 : (z - ((t : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I)).im =
          z.im - Real.exp (-s) / 2 := by
        simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
          Complex.I_re, Complex.ofReal_re]
        ring
      rw [h2] at h1
      have := (abs_le.1 h1).1
      linarith
    refine ⟨?_, hzim⟩
    show z ∈ Metric.ball (x : ℂ) r
    rw [Metric.mem_ball, dist_eq_norm]
    have e : z - (x : ℂ) = (z - ((t : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I)) +
        (((t - x : ℝ) : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I) := by push_cast; ring
    rw [e]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    have h3 : ‖((t - x : ℝ) : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I‖ ≤
        |t - x| + Real.exp (-s) / 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ Real.exp (-s) / 2)]
    linarith
  have hle : halfBallW x r ≤ hWin := inf_le_right
  have hval : (restrictField (halfBallW x r) K) (asTest (halfBallW x r) (atScale edgeBump t s)) =
      K (asTest hWin (atScale edgeBump t s)) := by
    rw [IGBlueprint.Lib.N2_3R.restrictField_apply hle]
    have hex : ∃ φ : Test (halfBallW x r), ∀ z, φ z = atScale edgeBump t s z :=
      test_atScale ht hs
    have e : ⇑(asTest (halfBallW x r) (atScale edgeBump t s)) = atScale edgeBump t s :=
      funext (Classical.epsilon_spec hex)
    rw [e]
  unfold edgeDens lenDens
  rw [ite_eq_left hball, hval]

lemma halfBall_vague (γ : ℝ) {x r : ℝ} (hr : 0 < r) (K : HField) {m : Measure ℝ}
    (hm : QuantumZipper.IsVagueLimitOnR (Ioo (x - r / 2) (x + r / 2))
      (edgeSeq γ (restrictField (halfBallW x r) K)) m) :
    QuantumZipper.IsVagueLimitOnR (Ioo (x - r / 2) (x + r / 2)) (lenSeq γ K) m := by
  refine ⟨hm.1, hm.2.1, fun f hf hfc hfs => (hm.2.2 f hf hfc hfs).congr' ?_⟩
  have hsmall : ∀ᶠ j : ℕ in atTop, Real.exp (-((2 ^ j : ℕ) : ℝ)) < r / 4 := by
    have : Tendsto (fun j : ℕ => Real.exp (-((2 ^ j : ℕ) : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
    exact this.eventually_lt_const (by positivity)
  filter_upwards [hsmall] with j hj
  set I := Ioo (x - r / 2) (x + r / 2) with hI
  have hIr : (edgeSeq γ (restrictField (halfBallW x r) K) j).restrict I =
      (lenSeq γ K j).restrict I := by
    unfold edgeSeq lenSeq edgeApp lenApp
    rw [restrict_withDensity measurableSet_Ioo, restrict_withDensity measurableSet_Ioo]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet I)] with t ht
    have htx : |t - x| < r / 2 := by
      rw [abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine congrArg (fun a => ENNReal.ofReal ((((2 ^ j : ℕ)) : ℝ)⁻¹ * a))
      (intervalIntegral.integral_congr fun s hs => ?_)
    have hn : (0 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [uIcc_of_le (by linarith)] at hs
    exact edgeDens_halfBall γ htx
      (lt_of_le_of_lt (Real.exp_le_exp.2 (neg_le_neg hs.1)) hj) K
  have hz : ∀ μ : Measure ℝ, ∫ t, f t ∂μ = ∫ t in I, f t ∂μ := fun μ =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
      image_eq_zero_of_notMem_tsupport fun h => hy (hfs h)).symm
  rw [hz (edgeSeq γ _ j), hz (lenSeq γ K j), hIr]

lemma chg_restrict (γ : ℝ) {U V W : Window} {f : ℂ → ℂ} (hWV : W ≤ V) (hf : Conf f V U)
    (h : Fld U) : chg γ W f h = restrictField W (chg γ V f h) := by
  have hid : Conf id W V := ⟨differentiableOn_id, injOn_id _, fun z hz => hWV hz⟩
  have h1 := chg_comp γ hf hid h
  rw [Function.comp_id] at h1
  rw [← h1]
  unfold chg
  rw [← IGBlueprint.Lib.N21_2.pullAdd_id_restrict hWV]
  refine IGBlueprint.Lib.N21_2Fin.pullAdd_congr_window _ (fun _ _ => rfl) (fun z _ => ?_)
  simp [corr]

/-! ## One point of a bank -/

lemma local_length (γ : ℝ) (h : PlaneField) (A : Curve) {F : SphereMap} {U : Region} {x0 y0 : Sph}
    (hF : ChordChart F U x0 y0) (hUA : U ⊆ A.traceᶜ) (hpole : pole ∈ A.trace)
    (hnt : A.trace.Nontrivial) {J : Set ℝ} (hJ : IsOpen J) {v : ℝ → ℝ} (hvc : ContinuousOn v J)
    (hvi : InjOn v J) (hvm : MapsTo v J (Ioo 0 1)) (hrun : ∀ y ∈ J, F (realPt y) = A.run (v y))
    (hne : ∀ y ∈ J, ∃ y' ∈ J, F (realPt y') ≠ F (realPt y))
    (hedge : ∀ (j : Side) (G : SphereMap) (I : Set ℝ) (u : ℝ → ℝ), ShoreChart A j G I u →
      EdgeRule γ hWin I (chg γ hWin (localCoord G) h))
    (hcommon : IsCommonLength γ h A (wallLen γ h A)) {x : ℝ} (hx : x ∈ J) :
    ∃ ρ > 0, Ioo (x - ρ) (x + ρ) ⊆ J ∧ ∃ m : Measure ℝ,
      QuantumZipper.IsVagueLimitOnR (Ioo (x - ρ) (x + ρ)) (lenSeq γ (chg γ hWin (localCoord F) h)) m ∧
      ∀ B ⊆ Ioo (x - ρ) (x + ρ), MeasurableSet B → m B = wallLen γ h A (v '' B) := by
  have hHo : IsOpen QH := isOpen_lt continuous_const Complex.continuous_im
  have hFc : ContinuousOn F (closure half) := hF.1.2
  have hFb : BijOn F half U := hF.1.1.2.2.1
  -- the component off the one wall which contains the piece
  have hIhalf : pt Complex.I ∈ half := ⟨Complex.I, by show 0 < Complex.I.im; simp, rfl⟩
  set z0 := F (pt Complex.I) with hz0
  have hz0U : z0 ∈ U := hFb.mapsTo hIhalf
  set V := connectedComponentIn A.traceᶜ z0 with hV
  have hUV : U ⊆ V := hF.1.1.2.1.2.isPreconnected.subset_connectedComponentIn hz0U hUA
  have hVA : V ⊆ A.traceᶜ := connectedComponentIn_subset _ _
  have hfin : V ⊆ planeRegion := fun p hp => by
    have : p ≠ pole := fun e => hVA hp (e ▸ hpole)
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 this
    exact ⟨w, mem_univ _, hw⟩
  -- two points of the wall on its boundary, and a chart of it
  have hcl : ∀ y ∈ J, F (realPt y) ∈ closure V \ V := fun y hy => by
    refine ⟨closure_mono hUV ?_, fun hm => hVA hm ?_⟩
    · have := hFc.image_closure (mem_image_of_mem F (mem_closure_half y))
      rwa [hFb.image_eq] at this
    · rw [hrun y hy]
      exact ⟨v y, Ioo_subset_Icc_self (hvm hy), rfl⟩
  obtain ⟨y1, hy1, hy1x⟩ := hne x hx
  set a0 := F (realPt x) with ha0
  set b0 := F (realPt y1) with hb0
  have hKc : IsCompact A.trace := by
    rw [IGBlueprint.Lib.N77_3Fin.trace_range]
    exact isCompact_range A.rep.continuous
  have hKn : IsConnected A.trace := by
    rw [IGBlueprint.Lib.N77_3Fin.trace_range]
    exact isConnected_range A.rep.continuous
  obtain ⟨G, hG⟩ := IGBlueprint.Lib.N77_3Fin.exists_chordChart hKc hKn hnt
    (IGBlueprint.Lib.N77_3Fin.locConn_trace A) (U := V) ⟨z0, hUA hz0U, rfl⟩ (hcl x hx) (hcl y1 hy1)
    (Ne.symm hy1x)
  have hGc : ContinuousOn G (closure half) := hG.1.2
  have hGb : BijOn G half V := hG.1.1.2.2.1
  -- the two charts in coordinates
  obtain ⟨hfv, hfd, hfi⟩ := chart_coord hF (hUV.trans hfin)
  obtain ⟨hgv, hgd, hgi⟩ := chart_coord hG hfin
  set f := localCoord F with hf
  set g0 := localCoord G with hg0
  have himg : ∀ z ∈ QH, f z ∈ g0 '' QH := fun z hz => by
    obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := hGb.surjOn (hUV (hFb.mapsTo (mem_image_of_mem pt hz)))
    exact ⟨w, hw, OnePoint.coe_injective ((hgv w hw).symm.trans (e.trans (hfv z hz)))⟩
  set E := univalentOPH hHo hgd hgi with hE
  set φ : ℂ → ℂ := fun z => E.symm (f z) with hφ
  have hgφ : ∀ z ∈ QH, g0 (φ z) = f z := fun z hz =>
    univalentOPH_apply_symm_apply hHo hgd hgi (himg z hz)
  have hφH : ∀ z ∈ QH, φ z ∈ QH := fun z hz => (univalentOPH hHo hgd hgi).map_target (himg z hz)
  have hφd : DifferentiableOn ℂ φ QH :=
    (differentiableOn_univalentOPH_symm hHo hgd hgi).comp hfd fun z hz => himg z hz
  have hφi : InjOn φ QH := fun z hz w hw e => hfi hz hw (by rw [← hgφ z hz, ← hgφ w hw, e])
  have hFG : ∀ z ∈ QH, F (pt z) = G (pt (φ z)) := fun z hz => by
    rw [hfv z hz, hgv _ (hφH z hz), hgφ z hz]
  -- a half disk at `x` on which the change of chart becomes real
  have hcont : Continuous fun y : ℝ => F (pt (y : ℂ)) :=
    hFc.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
      mem_closure_half
  have hN : IsOpen (J ∩ {y : ℝ | F (pt (y : ℂ)) ≠ b0}) := hJ.inter (isOpen_ne_fun hcont continuous_const)
  obtain ⟨r, hr, hrN⟩ := Metric.isOpen_iff.1 hN x ⟨hx, Ne.symm hy1x⟩
  have hreal : ∀ y : ℝ, (y : ℂ) ∈ Metric.ball (x : ℂ) r → y ∈ J ∧ F (pt (y : ℂ)) ≠ b0 := by
    intro y hy
    rw [Metric.mem_ball, Complex.isometry_ofReal.dist_eq] at hy
    exact hrN (Metric.mem_ball.2 hy)
  have hne' : ∀ y : ℝ, (𝓝[QH] (y : ℂ)).NeBot := fun y => by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have : QH = {z : ℂ | (0 : ℝ) < z.im} := rfl
    rw [this, Complex.closure_setOfPred_lt_im]
    simp
  have hlim : ∀ y : ℝ, (y : ℂ) ∈ Metric.ball (x : ℂ) r →
      Tendsto (fun z => (φ z).im) (𝓝[QH] (y : ℂ)) (𝓝 0) := by
    intro y hy
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    by_contra hcon
    have hfr : ∃ᶠ z in 𝓝[QH] (y : ℂ), ε ≤ (φ z).im := by
      refine (not_eventually.1 hcon).mp (eventually_nhdsWithin_of_forall fun z hz hn => ?_)
      have hpos : 0 < (φ z).im := hφH z hz
      rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hn
      exact not_lt.1 hn
    have := frequently_iff_neBot.1 hfr
    set l := 𝓝[QH] (y : ℂ) ⊓ 𝓟 {z | ε ≤ (φ z).im} with hl
    set W := Ultrafilter.of l with hW
    have hWl : (W : Filter ℂ) ≤ l := Ultrafilter.of_le l
    have hWH : (W : Filter ℂ) ≤ 𝓝[QH] (y : ℂ) := hWl.trans inf_le_left
    have hWε : ∀ᶠ z in (W : Filter ℂ), ε ≤ (φ z).im := hWl (mem_inf_of_right (mem_principal_self _))
    have hWQ : ∀ᶠ z in (W : Filter ℂ), z ∈ QH := hWH self_mem_nhdsWithin
    obtain ⟨p, -, hp⟩ := (isCompact_univ (X := Sph)).ultrafilter_le_nhds
      (Ultrafilter.map (fun z => pt (φ z)) W) (by simp)
    have hpt : Tendsto (fun z => pt (φ z)) (W : Filter ℂ) (𝓝 p) := hp
    have hmem : ∀ᶠ z in (W : Filter ℂ), pt (φ z) ∈ pt '' {w : ℂ | ε ≤ w.im} := by
      filter_upwards [hWε] with z hz
      exact ⟨_, hz, rfl⟩
    have hpcl : p ∈ closure (pt '' {w : ℂ | ε ≤ w.im}) := mem_closure_of_tendsto hpt hmem
    have hsub : pt '' {w : ℂ | ε ≤ w.im} ⊆ half := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨w, lt_of_lt_of_le hε hw, rfl⟩
    have hpc : p ∈ closure half := closure_mono hsub hpcl
    have h1 : Tendsto (fun z => G (pt (φ z))) (W : Filter ℂ) (𝓝 (G p)) := by
      refine (hGc p hpc).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hpt, ?_⟩)
      filter_upwards [hmem] with z hz
      exact subset_closure (hsub hz)
    have h2 : Tendsto (fun z => G (pt (φ z))) (W : Filter ℂ) (𝓝 (F (pt (y : ℂ)))) := by
      refine ((tendsto_chart hFc y).mono_left hWH).congr' ?_
      filter_upwards [hWQ] with z hz
      exact hFG z hz
    have hGp : G p = F (pt (y : ℂ)) := tendsto_nhds_unique h1 h2
    by_cases hpp : p = pole
    · apply (hreal y hy).2
      rw [← hGp, hpp]
      exact hG.2.2
    · obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hpp
      have hw : ε ≤ w.im := by
        have h3 : w ∈ closure {w : ℂ | ε ≤ w.im} := by
          rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
          exact hpcl
        rwa [(isClosed_le continuous_const Complex.continuous_im).closure_eq] at h3
      have hwV : G (pt w) ∈ V := hGb.mapsTo ⟨w, lt_of_lt_of_le hε hw, rfl⟩
      refine hVA hwV ?_
      change G (pt w) = F (pt (y : ℂ)) at hGp
      have hyJ := (hreal y hy).1
      rw [hGp, show F (pt (y : ℂ)) = A.run (v y) from hrun y hyJ]
      exact ⟨v y, Ioo_subset_Icc_self (hvm hyJ), rfl⟩
  obtain ⟨Φ, hΦd, hΦe, hΦr, hΦi⟩ := reflect_injOn (φ := φ) (x := x) hr (hφd.mono inter_subset_right)
    (hφi.mono inter_subset_right) (fun z hz => hφH z hz.2) hlim
  set g : ℝ → ℝ := fun t => (Φ t).re with hg
  have hball : ∀ t : ℝ, t ∈ Ioo (x - r) (x + r) → (t : ℂ) ∈ Metric.ball (x : ℂ) r := fun t ht => by
    rw [Metric.mem_ball, Complex.isometry_ofReal.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hΦg : ∀ t ∈ Ioo (x - r) (x + r), Φ t = (g t : ℂ) := fun t ht =>
    Complex.ext (by simp [hg]) (by simpa using hΦr t (hball t ht))
  have hΦc : ∀ t ∈ Ioo (x - r) (x + r), ContinuousAt Φ (t : ℂ) := fun t ht =>
    (hΦd.differentiableAt (Metric.isOpen_ball.mem_nhds (hball t ht))).continuousAt
  have hgc : ContinuousOn g (Ioo (x - r) (x + r)) := fun t ht =>
    (Complex.continuous_re.continuousAt.comp
      ((hΦc t ht).comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have hΦφ : ∀ t ∈ Ioo (x - r) (x + r), Tendsto φ (𝓝[QH] (t : ℂ)) (𝓝 (g t : ℂ)) := by
    intro t ht
    have h1 : Tendsto Φ (𝓝[QH] (t : ℂ)) (𝓝 (g t : ℂ)) := by
      rw [← hΦg t ht]
      exact (hΦc t ht).tendsto.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (hball t ht))] with z hz hzb
    exact hΦe ⟨hzb, hz⟩
  have hFGr : ∀ t ∈ Ioo (x - r) (x + r), F (realPt t) = G (realPt (g t)) := by
    intro t ht
    have := hne' t
    refine tendsto_nhds_unique (tendsto_chart hFc t) ?_
    have h1 : Tendsto (fun z => G (pt (φ z))) (𝓝[QH] (t : ℂ)) (𝓝 (G (pt (g t : ℂ)))) := by
      refine (hGc _ (mem_closure_half (g t))).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact (OnePoint.continuous_coe.tendsto _).comp (hΦφ t ht)
      · exact eventually_nhdsWithin_of_forall fun z hz =>
          subset_closure (mem_image_of_mem _ (hφH z hz))
    refine h1.congr' (eventually_nhdsWithin_of_forall fun z hz => ?_)
    exact (hFG z hz).symm
  -- the chart of the component read on the image of a smaller interval
  set I := Ioo (x - r / 2) (x + r / 2) with hI
  have hlohi : x - r / 2 < x + r / 2 := by linarith
  have hIcc : Icc (x - r / 2) (x + r / 2) ⊆ Ioo (x - r) (x + r) :=
    Icc_subset_Ioo (by linarith) (by linarith)
  have hIr : I ⊆ Ioo (x - r) (x + r) := Ioo_subset_Icc_self.trans hIcc
  have hIJ : I ⊆ J := fun t ht => (hreal t (hball t (hIr ht))).1
  have hgi' : InjOn g I := hΦi.mono hIr
  set I' := g '' I with hI'
  obtain ⟨p, q, hpq, hI'pq⟩ : ∃ p q, p < q ∧ I' = Ioo p q := by
    rcases (hgc.mono hIcc).strictMonoOn_of_injOn_Icc' hlohi.le (hΦi.mono hIcc) with hm | hm
    · refine ⟨g (x - r / 2), g (x + r / 2),
        hm (left_mem_Icc.2 hlohi.le) (right_mem_Icc.2 hlohi.le) hlohi, ?_⟩
      refine Subset.antisymm ?_ (intermediate_value_Ioo hlohi.le (hgc.mono hIcc))
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨hm (left_mem_Icc.2 hlohi.le) (Ioo_subset_Icc_self ht) ht.1,
        hm (Ioo_subset_Icc_self ht) (right_mem_Icc.2 hlohi.le) ht.2⟩
    · refine ⟨g (x + r / 2), g (x - r / 2),
        hm (left_mem_Icc.2 hlohi.le) (right_mem_Icc.2 hlohi.le) hlohi, ?_⟩
      refine Subset.antisymm ?_ (intermediate_value_Ioo' hlohi.le (hgc.mono hIcc))
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨hm (Ioo_subset_Icc_self ht) (right_mem_Icc.2 hlohi.le) ht.2,
        hm (left_mem_Icc.2 hlohi.le) (Ioo_subset_Icc_self ht) ht.1⟩
  set w : ℝ → ℝ := Function.invFunOn g I with hw
  have hwI : ∀ ξ ∈ I', w ξ ∈ I ∧ g (w ξ) = ξ := fun ξ hξ =>
    ⟨Function.invFunOn_mem hξ, Function.invFunOn_eq hξ⟩
  have hwg : ∀ t ∈ I, w (g t) = t := fun t ht => hgi'.leftInvOn_invFunOn ht
  have hwc : ContinuousOn w I' := by
    refine continuousOn_iff_isClosed.2 fun C hC =>
      ⟨g '' (C ∩ Icc (x - r / 2) (x + r / 2)),
        ((isCompact_Icc.inter_left hC).image_of_continuousOn
          (hgc.mono (inter_subset_right.trans hIcc))).isClosed, ?_⟩
    ext ξ
    constructor
    · rintro ⟨hC', hξ⟩
      exact ⟨⟨w ξ, ⟨hC', Ioo_subset_Icc_self (hwI ξ hξ).1⟩, (hwI ξ hξ).2⟩, hξ⟩
    · rintro ⟨⟨c, hc, rfl⟩, hξ⟩
      refine ⟨?_, hξ⟩
      have : w (g c) = c := hΦi (hIr (hwI _ hξ).1) (hIcc hc.2) (hwI _ hξ).2
      show w (g c) ∈ C
      rw [this]
      exact hc.1
  set u : ℝ → ℝ := fun ξ => v (w ξ) with hu
  have huc : ContinuousOn u I' := (hvc.mono hIJ).comp hwc fun ξ hξ => (hwI ξ hξ).1
  have hui : InjOn u I' := fun ξ hξ η hη e => by
    have := hvi (hIJ (hwI ξ hξ).1) (hIJ (hwI η hη).1) e
    rw [← (hwI ξ hξ).2, ← (hwI η hη).2, this]
  have hshore : ∃ i, ShoreChart A i G I' u := by
    have hmk : ∀ i : Side, i.select (StrictMonoOn u I') (StrictAntiOn u I') → ShoreChart A i G I' u :=
      fun i hi =>
      { comp := ⟨V, ⟨z0, hUA hz0U, rfl⟩, hG.1⟩
        isOpen := hI'pq ▸ isOpen_Ioo
        conn := hI'pq ▸ ordConnected_Ioo
        cont := huc
        mono := hi
        maps := fun ξ hξ => hvm (hIJ (hwI ξ hξ).1)
        value := fun ξ hξ => by
          have h1 := hFGr _ (hIr (hwI ξ hξ).1)
          rw [(hwI ξ hξ).2, hrun _ (hIJ (hwI ξ hξ).1)] at h1
          exact h1.symm }
    have hm : StrictMonoOn u I' ∨ StrictAntiOn u I' := by
      rw [hI'pq] at huc hui ⊢
      exact huc.strictMonoOn_of_injOn_Ioo hpq hui
    rcases hm with hm | hm
    · exact ⟨.left, hmk .left (by simpa [Side.select] using hm)⟩
    · exact ⟨.right, hmk .right (by simpa [Side.select] using hm)⟩
  obtain ⟨i, hi⟩ := hshore
  -- the rule of the length in this chart, pulled back by the change of chart
  have hpts : points (halfBallW x r) = Metric.ball (x : ℂ) r ∩ QH := rfl
  have hφc : Conf φ (halfBallW x r) hWin :=
    ⟨hφd.mono (hpts ▸ inter_subset_right), hφi.mono (hpts ▸ inter_subset_right),
      fun z hz => hφH z (hpts ▸ hz).2⟩
  have hflat : FlatEdge (halfBallW x r) I := by
    refine ⟨isOpen_Ioo, fun t ht => ⟨r / 2, by linarith, ?_⟩⟩
    have hsub : Metric.ball (t : ℂ) (r / 2) ⊆ Metric.ball (x : ℂ) r := by
      refine Metric.ball_subset_ball' ?_
      rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq]
      have : |t - x| < r / 2 := by
        rw [abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      linarith
    rw [hpts]
    ext z
    exact ⟨fun hz => ⟨hz.2, hz.1.2⟩, fun hz => ⟨⟨hsub hz.1, hz.2⟩, hz.1⟩⟩
  have hchart : EdgeChart φ (halfBallW x r) hWin I I' g := by
    refine ⟨hφc, hflat, fun t ht => ⟨mem_image_of_mem _ ht, ?_⟩⟩
    exact (hΦφ t (hIr ht)).mono_left (nhdsWithin_mono _ (hpts ▸ inter_subset_right))
  set k := chg γ hWin g0 h with hk
  obtain ⟨hv1, -, hv3⟩ := hedge i G I' u hi (fun _ => 0) continuousOn_const (halfBallW x r) φ I g hchart
  rw [IGBlueprint.Lib.N25_2.regular_zero, add_zero, ← hk] at hv1 hv3
  have hg0c : Conf g0 hWin ⊤ := ⟨hgd, hgi, fun _ _ => trivial⟩
  have hfc : Conf f hWin ⊤ := ⟨hfd, hfi, fun _ _ => trivial⟩
  have hchg : chg γ (halfBallW x r) φ k = restrictField (halfBallW x r) (chg γ hWin f h) := by
    have hle : halfBallW x r ≤ hWin := inf_le_right
    rw [hk, chg_comp γ hg0c hφc h, ← chg_restrict γ (W := halfBallW x r) hle hfc h]
    have he : EqOn (g0 ∘ φ) f (points (halfBallW x r)) := fun z hz => hgφ z (hpts ▸ hz).2
    refine IGBlueprint.Lib.N21_2Fin.pullAdd_congr_window _ he fun z hz => ?_
    have : deriv (g0 ∘ φ) z = deriv f z :=
      Filter.EventuallyEq.deriv_eq (he.eventuallyEq_of_mem ((halfBallW x r).isOpen.mem_nhds hz))
    simp only [corr, this]
  rw [hchg] at hv1 hv3
  set m := edgeLen γ I (restrictField (halfBallW x r) (chg γ hWin f h)) with hm
  have hlen := halfBall_vague γ hr (chg γ hWin f h) hv1
  have hxI : x - r / 2 < x ∧ x < x + r / 2 := ⟨by linarith, by linarith⟩
  refine ⟨r / 2, by linarith, hIJ, m, hlen, fun B hB hBm => ?_⟩
  have h1 : m B = qLenOn γ I' k (g '' B) := by
    rw [hv3 B hB hBm, edgeLen_half]
    simp
  have h2 := (hcommon i).2 G I' u hi
  have huI : u '' I' = v '' I := by
    ext a
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      exact ⟨w ξ, (hwI ξ hξ).1, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨g t, mem_image_of_mem _ ht, by simp only [hu]; rw [hwg t ht]⟩
  have hvB : MeasurableSet (v '' B) :=
    hBm.image_of_continuousOn_injOn (hvc.mono (hB.trans hIJ)) (hvi.mono (hB.trans hIJ))
  have hI'm : MeasurableSet I' := hI'pq ▸ measurableSet_Ioo
  have h3 := congrArg (fun μ : Measure ℝ => μ (v '' B)) h2
  rw [Measure.restrict_apply hvB, huI, inter_eq_left.2 (image_mono hB),
    Measure.map_apply_of_aemeasurable (huc.aemeasurable hI'm) hvB,
    Measure.restrict_apply' hI'm] at h3
  have h4 : u ⁻¹' (v '' B) ∩ I' = g '' B := by
    ext ξ
    constructor
    · rintro ⟨⟨t, ht, e⟩, hξ⟩
      have : t = w ξ := hvi (hIJ (hB ht)) (hIJ (hwI ξ hξ).1) e
      exact ⟨t, ht, this ▸ (hwI ξ hξ).2⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨t, ht, ?_⟩, mem_image_of_mem _ (hB ht)⟩
      simp only [hu]
      rw [hwg t (hB ht)]
  rw [h4] at h3
  rw [h1, h3]

/-! ## Both banks of a piece -/

lemma bank_length (γ : ℝ) (h : PlaneField) (A : Side → Curve) {F : SphereMap} {U : Region}
    (a b : Side → ℝ) (u : Side → ℝ → ℝ) (x0 y0 : Side → Sph)
    (hF : ∀ s, ChordChart F U (x0 s) (y0 s)) (hrun : ∀ s, RunsAlong F s (A s) (a s) (b s) (u s))
    (hUA : ∀ s, U ⊆ (A s).traceᶜ) (hfinish : ∀ s, (A s).finish = pole)
    (hstart : ∀ s, (A s).start ≠ pole)
    (hsimple : ∀ s, wallLen γ h (A s) {t ∈ unitInterval | (A s).run t ∈ (A s).multiple} = 0)
    (hcommon : ∀ s, IsCommonLength γ h (A s) (wallLen γ h (A s)))
    (hpos : ∀ s, ∀ c d, 0 ≤ c → c < d → d ≤ 1 → 0 < wallLen γ h (A s) (Ioo c d))
    (hfinite : ∀ s, ∀ d < 1, wallLen γ h (A s) (Iic d) < ⊤)
    (hedge : ∀ (s j : Side) (G : SphereMap) (I : Set ℝ) (w : ℝ → ℝ), ShoreChart (A s) j G I w →
      EdgeRule γ hWin I (chg γ hWin (localCoord G) h)) (s : Side) :
    (bankLen γ (chg γ hWin (localCoord F) h) s).map (u s) =
      (wallLen γ h (A s)).restrict (Ioo (a s) (b s)) := by
  set K := chg γ hWin (localCoord F) h with hK
  set v : Side → ℝ → ℝ := fun s y => u s (s.sign * y) with hv
  have hsign : ∀ s : Side, s.sign * s.sign = 1 := fun s => by cases s <;> norm_num [Side.sign]
  have hJo : ∀ s : Side, IsOpen s.ray := fun s =>
    isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have hmaps : ∀ s : Side, MapsTo (fun y => s.sign * y) s.ray (Ioi 0) := fun s y hy => hy
  have hvc : ∀ s, ContinuousOn (v s) s.ray := fun s =>
    (hrun s).2.2.2.1.comp (continuous_const.mul continuous_id).continuousOn (hmaps s)
  have hvi : ∀ s, InjOn (v s) s.ray := fun s y hy z hz e => by
    have := (hrun s).2.2.2.2.1.injOn (hmaps s hy) (hmaps s hz) e
    dsimp only at this
    calc y = s.sign * (s.sign * y) := by rw [← mul_assoc, hsign, one_mul]
      _ = s.sign * (s.sign * z) := by rw [this]
      _ = z := by rw [← mul_assoc, hsign, one_mul]
  have himage : ∀ s, v s '' s.ray = Ioo (a s) (b s) := fun s => by
    rw [← (hrun s).2.2.2.2.2.1]
    ext c
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨s.sign * y, hy, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      have e : s.sign * (s.sign * t) = t := by rw [← mul_assoc, hsign, one_mul]
      refine ⟨s.sign * t, ?_, by simp only [hv, e]⟩
      show 0 < s.sign * (s.sign * t)
      rw [e]; exact ht
  have hsub : ∀ s, Ioo (a s) (b s) ⊆ Ioo (0 : ℝ) 1 := fun s =>
    Ioo_subset_Ioo (hrun s).1 (hrun s).2.2.1
  have hvm : ∀ s, MapsTo (v s) s.ray (Ioo 0 1) := fun s y hy =>
    hsub s (himage s ▸ mem_image_of_mem _ hy)
  have hval : ∀ s, ∀ y ∈ s.ray, F (realPt y) = (A s).run (v s y) := fun s y hy => by
    have := (hrun s).2.2.2.2.2.2 (s.sign * y) hy
    rwa [← mul_assoc, hsign, one_mul] at this
  have hfin : ∀ s, pole ∈ (A s).trace := fun s =>
    ⟨1, ⟨zero_le_one, le_rfl⟩, hfinish s⟩
  have hnt : ∀ s, (A s).trace.Nontrivial := fun s =>
    ⟨(A s).start, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, pole, hfin s, hstart s⟩
  -- a wall is not constant on a bank
  have hne : ∀ s : Side, ∀ y ∈ s.ray, ∃ y' ∈ s.ray, F (realPt y') ≠ F (realPt y) := by
    intro s y hy
    by_contra hcon
    push Not at hcon
    have hab : a s < b s := (hrun s).2.1
    have hconst : ∀ t ∈ Ioo (a s) (b s), (A s).run t = F (realPt y) := fun t ht => by
      obtain ⟨y', hy', rfl⟩ := himage s ▸ ht
      rw [← hval s y' hy', hcon y' hy']
    have hmult : Ioo (a s) (b s) ⊆ {t ∈ unitInterval | (A s).run t ∈ (A s).multiple} := by
      intro t ht
      refine ⟨Ioo_subset_Icc_self (hsub s ht), ?_⟩
      have hinf : ((A s).times ((A s).run t)).Infinite := by
        refine (Ioo_infinite hab).mono fun t' ht' => ⟨Ioo_subset_Icc_self (hsub s ht'), ?_⟩
        rw [hconst t' ht', hconst t ht]
      show 1 < ((A s).times ((A s).run t)).encard
      rw [hinf.encard_eq]
      exact WithTop.one_lt_top
    exact (hpos s _ _ (hrun s).1 hab (hrun s).2.2.1).ne'
      (measure_mono_null hmult (hsimple s))
  -- the wall length carried to the line
  have hemb : ∀ s : Side, MeasurableEmbedding (s.ray.domRestrict (v s)) := fun s =>
    (hvc s).measurableEmbedding (hJo s).measurableSet (hvi s)
  set μs : Side → Measure ℝ := fun s =>
    ((wallLen γ h (A s)).comap (s.ray.domRestrict (v s))).map Subtype.val with hμs
  have hμ : ∀ (s : Side) (B : Set ℝ), MeasurableSet B → μs s B = wallLen γ h (A s) (v s '' (s.ray ∩ B)) := by
    intro s B hB
    simp only [hμs]
    rw [Measure.map_apply measurable_subtype_coe hB, (hemb s).comap_apply]
    congr 1
    ext c
    constructor
    · rintro ⟨⟨y, hy⟩, hyB, rfl⟩
      exact ⟨y, ⟨hy, hyB⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hyB⟩, rfl⟩
      exact ⟨⟨y, hy⟩, hyB, rfl⟩
  have hdisj : ∀ (s s' : Side), s ≠ s' → ∀ y ∈ s.ray, y ∉ s'.ray := by
    intro s s' hss y hy hy'
    change 0 < s.sign * y at hy
    change 0 < s'.sign * y at hy'
    cases s <;> cases s' <;> first
      | exact hss rfl
      | (simp only [Side.sign] at hy hy'; linarith)
  set μ := μs .left + μs .right with hμdef
  have hsplit : ∀ (s : Side) (B : Set ℝ), MeasurableSet B → B ⊆ s.ray →
      μ B = wallLen γ h (A s) (v s '' B) := by
    intro s B hB hBs
    have h0 : ∀ s', s' ≠ s → μs s' B = 0 := fun s' hs' => by
      rw [hμ s' B hB]
      have : s'.ray ∩ B = ∅ := eq_empty_of_forall_notMem fun y hy =>
        hdisj s' s hs' y hy.1 (hBs hy.2)
      rw [this, image_empty, measure_empty]
    have h1 : μs s B = wallLen γ h (A s) (v s '' B) := by
      rw [hμ s B hB, inter_eq_right.2 hBs]
    rw [hμdef, Measure.add_apply]
    cases s
    · rw [h1, h0 .right (by decide), add_zero]
    · rw [h1, h0 .left (by decide), zero_add]
  have hμfin : ∀ C : Set ℝ, IsCompact C → C ⊆ {0}ᶜ → μ C < ⊤ := by
    intro C hC hC0
    have hone : ∀ s, μs s C < ⊤ := by
      intro s
      rw [hμ s C hC.measurableSet]
      have hcl : s.ray ∩ C = {y | 0 ≤ s.sign * y} ∩ C := by
        ext y
        refine ⟨fun hy => ⟨le_of_lt (show 0 < s.sign * y from hy.1), hy.2⟩, fun hy => ⟨?_, hy.2⟩⟩
        refine lt_of_le_of_ne (show 0 ≤ s.sign * y from hy.1) fun e => hC0 hy.2 ?_
        have : s.sign ≠ 0 := by cases s <;> norm_num [Side.sign]
        exact (mul_eq_zero.1 e.symm).resolve_left this
      have hcomp : IsCompact (s.ray ∩ C) := by
        rw [hcl]
        exact hC.inter_left (isClosed_le continuous_const (continuous_const.mul continuous_id))
      have himc : IsCompact (v s '' (s.ray ∩ C)) :=
        hcomp.image_of_continuousOn ((hvc s).mono inter_subset_left)
      rcases (v s '' (s.ray ∩ C)).eq_empty_or_nonempty with he | he
      · rw [he, measure_empty]; exact ENNReal.zero_lt_top
      obtain ⟨d, hd, hmax⟩ := himc.exists_isGreatest he
      have hd1 : d < 1 := by
        obtain ⟨y, hy, rfl⟩ := hd
        exact (hvm s hy.1).2
      exact lt_of_le_of_lt (measure_mono fun c hc => hmax hc) (hfinite s d hd1)
    rw [hμdef, Measure.add_apply]
    exact ENNReal.add_lt_top.2 ⟨hone .left, hone .right⟩
  have h0o : IsOpen ({0}ᶜ : Set ℝ) := isClosed_singleton.isOpen_compl
  have hray : ∀ s : Side, s.ray ⊆ {0}ᶜ := fun s y hy e => by
    change 0 < s.sign * y at hy
    rw [mem_singleton_iff.1 e, mul_zero] at hy
    exact lt_irrefl _ hy
  have hglue : QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ K) (μ.restrict {0}ᶜ) := by
    refine isVagueLimitOnR_of_local h0o (finite_lenSeq γ K) hμfin fun x hx => ?_
    obtain ⟨s, hs⟩ : ∃ s : Side, x ∈ s.ray := by
      rcases lt_or_gt_of_ne (show x ≠ 0 from hx) with hx' | hx'
      · exact ⟨.left, show 0 < Side.left.sign * x by simp only [Side.sign]; linarith⟩
      · exact ⟨.right, show 0 < Side.right.sign * x by simp only [Side.sign]; linarith⟩
    obtain ⟨ρ, hρ, hIJ, m, hm, hmB⟩ := local_length γ h (A s) (hF s) (hUA s) (hfin s) (hnt s)
      (hJo s) (hvc s) (hvi s) (hvm s) (hval s) (hne s) (hedge s) (hcommon s) hs
    refine ⟨Ioo (x - ρ) (x + ρ), isOpen_Ioo, ⟨by linarith, by linarith⟩, hIJ.trans (hray s), ?_⟩
    have e : μ.restrict (Ioo (x - ρ) (x + ρ)) = m := by
      refine Measure.ext fun B hB => ?_
      rw [Measure.restrict_apply hB,
        hsplit s _ (hB.inter measurableSet_Ioo) (inter_subset_right.trans hIJ),
        ← hmB _ inter_subset_right (hB.inter measurableSet_Ioo)]
      exact measure_inter_conull hm.1
    rw [e]
    exact hm
  have hq : qLen γ K = μ.restrict {0}ᶜ := by
    have H : ∃ ν, QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ K) ν := ⟨_, hglue⟩
    unfold qLen qLenOn
    split_ifs
    exact QuantumZipper.LocalRule.isVagueLimitOnR_unique h0o H.choose_spec hglue
  -- push to the time of the wall
  set u' : ℝ → ℝ := (Ioi (0 : ℝ)).piecewise (u s) (fun _ => 0) with hu'
  have hu'm : Measurable u' := by
    classical
    exact (hrun s).2.2.2.1.measurable_piecewise continuousOn_const measurableSet_Ioi
  have hae : u s =ᵐ[bankLen γ K s] u' := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    rw [hu', piecewise_eq_of_mem _ _ _ ht]
  rw [Measure.map_congr hae]
  refine Measure.ext fun B hB => ?_
  have hsm : Measurable fun x : ℝ => s.sign * x := measurable_const_mul _
  unfold bankLen
  rw [Measure.map_apply hu'm hB, Measure.restrict_apply (hu'm hB),
    Measure.map_apply hsm ((hu'm hB).inter measurableSet_Ioi), hq]
  set S := (fun x : ℝ => s.sign * x) ⁻¹' (u' ⁻¹' B ∩ Ioi 0) with hS
  have hSm : MeasurableSet S := hsm ((hu'm hB).inter measurableSet_Ioi)
  have hSray : S ⊆ s.ray := fun y hy => hy.2
  rw [Measure.restrict_apply hSm, inter_eq_left.2 (hSray.trans (hray s)), hsplit s S hSm hSray,
    Measure.restrict_apply hB, ← himage s]
  congr 1
  have hu'v : ∀ y ∈ s.ray, u' (s.sign * y) = v s y := fun y hy => by
    rw [hu', piecewise_eq_of_mem _ _ _ (show s.sign * y ∈ Ioi (0 : ℝ) from hy)]
  ext c
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h1 : u' (s.sign * y) ∈ B := hy.1
    rw [hu'v y (hSray hy)] at h1
    exact ⟨h1, mem_image_of_mem _ (hSray hy)⟩
  · rintro ⟨hc, y, hy, rfl⟩
    refine ⟨y, ⟨?_, hy⟩, rfl⟩
    show u' (s.sign * y) ∈ B
    rw [hu'v y hy]
    exact hc

/-! ## The statement -/

theorem wallShores_of (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hgood : RootGood γ P h ξ)
    (hedge : ∀ᵐ x ∂P, ∀ (i j : Side) (F : SphereMap) (J : Set ℝ) (u : ℝ → ℝ),
      ShoreChart (walk (γ ^ 2) (quantumCurve γ (h x) (ξ x)) 0 i) j F J u →
        EdgeRule γ hWin J (chg γ hWin (localCoord F) (h x))) :
    WallShores γ P h ξ := by
  filter_upwards [hgood, hedge] with x ⟨S, h0, hg⟩ he
  intro η q e d hd m hm s
  obtain ⟨⟨l', g⟩, hg'⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨l, h', c, hr, hp, hchg⟩ := hd.1 m l' g hg'
  simp only [RawChain.single] at hr
  split_ifs at hr
  have hq : q = (h', c) := congrArg Prod.snd (Option.some.inj hr)
  have h1 : h' = h x := (congrArg Prod.fst hq).symm
  have h2 : c = q.2 := (congrArg Prod.snd hq).symm
  rw [h2] at hp
  have hfield : fieldAt d.out m = chg γ hWin (localCoord (d.piece m).F) (h x) := by
    simp only [fieldAt, hg', Option.map_some, Option.getD_some]
    rw [hchg, h1]
  rw [hfield]
  have hw : ∀ s : Side, ∃ i, halfWalls e q.2 s = walk (γ ^ 2) η 0 i := by
    intro s
    have : ∀ i : Side, q.2 (sideOf i) = walk (γ ^ 2) η 0 i := fun i => by
      cases i <;> rfl
    exact ⟨_, this _⟩
  choose i hi using hw
  have hchart := fun s => (hp.2 s).1
  refine bank_length γ (h x) (halfWalls e q.2) (d.piece m).a (d.piece m).b (d.piece m).u _ _
    hchart (fun s => (hp.2 s).2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ s
  · intro s z hz hzA
    obtain ⟨w0, -, hU⟩ := hp.1
    rw [hU] at hz
    have hz' := (connectedComponentIn_subset _ _ hz).2
    cases s
    · exact hz' (Or.inl hzA)
    · exact hz' (Or.inr hzA)
  · intro s; rw [hi s]; exact (hg.ends 0 h0 (i s)).2.1
  · intro s
    rw [hi s, (hg.ends 0 h0 (i s)).1]
    exact OnePoint.coe_ne_infty _
  · intro s; rw [hi s]; exact hg.simple 0 h0 (i s)
  · intro s; rw [hi s]; exact (hg.common 0 h0 (i s)).1
  · intro s; rw [hi s]; exact (hg.common 0 h0 (i s)).2.2.1
  · intro s; rw [hi s]; exact (hg.common 0 h0 (i s)).2.2.2.1
  · intro s j G I w hw
    rw [hi s] at hw
    exact he (i s) j G I w hw

end MoT.Pf.S19_N1
