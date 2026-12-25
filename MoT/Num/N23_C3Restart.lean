import MoT.Num.N23_C3RestartDef
import QuantumZipper.Proofs.Loewner.CoreArc1
import QuantumZipper.Proofs.Thm11.ExtMeasCont
import QuantumZipper.Proofs.RS.TipB
import QuantumZipper.Proofs.RS.TraceMain
import QuantumZipper.Proofs.RS.TraceShift
import QuantumZipper.Proofs.RS.OnePointFinalKoebe
import QuantumZipper.Proofs.RS.KoebeLoewnerTime
import QuantumZipper.Proofs.Thm11.ForwardClock
import QuantumZipper.Proofs.Zipper.FieldLawlerMeas
import QuantumZipper.Proofs.Zipper.ESMLMeas4
import QuantumZipper.Proofs.Probability.StrongMarkov
import QuantumZipper.Proofs.Probability.GermZeroOne
import QuantumZipper.Proofs.Thm18.G1PkgTrace
import QuantumZipper.Proofs.Thm18.LWFarCondMain
import QuantumZipper.Proofs.Thm18.G4TraceNull2Scale

/-! # The restart of the chord at a fixed clock time

The chord is restarted at the first time at which the logarithm of the conformal radius seen from `z` reaches a given level.
The strong Markov property makes the later curve a new chordal curve, independent of the past, and the distortion estimate
for univalent maps (a hypothesis here) compares the discs about `z` with discs about the image of `z`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real
open QuantumZipper

namespace MoT.N23
namespace Restart

/-- A Brownian motion with all paths continuous and started at zero. -/
structure Good {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) : Prop where
  brownian : IsBrownianReal B P
  meas : ∀ t, Measurable (B t)
  cont : ∀ ω, Continuous (B · ω)
  zero : ∀ ω, B 0 ω = 0

lemma cont_drive (κ : ℝ) {Ω : Type} {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (h : Continuous (B · ω)) :
    Continuous (drive κ B ω) := by
  unfold drive; exact continuous_const.mul (h.comp continuous_real_toNNReal)

lemma zero_drive (κ : ℝ) {Ω : Type} {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (h : B 0 ω = 0) : drive κ B ω 0 = 0 := by
  simp [drive, h]

/-! ## The trace -/

lemma ae_tendsto {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ8 : κ < 8) :
    ∀ᵐ ω ∂P, ContinuousOn (sleTrace κ B ω) (Ici 0) ∧ ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun y : ℝ => fwdMapInv (drive κ B ω) t (y * Complex.I)) (𝓝[>] 0) (𝓝 (sleTrace κ B ω t)) := by
  obtain ⟨δ, hδ, h⟩ := RS.ae_sleTrace_good hB hκ0 hκ8
  filter_upwards [h] with ω hω
  obtain ⟨_, hc, hb⟩ := hω
  refine ⟨hc, fun t ht => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge t
  obtain ⟨C, hC⟩ := hb N
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun y : ℝ => C * y ^ δ) (Eventually.of_forall fun y => norm_nonneg _) ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with y hy
    exact hC t ⟨ht, hN⟩ y hy
  · have h1 := ((Real.continuousAt_rpow_const 0 δ (Or.inr hδ.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul C
    simpa [Real.zero_rpow hδ.ne'] using h1

/-- The paths for which the curve comes within `r Im w` of `w`, read on a countable set of times. -/
def HitSet (κ r : ℝ) : Set (ℂ × (ℝ≥0 → ℝ)) :=
  {p | ∃ q : ℚ, 0 ≤ q ∧ ‖p.1 - Thm18Asm.G1Pkg.traceSel κ p.2 q‖ < r * p.1.im}

lemma measurableSet_hitSet (κ r : ℝ) : MeasurableSet (HitSet κ r) := by
  have h : HitSet κ r = ⋃ q : ℚ, ⋃ _ : 0 ≤ q,
      {p : ℂ × (ℝ≥0 → ℝ) | ‖p.1 - Thm18Asm.G1Pkg.traceSel κ p.2 q‖ < r * p.1.im} := by
    ext p; simp [HitSet]
  rw [h]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => measurableSet_lt ?_ ?_
  · exact (measurable_fst.sub (((measurable_pi_apply (q : ℝ)).comp
      (Thm18Asm.G1Pkg.measurable_traceSel κ)).comp measurable_snd)).norm
  · exact measurable_const.mul (Complex.measurable_im.comp measurable_fst)

lemma measurable_path {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hG : Good P B) :
    Measurable fun ω t => B t ω :=
  measurable_pi_iff.2 hG.meas

lemma ae_hit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hG : Good P B)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ8 : κ < 8) :
    ∀ᵐ ω ∂P, ∀ (w : ℂ) (r : ℝ),
      (w, fun t => B t ω) ∈ HitSet κ r ↔ infDist w (sleTrace κ B ω '' Ici 0) < r * w.im := by
  filter_upwards [ae_tendsto hG.brownian hκ0 hκ8] with ω hω w r
  have hsel : ∀ t : ℝ, 0 ≤ t → Thm18Asm.G1Pkg.traceSel κ (fun t => B t ω) t = sleTrace κ B ω t := fun t ht =>
    (Thm18Asm.G1Pkg.traceSel_eq (hG.cont ω) (hG.zero ω) ht).trans rfl
  rw [infDist_lt_iff (nonempty_Ici.image _)]
  constructor
  · rintro ⟨q, hq, h⟩
    have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
    refine ⟨sleTrace κ B ω q, ⟨q, hq', rfl⟩, ?_⟩
    rw [dist_eq_norm, ← hsel _ hq']
    exact h
  · rintro ⟨y, ⟨t, ht, rfl⟩, h⟩
    have ht0 : (0 : ℝ) ≤ t := ht
    have hc : ContinuousWithinAt (fun x => dist w (sleTrace κ B ω x)) (Ici 0) t :=
      (continuousWithinAt_const (b := w)).dist (hω.1 t ht)
    obtain ⟨δ, hδ, H⟩ := Metric.continuousWithinAt_iff.1 hc (r * w.im - dist w (sleTrace κ B ω t)) (by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + δ by linarith)
    have hq0 : (0 : ℝ) ≤ q := ht0.trans hq1.le
    refine ⟨q, by exact_mod_cast hq0, ?_⟩
    have h2 := H (x := (q : ℝ)) hq0 (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
    rw [Real.dist_eq] at h2
    have h3 := (abs_lt.1 h2).2
    rw [← dist_eq_norm, hsel _ hq0]
    linarith

lemma real_hit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hG : Good P B)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ8 : κ < 8) (w : ℂ) (r : ℝ) :
    (P.map fun ω t => B t ω).real (Prod.mk w ⁻¹' HitSet κ r) =
      P.real {ω | infDist w (sleTrace κ B ω '' Ici 0) < r * w.im} := by
  rw [map_measureReal_apply (measurable_path hG) (measurable_prodMk_left (measurableSet_hitSet κ r))]
  refine measureReal_congr ?_
  filter_upwards [ae_hit hG hκ0 hκ8] with ω h
  exact propext (h w r)

lemma hitProb_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hG : Good P B)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ8 : κ < 8) (φ r : ℝ) :
    hitProb κ P B φ r = (P.map fun ω t => B t ω).real (Prod.mk (Complex.exp (φ * Complex.I)) ⁻¹' HitSet κ r) := by
  rw [real_hit hG hκ0 hκ8, hitProb, Complex.exp_ofReal_mul_I_im]

lemma measurable_hitProb {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hG : Good P B) {κ : ℝ} (hκ0 : 0 < κ) (hκ8 : κ < 8) (r : ℝ) :
    Measurable fun φ => hitProb κ P B φ r := by
  simp_rw [hitProb_eq hG hκ0 hκ8]
  have h := measurable_measure_prodMk_left (ν := P.map fun ω t => B t ω) (measurableSet_hitSet κ r)
  have h2 : Measurable fun φ : ℝ => Complex.exp (φ * Complex.I) := by fun_prop
  exact (h.comp h2).ennreal_toReal

/-! ## Brownian scaling -/

lemma hit_scale {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hG : Good P B) {κ : ℝ} (hκ0 : 0 < κ) (hκ8 : κ < 8) {w : ℂ} (hw : 0 < w.im) (r : ℝ) :
    (P.map fun ω t => B t ω).real (Prod.mk w ⁻¹' HitSet κ r) = hitProb κ P B (Complex.arg w) r := by
  set l : ℝ := ‖w‖ with hl
  have hl0 : 0 < l := norm_pos_iff.2 fun h => by rw [h] at hw; simp at hw
  set B2 : ℝ≥0 → Ω → ℝ := Thm18Asm.G4TraceNull2.scaledBM l B with hB2
  have hG2 : Good P B2 :=
    { brownian := Thm18Asm.G4TraceNull2.isBrownianReal_scaledBM hG.brownian hl0
      meas := fun t => measurable_const.mul (hG.meas _)
      cont := fun ω => continuous_const.mul ((hG.cont ω).comp (continuous_const.mul continuous_id))
      zero := fun ω => by simp [hB2, Thm18Asm.G4TraceNull2.scaledBM, hG.zero] }
  have hlaw : (P.map fun ω t => B t ω) = P.map fun ω t => B2 t ω :=
    GermZeroOne.map_path_eq_of_isPreBrownianReal hG.brownian.toIsPreBrownianReal hG2.brownian.toIsPreBrownianReal
      hG.meas hG2.meas
  set e : ℂ := Complex.exp (Complex.arg w * Complex.I) with he
  have hwe : (l : ℂ) * e = w := Complex.norm_mul_exp_arg_mul_I w
  have heim : e.im = Real.sin (Complex.arg w) := Complex.exp_ofReal_mul_I_im _
  have heim' : w.im = l * e.im := by rw [← hwe, Complex.im_ofReal_mul]
  have hdrive : ∀ ω, drive κ B2 ω = fun u => drive κ B ω (l ^ 2 * u) / l := by
    intro ω; funext u
    have h1 : √(((l ^ 2).toNNReal : ℝ≥0) : ℝ) = l := by
      rw [Real.coe_toNNReal _ (sq_nonneg l), Real.sqrt_sq hl0.le]
    have h2 : (l ^ 2).toNNReal * u.toNNReal = (l ^ 2 * u).toNNReal := (Real.toNNReal_mul (sq_nonneg l)).symm
    simp only [drive, hB2, Thm18Asm.G4TraceNull2.scaledBM, h1, h2]
    ring
  have htr : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → sleTrace κ B2 ω t = sleTrace κ B ω (l ^ 2 * t) / l := by
    filter_upwards [ae_tendsto hG.brownian hκ0 hκ8] with ω hω t ht
    have h := (RS.trace_scale (cont_drive κ (hG.cont ω)) (zero_drive κ (hG.zero ω)) hl0 ht
      (hω.2 (l ^ 2 * t) (by positivity))).2
    unfold sleTrace
    rw [hdrive]
    exact h
  have hdist : ∀ a : ℂ, ‖e - a / l‖ = ‖w - a‖ / l := by
    intro a
    have h1 : e - a / l = (w - a) / l := by
      have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl0.ne'
      rw [← hwe]; field_simp
    rw [h1, norm_div, Complex.norm_real, Real.norm_of_nonneg hl0.le]
  have key : ∀ᵐ ω ∂P, (infDist w (sleTrace κ B ω '' Ici 0) < r * w.im ↔
      infDist e (sleTrace κ B2 ω '' Ici 0) < r * e.im) := by
    filter_upwards [htr] with ω h
    rw [infDist_lt_iff (nonempty_Ici.image _), infDist_lt_iff (nonempty_Ici.image _)]
    have hmul : ∀ a : ℂ, (‖e - a / l‖ < r * e.im ↔ ‖w - a‖ < r * w.im) := by
      intro a
      rw [hdist, div_lt_iff₀ hl0, heim']
      constructor <;> intro h <;> linarith
    constructor
    · rintro ⟨y, ⟨t, ht, rfl⟩, hy⟩
      have ht0 : (0 : ℝ) ≤ t := ht
      have ht' : (0 : ℝ) ≤ t / l ^ 2 := by positivity
      refine ⟨_, ⟨t / l ^ 2, ht', rfl⟩, ?_⟩
      rw [dist_eq_norm, h _ ht', mul_div_cancel₀ t (pow_ne_zero 2 hl0.ne'), hmul]
      rwa [dist_eq_norm] at hy
    · rintro ⟨y, ⟨t, ht, rfl⟩, hy⟩
      have ht0 : (0 : ℝ) ≤ t := ht
      have ht' : (0 : ℝ) ≤ l ^ 2 * t := by positivity
      refine ⟨_, ⟨l ^ 2 * t, ht', rfl⟩, ?_⟩
      rw [dist_eq_norm, ← hmul, ← h _ ht0, ← dist_eq_norm]
      exact hy
  rw [real_hit hG hκ0 hκ8, hitProb, ← he, ← heim]
  have h2 : P.real {ω | infDist e (sleTrace κ B2 ω '' Ici 0) < r * e.im} =
      P.real {ω | infDist e (sleTrace κ B ω '' Ici 0) < r * e.im} := by
    rw [← real_hit hG2 hκ0 hκ8, ← real_hit hG hκ0 hκ8, hlaw]
  rw [← h2]
  refine measureReal_congr ?_
  filter_upwards [key] with ω h
  exact propext h

/-! ## The stopping time -/

/-- `z` is swallowed, or the logarithm of the conformal radius has reached the level `L`. -/
def Reached (κ : ℝ) {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (z : ℂ) (L : ℝ) (t : ℝ≥0) (ω : Ω) : Prop :=
  z ∈ fwdHull (drive κ B ω) t ∨ FwdClock.fwdLogCR (drive κ B ω) t z ≤ L

/-- The first time at which `Reached` holds, cut off at `N`. -/
def stopT (κ : ℝ) {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (z : ℂ) (L : ℝ) (N : ℕ) (ω : Ω) : ℝ≥0 :=
  sInf (insert (N : ℝ≥0) {u | Reached κ B z L u ω})

section Path

variable {W : ℝ → ℝ} {z : ℂ}

lemma not_mem_fwdHull_iff (hW : Continuous W) (hz : 0 < z.im) {t : ℝ} (ht : 0 ≤ t) :
    z ∉ fwdHull W t ↔ 0 < (fwdMap W t z).im := by
  constructor
  · intro h
    exact (FwdHolo.mapsTo_fwdMap hW ht (show z ∈ H \ fwdHull W t from ⟨hz, h⟩))
  · intro h hmem
    have hsol : ∃ u, IsForwardSol W z t u := by
      by_contra hc
      rw [fwdMap, dif_neg hc] at h
      simp at h
    obtain ⟨u, hu⟩ := hsol
    have hlt : ENNReal.ofReal t < swallowTime W z := by
      rcases ht.eq_or_lt with rfl | ht0
      · simpa using swallowTime_pos hW hz
      have hne : (Icc (0 : ℝ) t).Nonempty := nonempty_Icc.2 ht
      obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn hne hu.1.norm
      have hm : 0 < ‖u x‖ := norm_pos_iff.2 (hu.2 x hx).1
      obtain ⟨S, hS, v, hv⟩ := CoreArc.exists_isForwardSol_beyond hW hz ht0 hm
        (fun s hs => ⟨u, isForwardSol_restrict hu hs.1 hs.2.le⟩)
        (fun s hs => by rw [fwdMap_eq hW hz hu ⟨hs.1, hs.2.le⟩]; exact hmin ⟨hs.1, hs.2.le⟩)
      exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (ht0.trans hS)).2 hS)
        (ofReal_le_swallowTime (ht.trans hS.le) ⟨v, hv⟩)
    exact (not_le.2 hlt) hmem.2

lemma clock_facts (hW : Continuous W) (hz : 0 < z.im) {t : ℝ} (ht : 0 ≤ t) (h : z ∉ fwdHull W t) :
    ContinuousOn (fun s => FwdClock.fwdLogCR W s z) (Icc 0 t) ∧
      StrictAntiOn (fun s => FwdClock.fwdLogCR W s z) (Icc 0 t) := by
  have hsol := exists_isForwardSol_of_not_mem_fwdHull ht (show z ∈ H from hz) h
  have hd := fun s hs => FwdClock.hasDerivWithinAt_fwdLogCR hW hz hsol (t := s) hs
  have hc : ContinuousOn (fun s => FwdClock.fwdLogCR W s z) (Icc 0 t) := fun s hs => (hd s hs).continuousWithinAt
  refine ⟨hc, strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 t) hc
    (f' := fun s => -4 * (fwdMap W s z).im ^ 2 / ‖fwdMap W s z‖ ^ 4)
    (fun s hs => (hd s (interior_subset hs)).mono interior_subset) fun s hs => ?_⟩
  have hs' : s ∈ Icc (0 : ℝ) t := interior_subset hs
  have him : 0 < (fwdMap W s z).im :=
    QuantumZipper.Thm11Asm.MeasCont.fwdMap_im_pos_of_not_mem_fwdHull hW hz ht h hs'
  have hn : 0 < ‖fwdMap W s z‖ := norm_pos_iff.2 fun h0 => by rw [h0] at him; simp at him
  have : 0 < 4 * (fwdMap W s z).im ^ 2 / ‖fwdMap W s z‖ ^ 4 := by positivity
  rw [neg_mul, neg_div]
  linarith

lemma clock_zero (hW : Continuous W) (hW0 : W 0 = 0) (hz : 0 < z.im) :
    z ∉ fwdHull W 0 ∧ FwdClock.fwdLogCR W 0 z = Real.log z.im := by
  have h0 : z ∉ fwdHull W 0 := fun h => by
    have := swallowTime_pos hW hz
    exact (not_le.2 this) (by simpa using h.2)
  refine ⟨h0, ?_⟩
  obtain ⟨u, hu⟩ := exists_isForwardSol_of_not_mem_fwdHull le_rfl (show z ∈ H from hz) h0
  have h1 : fwdMap W 0 z = z := by
    rw [fwdMap_eq hW hz hu ⟨le_rfl, le_rfl⟩, (hu.2 0 ⟨le_rfl, le_rfl⟩).2]
    simp [hW0]
  simp [FwdClock.fwdLogCR, logDerivFwd, h1]

end Path

section Stop

variable {κ : ℝ} {Ω : Type} {B : ℝ≥0 → Ω → ℝ} {z : ℂ} {L : ℝ}

lemma reached_mono (hc : ∀ ω, Continuous (B · ω)) (hz : 0 < z.im) {ω : Ω} {s t : ℝ≥0} (hst : s ≤ t)
    (h : Reached κ B z L s ω) : Reached κ B z L t ω := by
  by_cases ht : z ∈ fwdHull (drive κ B ω) t
  · exact Or.inl ht
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  rcases h with h | h
  · exact absurd (fwdHull_mono.1 hst' h) ht
  refine Or.inr (le_trans ?_ h)
  exact (clock_facts (cont_drive κ (hc ω)) hz t.coe_nonneg ht).2.antitoneOn ⟨s.coe_nonneg, hst'⟩
    ⟨t.coe_nonneg, le_rfl⟩ hst'

lemma reached_of_Ioo (hc : ∀ ω, Continuous (B · ω)) (hz : 0 < z.im) {ω : Ω} {t b : ℝ≥0} (htb : t < b)
    (h : ∀ u ∈ Ioo t b, Reached κ B z L u ω) : Reached κ B z L t ω := by
  by_cases ht : z ∈ fwdHull (drive κ B ω) t
  · exact Or.inl ht
  refine Or.inr ?_
  have hW := cont_drive κ (hc ω)
  have hlt : ENNReal.ofReal t < swallowTime (drive κ B ω) z :=
    not_le.1 fun hle => ht ⟨hz, hle⟩
  obtain ⟨r, hr0, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
  have htr : (t : ℝ) < r := (ENNReal.ofReal_lt_ofReal_iff'.1 hr1).1
  set m : ℝ := min r b with hm
  have htm : (t : ℝ) < m := lt_min htr (by exact_mod_cast htb)
  have hrK : z ∉ fwdHull (drive κ B ω) r := fun hh => (not_le.2 hr2) hh.2
  have hcont := (clock_facts hW hz hr0 hrK).1
  have h1 : Tendsto (fun s => FwdClock.fwdLogCR (drive κ B ω) s z) (𝓝[Ioo (t : ℝ) m] t)
      (𝓝 (FwdClock.fwdLogCR (drive κ B ω) t z)) :=
    (hcont t ⟨t.coe_nonneg, htr.le⟩).mono_left
      (nhdsWithin_mono _ fun s hs => ⟨t.coe_nonneg.trans hs.1.le, hs.2.le.trans (min_le_left _ _)⟩)
  have : (𝓝[Ioo (t : ℝ) m] (t : ℝ)).NeBot := left_nhdsWithin_Ioo_neBot htm
  refine le_of_tendsto h1 (eventually_nhdsWithin_of_forall fun s hs => ?_)
  have hs0 : (0 : ℝ) ≤ s := t.coe_nonneg.trans hs.1.le
  have hsr : s ≤ r := hs.2.le.trans (min_le_left _ _)
  have hu : (s.toNNReal : ℝ) = s := Real.coe_toNNReal _ hs0
  have hmem : s.toNNReal ∈ Ioo t b := by
    refine ⟨?_, ?_⟩
    · exact_mod_cast (show (t : ℝ) < s.toNNReal by rw [hu]; exact hs.1)
    · exact_mod_cast (show (s.toNNReal : ℝ) < b by rw [hu]; exact hs.2.trans_le (min_le_right _ _))
  rcases h _ hmem with hh | hh
  · rw [hu] at hh
    exact absurd (fwdHull_mono.1 hsr hh) hrK
  · rwa [hu] at hh

lemma stopT_le_iff (hc : ∀ ω, Continuous (B · ω)) (hz : 0 < z.im) (N : ℕ) (ω : Ω) (t : ℝ≥0) :
    stopT κ B z L N ω ≤ t ↔ (N : ℝ≥0) ≤ t ∨ Reached κ B z L t ω := by
  have hbdd : BddBelow (insert (N : ℝ≥0) {u | Reached κ B z L u ω}) := OrderBot.bddBelow _
  constructor
  · intro h
    by_cases hN : (N : ℝ≥0) ≤ t
    · exact Or.inl hN
    refine Or.inr (reached_of_Ioo hc hz (not_le.1 hN) fun u hu => ?_)
    obtain ⟨x, hx, hxu⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) (lt_of_le_of_lt h hu.1)
    rcases hx with rfl | hx
    · exact absurd (hxu.trans hu.2) (lt_irrefl _)
    · exact reached_mono hc hz hxu.le hx
  · rintro (h | h)
    · exact (csInf_le hbdd (mem_insert _ _)).trans h
    · exact csInf_le hbdd (mem_insert_of_mem _ h)

lemma stopT_eq {N M : ℕ} (hNM : N ≤ M) {ω : Ω} (h : Reached κ B z L N ω) :
    stopT κ B z L M ω = stopT κ B z L N ω := by
  have hbdd : ∀ S : Set ℝ≥0, BddBelow S := fun S => OrderBot.bddBelow S
  have key : ∀ K : ℕ, N ≤ K → stopT κ B z L K ω = sInf {u | Reached κ B z L u ω} := by
    intro K hK
    refine le_antisymm (le_csInf ⟨_, h⟩ fun x hx => csInf_le (hbdd _) (mem_insert_of_mem _ hx))
      (le_csInf (insert_nonempty _ _) fun x hx => ?_)
    rcases hx with rfl | hx
    · exact (csInf_le (hbdd _) h).trans (by exact_mod_cast hK)
    · exact csInf_le (hbdd _) hx
  rw [key M hNM, key N le_rfl]

end Stop

/-! ## Measurability before the stopping time -/

/-- `f_t(w)`. -/
def flow (κ : ℝ) {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (w : ℂ) (ω : Ω) : ℂ :=
  fwdMap (drive κ B ω) t w

lemma measurable_flow {κ : ℝ} {Ω : Type} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous (B · ω))
    (t : ℝ≥0) (hm : ∀ u ≤ t, Measurable (B u)) {w : ℂ} (hw : 0 < w.im) : Measurable (flow κ B t w) := by
  let p : Ω → C(Icc (0 : ℝ) t, ℝ) := fun ω =>
    ⟨fun u => B (u : ℝ).toNNReal ω, (hc ω).comp (continuous_real_toNNReal.comp continuous_subtype_val)⟩
  have hp : Measurable p := ContinuousMap.measurable_iff_eval.2 fun u =>
    hm _ (Real.toNNReal_le_iff_le_coe.2 u.2.2)
  have h : flow κ B t w = (fun f => fwdMap (CharFun.Wof κ t t.coe_nonneg f) t w) ∘ p := by
    funext ω
    refine fwdMap_congr_drive (cont_drive κ (hc ω)) (CharFun.continuous_Wof κ t t.coe_nonneg (p ω)) hw
      t.coe_nonneg fun r hr => ?_
    change drive κ B ω r = Real.sqrt κ * p ω (projIcc (0 : ℝ) t t.coe_nonneg r)
    rw [projIcc_of_mem t.coe_nonneg hr]
    rfl
  rw [h]
  exact (ESM.measurable_fwdMap_Wof κ t t.coe_nonneg hw).comp hp

lemma measurableSet_reached {κ : ℝ} {Ω : Type} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, Continuous (B · ω)) (t : ℝ≥0) (hm : ∀ u ≤ t, Measurable (B u)) {z : ℂ} (hz : 0 < z.im) (L : ℝ) :
    MeasurableSet {ω | Reached κ B z L t ω} := by
  set h : ℕ → ℂ := fun n => (((n : ℝ) + 1)⁻¹ : ℝ) with hh
  set D : Ω → ℂ := fun ω => limUnder atTop fun n => (flow κ B t (z + h n) ω - flow κ B t z ω) / h n with hD
  have hf0 := measurable_flow (κ := κ) hc t hm hz
  have hfn : ∀ n, Measurable (flow κ B t (z + h n)) := fun n =>
    measurable_flow hc t hm (by simpa [hh, -Complex.ofReal_inv, Complex.add_im, Complex.ofReal_im] using hz)
  have hDm : Measurable D :=
    (StronglyMeasurable.limUnder fun n => (((hfn n).sub hf0).div_const (h n)).stronglyMeasurable).measurable
  have heq : {ω | Reached κ B z L t ω} = {ω | 0 < (flow κ B t z ω).im}ᶜ ∪
      ({ω | 0 < (flow κ B t z ω).im} ∩ {ω | Real.log (flow κ B t z ω).im - Real.log ‖D ω‖ ≤ L}) := by
    ext ω
    have hW := cont_drive κ (hc ω)
    have hiff := not_mem_fwdHull_iff hW hz t.coe_nonneg
    by_cases hmem : z ∈ fwdHull (drive κ B ω) t
    · have hn : ¬ 0 < (flow κ B t z ω).im := fun h0 => hiff.2 h0 hmem
      exact iff_of_true (Or.inl hmem) (Or.inl hn)
    have hpos : 0 < (flow κ B t z ω).im := hiff.1 hmem
    have hder := FwdHolo.hasDerivAt_fwdMap hW t.coe_nonneg (show z ∈ H \ fwdHull (drive κ B ω) t from ⟨hz, hmem⟩)
    have hDe : D ω = Complex.exp (logDerivFwd (drive κ B ω) t z) := by
      refine Tendsto.limUnder_eq ?_
      have h0 : Tendsto h atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
        · have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
            simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
          rw [Complex.ofReal_zero] at h2
          exact h2
        · have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
          exact Complex.ofReal_ne_zero.2 this.ne'
      have h3 := hder.tendsto_slope_zero.comp h0
      refine h3.congr fun n => ?_
      simp only [Function.comp, smul_eq_mul, flow]
      rw [div_eq_inv_mul]
    have hX : FwdClock.fwdLogCR (drive κ B ω) t z = Real.log (flow κ B t z ω).im - Real.log ‖D ω‖ := by
      rw [hDe, Complex.norm_exp, Real.log_exp]
      rfl
    constructor
    · rintro (h1 | h1)
      · exact absurd h1 hmem
      · exact Or.inr ⟨hpos, show _ ≤ L by rwa [← hX]⟩
    · rintro (h1 | ⟨_, h1⟩)
      · exact absurd hpos h1
      · exact Or.inr (show _ ≤ L by rw [hX]; exact h1)
  have hS : MeasurableSet {ω | 0 < (flow κ B t z ω).im} :=
    measurableSet_lt measurable_const (Complex.measurable_im.comp hf0)
  rw [heq]
  refine hS.compl.union (hS.inter (measurableSet_le ?_ measurable_const))
  exact (Real.measurable_log.comp (Complex.measurable_im.comp hf0)).sub (Real.measurable_log.comp hDm.norm)

/-! ## The restart -/

/-- A time just below `x` on the dyadic grid of mesh `2^{-n}`. -/
def down (n : ℕ) (x : ℝ≥0) : ℝ≥0 := (⌊x * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n

lemma down_le (n : ℕ) (x : ℝ≥0) : down n x ≤ x := by
  unfold down
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le (zero_le)

lemma tendsto_down (x : ℝ≥0) : Tendsto (fun n => down n x) atTop (𝓝 x) := by
  have h0 : Tendsto (fun n : ℕ => (x : ℝ) - (1 / 2 : ℝ) ^ n) atTop (𝓝 (x : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (x : ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  refine NNReal.tendsto_coe.1 (tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds (fun n => ?_)
    fun n => by exact_mod_cast down_le n x)
  have h1 : (x : ℝ) * 2 ^ n < (⌊x * 2 ^ n⌋₊ : ℝ) + 1 := by exact_mod_cast Nat.lt_floor_add_one (x * 2 ^ n)
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h3 : ((down n x : ℝ≥0) : ℝ) = (⌊x * 2 ^ n⌋₊ : ℝ) / 2 ^ n := by simp [down]
  change (x : ℝ) - (1 / 2 : ℝ) ^ n ≤ ((down n x : ℝ≥0) : ℝ)
  rw [h3, le_div_iff₀ h2, sub_mul, ← mul_pow]
  norm_num
  linarith

set_option maxHeartbeats 1000000 in
/-- The restart at the first time the level is reached, for a motion with good paths. -/
lemma main {κ : ℝ} (hκ0 : 0 < κ) (hκ4 : κ < 4) {C : ℝ} (hC : 0 < C)
    (hQ5 : ∀ (f : ℂ → ℂ) (z : ℂ) (R : ℝ), 0 < R → DifferentiableOn ℂ f (ball z R) → InjOn f (ball z R) →
      ∀ e : ℝ, 0 < e → e ≤ R / 2 →
        ball (f z) (‖deriv f z‖ * e * (1 - C * e / R)) ⊆ f '' ball z e ∧
          f '' ball z e ⊆ ball (f z) (‖deriv f z‖ * e * (1 + C * e / R)))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hG : Good P B)
    {z : ℂ} (hz : 0 < z.im) (s : ℝ≥0) :
    ∃ (Θ : Ω → ℝ) (A : Set Ω), Measurable Θ ∧ MeasurableSet A ∧
      (∀ E : Set ℝ, MeasurableSet E → P (angleEvent κ B z s E) = P (A ∩ Θ ⁻¹' E)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ v : ℝ, v = ε / z.im * Real.exp (4 / κ * s) →
        v ≤ min (CA.Koebe.koebeCovConst / 2) (1 / (2 * (C / CA.Koebe.koebeCovConst))) →
        (∫ ω in A, hitProb κ P B (Θ ω) (v * (1 - C / CA.Koebe.koebeCovConst * v)) ∂P ≤
            P.real {ω | infDist z (sleTrace κ B ω '' Ici 0) < ε}) ∧
          P.real {ω | infDist z (sleTrace κ B ω '' Ici 0) < ε} ≤
            ∫ ω in A, hitProb κ P B (Θ ω) (v * (1 + C / CA.Koebe.koebeCovConst * v)) ∂P := by
  have hκ8 : κ < 8 := by linarith
  set c : ℝ := CA.Koebe.koebeCovConst with hcdef
  have hc0 : 0 < c := CA.Koebe.koebeCovConst_pos
  have hc1 : c ≤ 1 := by
    have h := RS.onePointC1_le_half
    unfold RS.onePointC1 at h
    rw [← hcdef] at h
    linarith
  set L : ℝ := Real.log z.im - 4 / κ * s with hL
  have hLle : L ≤ Real.log z.im := by
    have : (0 : ℝ) ≤ 4 / κ * s := by positivity
    rw [hL]; linarith
  have heL : Real.exp L = z.im * Real.exp (-(4 / κ * s)) := by
    rw [hL, sub_eq_add_neg, Real.exp_add, Real.exp_log hz]
  have heLle : Real.exp L ≤ z.im := (Real.exp_le_exp.2 hLle).trans_eq (Real.exp_log hz)
  -- the filtration and the stopping times
  set 𝓕 := FieldLawler.natFilt B hG.meas with h𝓕
  have hBm : ∀ t u : ℝ≥0, u ≤ t → Measurable[𝓕 t] (B u) := by
    intro t u hu
    have h1 : Measurable[𝓕 t] fun ω (r : Set.Iic t) => B r ω := comap_measurable _
    exact (measurable_pi_apply (⟨u, hu⟩ : Set.Iic t)).comp h1
  have hReach : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | Reached κ B z L t ω} := fun t =>
    @measurableSet_reached κ Ω (𝓕 t) B hG.cont t (hBm t) z hz L
  have hflow : ∀ t : ℝ≥0, Measurable[𝓕 t] (flow κ B t z) := fun t =>
    @measurable_flow κ Ω (𝓕 t) B hG.cont t (hBm t) z hz
  set σ : ℕ → Ω → ℝ≥0 := fun N => stopT κ B z L N with hσdef
  have hσle : ∀ N ω (t : ℝ≥0), σ N ω ≤ t ↔ (N : ℝ≥0) ≤ t ∨ Reached κ B z L t ω := fun N ω t =>
    stopT_le_iff hG.cont hz N ω t
  have hst : ∀ N, IsStoppingTime 𝓕 (fun ω => (σ N ω : WithTop ℝ≥0)) := by
    intro N t
    have h1 : {ω | (σ N ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = {ω | (N : ℝ≥0) ≤ t ∨ Reached κ B z L t ω} := by
      ext ω; simp only [mem_setOf_eq, WithTop.coe_le_coe, hσle]
    change MeasurableSet[𝓕 t] {ω | (σ N ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}
    rw [h1]
    by_cases h : (N : ℝ≥0) ≤ t
    · simp only [h, true_or, setOf_true]; exact MeasurableSet.univ
    · simp only [h, false_or]; exact hReach t
  set A : ℕ → Set Ω := fun N => {ω | Reached κ B z L N ω} with hAdef
  have hAm : ∀ N, MeasurableSet (A N) := fun N => 𝓕.le _ _ (hReach N)
  have hAmono : Monotone A := fun N M h ω hω => reached_mono hG.cont hz (by exact_mod_cast h) hω
  have hAσ : ∀ N, MeasurableSet[(hst N).measurableSpace] (A N) := by
    intro N
    rw [(hst N).measurableSet]
    refine ⟨le_iSup (fun t => 𝓕 t) (N : ℝ≥0) _ (hReach N), fun t => ?_⟩
    have h1 : {ω | (σ N ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = {ω | σ N ω ≤ t} := by
      ext ω; simp only [mem_setOf_eq, WithTop.coe_le_coe]
    change MeasurableSet[𝓕 t] (A N ∩ {ω | (σ N ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)})
    rw [h1]
    by_cases h : (N : ℝ≥0) ≤ t
    · have h2 : A N ∩ {ω | σ N ω ≤ t} = A N := inter_eq_left.2 fun ω _ => (hσle N ω t).2 (Or.inl h)
      rw [h2]; exact 𝓕.mono h _ (hReach N)
    · have h2 : A N ∩ {ω | σ N ω ≤ t} = {ω | Reached κ B z L t ω} := by
        ext ω
        simp only [mem_inter_iff, mem_setOf_eq, hσle, h, false_or, hAdef]
        exact ⟨fun h' => h'.2, fun h' => ⟨reached_mono hG.cont hz (not_le.1 h).le h', h'⟩⟩
      rw [h2]; exact hReach t
  -- the image of `z` at the stopping time
  set g : ℕ → ℕ → Ω → ℂ := fun N n ω => flow κ B (down n (σ N ω)) z ω with hgdef
  have hg : ∀ N n, Measurable[(hst N).measurableSpace] (g N n) := by
    intro N n U hU
    have h1 : g N n ⁻¹' U = ⋃ k : ℕ, ({ω | ⌊σ N ω * 2 ^ n⌋₊ = k} ∩ flow κ B ((k : ℝ≥0) / 2 ^ n) z ⁻¹' U) := by
      ext ω
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_setOf_eq, hgdef, down]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨k, hk, h⟩ => by rw [hk]; exact h⟩
    rw [h1]
    refine @MeasurableSet.iUnion Ω ℕ (hst N).measurableSpace _ _ fun k => ?_
    have hσm : Measurable[(hst N).measurableSpace] (σ N) := by
      have h2 := (hst N).measurable
      have h3 : Measurable fun x : WithTop ℝ≥0 => x.untopD 0 := WithTop.measurable_untopD 0
      exact h3.comp h2
    have hk : MeasurableSet[(hst N).measurableSpace] {ω | ⌊σ N ω * 2 ^ n⌋₊ = k} :=
      (Nat.measurable_floor.comp (hσm.mul_const _)) (measurableSet_singleton k)
    rw [(hst N).measurableSet] at hk ⊢
    refine ⟨hk.1.inter (le_iSup (fun t => 𝓕 t) _ _ (hflow _ hU)), fun t => ?_⟩
    change MeasurableSet[𝓕 t] (({ω | ⌊σ N ω * 2 ^ n⌋₊ = k} ∩ flow κ B ((k : ℝ≥0) / 2 ^ n) z ⁻¹' U) ∩
      {ω | (σ N ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)})
    rw [inter_right_comm]
    by_cases hkt : (k : ℝ≥0) / 2 ^ n ≤ t
    · exact (hk.2 t).inter (𝓕.mono hkt _ (hflow _ hU))
    · have h2 : {ω | ⌊σ N ω * 2 ^ n⌋₊ = k} ∩ {ω | (σ N ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = ∅ := by
        refine eq_empty_of_forall_notMem fun ω ⟨h3, h4⟩ => hkt ?_
        have h5 : σ N ω ≤ t := WithTop.coe_le_coe.1 h4
        have h6 := down_le n (σ N ω)
        unfold down at h6
        rw [show ⌊σ N ω * 2 ^ n⌋₊ = k from h3] at h6
        exact h6.trans h5
      rw [h2, empty_inter]
      exact @MeasurableSet.empty Ω (𝓕 t)
  set w : ℕ → Ω → ℂ := fun N ω => limUnder atTop fun n => g N n ω with hwdef
  have hwσ : ∀ N, Measurable[(hst N).measurableSpace] (w N) := by
    intro N
    letI : MeasurableSpace Ω := (hst N).measurableSpace
    exact (StronglyMeasurable.limUnder fun n => (hg N n).stronglyMeasurable).measurable
  have hwm : ∀ N, Measurable (w N) := fun N => (hwσ N).mono
    (((hst N).measurableSpace_le).trans le_rfl) le_rfl
  set wa : Ω → ℂ := fun ω => limUnder atTop fun N => w N ω with hwadef
  have hwa : ∀ N, ∀ ω ∈ A N, wa ω = w N ω := by
    intro N ω hω
    refine Tendsto.limUnder_eq (tendsto_nhds_of_eventually_eq ?_)
    filter_upwards [eventually_ge_atTop N] with M hM
    have h1 : σ M ω = σ N ω := stopT_eq hM hω
    simp only [hwdef, hgdef, h1]
  have hwam : Measurable wa := (StronglyMeasurable.limUnder fun N => (hwm N).stronglyMeasurable).measurable
  -- the later motion
  set B' : ℕ → ℝ≥0 → Ω → ℝ := fun N => StrongMarkov.smShift B (σ N) with hB'def
  have hind : ∀ t, Indep (𝓕 t) (MeasurableSpace.comap (StrongMarkov.smPath B (fun _ => t)) MeasurableSpace.pi) P :=
    StrongMarkov.indep_shift_of_le_past hG.brownian.toIsPreBrownianReal fun t => le_of_eq rfl
  have hσm' : ∀ N, Measurable (σ N) := fun N => StrongMarkov.measurable_of_isStoppingTime (hst N)
  have hG' : ∀ N, Good P (B' N) := fun N =>
    { brownian := StrongMarkov.isBrownianReal_smShift hG.brownian.toIsPreBrownianReal hG.cont hG.meas hind (hst N)
      meas := fun t => StrongMarkov.measurable_smShift hG.cont hG.meas (hσm' N) t
      cont := fun ω => ((hG.cont ω).comp (continuous_const.add continuous_id)).sub continuous_const
      zero := fun ω => by simp [hB'def, StrongMarkov.smShift] }
  set μ : Measure (ℝ≥0 → ℝ) := P.map fun ω t => B t ω with hμdef
  have hμ : ∀ N, (P.map fun ω t => B' N t ω) = μ := fun N =>
    GermZeroOne.map_path_eq_of_isPreBrownianReal (hG' N).brownian.toIsPreBrownianReal
      hG.brownian.toIsPreBrownianReal (hG' N).meas hG.meas
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff (measurable_path hG).aemeasurable).mpr inferInstance
  -- almost sure properties
  have hgood : ∀ᵐ ω ∂P, (∀ t : ℝ≥0, z ∉ fwdHull (drive κ B ω) t) ∧
      (∀ t : ℝ, 0 ≤ t → Tendsto (fun y : ℝ => fwdMapInv (drive κ B ω) t (y * Complex.I)) (𝓝[>] 0)
        (𝓝 (sleTrace κ B ω t))) ∧
      (∀ t : ℝ, 0 ≤ t → fwdHull (drive κ B ω) t = sleTrace κ B ω '' Ioc 0 t) ∧
      ∀ N : ℕ, (∀ t : ℝ, 0 ≤ t → Tendsto (fun y : ℝ => fwdMapInv (drive κ (B' N) ω) t (y * Complex.I)) (𝓝[>] 0)
          (𝓝 (sleTrace κ (B' N) ω t))) ∧
        (∀ t > (0 : ℝ), sleTrace κ (B' N) ω t ∈ H) ∧
        ∀ (x : ℂ) (r : ℝ), (x, fun t => B' N t ω) ∈ HitSet κ r ↔ infDist x (sleTrace κ (B' N) ω '' Ici 0) < r * x.im := by
    have h1 := RS.ae_forall_notMem_fwdHull hG.brownian hκ0 hκ4.le hz
    have h2 := ae_tendsto hG.brownian hκ0 hκ8
    have h3 := RS.ae_fwdHull_eq_sleTrace_image_of_le_four hG.brownian hκ0 hκ4.le
    have h4 : ∀ᵐ ω ∂P, ∀ N : ℕ, (∀ t : ℝ, 0 ≤ t → Tendsto
          (fun y : ℝ => fwdMapInv (drive κ (B' N) ω) t (y * Complex.I)) (𝓝[>] 0) (𝓝 (sleTrace κ (B' N) ω t))) ∧
        (∀ t > (0 : ℝ), sleTrace κ (B' N) ω t ∈ H) ∧
        ∀ (x : ℂ) (r : ℝ), (x, fun t => B' N t ω) ∈ HitSet κ r ↔
          infDist x (sleTrace κ (B' N) ω '' Ici 0) < r * x.im := by
      refine ae_all_iff.2 fun N => ?_
      filter_upwards [ae_tendsto (hG' N).brownian hκ0 hκ8,
        RS.ae_sleTrace_simple_of_le_four (hG' N).brownian hκ0 hκ4.le, ae_hit (hG' N) hκ0 hκ8] with ω a b d
      exact ⟨a.2, b.2, d⟩
    filter_upwards [h1, h2, h3, h4] with ω a b d e
    refine ⟨fun t ht => ?_, b.2, d, e⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (t : ℝ)
    exact a n (fwdHull_mono.1 hn ht)
  -- the state at the stopping time
  have hstate : ∀ (N : ℕ) (ω : Ω), (∀ t : ℝ≥0, z ∉ fwdHull (drive κ B ω) t) → ω ∈ A N →
      FwdClock.fwdLogCR (drive κ B ω) (σ N ω) z = L ∧ w N ω = fwdMap (drive κ B ω) (σ N ω) z := by
    intro N ω hns hω
    have hW := cont_drive κ (hG.cont ω)
    have hz0 := clock_zero (z := z) hW (zero_drive κ (hG.zero ω)) hz
    set τ := σ N ω with hτ
    have hcl := clock_facts hW hz τ.coe_nonneg (hns τ)
    have hτR : Reached κ B z L τ ω := by
      have h1 : σ N ω ≤ τ := le_rfl
      rcases (hσle N ω τ).1 h1 with h2 | h2
      · exact reached_mono hG.cont hz h2 hω
      · exact h2
    have hXτ : FwdClock.fwdLogCR (drive κ B ω) τ z ≤ L := hτR.resolve_left (hns τ)
    refine ⟨le_antisymm hXτ (not_lt.1 fun hlt => ?_), ?_⟩
    · have h1 : L ∈ Icc (FwdClock.fwdLogCR (drive κ B ω) τ z) (FwdClock.fwdLogCR (drive κ B ω) 0 z) :=
        ⟨hXτ, by rw [hz0.2]; exact hLle⟩
      obtain ⟨t, ht, hte⟩ := intermediate_value_Icc' τ.coe_nonneg hcl.1 h1
      have hu : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
      have h2 : σ N ω ≤ t.toNNReal := (hσle N ω _).2 (Or.inr (Or.inr (by rw [hu]; exact hte.le)))
      have h3 : (τ : ℝ) ≤ t := by rw [← hu]; exact_mod_cast h2
      have h4 : t = τ := le_antisymm ht.2 h3
      rw [h4] at hte
      exact absurd hte hlt.ne
    · refine Tendsto.limUnder_eq ?_
      have hsol := exists_isForwardSol_of_not_mem_fwdHull τ.coe_nonneg (show z ∈ H from hz) (hns τ)
      obtain ⟨u, hu⟩ := hsol
      have hcont : ContinuousOn (fun x : ℝ≥0 => fwdMap (drive κ B ω) x z) (Iic τ) := by
        refine (hu.1.comp NNReal.continuous_coe.continuousOn fun x hx => ?_).congr fun x hx => ?_
        · exact ⟨x.coe_nonneg, by exact_mod_cast (mem_Iic.1 hx)⟩
        · exact fwdMap_eq hW hz hu ⟨x.coe_nonneg, by exact_mod_cast (mem_Iic.1 hx)⟩
      have h1 : Tendsto (fun n => down n τ) atTop (𝓝[Iic τ] τ) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_down τ, Eventually.of_forall fun n => down_le n τ⟩
      exact (hcont τ (mem_Iic.2 le_rfl)).tendsto.comp h1
  -- the set `A` and the angle
  set Θ : Ω → ℝ := fun ω => Complex.arg (wa ω) with hΘ
  have hΘm : Measurable Θ := Complex.measurable_arg.comp hwam
  refine ⟨Θ, ⋃ N, A N, hΘm, MeasurableSet.iUnion hAm, ?_, ?_⟩
  · intro E _
    refine measure_congr ?_
    filter_upwards [hgood] with ω hω
    obtain ⟨hns, -, -, -⟩ := hω
    refine propext ?_
    change (∃ t : ℝ, 0 ≤ t ∧ z ∉ fwdHull (drive κ B ω) t ∧ FwdClock.fwdLogCR (drive κ B ω) t z = L ∧
      Complex.arg (fwdMap (drive κ B ω) t z) ∈ E) ↔ ω ∈ (⋃ N, A N) ∩ Θ ⁻¹' E
    constructor
    · rintro ⟨t, ht0, -, htL, htE⟩
      have hu : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht0
      have hR : Reached κ B z L t.toNNReal ω := Or.inr (by rw [hu]; exact htL.le)
      obtain ⟨N, hN⟩ := exists_nat_ge t.toNNReal
      have hAN : ω ∈ A N := reached_mono hG.cont hz hN hR
      obtain ⟨hX, hw⟩ := hstate N ω hns hAN
      have hσt : σ N ω ≤ t.toNNReal := (hσle N ω _).2 (Or.inr hR)
      have hσt' : (σ N ω : ℝ) ≤ t := by rw [← hu]; exact_mod_cast hσt
      have hcl := clock_facts (cont_drive κ (hG.cont ω)) hz ht0 (by rw [← hu]; exact hns _)
      have heq : (σ N ω : ℝ) = t :=
        hcl.2.injOn ⟨NNReal.coe_nonneg _, hσt'⟩ ⟨ht0, le_rfl⟩ (by rw [hX, htL])
      refine ⟨mem_iUnion.2 ⟨N, hAN⟩, ?_⟩
      change Complex.arg (wa ω) ∈ E
      rw [hwa N ω hAN, hw, heq]
      exact htE
    · rintro ⟨hA, hE⟩
      obtain ⟨N, hAN⟩ := mem_iUnion.1 hA
      obtain ⟨hX, hw⟩ := hstate N ω hns hAN
      refine ⟨σ N ω, NNReal.coe_nonneg _, hns _, hX, ?_⟩
      rw [← hw, ← hwa N ω hAN]
      exact hE
  intro ε hε v hv hvle
  have hv0 : 0 < v := by
    rw [hv]; exact mul_pos (div_pos hε hz) (Real.exp_pos _)
  have hvc : v ≤ c / 2 := hvle.trans (min_le_left _ _)
  have hKv : C / c * v ≤ 1 / 2 := by
    have h1 : v ≤ 1 / (2 * (C / c)) := hvle.trans (min_le_right _ _)
    have h2 : 0 < C / c := div_pos hC hc0
    have h3 := mul_le_mul_of_nonneg_left h1 h2.le
    have h4 : C / c * (1 / (2 * (C / c))) = 1 / 2 := by field_simp
    linarith
  set R : ℝ := c * Real.exp L with hR
  have hR0 : 0 < R := mul_pos hc0 (Real.exp_pos _)
  have hεv : ε = v * Real.exp L := by
    have h1 : Real.exp (4 / κ * s) * Real.exp (-(4 / κ * s)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc ε = ε / z.im * z.im * (Real.exp (4 / κ * s) * Real.exp (-(4 / κ * s))) := by
          rw [h1, mul_one, div_mul_cancel₀ _ hz.ne']
      _ = v * Real.exp L := by rw [hv, heL]; ring
  have hεR : ε ≤ R / 2 := by
    rw [hεv, hR]
    have := mul_le_mul_of_nonneg_right hvc (Real.exp_pos L).le
    linarith
  have hCR : C * ε / R = C / c * v := by
    rw [hεv, hR]
    have := (Real.exp_pos L).ne'
    field_simp
  -- what happens on `A N`
  set S : ℝ → Set (ℂ × (ℝ≥0 → ℝ)) := HitSet κ with hSdef
  set E : ℕ → ℝ → Set Ω := fun N r => A N ∩ {ω | (w N ω, fun t => B' N t ω) ∈ S r} with hEdef
  have hdet : ∀ᵐ ω ∂P, ∀ N : ℕ, ω ∈ A N → 0 < (w N ω).im ∧
      (ω ∈ E N (v * (1 - C / c * v)) → infDist z (sleTrace κ B ω '' Ici 0) < ε) ∧
      (infDist z (sleTrace κ B ω '' Ici 0) < ε → ω ∈ E N (v * (1 + C / c * v))) := by
    filter_upwards [hgood] with ω hω N hAN
    obtain ⟨hns, htend, hhull, hlater⟩ := hω
    obtain ⟨htend', hsimple, hhit⟩ := hlater N
    obtain ⟨hX, hw⟩ := hstate N ω hns hAN
    set τ := σ N ω with hτ
    set W := drive κ B ω with hWdef
    have hW : Continuous W := cont_drive κ (hG.cont ω)
    have hW0 : W 0 = 0 := zero_drive κ (hG.zero ω)
    have hτ0 : (0 : ℝ) ≤ τ := τ.coe_nonneg
    have hzm : z ∈ H \ fwdHull W τ := ⟨hz, hns τ⟩
    have hwim : 0 < (w N ω).im := by rw [hw]; exact FwdHolo.mapsTo_fwdMap hW hτ0 hzm
    have hcl := clock_facts hW hz hτ0 (hns τ)
    -- the past of the curve stays away from `z`
    have hpast : ∀ t ∈ Icc (0 : ℝ) τ, R ≤ dist z (sleTrace κ B ω t) := by
      intro t ht
      have ht' : z ∉ fwdHull W t := fun h => hns τ (fwdHull_mono.1 ht.2 h)
      have h1 := RS.koebe_logCR_le_dist hW hW0 ht.1 (htend t ht.1) (show z ∈ H \ fwdHull W t from ⟨hz, ht'⟩)
      refine le_trans ?_ h1
      rw [hR, ← hcdef]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc0.le
      rw [← hX]
      exact hcl.2.antitoneOn ht ⟨hτ0, le_rfl⟩ ht.2
    have hball : ball z R ⊆ H \ fwdHull W τ := by
      intro y hy
      rw [mem_ball] at hy
      have hyim : 0 < y.im := by
        have h1 : |(y - z).im| ≤ ‖y - z‖ := Complex.abs_im_le_norm _
        rw [← dist_eq_norm, Complex.sub_im] at h1
        have h2 : R ≤ z.im := by
          have := mul_le_mul hc1 heLle (Real.exp_pos L).le zero_le_one
          rw [one_mul] at this
          exact this
        have := (abs_le.1 h1).1
        linarith
      refine ⟨hyim, fun hmem => ?_⟩
      rw [hhull τ hτ0] at hmem
      obtain ⟨t, ht, rfl⟩ := hmem
      have := hpast t ⟨ht.1.le, ht.2⟩
      rw [dist_comm] at this
      linarith
    have hdiff : DifferentiableOn ℂ (fwdMap W τ) (ball z R) := (FwdHolo.differentiableOn_fwdMap hW hτ0).mono hball
    have hinj : InjOn (fwdMap W τ) (ball z R) := (FwdHolo.injOn_fwdMap hW hτ0).mono hball
    have hderiv : ‖deriv (fwdMap W τ) z‖ * ε = v * (w N ω).im := by
      have h1 := (FwdHolo.hasDerivAt_fwdMap hW hτ0 hzm).deriv
      have h2 : (logDerivFwd W τ z).re = Real.log (w N ω).im - L := by
        have h3 : Real.log (fwdMap W τ z).im - (logDerivFwd W τ z).re = L := hX
        rw [hw]; linarith
      rw [h1, Complex.norm_exp, h2, sub_eq_add_neg, Real.exp_add, Real.exp_log hwim, hεv]
      have h4 : Real.exp (-L) * Real.exp L = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc (w N ω).im * Real.exp (-L) * (v * Real.exp L) = v * (w N ω).im * (Real.exp (-L) * Real.exp L) := by ring
        _ = v * (w N ω).im := by rw [h4, mul_one]
    have himg := hQ5 (fwdMap W τ) z R hR0 hdiff hinj ε hε hεR
    rw [hCR, hderiv, ← hw] at himg
    -- the later curve
    set γ' : ℝ → ℂ := sleTrace κ (B' N) ω with hγ'
    have hcomp : ∀ u : ℝ, 0 ≤ u → γ' u ∈ H → sleTrace κ B ω (τ + u) = fwdMapInv W τ (γ' u) := by
      intro u hu hH
      have hc' : Continuous fun r => B' N r ω := (hG' N).cont ω
      have hEq : EqOn (drive κ (B' N) ω) (RS.shiftDrive W τ) (Ici 0) := fun r hr =>
        RS.drive_shift κ B τ ω hr
      have htd : Tendsto (fun y : ℝ => fwdMapInv (RS.shiftDrive W τ) u (y * Complex.I)) (𝓝[>] 0) (𝓝 (γ' u)) := by
        refine (htend' u hu).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        refine RS.fwdMapInv_congr_Ici (cont_drive κ hc') (zero_drive κ ((hG' N).zero ω))
          (RS.continuous_shiftDrive hW τ) (RS.shiftDrive_zero _ _) hEq hu ?_
        show 0 < ((y : ℂ) * Complex.I).im
        simpa using hy
      exact (RS.trace_add_of_tendsto_shift hW hW0 hτ0 hu hH htd).2.2
    have hin : infDist (w N ω) (γ' '' Ici 0) < v * (1 - C / c * v) * (w N ω).im →
        infDist z (sleTrace κ B ω '' Ici 0) < ε := by
      intro h
      rw [infDist_lt_iff (nonempty_Ici.image _)] at h
      obtain ⟨p, ⟨u, hu, rfl⟩, hp⟩ := h
      have hu0 : (0 : ℝ) ≤ u := hu
      have hsub : γ' u ∈ ball (w N ω) (v * (w N ω).im * (1 - C / c * v)) := by
        rw [mem_ball, dist_comm]
        refine hp.trans_eq ?_
        ring
      obtain ⟨y, hy, hfy⟩ := (himg.1 hsub)
      have hyR : y ∈ ball z R := ball_subset_ball (hεR.trans (by linarith)) hy
      have hyD := hball hyR
      have hH : γ' u ∈ H := by rw [← hfy]; exact FwdHolo.mapsTo_fwdMap hW hτ0 hyD
      have h1 := hcomp u hu0 hH
      rw [← hfy, RS.fwdMapInv_fwdMap hW hW0 hτ0 hyD] at h1
      have h2 : (0 : ℝ) ≤ τ + u := add_nonneg hτ0 hu0
      refine lt_of_le_of_lt (infDist_le_dist_of_mem ⟨_, h2, rfl⟩) ?_
      rw [h1, dist_comm]
      exact mem_ball.1 hy
    have hout : infDist z (sleTrace κ B ω '' Ici 0) < ε →
        infDist (w N ω) (γ' '' Ici 0) < v * (1 + C / c * v) * (w N ω).im := by
      intro h
      rw [infDist_lt_iff (nonempty_Ici.image _)] at h
      obtain ⟨p, ⟨t, ht, rfl⟩, hp⟩ := h
      have ht0 : (0 : ℝ) ≤ t := ht
      have htτ : (τ : ℝ) < t := by
        by_contra hle
        have := hpast t ⟨ht0, not_lt.1 hle⟩
        linarith
      set u := t - (τ : ℝ) with hu
      have hu0 : 0 < u := sub_pos.2 htτ
      have hH := hsimple u hu0
      have h1 := hcomp u hu0.le hH
      rw [show (τ : ℝ) + u = t by rw [hu]; ring] at h1
      have h2 : fwdMap W τ (sleTrace κ B ω t) = γ' u := by rw [h1]; exact RS.fwdMap_fwdMapInv hW hW0 hτ0 hH
      have h3 : γ' u ∈ fwdMap W τ '' ball z ε := ⟨_, by rw [mem_ball, dist_comm]; exact hp, h2⟩
      have h4 := himg.2 h3
      rw [mem_ball, dist_comm] at h4
      refine lt_of_le_of_lt (infDist_le_dist_of_mem ⟨u, hu0.le, rfl⟩) (h4.trans_eq ?_)
      ring
    refine ⟨hwim, fun hE => hin ((hhit _ _).1 hE.2), fun h => ⟨hAN, (hhit _ _).2 (hout h)⟩⟩
  -- independence
  have hprob : ∀ N : ℕ, ∀ r : ℝ, P.real (E N r) = ∫ ω in A N, hitProb κ P B (Θ ω) r ∂P := by
    intro N r
    set ξ : Ω → ℂ × ℝ := fun ω => (w N ω, (A N).indicator 1 ω) with hξ
    have hξσ : Measurable[(hst N).measurableSpace] ξ := by
      letI : MeasurableSpace Ω := (hst N).measurableSpace
      exact (hwσ N).prodMk (measurable_one.indicator (hAσ N))
    have hξm : Measurable ξ := (hwm N).prodMk (measurable_one.indicator (hAm N))
    have hY : Measurable (StrongMarkov.smPath B (σ N)) := StrongMarkov.measurable_smPath hG.cont hG.meas (hσm' N)
    have hI := StrongMarkov.indep_smPath hG.brownian.toIsPreBrownianReal hG.cont hG.meas hind (hst N)
    have hIF : IndepFun ξ (StrongMarkov.smPath B (σ N)) P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_left hI hξσ.comap_le
    set T : Set ((ℂ × ℝ) × (ℝ≥0 → ℝ)) := {p | p.1.2 = 1 ∧ (p.1.1, p.2) ∈ S r} with hT
    have hTm : MeasurableSet T := by
      refine MeasurableSet.inter ((measurable_snd.comp measurable_fst) (measurableSet_singleton (1 : ℝ))) ?_
      exact ((measurable_fst.comp measurable_fst).prodMk measurable_snd) (measurableSet_hitSet κ r)
    have h1 := Thm18Asm.LWFar.lwc_freeze (P := P) hξm hY hIF hTm
    have hE : (fun ω => (ξ ω, StrongMarkov.smPath B (σ N) ω)) ⁻¹' T = E N r := by
      ext ω
      have h2 : (A N).indicator (1 : Ω → ℝ) ω = 1 ↔ ω ∈ A N := by
        by_cases h : ω ∈ A N <;> simp [h]
      change ((A N).indicator (1 : Ω → ℝ) ω = 1 ∧ (w N ω, fun t => B' N t ω) ∈ S r) ↔ _
      rw [h2]
      rfl
    have hmap : P.map (StrongMarkov.smPath B (σ N)) = μ := hμ N
    rw [hE, hmap] at h1
    have h3 : ∀ᵐ ω ∂P, μ (Prod.mk (ξ ω) ⁻¹' T) =
        (A N).indicator (fun ω => ENNReal.ofReal (hitProb κ P B (Θ ω) r)) ω := by
      filter_upwards [hdet] with ω hω
      by_cases h : ω ∈ A N
      · have h4 : Prod.mk (ξ ω) ⁻¹' T = Prod.mk (w N ω) ⁻¹' S r := by
          ext y
          simp [hT, hξ, h]
        have h5 := hit_scale hG hκ0 hκ8 (hω N h).1 r
        rw [indicator_of_mem h, h4, hΘ]
        simp only [hwa N ω h]
        rw [← h5, ofReal_measureReal]
      · have h4 : Prod.mk (ξ ω) ⁻¹' T = ∅ := by
          ext y
          simp [hT, hξ, h]
        rw [indicator_of_notMem h, h4, measure_empty]
    rw [lintegral_congr_ae h3, lintegral_indicator (hAm N)] at h1
    have hm : Measurable fun ω => hitProb κ P B (Θ ω) r := (measurable_hitProb hG hκ0 hκ8 r).comp hΘm
    rw [measureReal_def, h1, ← integral_toReal hm.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun ω => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    exact ENNReal.toReal_ofReal (show 0 ≤ hitProb κ P B (Θ ω) r from measureReal_nonneg)
  -- the limit in `N`
  have hint : ∀ r : ℝ, Integrable (fun ω => hitProb κ P B (Θ ω) r) P := by
    intro r
    refine Integrable.of_bound ((measurable_hitProb hG hκ0 hκ8 r).comp hΘm).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ hitProb κ P B (Θ ω) r from measureReal_nonneg)]
    exact measureReal_le_one
  have hlim : ∀ r : ℝ, Tendsto (fun N => ∫ ω in A N, hitProb κ P B (Θ ω) r ∂P) atTop
      (𝓝 (∫ ω in ⋃ N, A N, hitProb κ P B (Θ ω) r ∂P)) := fun r =>
    tendsto_setIntegral_of_monotone hAm hAmono (hint r).integrableOn
  constructor
  · refine le_of_tendsto (hlim _) (Eventually.of_forall fun N => ?_)
    rw [← hprob N]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hdet] with ω h hE
    exact (h N hE.1).2.1 hE
  · set F : Set Ω := {ω | infDist z (sleTrace κ B ω '' Ici 0) < ε} with hF
    have hsub : ∀ᵐ ω ∂P, ω ∈ F → ω ∈ ⋃ N, A N ∩ F := by
      filter_upwards [hgood] with ω hω hmem
      obtain ⟨hns, htend, -, -⟩ := hω
      have h0 := hmem
      change infDist z (sleTrace κ B ω '' Ici 0) < ε at h0
      rw [infDist_lt_iff (nonempty_Ici.image _)] at h0
      obtain ⟨p, ⟨t, ht, rfl⟩, hp⟩ := h0
      have ht0 : (0 : ℝ) ≤ t := ht
      have hu : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht0
      have hR' : Reached κ B z L t.toNNReal ω := by
        refine Or.inr (not_lt.1 fun hlt => ?_)
        rw [hu] at hlt
        have h1 := RS.koebe_logCR_le_dist (cont_drive κ (hG.cont ω)) (zero_drive κ (hG.zero ω)) ht0 (htend t ht0)
          (show z ∈ H \ fwdHull (drive κ B ω) t from ⟨hz, by rw [← hu]; exact hns _⟩)
        have h2 : R ≤ dist z (sleTrace κ B ω t) := by
          refine le_trans ?_ h1
          rw [hR, ← hcdef]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hlt.le) hc0.le
        linarith
      obtain ⟨N, hN⟩ := exists_nat_ge t.toNNReal
      exact mem_iUnion.2 ⟨N, reached_mono hG.cont hz hN hR', hmem⟩
    have hmono : Monotone fun N => A N ∩ F := fun N M h => inter_subset_inter_left _ (hAmono h)
    have h1 : P.real F ≤ P.real (⋃ N, A N ∩ F) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (by
        filter_upwards [hsub] with ω h hm using h hm))
    refine h1.trans ?_
    have h2 : Tendsto (fun N => P.real (A N ∩ F)) atTop (𝓝 (P.real (⋃ N, A N ∩ F))) :=
      (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hmono)
    refine le_of_tendsto h2 (Eventually.of_forall fun N => ?_)
    have h3 : P.real (A N ∩ F) ≤ P.real (E N (v * (1 + C / c * v))) := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [hdet] with ω h hm
      exact (h N hm.1).2.2 hm.2
    refine h3.trans ?_
    rw [hprob N]
    exact setIntegral_mono_set (hint _).integrableOn
      (Eventually.of_forall fun ω => measureReal_nonneg) (subset_iUnion A N).eventuallyLE

end Restart

open Restart in
/-- The restart at a fixed clock time, from the distortion estimate for univalent maps. -/
theorem restartSandwich_of_distortion {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 4)
    (h5 : ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ) (z : ℂ) (R : ℝ), 0 < R → DifferentiableOn ℂ f (ball z R) →
      InjOn f (ball z R) →
      (∀ w ∈ closedBall z (R / 2), ‖f w - f z - deriv f z * (w - z)‖ ≤ C * ‖deriv f z‖ * ‖w - z‖ ^ 2 / R) ∧
      ∀ e : ℝ, 0 < e → e ≤ R / 2 →
        ball (f z) (‖deriv f z‖ * e * (1 - C * e / R)) ⊆ f '' ball z e ∧
          f '' ball z e ⊆ ball (f z) (‖deriv f z‖ * e * (1 + C * e / R))) :
    RestartSandwich κ := by
  obtain ⟨C, hC, hQ⟩ := h5
  have hκ0 := hκ.1
  have hκ4 := hκ.2
  have hκ8 : κ < 8 := by linarith
  have hc0 : 0 < CA.Koebe.koebeCovConst := CA.Koebe.koebeCovConst_pos
  refine ⟨C / CA.Koebe.koebeCovConst, min (CA.Koebe.koebeCovConst / 2) (1 / (2 * (C / CA.Koebe.koebeCovConst))),
    div_pos hC hc0, lt_min (by positivity) (by positivity), ?_⟩
  intro Ω _ P _ B hB
  -- a version with continuous paths started at zero
  obtain ⟨B1, hB1m, hB1c, hB1⟩ := CharFun.exists_good_version hB
  set B2 : ℝ≥0 → Ω → ℝ := fun t ω => B1 t ω - B1 0 ω with hB2
  have heq : ∀ᵐ ω ∂P, ∀ t, B2 t ω = B t ω := by
    filter_upwards [hB1, hB.eval_zero_ae_eq_zero] with ω h h0 t
    simp only [hB2, h t, h 0, h0, sub_zero]
  have hcont : ∀ ω, Continuous (B2 · ω) := fun ω => (hB1c ω).sub continuous_const
  have hG : Good P B2 :=
    { brownian :=
        { toIsPreBrownianReal := hB.toIsPreBrownianReal.congr fun t => by
            filter_upwards [heq] with ω h using (h t).symm
          cont := Eventually.of_forall hcont }
      meas := fun t => (hB1m t).sub (hB1m 0)
      cont := hcont
      zero := fun ω => sub_self _ }
  have hdr : ∀ᵐ ω ∂P, drive κ B2 ω = drive κ B ω := by
    filter_upwards [heq] with ω h
    funext u
    simp only [drive, h]
  have hhit : ∀ φ r, hitProb κ P B φ r = hitProb κ P B2 φ r := by
    intro φ r
    refine measureReal_congr ?_
    filter_upwards [hdr] with ω h
    refine propext ?_
    change infDist _ (trace (drive κ B ω) '' Ici 0) < _ ↔ infDist _ (trace (drive κ B2 ω) '' Ici 0) < _
    rw [h]
  have hdist : ∀ (z : ℂ) (ε : ℝ), P.real {ω | infDist z (sleTrace κ B ω '' Ici 0) < ε} =
      P.real {ω | infDist z (sleTrace κ B2 ω '' Ici 0) < ε} := by
    intro z ε
    refine measureReal_congr ?_
    filter_upwards [hdr] with ω h
    refine propext ?_
    change infDist z (trace (drive κ B ω) '' Ici 0) < ε ↔ infDist z (trace (drive κ B2 ω) '' Ici 0) < ε
    rw [h]
  refine ⟨fun v => ?_, fun z hz s => ?_⟩
  · simp_rw [hhit]
    exact measurable_hitProb hG hκ0 hκ8 v
  obtain ⟨Θ, A, hΘ, hA, hang, hsand⟩ := main hκ0 hκ4 hC (fun f z R hR hd hi => (hQ f z R hR hd hi).2) hG hz s
  refine ⟨Θ, A, hΘ, hA, fun E hE => ?_, fun ε hε v hv hvle => ?_⟩
  · rw [← hang E hE]
    refine measure_congr ?_
    filter_upwards [hdr] with ω h
    refine propext ?_
    change (∃ t : ℝ, _) ↔ ∃ t : ℝ, _
    simp only [h]
  · simp_rw [hhit, hdist]
    exact hsand ε hε v hv hvle

end MoT.N23
