import MoT.Num.N11_7Trace
import IGBlueprint.Lib.N6_1Gir
import InteractingSLE.Foundations.SLE.All
import InteractingSLE.Spec.Ito.Measurability
import InteractingSLE.Spec.Supplement.GW2aForceBessel
import QuantumZipper.Proofs.RS.TransienceCanon
/-! # A Brownian motion with a truncated Bessel drift

The law of the path of a Brownian motion is the same on every space. Adding the drift `λ / max Z δ` on a time window,
where `Z` is a Bessel path driven by the motion, changes this law by a density bounded in `L²`, uniformly for bounded
`λ`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint InteractingSLE
open InteractingSLE.Ito InteractingSLE.Girsanov
open InteractingSLE.Bessel (IsBesselPath besselProc besselPath)
open scoped NNReal ENNReal Real
namespace MoT.Num.N11_7.Stop

/-- Continuous real paths. -/
abbrev Pth : Type := C(ℝ≥0, ℝ)

section Law
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The path of a process with continuous paths. -/
def path (B : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous (B · ω)) (ω : Ω) : Pth := ⟨fun t => B t ω, hc ω⟩

theorem measurable_path (hc : ∀ ω, Continuous (B · ω)) (hm : ∀ t, Measurable (B t)) : Measurable (path B hc) :=
  ContinuousMap.measurable_iff_eval.2 hm

theorem map_path_eq {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {B' : ℝ≥0 → Ω' → ℝ} (hB : IsPreBrownianReal B P) (hB' : IsPreBrownianReal B' P')
    (hm : ∀ t, Measurable (B t)) (hm' : ∀ t, Measurable (B' t)) (hc : ∀ ω, Continuous (B · ω))
    (hc' : ∀ ω, Continuous (B' · ω)) : P.map (path B hc) = P'.map (path B' hc') := by
  let j : QuantumZipper.RS.CPath → Pth := fun f => ⟨f.1, f.2⟩
  have hj : Measurable j := ContinuousMap.measurable_iff_eval.2 fun t =>
    (measurable_pi_apply t).comp measurable_subtype_coe
  have e : path B hc = j ∘ QuantumZipper.RS.toCPath B hc := rfl
  have e' : path B' hc' = j ∘ QuantumZipper.RS.toCPath B' hc' := rfl
  rw [e, e', ← Measure.map_map hj (QuantumZipper.RS.measurable_toCPath hm hc),
    ← Measure.map_map hj (QuantumZipper.RS.measurable_toCPath hm' hc'),
    QuantumZipper.RS.map_toCPath_eq hB hB' hm hm' hc hc']

/-- The integral of a functional of the path does not depend on the space carrying the Brownian motion. -/
theorem integral_path_eq {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {B' : ℝ≥0 → Ω' → ℝ} (hB : IsPreBrownianReal B P) (hB' : IsPreBrownianReal B' P')
    (hm : ∀ t, Measurable (B t)) (hm' : ∀ t, Measurable (B' t)) (hc : ∀ ω, Continuous (B · ω))
    (hc' : ∀ ω, Continuous (B' · ω)) {h : Pth → ℝ} (hh : Measurable h) :
    ∫ ω, h (path B hc ω) ∂P = ∫ ω, h (path B' hc' ω) ∂P' := by
  rw [← integral_map (measurable_path hc hm).aemeasurable hh.aestronglyMeasurable,
    ← integral_map (measurable_path hc' hm').aemeasurable hh.aestronglyMeasurable,
    map_path_eq hB hB' hm hm' hc hc']

theorem integral_weight {Z : Ω → ℝ} (hZm : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω) (f : Ω → ℝ) :
    ∫ ω, f ω ∂weight P Z = ∫ ω, Z ω * f ω ∂P := by
  rw [weight, integral_withDensity_eq_integral_toReal_smul hZm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (hZ0 _), smul_eq_mul]

end Law

/-! ### The drift -/

/-- The Bessel path of dimension `1 + 2c` driven by `x`, started at zero. -/
def zt (c : ℝ) (x : Pth) : ℝ≥0 → ℝ := besselPath c 0 fun s => x s.toNNReal

theorem measurable_zt {c : ℝ} (hc : 0 < c) : Measurable fun p : ℝ≥0 × Pth => zt c p.2 p.1 := by
  have h := InteractingSLE.Bessel.measurable_besselProc_uncurry (Ω := Pth) (B := fun t x => x t) (x := 0) (c := c)
    (fun r => ContinuousMap.measurable_eval r) (fun x => x.continuous) hc
  have e : (fun p : ℝ≥0 × Pth => zt c p.2 p.1) =
      (fun p : ℝ × Pth => besselProc c 0 (fun t x => x t) p.1.toNNReal p.2) ∘ fun p => ((p.1 : ℝ), p.2) := by
    funext p
    simp only [Function.comp, Real.toNNReal_coe]
    rfl
  rw [e]
  exact h.comp ((measurable_fst.coe_nnreal_real).prodMk measurable_snd)

/-- The drift on the window `(a, N]`. -/
def th (c lam δ : ℝ) (a N : ℝ≥0) (x : Pth) (s : ℝ≥0) : ℝ :=
  (Ioc a N).indicator (fun s => lam / max (zt c x s) δ) s

theorem abs_div_max_le {lam δ z : ℝ} (hδ : 0 < δ) : |lam / max z δ| ≤ |lam| / δ := by
  have h : 0 < max z δ := lt_max_of_lt_right hδ
  rw [abs_div, abs_of_pos h]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hδ (le_max_right _ _)

theorem abs_th_le {c lam δ : ℝ} (hδ : 0 < δ) (a N : ℝ≥0) (x : Pth) (s : ℝ≥0) : |th c lam δ a N x s| ≤ |lam| / δ := by
  unfold th
  by_cases h : s ∈ Ioc a N
  · rw [indicator_of_mem h]; exact abs_div_max_le hδ
  · rw [indicator_of_notMem h, abs_zero]; positivity

theorem measurable_th {c : ℝ} (hc : 0 < c) (lam δ : ℝ) (a N : ℝ≥0) :
    Measurable fun p : ℝ≥0 × Pth => th c lam δ a N p.2 p.1 := by
  have e : (fun p : ℝ≥0 × Pth => th c lam δ a N p.2 p.1) =
      (Prod.fst ⁻¹' Ioc a N).indicator fun p => lam / max (zt c p.2 p.1) δ := by
    funext p; rfl
  rw [e]
  exact (measurable_const.div ((measurable_zt hc).max measurable_const)).indicator
    (measurableSet_Ioc.preimage measurable_fst)

theorem intervalIntegrable_th {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (lam : ℝ) (a N : ℝ≥0) (x : Pth) (u v : ℝ) :
    IntervalIntegrable (fun r : ℝ => th c lam δ a N x r.toNNReal) volume u v := by
  have hm : Measurable fun r : ℝ => th c lam δ a N x r.toNNReal := by
    have h1 : Measurable fun r : ℝ => ((r.toNNReal, x) : ℝ≥0 × Pth) :=
      measurable_real_toNNReal.prodMk measurable_const
    have h2 := (measurable_th hc lam δ a N).comp h1
    exact h2
  refine IntervalIntegrable.mono_fun' (g := fun _ => |lam| / δ) intervalIntegrable_const hm.aestronglyMeasurable
    (Eventually.of_forall fun r => ?_)
  simp only [Real.norm_eq_abs]
  exact abs_th_le hδ a N x _

/-- The motion with the drift added, as a functional of its path. -/
def Yd {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (lam : ℝ) (a N : ℝ≥0) (x : Pth) : Pth :=
  ⟨fun t => x t + ∫ r in (0 : ℝ)..t, th c lam δ a N x r.toNNReal,
    x.continuous.add ((intervalIntegral.continuous_primitive
      (fun u v => intervalIntegrable_th hc hδ lam a N x u v) 0).comp NNReal.continuous_coe)⟩

theorem measurable_Yd {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (lam : ℝ) (a N : ℝ≥0) : Measurable (Yd hc hδ lam a N) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  show Measurable fun x : Pth => x t + ∫ r in (0 : ℝ)..t, th c lam δ a N x r.toNNReal
  refine (ContinuousMap.measurable_eval t).add ?_
  have h : Measurable fun p : Pth × ℝ => th c lam δ a N p.1 p.2.toNNReal := by
    have h1 : Measurable fun p : Pth × ℝ => ((p.2.toNNReal, p.1) : ℝ≥0 × Pth) :=
      (measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst
    have h3 := (measurable_th hc lam δ a N).comp h1
    exact h3
  have h2 := h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) t))
  convert h2.measurable using 1
  funext x
  rw [intervalIntegral.integral_of_le t.coe_nonneg]

/-- Before time `a` nothing is added. -/
theorem Yd_of_le {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (lam : ℝ) {a N t : ℝ≥0} (x : Pth) (ht : t ≤ a) :
    Yd hc hδ lam a N x t = x t := by
  show x t + ∫ r in (0 : ℝ)..t, th c lam δ a N x r.toNNReal = x t
  rw [intervalIntegral.integral_zero_ae, add_zero]
  refine Eventually.of_forall fun r hr => ?_
  rw [uIoc_of_le t.coe_nonneg] at hr
  refine indicator_of_notMem (fun h => ?_) _
  exact (h.1.trans_le ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans ht)).false

theorem Yd_increment {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (lam : ℝ) (a N r : ℝ≥0) (x : Pth) :
    Yd hc hδ lam a N x (a + r) - Yd hc hδ lam a N x a =
      x (a + r) - x a + ∫ u in (a : ℝ)..(a + r : ℝ≥0), th c lam δ a N x u.toNNReal := by
  show (x (a + r) + ∫ u in (0 : ℝ)..(a + r : ℝ≥0), th c lam δ a N x u.toNNReal) -
    (x a + ∫ u in (0 : ℝ)..a, th c lam δ a N x u.toNNReal) = _
  rw [← intervalIntegral.integral_interval_sub_left (intervalIntegrable_th hc hδ lam a N x 0 (a + r : ℝ≥0))
    (intervalIntegrable_th hc hδ lam a N x 0 a)]
  ring

theorem abs_Yd_sub_le {c c' δ : ℝ} (hc : 0 < c) (hc' : 0 < c') (hδ : 0 < δ) (lam lam' : ℝ) (a N : ℝ≥0) (x : Pth)
    (t : ℝ≥0) : |Yd hc hδ lam a N x t - Yd hc' hδ lam' a N x t| ≤
      ∫ r in Ioc (0 : ℝ) N, |th c lam δ a N x r.toNNReal - th c' lam' δ a N x r.toNNReal| := by
  set f : ℝ → ℝ := fun r => th c lam δ a N x r.toNNReal - th c' lam' δ a N x r.toNNReal with hf
  have hi : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun u v =>
    (intervalIntegrable_th hc hδ lam a N x u v).sub (intervalIntegrable_th hc' hδ lam' a N x u v)
  have e : Yd hc hδ lam a N x t - Yd hc' hδ lam' a N x t = ∫ r in (0 : ℝ)..t, f r := by
    show (x t + ∫ r in (0 : ℝ)..t, th c lam δ a N x r.toNNReal) -
      (x t + ∫ r in (0 : ℝ)..t, th c' lam' δ a N x r.toNNReal) = _
    rw [hf, intervalIntegral.integral_sub (intervalIntegrable_th hc hδ lam a N x 0 t)
      (intervalIntegrable_th hc' hδ lam' a N x 0 t)]
    ring
  rw [e, intervalIntegral.integral_of_le t.coe_nonneg, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Real.norm_eq_abs]
  have hz : ∀ r : ℝ, (N : ℝ) < r → f r = 0 := fun r hr => by
    have : r.toNNReal ∉ Ioc a N := fun h => by
      have := Real.toNNReal_le_iff_le_coe.1 h.2
      exact (hr.trans_le this).false
    simp only [hf, th, indicator_of_notMem this, sub_self]
  have hiN : IntegrableOn (fun r => |f r|) (Ioc (0 : ℝ) N) :=
    ((hi 0 N).1).abs
  have hit : IntegrableOn (fun r => |f r|) (Ioc (0 : ℝ) t) := ((hi 0 t).1).abs
  rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  refine integral_mono (hit.integrable_indicator measurableSet_Ioc) (hiN.integrable_indicator measurableSet_Ioc)
    fun r => ?_
  by_cases hr : r ∈ Ioc (0 : ℝ) t
  · rw [indicator_of_mem hr]
    by_cases hrN : r ≤ N
    · have hrm : r ∈ Ioc (0 : ℝ) N := ⟨hr.1, hrN⟩
      rw [indicator_of_mem hrm]
      try exact le_rfl
    · rw [hz r (not_le.1 hrN), abs_zero]
      exact indicator_nonneg (fun _ _ => abs_nonneg _) _
  · rw [indicator_of_notMem hr]
    exact indicator_nonneg (fun _ _ => abs_nonneg _) _

/-! ### The change of measure -/

section Gir
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 ‹_›}
  {B : ℝ≥0 → Ω → ℝ}

/-- One change of measure makes the drifted motion a Brownian motion, a second one gives the old motion back. -/
theorem exists_weights (hB : IsFilteredBrownianReal 𝓕 B P) (hc0 : ∀ ω, Continuous (B · ω))
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → ∀ t, MeasurableSet[𝓕 t] s)
    {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (lam : ℝ) (a N : ℝ≥0) :
    ∃ (Z : Ω → ℝ) (B2 : ℝ≥0 → Ω → ℝ) (Z2 : Ω → ℝ) (hc2 : ∀ ω, Continuous (B2 · ω)),
      Measurable Z ∧ (∀ ω, 0 ≤ Z ω) ∧ (∀ᵐ ω ∂P, 0 < Z ω) ∧ IsFilteredBrownianReal 𝓕 B2 (weight P Z) ∧
      (∀ᵐ ω ∂P, path B2 hc2 ω = Yd hc hδ lam a N (path B hc0 ω)) ∧
      Measurable Z2 ∧ (∀ ω, 0 ≤ Z2 ω) ∧ Integrable (fun ω => Z2 ω ^ 2) (weight P Z) ∧
      ∫ ω, Z2 ω ^ 2 ∂weight P Z ≤ Real.exp ((lam / δ) ^ 2 * N) ∧
      IsFilteredBrownianReal 𝓕 B (weight (weight P Z) Z2) := by
  classical
  have hBm : ∀ t, Measurable (B t) := fun t => (hB.2.1 t).mono (𝓕.le t) le_rfl
  have hZ : ∀ᵐ ω ∂P, IsBesselPath c 0 (fun t => B t ω) (fun t => zt c (path B hc0 ω) t) :=
    InteractingSLE.Bessel.ae_isBesselPath hB.1.toIsPreBrownianReal hc0 hBm hc (le_refl (0 : ℝ))
  set S : Set Ω := toMeasurable P {ω | ¬ IsBesselPath c 0 (fun t => B t ω) (fun t => zt c (path B hc0 ω) t)} with hS
  have hSm : MeasurableSet S := measurableSet_toMeasurable _ _
  have hS0 : P S = 0 := by rw [hS, measure_toMeasurable]; exact ae_iff.1 hZ
  have hSZ : ∀ ω ∉ S, IsBesselPath c 0 (fun t => B t ω) (fun t => zt c (path B hc0 ω) t) := fun ω h => by
    by_contra h'
    exact h (subset_toMeasurable P _ h')
  set Zt : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ S then 1 else zt c (path B hc0 ω) t with hZt
  set W : ℝ≥0 → Ω → ℝ := fun t ω => lam / max (Zt t ω) δ with hW
  set θ : ℝ≥0 → Ω → ℝ := fun t ω => (Ioc a N).indicator (fun t => W t ω) t with hθd
  have hZtc : ∀ ω, Continuous fun t => Zt t ω := fun ω => by
    by_cases h : ω ∈ S
    · simp only [hZt, if_pos h]; exact continuous_const
    · simp only [hZt, if_neg h]; exact (hSZ ω h).1
  have hWc : ∀ ω, Continuous fun t => W t ω := fun ω =>
    continuous_const.div ((hZtc ω).max continuous_const) fun t => (lt_max_of_lt_right hδ).ne'
  have hZta : ∀ t, Measurable[𝓕 t] (Zt t) := fun t => by
    have h1 : Measurable[𝓕 t] fun ω => zt c (path B hc0 ω) t :=
      InteractingSLE.Bessel.besselProc_measurable 𝓕 (fun s => hB.2.1 s) hc0 hc t
    exact Measurable.ite (hnull S hSm hS0 t) measurable_const h1
  have hWa : StronglyAdapted 𝓕 W := fun t =>
    (measurable_const.div ((hZta t).max measurable_const)).stronglyMeasurable
  have hprog : IsStronglyProgressive 𝓕 W := hWa.isStronglyProgressive_of_continuous hWc
  have hθ : IsStronglyProgressive 𝓕 θ := fun t => by
    have h1 := hprog t
    exact h1.indicator ((measurable_subtype_coe.comp (@measurable_fst _ _ _ (𝓕 t))) measurableSet_Ioc)
  have hθm : ∀ ω, Measurable fun t => θ t ω := fun ω => (hWc ω).measurable.indicator measurableSet_Ioc
  have hθb : ∀ t ω, |θ t ω| ≤ |lam| / δ := fun t ω => by
    by_cases h : t ∈ Ioc a N
    · simp only [hθd, indicator_of_mem h]; exact abs_div_max_le hδ
    · simp only [hθd, indicator_of_notMem h, abs_zero]; positivity
  have hθc : ∀ ω (v : ℝ≥0), ContinuousWithinAt (fun s => θ s ω) (Iic v) v := fun ω v => by
    by_cases h1 : v ≤ a
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun s hs => ?_) ?_
      · exact indicator_of_notMem (fun h => (h.1.trans_le (le_trans hs h1)).false) _
      · exact indicator_of_notMem (fun h => (h.1.trans_le h1).false) _
    rw [not_le] at h1
    by_cases h2 : v ≤ N
    · have hv : v ∈ Ioc a N := ⟨h1, h2⟩
      refine ((hWc ω).continuousWithinAt).congr_of_eventuallyEq ?_ (indicator_of_mem hv (fun t => W t ω))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds h1)] with s hs hsa
      have hsm : s ∈ Ioc a N := ⟨hsa, le_trans hs h2⟩
      exact indicator_of_mem hsm (fun t => W t ω)
    rw [not_le] at h2
    refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_
      (indicator_of_notMem (fun h => (h2.trans_le h.2).false) _)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h2)] with s hs
    exact indicator_of_notMem (fun h => (lt_of_lt_of_le hs h.2).false) _
  have hreg : ∀ Q : Measure Ω, IsRiemannRegular Q θ := fun Q =>
    Eventually.of_forall fun ω => Eventually.of_forall fun u => hθc ω u.toNNReal
  have hsq : ∀ ω (u v : ℝ), IntervalIntegrable (fun r : ℝ => θ r.toNNReal ω ^ 2) volume u v := fun ω u v => by
    refine IntervalIntegrable.mono_fun' (g := fun _ => (|lam| / δ) ^ 2) intervalIntegrable_const
      (((hθm ω).comp measurable_real_toNNReal).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun r => ?_)
    simp only [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hθb _ _) 2
  have hdi : ∀ ω (u v : ℝ), IntervalIntegrable (fun r : ℝ => θ r.toNNReal ω) volume u v := fun ω u v => by
    refine IntervalIntegrable.mono_fun' (g := fun _ => |lam| / δ) intervalIntegrable_const
      ((hθm ω).comp measurable_real_toNNReal).aestronglyMeasurable (Eventually.of_forall fun r => ?_)
    simp only [Real.norm_eq_abs]
    exact hθb _ _
  have hE : ∀ ω (t : ℝ≥0), quadInt θ t ω ≤ (lam / δ) ^ 2 * N := fun ω t => by
    unfold quadInt
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    set I : Set ℝ := Ioc (a : ℝ) N with hI
    have hle : ∀ u ∈ Ioc (0 : ℝ) t, θ u.toNNReal ω ^ 2 ≤ I.indicator (fun _ => (lam / δ) ^ 2) u := fun u hu => by
      by_cases h : u.toNNReal ∈ Ioc a N
      · have hu' : u ∈ I := by
          refine ⟨?_, ?_⟩
          · have := Real.lt_toNNReal_iff_coe_lt.1 h.1
            exact this
          · exact Real.toNNReal_le_iff_le_coe.1 h.2
        rw [indicator_of_mem hu']
        have h3 := pow_le_pow_left₀ (abs_nonneg _) (hθb u.toNNReal ω) 2
        rwa [sq_abs, div_pow, sq_abs, ← div_pow] at h3
      · simp only [hθd, indicator_of_notMem h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact indicator_nonneg (fun _ _ => sq_nonneg _) _
    have hIi : Integrable (I.indicator fun _ => (lam / δ) ^ 2) volume :=
      (integrableOn_const (measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
    refine (setIntegral_mono_on (hsq ω 0 t).1 hIi.integrableOn measurableSet_Ioc hle).trans ?_
    refine (setIntegral_le_integral hIi (Eventually.of_forall fun u =>
      indicator_nonneg (fun _ _ => sq_nonneg _) u)).trans ?_
    rw [integral_indicator_const _ (show MeasurableSet I from measurableSet_Ioc), smul_eq_mul, mul_comm, hI,
      Real.volume_real_Ioc]
    refine mul_le_mul_of_nonneg_left (max_le ?_ N.coe_nonneg) (sq_nonneg _)
    linarith [a.coe_nonneg]
  have hcontB : ∀ᵐ ω ∂P, Continuous fun t => B t ω := Eventually.of_forall hc0
  obtain ⟨Z, hZm, hZ0, -, -, -, -, hZpos, hF⟩ :=
    Lib.N6_1.girsanov_energy hB hcontB hθ (hreg P) (fun ω t => hsq ω 0 t) hE
  set B2 := girsanovProcess B θ with hB2
  have hdc : ∀ ω, Continuous fun t : ℝ≥0 => drift θ t ω := fun ω =>
    (intervalIntegral.continuous_primitive (hdi ω) 0).comp NNReal.continuous_coe
  have hc2 : ∀ ω, Continuous (B2 · ω) := fun ω => (hc0 ω).add (hdc ω)
  have hθn : IsStronglyProgressive 𝓕 (-θ) := fun t => (hθ t).neg
  have hregn : IsRiemannRegular (weight P Z) (-θ) :=
    Eventually.of_forall fun ω => Eventually.of_forall fun u => (hθc ω u.toNNReal).neg
  have hsqn : ∀ ω (t : ℝ), IntervalIntegrable (fun r : ℝ => (-θ) r.toNNReal ω ^ 2) volume 0 t := fun ω t => by
    simpa only [Pi.neg_apply, neg_sq] using hsq ω 0 t
  have hEn : ∀ ω (t : ℝ≥0), quadInt (-θ) t ω ≤ (lam / δ) ^ 2 * N := fun ω t => by
    have := hE ω t
    simpa only [quadInt, Pi.neg_apply, neg_sq] using this
  obtain ⟨Z2, hZ2m, hZ20, -, -, hZ2i, hZ2b, -, hF2⟩ :=
    Lib.N6_1.girsanov_energy hF (Eventually.of_forall hc2) hθn hregn hsqn hEn
  have hback : girsanovProcess B2 (-θ) = B := by
    funext t ω
    show (B t ω + drift θ t ω) + drift (-θ) t ω = B t ω
    have : drift (-θ) t ω = -drift θ t ω := by
      simp only [drift, Pi.neg_apply, intervalIntegral.integral_neg]
    rw [this]; ring
  rw [hback] at hF2
  refine ⟨Z, B2, Z2, hc2, hZm, hZ0, hZpos, hF, ?_, hZ2m, hZ20, hZ2i, hZ2b, hF2⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hS0] with ω hω
  refine ContinuousMap.ext fun t => ?_
  show B t ω + drift θ t ω = B t ω + ∫ r in (0 : ℝ)..t, th c lam δ a N (path B hc0 ω) r.toNNReal
  have e : ∀ s : ℝ≥0, θ s ω = th c lam δ a N (path B hc0 ω) s := fun s => by
    simp only [hθd, hW, hZt, if_neg hω]
    rfl
  simp only [drift, e]

/-- A bounded functional of the drifted motion is controlled by its second moment under the Brownian motion. -/
theorem integral_Yd_le (hB : IsFilteredBrownianReal 𝓕 B P) (hc0 : ∀ ω, Continuous (B · ω))
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → ∀ t, MeasurableSet[𝓕 t] s)
    {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (lam : ℝ) (a N : ℝ≥0) {h : Pth → ℝ} (hh : Measurable h)
    (h0 : ∀ x, 0 ≤ h x) {C : ℝ} (hC : ∀ x, h x ≤ C) {κ : ℝ} (hκ : 0 < κ) :
    ∫ ω, h (Yd hc hδ lam a N (path B hc0 ω)) ∂P ≤
      (∫ ω, h (path B hc0 ω) ^ 2 ∂P) / (2 * κ) + κ * Real.exp ((lam / δ) ^ 2 * N) / 2 := by
  obtain ⟨Z, B2, Z2, hc2, hZm, hZ0, -, hF, he, hZ2m, hZ20, hZ2i, hZ2b, hF2⟩ :=
    exists_weights hB hc0 hnull hc hδ lam a N
  have hPQ : IsProbabilityMeasure (weight P Z) := hF.1.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hPQ2 : IsProbabilityMeasure (weight (weight P Z) Z2) :=
    hF2.1.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hBm : ∀ t, Measurable (B t) := fun t => (hB.2.1 t).mono (𝓕.le t) le_rfl
  have hB2m : ∀ t, Measurable (B2 t) := fun t => (hF.2.1 t).mono (𝓕.le t) le_rfl
  have hac : weight (weight P Z) Z2 ≪ P :=
    (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous _ _)
  have hp : Measurable (path B2 hc2) := measurable_path hc2 hB2m
  have hY : Measurable fun x => h (Yd hc hδ lam a N x) := hh.comp (measurable_Yd hc hδ lam a N)
  -- under the second measure `B` is a Brownian motion again
  have e1 : ∫ ω, h (Yd hc hδ lam a N (path B hc0 ω)) ∂P = ∫ ω, h (path B2 hc2 ω) ∂weight (weight P Z) Z2 := by
    rw [integral_path_eq (P := P) (P' := weight (weight P Z) Z2) hB.1.toIsPreBrownianReal
      hF2.1.toIsPreBrownianReal hBm hBm hc0 hc0 hY]
    refine integral_congr_ae ?_
    filter_upwards [hac.ae_le he] with ω hω
    rw [hω]
  have hb : ∀ x, ‖h x‖ ≤ C := fun x => by rw [Real.norm_of_nonneg (h0 x)]; exact hC x
  have hi : Integrable (fun ω => h (path B2 hc2 ω) ^ 2) (weight P Z) :=
    (integrable_const (C ^ 2)).mono' ((hh.comp hp).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        simp only [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb _) 2)
  have e2 : ∫ ω, h (path B2 hc2 ω) ^ 2 ∂weight P Z = ∫ ω, h (path B hc0 ω) ^ 2 ∂P :=
    integral_path_eq (P := weight P Z) (P' := P) hF.1.toIsPreBrownianReal hB.1.toIsPreBrownianReal hB2m hBm hc2 hc0
      (h := fun x => h x ^ 2) (hh.pow_const 2)
  rw [e1, integral_weight hZ2m hZ20]
  have hint : Integrable (fun ω => h (path B2 hc2 ω) ^ 2 / (2 * κ) + κ * Z2 ω ^ 2 / 2) (weight P Z) :=
    (hi.div_const _).add ((hZ2i.const_mul κ).div_const 2)
  have hle : ∫ ω, Z2 ω * h (path B2 hc2 ω) ∂weight P Z ≤
      ∫ ω, (h (path B2 hc2 ω) ^ 2 / (2 * κ) + κ * Z2 ω ^ 2 / 2) ∂weight P Z := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => mul_nonneg (hZ20 _) (h0 _)) hint
      (Eventually.of_forall fun ω => ?_)
    have : 0 ≤ (h (path B2 hc2 ω) - κ * Z2 ω) ^ 2 / (2 * κ) := div_nonneg (sq_nonneg _) (by positivity)
    have e : (h (path B2 hc2 ω) - κ * Z2 ω) ^ 2 / (2 * κ) =
        h (path B2 hc2 ω) ^ 2 / (2 * κ) + κ * Z2 ω ^ 2 / 2 - Z2 ω * h (path B2 hc2 ω) := by
      field_simp <;> ring
    linarith
  refine hle.trans ?_
  rw [integral_add (hi.div_const _) ((hZ2i.const_mul κ).div_const 2), integral_div, integral_div,
    integral_const_mul, e2]
  gcongr

/-- The drifted motion, scaled, almost surely drives a curve. -/
theorem ae_trace_Yd (hB : IsFilteredBrownianReal 𝓕 B P) (hc0 : ∀ ω, Continuous (B · ω))
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → ∀ t, MeasurableSet[𝓕 t] s)
    {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (lam : ℝ) (a N : ℝ≥0) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᵐ ω ∂P, ∃ η, IsGeneratingTrace (fun t => γ * Yd hc hδ lam a N (path B hc0 ω) t) ⊤ η := by
  obtain ⟨Z, B2, Z2, hc2, hZm, -, hZpos, hF, he, -⟩ := exists_weights hB hc0 hnull hc hδ lam a N
  have hPQ : IsProbabilityMeasure (weight P Z) := hF.1.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hac : P ≪ weight P Z := by
    refine withDensity_absolutelyContinuous' hZm.ennreal_ofReal.aemeasurable ?_
    filter_upwards [hZpos] with ω hω
    exact (ENNReal.ofReal_pos.2 hω).ne'
  have h := InteractingSLE.ae_isGeneratingTrace_sleTrace hF.1 (κ := γ ^ 2) (pow_pos hγ 2)
  filter_upwards [hac.ae_le h, he] with ω h1 h2
  refine ⟨fun t => QuantumZipper.sleTrace (γ ^ 2) B2 ω t, ?_⟩
  have e : (fun t => γ * Yd hc hδ lam a N (path B hc0 ω) t) = fun t => Real.sqrt (γ ^ 2) * B2 t ω := by
    funext t
    rw [← h2, Real.sqrt_sq hγ.le]
    rfl
  rw [e]
  exact h1.1

end Gir
end MoT.Num.N11_7.Stop
