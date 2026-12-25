import MoT.Num.N23_cover_drivers
import IGBlueprint.Lib.N38_3FinRadStep
import IGBlueprint.Lib.N38_3FinAlive
import IGBlueprint.Lib.N21_1PairChartMeas
import IGBlueprint.Lib.N21_1PairChartClockCut
import IGBlueprint.Lib.RadialChordal
import IGBlueprint.Lib.RadialChordalLawA
import IGBlueprint.Lib.RadWinC
import IGBlueprint.Lib.N20_0Kernel
import IGBlueprint.Lib.RadTransfer
import IGBlueprint.Lib.ExtMillerWuWien
import IGBlueprint.Lib.ChartStop
import IGBlueprint.Lib.ChartGirs
import IGBlueprint.Lib.N20_0ExteriorPullback
import InteractingSLE.Spec.Sec2.OneForceNone
import InteractingSLE.Spec.Sec2.OneForceLaw
import InteractingSLE.Spec.Sec2.AddMarksGirsanov
import InteractingSLE.Spec.Sec4.Prop412

/-! # 23.6 (the rays), the covering: the chart of a radial path

A radial path started from a gap which is not degenerate is, near every time before the gap closes, the conformal image of a
chordal trace whose driver behaves as a Brownian path does. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet IGBlueprint.Lib.ChartPath
open IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartInst IGBlueprint.Lib.ChartRad IGBlueprint.Lib.OneRad
open IGBlueprint.Lib.OneLaw IGBlueprint.Lib.SW
open QuantumZipper.RS (CPath canonBM measurable_canonBM continuous_canonBM toCPath measurable_toCPath)

namespace MoT.N23.CoverChart

open MoT.N23.Cover

/-! ## A set of paths which is measurable and causal -/

def stopC (v : ℝ≥0) (f : CPath) : CPath :=
  ⟨fun t => f.1 (min t v), f.2.comp (continuous_id.min continuous_const)⟩

def incC (v : ℝ≥0) (f : CPath) : CPath :=
  ⟨fun t => f.1 (v + t) - f.1 v, (f.2.comp (continuous_const.add continuous_id)).sub continuous_const⟩

def glueC (v : ℝ≥0) (p : CPath × CPath) : CPath :=
  ⟨fun t => p.1.1 (min t v) + p.2.1 (t - v),
    (p.1.2.comp (continuous_id.min continuous_const)).add (p.2.2.comp (continuous_id.sub continuous_const))⟩

theorem measurable_ev (t : ℝ≥0) : Measurable fun f : CPath => f.1 t :=
  (measurable_pi_apply t).comp measurable_subtype_coe

theorem measurable_stopC (v : ℝ≥0) : Measurable (stopC v) :=
  Measurable.subtype_mk (measurable_pi_iff.2 fun t => measurable_ev (min t v))

theorem measurable_incC (v : ℝ≥0) : Measurable (incC v) :=
  Measurable.subtype_mk (measurable_pi_iff.2 fun t => (measurable_ev (v + t)).sub (measurable_ev v))

theorem measurable_glueC (v : ℝ≥0) : Measurable (glueC v) :=
  Measurable.subtype_mk (measurable_pi_iff.2 fun t =>
    ((measurable_ev (min t v)).comp measurable_fst).add ((measurable_ev (t - v)).comp measurable_snd))

theorem glueC_stop_inc (v : ℝ≥0) (f : CPath) : glueC v (stopC v f, incC v f) = f := by
  apply Subtype.ext
  funext t
  show f.1 (min (min t v) v) + (f.1 (v + (t - v)) - f.1 v) = f.1 t
  rcases le_total t v with h | h
  · rw [min_eq_left h, min_eq_left h, tsub_eq_zero_of_le h, add_zero, sub_self, add_zero]
  · rw [min_eq_right h, min_self, add_tsub_cancel_of_le h]; ring

theorem exists_causal_set (v : ℝ≥0) (P : Measure CPath) [IsProbabilityMeasure P]
    (hP : IsBrownianReal canonBM P) (hP0 : ∀ᵐ f ∂P, f.1 0 = 0) (Gd : CPath → Prop)
    (hc : ∀ f g : CPath, EqOn f.1 g.1 (Iic v) → Gd f → Gd g) (hae : ∀ᵐ f ∂P, Gd f) :
    ∃ H : Set CPath, MeasurableSet H ∧ (∀ f ∈ H, Gd f) ∧ (∀ᵐ f ∂P, f ∈ H) ∧
      ∀ f g : CPath, EqOn f.1 g.1 (Iic v) → f ∈ H → g ∈ H := by
  have hstop := measurable_stopC v
  have hinc := measurable_incC v
  have hglue := measurable_glueC v
  -- independence of the past and the increments
  have h1 := (hP.toIsPreBrownianReal.indepFun_shift v).symm.comp
    (φ := fun y : Iic v → ℝ => fun t : ℝ≥0 => y ⟨min t v, min_le_right t v⟩) (ψ := id)
    (measurable_pi_iff.2 fun t => measurable_pi_apply _) measurable_id
  have h2 : IndepFun (stopC v) (incC v) P := by
    rw [IndepFun_iff_Indep] at h1 ⊢
    have e1 : (inferInstance : MeasurableSpace CPath).comap (stopC v) =
        MeasurableSpace.pi.comap (fun f : CPath => (stopC v f).1) := by
      change (MeasurableSpace.pi.comap (Subtype.val : CPath → ℝ≥0 → ℝ)).comap (stopC v) = _
      rw [MeasurableSpace.comap_comp]; rfl
    have e2 : (inferInstance : MeasurableSpace CPath).comap (incC v) =
        MeasurableSpace.pi.comap (fun f : CPath => (incC v f).1) := by
      change (MeasurableSpace.pi.comap (Subtype.val : CPath → ℝ≥0 → ℝ)).comap (incC v) = _
      rw [MeasurableSpace.comap_comp]; rfl
    rw [e1, e2]
    exact h1
  have h3 := (indepFun_iff_map_prod_eq_prod_map_map hstop.aemeasurable hinc.aemeasurable).1 h2
  -- the increments have the law of the path
  have hlaw : P.map (incC v) = P := by
    have hb := hP.toIsPreBrownianReal.shift v
    have hbm : ∀ t : ℝ≥0, Measurable fun f : CPath => canonBM (v + t) f - canonBM v f := fun t =>
      (measurable_ev (v + t)).sub (measurable_ev v)
    have hbc : ∀ f : CPath, Continuous fun t : ℝ≥0 => canonBM (v + t) f - canonBM v f := fun f => (incC v f).2
    exact IGBlueprint.Lib.ExtMillerWu.wiener_unique (QuantumZipper.RS.isBrownianReal_canonBM hb hbm hbc) hP
  haveI : IsProbabilityMeasure (P.map (stopC v)) := (Measure.isProbabilityMeasure_map_iff hstop.aemeasurable).2 inferInstance
  have hdec : P = ((P.map (stopC v)).prod P).map (glueC v) := by
    rw [hlaw] at h3
    rw [← h3, Measure.map_map hglue (hstop.prodMk hinc)]
    have : glueC v ∘ (fun f => (stopC v f, incC v f)) = id := funext fun f => glueC_stop_inc v f
    rw [this, Measure.map_id]
  set T0 := toMeasurable P {f | ¬Gd f} with hT0
  have hT0m : MeasurableSet T0 := measurableSet_toMeasurable _ _
  have hT00 : P T0 = 0 := by rw [hT0, measure_toMeasurable]; exact ae_iff.1 hae
  have h4 : ∀ᵐ p ∂(P.map (stopC v)).prod P, glueC v p ∉ T0 := by
    have : ∀ᵐ f ∂((P.map (stopC v)).prod P).map (glueC v), f ∉ T0 := by
      rw [← hdec]; exact measure_eq_zero_iff_ae_notMem.1 hT00
    exact (ae_map_iff (p := fun f => f ∉ T0) hglue.aemeasurable hT0m.compl).1 this
  have h5 : ∀ᵐ q ∂P.prod (P.map (stopC v)), glueC v (q.2, q.1) ∉ T0 := by
    rw [← Measure.prod_swap, ae_map_iff measurable_swap.aemeasurable]
    · exact h4
    · exact ((hglue.comp measurable_swap) hT0m).compl
  have h6 := Measure.ae_ae_of_ae_prod h5
  obtain ⟨e, he1, he0⟩ := (h6.and hP0).exists
  set T : Set CPath := (fun f => glueC v (stopC v f, e)) ⁻¹' T0 with hT
  have hTm : MeasurableSet T := (hglue.comp (hstop.prodMk measurable_const)) hT0m
  have hTP : P T = 0 := by
    have hA : MeasurableSet {k : CPath | glueC v (k, e) ∈ T0} :=
      (hglue.comp (measurable_id.prodMk measurable_const)) hT0m
    have : T = stopC v ⁻¹' {k : CPath | glueC v (k, e) ∈ T0} := rfl
    rw [this, ← Measure.map_apply hstop hA]
    exact measure_eq_zero_iff_ae_notMem.2 he1
  refine ⟨Tᶜ, hTm.compl, fun f hf => ?_, measure_eq_zero_iff_ae_notMem.1 hTP, fun f g hfg hf => ?_⟩
  · by_contra hn
    apply hf
    show glueC v (stopC v f, e) ∈ T0
    refine subset_toMeasurable P {f | ¬Gd f} (fun hg => hn (hc _ _ (fun t ht => ?_) hg))
    have htv : t ≤ v := ht
    show f.1 (min (min t v) v) + e.1 (t - v) = f.1 t
    rw [min_eq_left htv, min_eq_left htv, tsub_eq_zero_of_le htv, he0, add_zero]
  · have : stopC v f = stopC v g := Subtype.ext (funext fun t => hfg (min_le_right t v))
    simp only [mem_compl_iff, hT, mem_preimage] at hf ⊢
    rwa [← this]

/-! ## The good drivers of a given horizon -/

def Gd (k : ℝ) (B : ℝ≥0 → Set (ℝ≥0 → ℝ)) (v : ℝ≥0) (f : CPath) : Prop :=
  ∃ g : ℝ≥0 → ℝ, Continuous g ∧ g 0 = 0 ∧ EqOn g (fun t => Real.sqrt k * f.1 t) (Iic v) ∧ g ∈ B v ∧
    ∃ η : ℝ≥0 → ℂ, InteractingSLE.IsGeneratingTrace g ⊤ η ∧ ∀ t, 0 < t → η t ∈ QuantumZipper.H

theorem ae_gd {k : ℝ} (hk : flowing k) {B : ℝ≥0 → Set (ℝ≥0 → ℝ)} (hB : DriverSets k B) (P : Measure CPath)
    [IsProbabilityMeasure P] (hP : IsBrownianReal canonBM P) (v : ℝ≥0) : ∀ᵐ f ∂P, Gd k B v f := by
  have hbm : ∀ t, Measurable (canonBM t) := measurable_canonBM
  have hfb := InteractingSLE.OneForce.isFilteredBrownianReal_natFilt hP hbm
  have hE := InteractingSLE.OneForce.isIntegratedSLEEvolution_none (a := k) (xL := ![]) (xR := ![])
    (ρL := ![]) (ρR := ![]) hfb (![] : Fin 0 → ℝ≥0 → CPath → ℝ) (![] : Fin 0 → ℝ≥0 → CPath → ℝ)
  have htr := InteractingSLE.Sec4.ae_simple_trace_of_cond44 hk.1 hk.2
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    ⟨fun j h1 h2 => by exfalso; omega, fun j h1 h2 => by exfalso; omega⟩ hE
  filter_upwards [htr, hB.full P hP v, hP.toIsPreBrownianReal.eval_zero_ae_eq_zero] with f hf hBf h0
  obtain ⟨-, -, η, hη, -, hH, -⟩ := hf
  refine ⟨fun t => Real.sqrt k * f.1 t, continuous_const.mul f.2, ?_, fun _ _ => rfl, hBf, η, hη, hH⟩
  have h0' : f.1 0 = 0 := h0
  simp [h0']

theorem exists_H {k : ℝ} (hk : flowing k) {B : ℝ≥0 → Set (ℝ≥0 → ℝ)} (hB : DriverSets k B) (P : Measure CPath)
    [IsProbabilityMeasure P] (hP : IsBrownianReal canonBM P) (v : ℝ≥0) :
    ∃ H : Set CPath, MeasurableSet H ∧ (∀ f ∈ H, Gd k B v f) ∧ (∀ᵐ f ∂P, f ∈ H) ∧
      ∀ f g : CPath, EqOn f.1 g.1 (Iic v) → f ∈ H → g ∈ H := by
  refine exists_causal_set v P hP hP.toIsPreBrownianReal.eval_zero_ae_eq_zero (Gd k B v) ?_ (ae_gd hk hB P hP v)
  rintro f g h ⟨g', h1, h2, h3, h4, h5⟩
  exact ⟨g', h1, h2, fun t ht => (h3 ht).trans (congrArg (Real.sqrt k * ·) (h ht)), h4, h5⟩

/-! ## Conditions on a closed interval, read at rational times -/

theorem forall_Icc_iff_rat {φ : ℝ → ℝ} {T : ℚ} (hT : 0 ≤ T) (hφ : ContinuousOn φ (Icc 0 (T:ℝ))) {S : Set ℝ}
    (hS : IsClosed S) :
    (∀ s ∈ Icc (0:ℝ) T, φ s ∈ S) ↔ ∀ q : ℚ, 0 ≤ q → q ≤ T → φ q ∈ S := by
  refine ⟨fun h q h0 h1 => h q ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩, fun h s hs => ?_⟩
  have hT' : (0:ℝ) ≤ T := by exact_mod_cast hT
  have hc : Continuous fun x : ℝ => φ (max 0 (min x T)) :=
    hφ.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
      fun x => ⟨le_max_left _ _, max_le hT' (min_le_right _ _)⟩
  have hcl : IsClosed ((fun x : ℝ => φ (max 0 (min x T))) ⁻¹' S) := hS.preimage hc
  have hsub : range ((↑) : ℚ → ℝ) ⊆ (fun x : ℝ => φ (max 0 (min x T))) ⁻¹' S := by
    rintro _ ⟨q, rfl⟩
    have e : max (0:ℝ) (min (q:ℝ) T) = ((max 0 (min q T) : ℚ) : ℝ) := by simp
    simp only [mem_preimage, e]
    exact h _ (le_max_left _ _) (max_le hT (min_le_right _ _))
  have := hcl.closure_subset_iff.2 hsub
    (show s ∈ closure (range ((↑) : ℚ → ℝ)) by rw [(Rat.denseRange_cast (𝕜 := ℝ)).closure_range]; trivial)
  have hcs : max (0:ℝ) (min s T) = s := by rw [min_eq_left hs.2, max_eq_right hs.1]
  simpa only [mem_preimage, hcs] using this

theorem forall_Icc_Ioo_iff {φ : ℝ → ℝ} {T : ℚ} (hT : 0 ≤ T) (hφ : Continuous φ) {a b : ℝ} :
    (∀ s ∈ Icc (0:ℝ) T, φ s ∈ Ioo a b) ↔
      ∃ m : ℕ, ∀ q : ℚ, 0 ≤ q → q ≤ T → φ q ∈ Icc (a + 1 / ((m:ℝ) + 1)) (b - 1 / ((m:ℝ) + 1)) := by
  have hT' : (0:ℝ) ≤ T := by exact_mod_cast hT
  constructor
  · intro h
    have hne : (Icc (0:ℝ) T).Nonempty := nonempty_Icc.2 hT'
    obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn hne hφ.continuousOn
    obtain ⟨x1, hx1, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hφ.continuousOn
    have hd : 0 < min (φ x0 - a) (b - φ x1) := lt_min (sub_pos.2 (h x0 hx0).1) (sub_pos.2 (h x1 hx1).2)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hd
    refine ⟨m, fun q h0 h1 => ?_⟩
    have hq : (q:ℝ) ∈ Icc (0:ℝ) T := ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
    have m1 : φ x0 ≤ φ q := isMinOn_iff.1 hmin _ hq
    have m2 : φ q ≤ φ x1 := isMaxOn_iff.1 hmax _ hq
    have l1 := hm.trans_le (min_le_left _ _)
    have l2 := hm.trans_le (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨m, h⟩ s hs
    have hm : (0:ℝ) < 1 / ((m:ℝ) + 1) := by positivity
    have := (forall_Icc_iff_rat hT hφ.continuousOn isClosed_Icc).2 h s hs
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-! ## The charts with rational parameters -/

def eps (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1) / 4

theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

theorem eps_le (n : ℕ) : eps n ≤ 1 / 4 := by
  have : (1:ℝ) / ((n:ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  unfold eps; linarith

theorem eps_lt_pi (n : ℕ) : eps n < π := (eps_le n).trans_lt (by linarith [Real.pi_gt_three])

theorem four_eps_le (n : ℕ) : 4 * eps n ≤ π := by linarith [eps_le n, Real.pi_gt_three]

def wr (r : Radial) : ℝ → ℝ := fun u => r.W u.toNNReal

def gapR (r : Radial) (s : ℝ) : ℝ := r.V 0 s.toNNReal - r.W s.toNNReal + 2 * π

def y0r (a : ℚ) (r : Radial) : ℝ := (a:ℝ) - r.W 0

theorem continuous_wr {r : Radial} (h : Continuous r.W) : Continuous (wr r) := h.comp continuous_real_toNNReal

theorem continuous_gapR {r : Radial} (h : Continuous r.W) (h' : Continuous (r.V 0)) : Continuous (gapR r) :=
  ((h'.comp continuous_real_toNNReal).sub (h.comp continuous_real_toNNReal)).add continuous_const

def Cnd (a : ℚ) (n : ℕ) (T v : ℚ) (r : Radial) : Prop :=
  (0 ≤ T ∧ 0 ≤ v) ∧ (∀ s ∈ Icc (0:ℝ) T, gapR r s ∈ Ioo 0 (2 * π)) ∧
    (∀ s ∈ Icc (0:ℝ) T, Yp (eps n) (y0r a r) (wr r) s ∈ Icc (4 * eps n) (2 * π - 4 * eps n)) ∧
    Real.sin (((a:ℝ) - r.V 0 0 - 2 * π) / 2) < 0 ∧ (v:ℝ) < up 1 (eps n) (y0r a r) (wr r) T

theorem continuous_chD {ε y0 : ℝ} {w : ℝ → ℝ} (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) {T : ℝ}
    (hT : 0 ≤ T) : Continuous fun u : ℝ => chD 1 ε y0 w T u := by
  have hu : ContinuousOn (up 1 ε y0 w) (Icc 0 T) := fun r hr =>
    (hasDerivWithinAt_up hw hε hεπ hT hr).continuousWithinAt
  have hic := continuous_invClock hT hu
    ((up_strictMonoOn (y0 := y0) hw hε hεπ one_pos).mono Icc_subset_Ici_self) up_zero
  have hF : ContinuousOn (fun s => Ap 1 ε y0 w s * Zp ε y0 w s + Cp 1 ε y0 w s) (Icc 0 T) :=
    (ContinuousOn.mul (fun r hr => (hasDerivWithinAt_Ap hw hε hεπ hT hr).continuousWithinAt)
      (continuousOn_Zp hw hε hεπ hT)).add fun r hr => (hasDerivWithinAt_Cp hw hε hεπ hT hr).continuousWithinAt
  exact hF.comp_continuous (continuous_const.max (continuous_const.min hic))
    fun u => ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩

def drvC (k : ℝ) (a : ℚ) (n : ℕ) (T : ℚ) (r : Radial) (hr : Continuous r.W) : CPath :=
  ⟨fun u => chD 1 (eps n) (y0r a r) (wr r) ((T:ℝ).toNNReal : ℝ) u / Real.sqrt k,
    ((continuous_chD (continuous_wr hr) (eps_pos n) (eps_lt_pi n) (NNReal.coe_nonneg _)).comp
      NNReal.continuous_coe).div_const _⟩

def Flow (r : Radial) : Prop :=
  ∀ T : ℚ, 0 ≤ T → (∀ s ∈ Icc (0:ℝ) T, gapR r s ∈ Ioo 0 (2 * π)) → ∀ s : ℚ, 0 ≤ s → s ≤ T →
    r.V 0 (s:ℝ).toNNReal = r.V 0 0 + ∫ u in (0:ℝ)..(s:ℝ), Real.cot ((r.V 0 u.toNNReal - r.W u.toNNReal) / 2)

def good (k : ℝ) (H : ℚ → Set CPath) : Set Radial :=
  {r | ∃ hr : r ∈ RadTransfer.Cont, Flow r ∧ ∀ (a : ℚ) (n : ℕ) (T v : ℚ), Cnd a n T v r → drvC k a n T r hr.1 ∈ H v}

/-! ## Measurability -/

theorem measurable_cot : Measurable Real.cot := by
  rw [show Real.cot = fun x => Real.cos x / Real.sin x from funext Real.cot_eq_cos_div_sin]
  exact Real.measurable_cos.div Real.measurable_sin

theorem measurableSet_good (k : ℝ) (H : ℚ → Set CPath) (hH : ∀ v, MeasurableSet (H v)) :
    MeasurableSet (good k H) := by
  have mW : ∀ t : ℝ≥0, Measurable fun s : RadTransfer.Cont => s.1.W t := fun t =>
    (RadTransfer.measurable_W t).comp measurable_subtype_coe
  have mV : ∀ t : ℝ≥0, Measurable fun s : RadTransfer.Cont => s.1.V 0 t := fun t =>
    (RadTransfer.measurable_V 0 t).comp measurable_subtype_coe
  have mgap : ∀ x : ℝ, Measurable fun s : RadTransfer.Cont => gapR s.1 x := fun x =>
    ((mV _).sub (mW _)).add_const _
  have hwm : ∀ t : ℝ≥0, Measurable fun s : RadTransfer.Cont => s.1.W t := mW
  have hwc : ∀ s : RadTransfer.Cont, Continuous fun t : ℝ≥0 => s.1.W t := fun s => s.2.1
  have mgapS : ∀ T : ℚ, MeasurableSet {s : RadTransfer.Cont | ∀ x ∈ Icc (0:ℝ) T, gapR s.1 x ∈ Ioo 0 (2 * π)} := by
    intro T
    by_cases hT : 0 ≤ T
    · have e : {s : RadTransfer.Cont | ∀ x ∈ Icc (0:ℝ) T, gapR s.1 x ∈ Ioo 0 (2 * π)} =
          ⋃ m : ℕ, ⋂ (q : ℚ) (_ : 0 ≤ q) (_ : q ≤ T),
            {s : RadTransfer.Cont | gapR s.1 q ∈ Icc (0 + 1 / ((m:ℝ) + 1)) (2 * π - 1 / ((m:ℝ) + 1))} := by
        ext s
        simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
        exact forall_Icc_Ioo_iff hT (continuous_gapR s.2.1 (s.2.2 0))
      rw [e]
      exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ => mgap _ measurableSet_Icc
    · have e : {s : RadTransfer.Cont | ∀ x ∈ Icc (0:ℝ) T, gapR s.1 x ∈ Ioo 0 (2 * π)} = univ := by
        refine eq_univ_of_forall fun s x hx => absurd (hx.1.trans hx.2) ?_
        exact_mod_cast hT
      rw [e]; exact MeasurableSet.univ
  have mint : ∀ x : ℚ, 0 ≤ x → Measurable fun s : RadTransfer.Cont =>
      ∫ u in (0:ℝ)..(x:ℝ), Real.cot ((s.1.V 0 u.toNNReal - s.1.W u.toNNReal) / 2) := by
    intro x hx
    have hx' : (0:ℝ) ≤ x := by exact_mod_cast hx
    have hm : StronglyMeasurable (Function.uncurry fun (u : ℝ) (s : RadTransfer.Cont) =>
        s.1.V 0 u.toNNReal - s.1.W u.toNNReal) :=
      stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (fun s => ((s.2.2 0).comp continuous_real_toNNReal).sub (s.2.1.comp continuous_real_toNNReal))
        (fun u => ((mV _).sub (mW _)).stronglyMeasurable)
    have hF : StronglyMeasurable fun p : ℝ × RadTransfer.Cont =>
        Real.cot ((p.2.1.V 0 p.1.toNNReal - p.2.1.W p.1.toNNReal) / 2) :=
      (measurable_cot.comp (hm.measurable.div_const 2)).stronglyMeasurable
    have := hF.integral_prod_left' (μ := volume.restrict (Ioc (0:ℝ) x))
    simp only [intervalIntegral.integral_of_le hx']
    exact this.measurable
  have mFlow : MeasurableSet {s : RadTransfer.Cont | Flow s.1} := by
    have e : {s : RadTransfer.Cont | Flow s.1} = ⋂ (T : ℚ) (_ : 0 ≤ T),
        ({s : RadTransfer.Cont | ∀ x ∈ Icc (0:ℝ) T, gapR s.1 x ∈ Ioo 0 (2 * π)}ᶜ ∪
          ⋂ (x : ℚ) (_ : 0 ≤ x) (_ : x ≤ T), {s : RadTransfer.Cont | s.1.V 0 (x:ℝ).toNNReal =
            s.1.V 0 0 + ∫ u in (0:ℝ)..(x:ℝ), Real.cot ((s.1.V 0 u.toNNReal - s.1.W u.toNNReal) / 2)}) := by
      ext s
      simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
      exact forall_congr' fun T => forall_congr' fun _ => imp_iff_not_or
    rw [e]
    exact MeasurableSet.iInter fun T => MeasurableSet.iInter fun _ => (mgapS T).compl.union
      (MeasurableSet.iInter fun x => MeasurableSet.iInter fun hx => MeasurableSet.iInter fun _ =>
        measurableSet_eq_fun (mV _) ((mV 0).add (mint x hx)))
  have mC : ∀ (a : ℚ) (n : ℕ) (T v : ℚ),
      MeasurableSet {s : RadTransfer.Cont | Cnd a n T v s.1 → drvC k a n T s.1 s.2.1 ∈ H v} := by
    intro a n T v
    set p : Prm := ⟨eps n, a, 0⟩ with hp
    set w : ℝ≥0 → RadTransfer.Cont → ℝ := fun t s => s.1.W t with hw
    have hε : 0 < p.ε := eps_pos n
    have hεπ : p.ε < π := eps_lt_pi n
    have hy : ∀ s : RadTransfer.Cont, y0 p w s = y0r a s.1 := fun s => by simp [y0, y0r, hp, hw]
    have hrp : ∀ s : RadTransfer.Cont, rp w s = wr s.1 := fun s => rfl
    have hD : Measurable fun s : RadTransfer.Cont => drvC k a n T s.1 s.2.1 := by
      refine Measurable.subtype_mk (measurable_pi_iff.2 fun u => Measurable.div_const ?_ _)
      have := IGBlueprint.Lib.N21_1Pair.measurable_chD (p := p) (w := w) hwm hwc hε hεπ (T:ℝ).toNNReal (u:ℝ)
      simpa only [hy, hrp] using this
    have hA : MeasurableSet {s : RadTransfer.Cont | Cnd a n T v s.1} := by
      by_cases hTv : 0 ≤ T ∧ 0 ≤ v
      swap
      · have e : {s : RadTransfer.Cont | Cnd a n T v s.1} = ∅ :=
          eq_empty_of_forall_notMem fun s h => hTv h.1
        rw [e]; exact MeasurableSet.empty
      have hT : 0 ≤ T := hTv.1
      have hT' : (0:ℝ) ≤ T := by exact_mod_cast hT
      have hsw : StronglyAdapted (Filtration.const ℝ≥0 (inferInstance : MeasurableSpace RadTransfer.Cont) le_rfl) w :=
        fun t => (hwm t).stronglyMeasurable
      have mY : ∀ q : ℚ, 0 ≤ q → Measurable fun s : RadTransfer.Cont => Yp (eps n) (y0r a s.1) (wr s.1) q := by
        intro q hq
        have hq' : (0:ℝ) ≤ q := by exact_mod_cast hq
        have := IGBlueprint.Lib.ChartProc.measurable_Yt (p := p) hsw hwc hε hεπ (q:ℝ).toNNReal
        have e : Yt p w (q:ℝ).toNNReal = fun s : RadTransfer.Cont => Yp (eps n) (y0r a s.1) (wr s.1) q := by
          funext s
          show Yp p.ε (y0 p w s) (rp w s) ((q:ℝ).toNNReal : ℝ) = _
          rw [hy, hrp, Real.coe_toNNReal _ hq']
        rw [e] at this
        exact this
      have mup : Measurable fun s : RadTransfer.Cont => up 1 (eps n) (y0r a s.1) (wr s.1) T := by
        have := IGBlueprint.Lib.ChartProc.measurable_ut (p := p) (a0 := fun _ : RadTransfer.Cont => (1:ℝ)) hsw hwc
          measurable_const hε hεπ (T:ℝ).toNNReal
        have e : ut p (fun _ => 1) w (T:ℝ).toNNReal = fun s : RadTransfer.Cont =>
            up 1 (eps n) (y0r a s.1) (wr s.1) T := by
          funext s
          show up 1 p.ε (y0 p w s) (rp w s) ((T:ℝ).toNNReal : ℝ) = _
          rw [hy, hrp, Real.coe_toNNReal _ hT']
        rw [e] at this
        exact this
      have mYS : MeasurableSet {s : RadTransfer.Cont | ∀ x ∈ Icc (0:ℝ) T,
          Yp (eps n) (y0r a s.1) (wr s.1) x ∈ Icc (4 * eps n) (2 * π - 4 * eps n)} := by
        have e : {s : RadTransfer.Cont | ∀ x ∈ Icc (0:ℝ) T,
              Yp (eps n) (y0r a s.1) (wr s.1) x ∈ Icc (4 * eps n) (2 * π - 4 * eps n)} =
            ⋂ (q : ℚ) (_ : 0 ≤ q) (_ : q ≤ T),
              {s : RadTransfer.Cont | Yp (eps n) (y0r a s.1) (wr s.1) q ∈ Icc (4 * eps n) (2 * π - 4 * eps n)} := by
          ext s
          simp only [mem_ofPred_eq, mem_iInter]
          exact forall_Icc_iff_rat hT
            (continuousOn_Yp (continuous_wr s.2.1) (eps_pos n) (eps_lt_pi n) hT') isClosed_Icc
        rw [e]
        exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun hq => MeasurableSet.iInter fun _ =>
          mY q hq measurableSet_Icc
      have msin : MeasurableSet {s : RadTransfer.Cont | Real.sin (((a:ℝ) - s.1.V 0 0 - 2 * π) / 2) < 0} :=
        measurableSet_lt (Real.measurable_sin.comp (((measurable_const.sub (mV 0)).sub_const _).div_const 2))
          measurable_const
      have e : {s : RadTransfer.Cont | Cnd a n T v s.1} =
          {s : RadTransfer.Cont | ∀ x ∈ Icc (0:ℝ) T, gapR s.1 x ∈ Ioo 0 (2 * π)} ∩
          ({s : RadTransfer.Cont | ∀ x ∈ Icc (0:ℝ) T,
              Yp (eps n) (y0r a s.1) (wr s.1) x ∈ Icc (4 * eps n) (2 * π - 4 * eps n)} ∩
          ({s : RadTransfer.Cont | Real.sin (((a:ℝ) - s.1.V 0 0 - 2 * π) / 2) < 0} ∩
          {s : RadTransfer.Cont | (v:ℝ) < up 1 (eps n) (y0r a s.1) (wr s.1) T})) := by
        ext s
        simp only [Cnd, hTv, true_and, and_true, mem_inter_iff, mem_ofPred_eq]
      rw [e]
      exact (mgapS T).inter (mYS.inter (msin.inter (measurableSet_lt measurable_const mup)))
    have e : {s : RadTransfer.Cont | Cnd a n T v s.1 → drvC k a n T s.1 s.2.1 ∈ H v} =
        {s : RadTransfer.Cont | Cnd a n T v s.1}ᶜ ∪
          (fun s : RadTransfer.Cont => drvC k a n T s.1 s.2.1) ⁻¹' H v := by
      ext s
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]
      exact imp_iff_not_or
    rw [e]
    exact hA.compl.union (hD (hH v))
  have mAll : MeasurableSet {s : RadTransfer.Cont |
      ∀ (a : ℚ) (n : ℕ) (T v : ℚ), Cnd a n T v s.1 → drvC k a n T s.1 s.2.1 ∈ H v} := by
    have e : {s : RadTransfer.Cont | ∀ (a : ℚ) (n : ℕ) (T v : ℚ), Cnd a n T v s.1 → drvC k a n T s.1 s.2.1 ∈ H v} =
        ⋂ (a : ℚ) (n : ℕ) (T : ℚ) (v : ℚ),
          {s : RadTransfer.Cont | Cnd a n T v s.1 → drvC k a n T s.1 s.2.1 ∈ H v} := by
      ext s; simp only [mem_ofPred_eq, mem_iInter]
    rw [e]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun n => MeasurableSet.iInter fun T =>
      MeasurableSet.iInter fun v => mC a n T v
  have e : good k H = Subtype.val '' ({s : RadTransfer.Cont | Flow s.1} ∩ {s : RadTransfer.Cont |
      ∀ (a : ℚ) (n : ℕ) (T v : ℚ), Cnd a n T v s.1 → drvC k a n T s.1 s.2.1 ∈ H v}) := by
    ext r
    constructor
    · rintro ⟨hr, h1, h2⟩
      exact ⟨⟨r, hr⟩, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
      exact ⟨s.2, h1, h2⟩
  rw [e]
  exact RadTransfer.measurableSet_cont.subtype_image (mFlow.inter mAll)

/-! ## The chart of a good path -/

theorem cot_add_pi' (x : ℝ) : Real.cot (x + π) = Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_add_pi, Real.sin_add_pi, neg_div_neg_eq]

theorem chartAt_of_good {k : ℝ} (hk : flowing k) {B : ℝ≥0 → Set (ℝ≥0 → ℝ)} {H : ℚ → Set CPath}
    (hH : ∀ v : ℚ, ∀ f ∈ H v, Gd k B (v:ℝ).toNNReal f) {r : Radial} (hr : r ∈ good k H) {t₀ d : ℝ}
    (ht0 : 0 < t₀) (hd0 : 0 < d)
    (hgap : ∀ t : ℝ≥0, (t:ℝ) ≤ t₀ + d → -(r.oneGap t) ∈ Ioo 0 (2 * π)) : ChartAt B r t₀ := by
  obtain ⟨hrC, hFlow, hgood⟩ := hr
  have hW : Continuous r.W := hrC.1
  have hV : Continuous (r.V 0) := hrC.2 0
  have hpi := Real.pi_pos
  obtain ⟨T, hT1, hT2⟩ := exists_rat_btwn (show t₀ < t₀ + d by linarith)
  have hTr : (0:ℝ) < T := ht0.trans hT1
  have hTq : (0:ℚ) ≤ T := by exact_mod_cast hTr.le
  have hgapR : ∀ s ∈ Icc (0:ℝ) T, gapR r s ∈ Ioo 0 (2 * π) := by
    intro s hs
    have h := hgap s.toNNReal (by rw [Real.coe_toNNReal _ hs.1]; linarith [hs.2])
    simp only [Radial.oneGap, mem_Ioo] at h
    unfold gapR
    constructor <;> linarith [h.1, h.2]
  -- the flow of the force point
  set hf : ℝ → ℝ := fun u =>
    Real.cot ((r.V 0 (max 0 (min u (T:ℝ))).toNNReal - r.W (max 0 (min u (T:ℝ))).toNNReal) / 2) with hhf
  have hclamp : ∀ u : ℝ, max 0 (min u (T:ℝ)) ∈ Icc (0:ℝ) T := fun u =>
    ⟨le_max_left _ _, max_le hTr.le (min_le_right _ _)⟩
  have hsinneg : ∀ s ∈ Icc (0:ℝ) T, Real.sin ((r.V 0 s.toNNReal - r.W s.toNNReal) / 2) < 0 := by
    intro s hs
    have h := hgapR s hs
    unfold gapR at h
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [h.2]) (by linarith [h.1])
  have hfc : Continuous hf := by
    have hc : Continuous fun u : ℝ =>
        (r.V 0 (max 0 (min u (T:ℝ))).toNNReal - r.W (max 0 (min u (T:ℝ))).toNNReal) / 2 := by
      have hm : Continuous fun u : ℝ => (max 0 (min u (T:ℝ))).toNNReal :=
        continuous_real_toNNReal.comp (continuous_const.max (continuous_id.min continuous_const))
      exact ((hV.comp hm).sub (hW.comp hm)).div_const 2
    have e : hf = fun u => Real.cos ((r.V 0 (max 0 (min u (T:ℝ))).toNNReal - r.W (max 0 (min u (T:ℝ))).toNNReal) / 2) /
        Real.sin ((r.V 0 (max 0 (min u (T:ℝ))).toNNReal - r.W (max 0 (min u (T:ℝ))).toNNReal) / 2) := by
      funext u; simp only [hhf, Real.cot_eq_cos_div_sin]
    rw [e]
    exact (Real.continuous_cos.comp hc).div (Real.continuous_sin.comp hc) fun u => (hsinneg _ (hclamp u)).ne
  set F : ℝ → ℝ := fun s => r.V 0 0 + ∫ u in (0:ℝ)..s, hf u with hF
  have hFd : ∀ s, HasDerivAt F (hf s) s := fun s =>
    ((hfc.integral_hasStrictDerivAt 0 s).hasDerivAt).const_add (r.V 0 0)
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun s => (hFd s).continuousAt
  have hVF : ∀ s ∈ Icc (0:ℝ) T, r.V 0 s.toNNReal = F s := by
    have key : ∀ s ∈ Icc (0:ℝ) T, r.V 0 s.toNNReal - F s ∈ ({0} : Set ℝ) := by
      refine (forall_Icc_iff_rat hTq ((hV.comp continuous_real_toNNReal).sub hFc).continuousOn
        isClosed_singleton).2 fun q h0 h1 => ?_
      have hq0 : (0:ℝ) ≤ q := by exact_mod_cast h0
      have hq1 : (q:ℝ) ≤ T := by exact_mod_cast h1
      have h := hFlow T hTq hgapR q h0 h1
      have e : ∫ u in (0:ℝ)..(q:ℝ), Real.cot ((r.V 0 u.toNNReal - r.W u.toNNReal) / 2) =
          ∫ u in (0:ℝ)..(q:ℝ), hf u := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [uIcc_of_le hq0] at hu
        have hc : max 0 (min u (T:ℝ)) = u := by rw [min_eq_left (hu.2.trans hq1), max_eq_right hu.1]
        simp only [hhf, hc]
      show r.V 0 (q:ℝ).toNNReal - F q ∈ ({0} : Set ℝ)
      rw [mem_singleton_iff, sub_eq_zero, h, e]
    exact fun s hs => sub_eq_zero.1 (key s hs)
  set θb : ℝ → ℝ := fun s => F s + 2 * π with hθb
  set b := θb 0 with hb
  have hb' : b = r.V 0 0 + 2 * π := by simp [hb, hθb, hF]
  have hθbg : ∀ s ∈ Icc (0:ℝ) T, θb s - r.W s.toNNReal = gapR r s := by
    intro s hs
    simp only [hθb, ← hVF s hs, gapR]; ring
  have hLive : IGBlueprint.Lib.N38_3Fin.Live r.W b T := by
    refine ⟨θb, rfl, fun s hs => ?_, fun s hs => ?_⟩
    · have h := ((hFd s).add_const (2 * π)).hasDerivWithinAt (s := Icc (0:ℝ) T)
      have e : hf s = Real.cot ((θb s - r.W s.toNNReal) / 2) := by
        have hc : max 0 (min s (T:ℝ)) = s := by rw [min_eq_left hs.2, max_eq_right hs.1]
        have e2 : (θb s - r.W s.toNNReal) / 2 = (r.V 0 s.toNNReal - r.W s.toNNReal) / 2 + π := by
          simp only [hθb, ← hVF s hs]; ring
        rw [e2, cot_add_pi']
        simp only [hhf, hc]
      rw [e] at h
      exact h
    · rw [hθbg s hs]
      have h := hgapR s hs
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])).ne'
  -- a rational pole
  have hg0 := hgapR 0 ⟨le_rfl, hTr.le⟩
  have hg00 : gapR r 0 = r.V 0 0 - r.W 0 + 2 * π := by simp [gapR]
  obtain ⟨δ1, hδ1, hopenT⟩ : ∃ δ > 0, ∀ a : ℝ, |a - b| < δ → IGBlueprint.Lib.N38_3Fin.Live r.W a (T + δ) :=
    IGBlueprint.Lib.N38_3Fin.live_open hW hTr.le hLive
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show b - min δ1 (gapR r 0) < b by
    have := lt_min hδ1 hg0.1; linarith)
  have hab : |(a:ℝ) - b| < δ1 := by
    rw [abs_lt]
    have := min_le_left δ1 (gapR r 0)
    constructor <;> linarith
  obtain ⟨θ, hθ0, hθm, hθs⟩ := (hopenT a hab).mono (show (T:ℝ) ≤ T + δ1 by linarith)
  have haW0 : 0 < (a:ℝ) - r.W 0 := by
    have := min_le_right δ1 (gapR r 0); linarith
  have haW1 : (a:ℝ) - r.W 0 < 2 * π := by linarith [hg0.2]
  have hwc : Continuous (wr r) := continuous_wr hW
  obtain ⟨kk, n, hpole⟩ := pole_canon (x := (a:ℝ)) hwc hTr.le hθ0 (fun s hs => hθm s hs) (fun s hs => hθs s hs)
  have hwr0 : wr r 0 = r.W 0 := by simp [wr]
  have hk0 : kk = 0 := by
    have h0 := (hpole 0 ⟨le_rfl, hTr.le⟩).2
    rw [show (1:ℝ) / ((n:ℝ) + 1) / 4 = eps n from rfl, Yp_zero hwc (eps_pos n) (eps_lt_pi n), hwr0] at h0
    have hn : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    have h1 : (kk:ℝ) < 1 := by
      by_contra hc
      have : 2 * π * 1 ≤ 2 * π * (kk:ℝ) := mul_le_mul_of_nonneg_left (not_lt.1 hc) (by positivity)
      linarith [h0.1]
    have h2 : (-1:ℝ) < kk := by
      by_contra hc
      have : 2 * π * (kk:ℝ) ≤ 2 * π * (-1) := mul_le_mul_of_nonneg_left (not_lt.1 hc) (by positivity)
      linarith [h0.2]
    have h1' : kk < 1 := by exact_mod_cast h1
    have h2' : (-1:ℤ) < kk := by exact_mod_cast h2
    omega
  set ε := eps n with hε'
  have hε : 0 < ε := eps_pos n
  have hεπ : ε < π := eps_lt_pi n
  set y := y0r a r with hy
  have hya : (a:ℝ) - wr r 0 - 2 * π * (kk:ℝ) = y := by rw [hwr0, hk0]; simp [hy, y0r]
  have h4 : 4 * ε = 1 / ((n:ℝ) + 1) := by rw [hε']; unfold eps; ring
  have hin : ∀ s ∈ Icc (0:ℝ) T, Yp ε y (wr r) s ∈ Icc (4 * ε) (2 * π - 4 * ε) := by
    intro s hs
    have h := (hpole s hs).2
    rw [show (1:ℝ) / ((n:ℝ) + 1) / 4 = ε from rfl, hya, ← h4] at h
    exact h
  have hθeq : ∀ s ∈ Icc (0:ℝ) T, θ s = θp a ε y (wr r) s := by
    intro s hs
    have h := (hpole s hs).1
    rwa [show (1:ℝ) / ((n:ℝ) + 1) / 4 = ε from rfl, hya] at h
  have hzc : ∀ s ∈ Icc (0:ℝ) T, zc θ r.W s = Zp ε y (wr r) s := by
    intro s hs
    have e : zc θ r.W s = zc (θp a ε y (wr r)) r.W s := by unfold zc; rw [hθeq s hs]
    rw [e]
    refine zc_eq_of_inside (w := wr r) (x := (a:ℝ)) (fun _ _ => rfl) (k := 0) ?_ hs.1 ?_
    · rw [hwr0]; simp [hy, y0r]
    · have h := hin s hs
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hwinT : IsWindow r.W T θ (Ap 1 ε y (wr r)) (Cp 1 ε y (wr r)) (up 1 ε y (wr r)) := by
    refine ⟨hTr.le, (hW.comp continuous_real_toNNReal).continuousOn, fun s hs => hθm s hs, fun s hs => hθs s hs,
      fun s _ => Ap_pos one_pos s, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, by simp [up]⟩
    · rw [hzc s hs]; exact hasDerivWithinAt_Ap hwc hε hεπ hTr.le hs
    · rw [hzc s hs]; exact hasDerivWithinAt_Cp hwc hε hεπ hTr.le hs
    · rw [udot, hzc s hs]; exact hasDerivWithinAt_up hwc hε hεπ hTr.le hs
  have hcd : chordDriver (Ap 1 ε y (wr r)) (Cp 1 ε y (wr r)) θ r.W (up 1 ε y (wr r)) T =
      chD 1 ε y (wr r) T := by
    funext v
    have hmem : max 0 (min (T:ℝ) (invClock (up 1 ε y (wr r)) T v)) ∈ Icc (0:ℝ) T :=
      ⟨le_max_left _ _, max_le hTr.le (min_le_left _ _)⟩
    rw [chordDriver, wch, hzc _ hmem, chD]
  -- times
  set δ := min (((T:ℝ) - t₀) / 2) (t₀ / 2) with hδ
  have hδ0' : 0 < δ := lt_min (by linarith) (by linarith)
  have hδt : δ < t₀ := (min_le_right _ _).trans_lt (by linarith)
  have hδT : t₀ + δ < T := by
    have := min_le_left (((T:ℝ) - t₀) / 2) (t₀ / 2)
    rw [← hδ] at this; linarith
  obtain ⟨T2, hT21, hT22⟩ := exists_rat_btwn hδT
  have hT2pos : (0:ℝ) < T2 := by linarith
  have hT2mem : (T2:ℝ) ∈ Icc (0:ℝ) T := ⟨hT2pos.le, hT22.le⟩
  have hmono : StrictMonoOn (up 1 ε y (wr r)) (Ici 0) := up_strictMonoOn (y0 := y) hwc hε hεπ one_pos
  have huu : up 1 ε y (wr r) T2 < up 1 ε y (wr r) T := hmono hT2pos.le hTr.le hT22
  obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn huu
  have hu2 : 0 < up 1 ε y (wr r) T2 := by
    have := hmono (self_mem_Ici) (show (T2:ℝ) ∈ Ici (0:ℝ) from hT2pos.le) hT2pos
    rwa [up_zero] at this
  have hvpos : (0:ℝ) < v := hu2.trans hv1
  have hvq : (0:ℚ) ≤ v := by exact_mod_cast hvpos.le
  have hCnd : Cnd a n T v r := by
    refine ⟨⟨hTq, hvq⟩, hgapR, hin, ?_, hv2⟩
    have e : ((a:ℝ) - r.V 0 0 - 2 * π) = (a:ℝ) - b := by rw [hb']; ring
    have := min_le_right δ1 (gapR r 0)
    rw [e]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hg0.2])
  obtain ⟨g, hgc, hg0', hgeq, hgB, η, hη, hηH⟩ := hH v _ (hgood a n T v hCnd)
  have hTT : ((T:ℝ).toNNReal : ℝ) = T := Real.coe_toNNReal _ hTr.le
  set V : ℝ≥0 := (v:ℝ).toNNReal with hV'
  have hVv : (V:ℝ) = v := Real.coe_toNNReal _ hvpos.le
  have hsk : Real.sqrt k ≠ 0 := (Real.sqrt_pos.2 hk.1).ne'
  have hgchD : ∀ u : ℝ≥0, u ≤ V → g u = chD 1 ε y (wr r) T u := by
    intro u hu
    have h : g u = Real.sqrt k * (chD 1 ε y (wr r) ((T:ℝ).toNNReal : ℝ) u / Real.sqrt k) := hgeq hu
    rw [hTT] at h
    rw [h, mul_div_cancel₀ _ hsk]
  have hwin := hwinT.restrict hT2mem
  have hηL : ∀ u : ℝ≥0, (u:ℝ) ≤ up 1 ε y (wr r) T2 →
      g u = chordDriver (Ap 1 ε y (wr r)) (Cp 1 ε y (wr r)) θ r.W (up 1 ε y (wr r)) T2 u := by
    intro u hu
    have huV : u ≤ V := by
      rw [← NNReal.coe_le_coe, hVv]; exact hu.trans hv1.le
    rw [hwinT.chordDriver_restrict hT2mem ⟨u.coe_nonneg, hu⟩, hcd]
    exact hgchD u huV
  have htr := IGBlueprint.Lib.RadialChordal.window_trace hwin hηL hη
  have hc0 : chordDriver (Ap 1 ε y (wr r)) (Cp 1 ε y (wr r)) θ r.W (up 1 ε y (wr r)) T2 0 = 0 := by
    rw [hwin.chordDriver_zero, wch, hzc 0 ⟨le_rfl, hTr.le⟩, Ap_zero, Cp_zero]; ring
  set A0 := Ap 1 ε y (wr r) 0 with hA0
  set C0 := Cp 1 ε y (wr r) 0 with hC0
  set p := cis (θ 0) with hp
  have hApos : 0 < A0 := Ap_pos one_pos 0
  have hp1 : ‖p‖ = 1 := norm_cis _
  have hp0 : p ≠ 0 := fun h => by rw [h, norm_zero] at hp1; exact zero_ne_one hp1
  set Φ : ℂ → ℂ := mobInv A0 C0 p with hΦ
  have hHb : QuantumZipper.H ⊆ QuantumZipper.Hbar := fun z (hz : 0 < z.im) => hz.le
  have hHo : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
  set U : Set ℂ := QuantumZipper.H ∩ Φ ⁻¹' ({0}ᶜ) with hU
  set c : ℝ → ℝ≥0 := fun t => (up 1 ε y (wr r) t).toNNReal with hc
  have hIcc : Icc (t₀ - δ) (t₀ + δ) ⊆ Ioo (0:ℝ) T2 := fun t ht =>
    ⟨by linarith [ht.1], ht.2.trans_lt hT21⟩
  have hupos : ∀ t : ℝ, 0 < t → 0 < up 1 ε y (wr r) t := by
    intro t ht
    have := hmono (self_mem_Ici) (show t ∈ Ici (0:ℝ) from ht.le) ht
    rwa [up_zero] at this
  have hη' : InteractingSLE.IsGeneratingTrace g V η :=
    ⟨hη.1, hη.2.1.mono fun _ _ => show (_ : ℝ≥0∞) ≤ ⊤ from le_top, fun t ht => hη.2.2 t (lt_of_lt_of_le ht le_top)⟩
  refine ⟨δ, g, V, η, c, U, Φ, hδ0', hδt, hgc, hg0', hgB, hη', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((IGBlueprint.Lib.SW.continuousOn_mobInv hApos p).mono hHb).isOpen_inter_preimage
      hHo isOpen_compl_singleton
  · intro z hz
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (w - (C0:ℂ)) / (A0:ℂ)) z :=
      (differentiableAt_id.sub_const _).div_const _
    refine DifferentiableAt.differentiableWithinAt ?_
    show DifferentiableAt ℂ (fun w => mobInv A0 C0 p w) z
    unfold mobInv
    exact ((h1.sub_const _).div (h1.add_const _) (q_add_I_ne (C := C0) hApos hz.1)).const_mul _
  · exact (IGBlueprint.Lib.RadialChordal.injOn_mobInv hApos hp0).mono fun z hz => hHb hz.1
  · intro z hz
    refine ⟨?_, hz.2⟩
    show Φ z ∈ Metric.ball (0:ℂ) 1
    rw [mem_ball_zero_iff]
    exact norm_mobInv_lt hApos hp1 hz.1
  · intro s hs t ht hst
    have h := hmono (hIcc hs).1.le (hIcc ht).1.le hst
    exact (Real.toNNReal_lt_toNNReal_iff_of_nonneg (hupos s (hIcc hs).1).le).2 h
  · have hcont : ContinuousOn (up 1 ε y (wr r)) (Icc (t₀ - δ) (t₀ + δ)) := fun t ht =>
      ((hasDerivWithinAt_up hwc hε hεπ hTr.le
        ⟨(hIcc ht).1.le, (hIcc ht).2.le.trans hT22.le⟩).continuousWithinAt).mono fun s hs =>
          ⟨(hIcc hs).1.le, (hIcc hs).2.le.trans hT22.le⟩
    exact continuous_real_toNNReal.comp_continuousOn hcont
  · intro t ht
    have htI := hIcc ht
    have hut : 0 < up 1 ε y (wr r) t := hupos t htI.1
    have hutT : up 1 ε y (wr r) t < up 1 ε y (wr r) T2 := hmono htI.1.le hT2pos.le htI.2
    have hct : (c t : ℝ) = up 1 ε y (wr r) t := Real.coe_toNNReal _ hut.le
    have hcpos : 0 < c t := by rw [← NNReal.coe_lt_coe, hct]; exact hut
    have htt : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal _ htI.1.le
    have htle : ((t.toNNReal : ℝ≥0) : ℝ) ≤ T2 := by rw [htt]; exact htI.2.le
    have htip : radialTip r.W t.toNNReal = Φ (η (c t)) := by
      have h := hwin.radialTip_eq hc0 htr.1 htr.2 htle
      rw [htt] at h
      exact h
    have hdg := hwin.diskGenerated_of_window hc0 htr.1 htr.2 hT2pos htle
    have hne : radialTip r.W t.toNNReal ≠ 0 :=
      IGBlueprint.Lib.N20_0.radialInv_nonzero_on_closure hW hdg
        (mem_closure_D_of_norm (norm_cis _)) (by
          intro h
          have h1 := norm_cis (r.W t.toNNReal)
          rw [h, norm_zero] at h1
          exact zero_ne_one h1)
    refine ⟨hcpos, ?_, ⟨hηH _ hcpos, ?_⟩, htip⟩
    · rw [← NNReal.coe_lt_coe, hct, hVv]; exact hutT.trans hv1
    · show Φ (η (c t)) ∈ ({0}ᶜ : Set ℂ)
      rw [← htip]; exact hne

/-! ## Almost every radial path is good -/

theorem ae_good {k : ℝ} (hk : flowing k) (P : Measure CPath) [IsProbabilityMeasure P]
    (hB0 : IsBrownianReal RadTransfer.canonBM0 P) (H : ℚ → Set CPath) (hPw : IsBrownianReal canonBM P)
    (hHae : ∀ v, ∀ᵐ f ∂P, f ∈ H v)
    (hHc : ∀ v : ℚ, ∀ f g : CPath, EqOn f.1 g.1 (Iic (v:ℝ).toNNReal) → f ∈ H v → g ∈ H v)
    (w x : ℝ) (hx : x ∈ Icc 0 (2 * π)) :
    ∀ᵐ f ∂P, IGBlueprint.Lib.N20_1R.Sh (-(2 * π)) (radProc k (2 - k) 0 w x RadTransfer.canonBM0 f) ∈ good k H := by
  have hq : 0 < k := hk.1
  have hρ : -2 < 2 - k := by linarith [hk.2]
  have hpi := Real.pi_pos
  have hBm : ∀ t, Measurable (RadTransfer.canonBM0 t) := RadTransfer.measurable_canonBM0
  have hBc : ∀ f : CPath, Continuous (RadTransfer.canonBM0 · f) := RadTransfer.continuous_canonBM0
  have hGE := ae_goodE (q := k) (ρ := 2 - k) (μ := 0) (x := x) hB0 hBm hBc hρ hx
  set R : CPath → Radial := fun f =>
    IGBlueprint.Lib.N20_1R.Sh (-(2 * π)) (radProc k (2 - k) 0 w x RadTransfer.canonBM0 f) with hR
  have hRW : ∀ f, (R f).W = (radProc k (2 - k) 0 w x RadTransfer.canonBM0 f).W := fun f => rfl
  have hRV : ∀ f t, (R f).V 0 t = (radProc k (2 - k) 0 w x RadTransfer.canonBM0 f).V 0 t + -(2 * π) :=
    fun f t => by simp [hR, IGBlueprint.Lib.N20_1R.Sh]
  have hRC : ∀ f, R f ∈ RadTransfer.Cont := by
    intro f
    have h := continuous_radProc (q := k) (μ := 0) (w := w) (x := x) (ρ := 2 - k) hBc hρ f
    refine ⟨h.1, fun i => ?_⟩
    by_cases hi : i = 0
    · subst hi
      have e : (R f).V 0 = fun t => (radProc k (2 - k) 0 w x RadTransfer.canonBM0 f).V 0 t + -(2 * π) :=
        funext (hRV f)
      rw [e]; exact (h.2 0).add_const _
    · have e : (R f).V i = (radProc k (2 - k) 0 w x RadTransfer.canonBM0 f).V i := by
        simp [hR, IGBlueprint.Lib.N20_1R.Sh, hi]
      rw [e]; exact h.2 i
  -- the values on the good event
  have hval : ∀ f, GoodE k (2 - k) 0 x RadTransfer.canonBM0 f →
      (R f).W 0 = w ∧ (R f).V 0 0 = w + x - 2 * π ∧
      (∀ t : ℝ≥0, gapR (R f) t = gapPath k (2 - k) 0 x RadTransfer.canonBM0 f t) ∧
      (∀ t : ℝ≥0, (R f).V 0 t = w + x - 2 * π + cotInt (gapPath k (2 - k) 0 x RadTransfer.canonBM0 f) t) := by
    intro f hf
    have hg0 : gapPath k (2 - k) 0 x RadTransfer.canonBM0 f 0 = x := by
      have h := hf.2 0
      simpa [gapPath, RadTransfer.canonBM0_zero] using h
    have hVt : ∀ t : ℝ≥0, (R f).V 0 t = w + x - 2 * π + cotInt (gapPath k (2 - k) 0 x RadTransfer.canonBM0 f) t := by
      intro t
      rw [hRV, radProc_V, if_pos hf.1, if_pos rfl]; ring
    have hWt : ∀ t : ℝ≥0, (R f).W t = w + x + cotInt (gapPath k (2 - k) 0 x RadTransfer.canonBM0 f) t -
        gapPath k (2 - k) 0 x RadTransfer.canonBM0 f t := by
      intro t
      rw [hRW, radProc_W, if_pos hf.1]
    have hci : cotInt (gapPath k (2 - k) 0 x RadTransfer.canonBM0 f) 0 = 0 := by simp [cotInt]
    refine ⟨?_, ?_, fun t => ?_, hVt⟩
    · rw [hWt, hci, hg0]; ring
    · rw [hVt, hci]; ring
    · unfold gapR
      rw [Real.toNNReal_coe, hVt, hWt]; ring
  have hFlow : ∀ f, GoodE k (2 - k) 0 x RadTransfer.canonBM0 f → Flow (R f) := by
    intro f hf T _ _ s hs _
    obtain ⟨-, hV0, hgap, hVt⟩ := hval f hf
    have hs' : (0:ℝ) ≤ s := by exact_mod_cast hs
    rw [hVt, hV0]
    unfold cotInt
    rw [Real.coe_toNNReal _ hs']
    congr 1
    refine intervalIntegral.integral_congr fun u _ => ?_
    have h := hgap u.toNNReal
    unfold gapR at h
    rw [Real.toNNReal_coe] at h
    have e : ((R f).V 0 u.toNNReal - (R f).W u.toNNReal) / 2 + π =
        gapPath k (2 - k) 0 x RadTransfer.canonBM0 f u.toNNReal / 2 := by linarith
    show Real.cot (gapPath k (2 - k) 0 x RadTransfer.canonBM0 f u.toNNReal / 2) = _
    rw [← e, cot_add_pi']
  have hdrv : ∀ (a : ℚ) (n : ℕ) (T v : ℚ),
      ∀ᵐ f ∂P, Cnd a n T v (R f) → drvC k a n T (R f) (hRC f).1 ∈ H v := by
    intro a n T v
    by_cases hconst : (0 ≤ T ∧ 0 ≤ v) ∧ (a:ℝ) - w ∈ Icc (4 * eps n) (2 * π - 4 * eps n) ∧
        Real.sin (((a:ℝ) - w - x) / 2) < 0
    swap
    · filter_upwards [hGE] with f hf hC
      exfalso
      obtain ⟨hW0, hV0, -, -⟩ := hval f hf
      have hTr : (0:ℝ) ≤ T := by exact_mod_cast hC.1.1
      refine hconst ⟨hC.1, ?_, ?_⟩
      · have h := hC.2.2.1 0 ⟨le_rfl, hTr⟩
        rw [Yp_zero (continuous_wr (hRC f).1) (eps_pos n) (eps_lt_pi n)] at h
        simpa only [y0r, hW0] using h
      · have h := hC.2.2.2.1
        rw [hV0] at h
        have e : ((a:ℝ) - (w + x - 2 * π) - 2 * π) = (a:ℝ) - w - x := by ring
        rwa [e] at h
    obtain ⟨⟨hT, hv⟩, ha1, ha2⟩ := hconst
    have hTr : (0:ℝ) ≤ T := by exact_mod_cast hT
    have hvr : (0:ℝ) ≤ v := by exact_mod_cast hv
    set ε := eps n with hε'
    have hε : 0 < ε := eps_pos n
    have hεπ : ε < π := eps_lt_pi n
    set p : Prm := ⟨ε, a, 0⟩ with hp
    set w0 : ℝ≥0 → CPath → ℝ := wS k (2 - k) 0 w x RadTransfer.canonBM0 0 with hw0
    set g0 : ℝ≥0 → CPath → ℝ := gS k (2 - k) 0 w x RadTransfer.canonBM0 0 with hg0
    set β0 : ℝ≥0 → CPath → ℝ := βS RadTransfer.canonBM0 0 with hβ0
    set 𝓕 := IGBlueprint.Lib.ChartRad.𝓗 k (2 - k) 0 x hBm hBc hρ P 0 with h𝓕
    have hw0c : ∀ f, Continuous (w0 · f) := continuous_wS (q := k) (μ := 0) (w := w) (x := x) hBc hρ 0
    have hg0c : ∀ f, Continuous (g0 · f) := continuous_gS (q := k) (μ := 0) (w := w) (x := x) hBc hρ 0
    have hw0m : StronglyAdapted 𝓕 w0 := fun t =>
      (measurable_wS (q := k) (μ := 0) (w := w) (x := x) hBm hBc hρ 0 t).stronglyMeasurable
    have hg0m : StronglyAdapted 𝓕 g0 := fun t =>
      (measurable_gS (q := k) (μ := 0) (w := w) (x := x) hBm hBc hρ 0 t).stronglyMeasurable
    have hβ : IsFilteredBrownianReal 𝓕 β0 P := isFilteredBrownianReal_βS hB0 hBm hBc hρ hx 0
    have hβc : ∀ f, Continuous (β0 · f) := continuous_βS hBc 0
    set cap : ℝ≥0 := 2 * (T:ℝ).toNNReal + 2 with hcap
    obtain ⟨Q, hQ, βt, hβt, hβtc, hgir⟩ := IGBlueprint.Lib.ChartGirs.exists_girsanov hβ hβc
      (Y := Yt p w0) (IGBlueprint.Lib.ChartProc.measurable_Yt (p := p) hw0m hw0c hε hεπ)
      (IGBlueprint.Lib.ChartProc.continuous_Yt (p := p) hw0c hε hεπ)
      (continuous_thG (q := k) (μ := 0) (ρ := 2 - k) hε hεπ) (abs_thG_le hq hε hεπ) cap
    haveI := hQ.isProb
    set N := toMeasurable P {f | ¬GoodE k (2 - k) 0 x RadTransfer.canonBM0 f} with hN
    have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
    have hN0 : P N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 hGE
    set G : Set CPath := Nᶜ with hG
    have hGm : MeasurableSet[𝓕 0] G :=
      (Ito.measurableSet_usualAugmentation_of_null hNm hN0 0).compl
    have hGgood : ∀ f ∈ G, GoodE k (2 - k) 0 x RadTransfer.canonBM0 f := by
      intro f hf
      by_contra h
      exact hf (subset_toMeasurable P {f | ¬GoodE k (2 - k) 0 x RadTransfer.canonBM0 f} h)
    have hGP : ∀ᵐ f ∂P, f ∈ G := measure_eq_zero_iff_ae_notMem.1 hN0
    have hGQ : ∀ᵐ f ∂Q, f ∈ G := hQ.ac.ae_le hGP
    have hw0R : ∀ f, wr (R f) = rp w0 f := by
      intro f
      funext u
      show (R f).W u.toNNReal = (radProc k (2 - k) 0 w x RadTransfer.canonBM0 f).W (0 + u.toNNReal)
      rw [zero_add, hRW]
    have hy0 : ∀ f ∈ G, y0 p w0 f = (a:ℝ) - w := by
      intro f hf
      have h : w0 0 f = w := by
        have := (hval f (hGgood f hf)).1
        show (radProc k (2 - k) 0 w x RadTransfer.canonBM0 f).W (0 + 0) = w
        rwa [add_zero]
      simp [y0, hp, h]
    have hy0R : ∀ f ∈ G, y0r a (R f) = y0 p w0 f := by
      intro f hf
      rw [hy0 f hf, y0r, (hval f (hGgood f hf)).1]
    have hgapg : ∀ f ∈ G, ∀ s : ℝ, gapR (R f) s = g0 s.toNNReal f := by
      intro f hf s
      have e : gapR (R f) s = gapR (R f) (s.toNNReal : ℝ) := by
        unfold gapR; rw [Real.toNNReal_coe]
      rw [e, (hval f (hGgood f hf)).2.2.1 s.toNNReal, hg0, gS_eq_of_fin (hGgood f hf).1, zero_add]
    have hgap0 : ∀ f ∈ G, g0 0 f = x := by
      intro f hf
      have h := hgapg f hf 0
      rw [Real.toNNReal_zero] at h
      have hv := hval f (hGgood f hf)
      rw [← h]
      unfold gapR
      rw [Real.toNNReal_zero, hv.1, hv.2.1]; ring
    have hW : WinHyp 𝓕 Q k 0 (2 - k) p cap (fun _ => 1) w0 g0 β0 βt 1 G := by
      refine
        { hq := hq, hε := hε, hε4 := four_eps_le n, hm := one_pos, hwm := hw0m, hwc := hw0c, hgm := hg0m,
          hgc := hg0c, ha := measurable_const, hB := hβt, hBc := hβtc, hB0 := fun f => ?_, hG := hGm,
          good := fun f hf => ?_ }
      · rw [hgir f 0 zero_le, hβ0]; simp [βS]
      · refine ⟨goodPath_of_goodE (w := w) hq hρ hBc (hGgood f hf) 0, fun t ht => hgir f t ht, ?_, by simp⟩
        rw [hy0 f hf]
        show (a:ℝ) - w ∈ Icc (2 * ε) (2 * π - 2 * ε)
        exact ⟨by linarith [ha1.1], by linarith [ha1.2]⟩
    have hgap : ∀ f ∈ G, GapOn (rp w0 f) (rp g0 f) (S2 p w0 G cap f) := fun f hf =>
      gapOn_of_goodE (w := w) hq hρ hBc (hGgood f hf) 0 (NNReal.coe_nonneg _)
    have hbb : ∀ f ∈ G, bb p.ε (y0 p w0 f) (rp w0 f) (rp g0 f) 0 = ((a:ℝ) - w - x) / 2 := by
      intro f hf
      rw [bb_zero (p := p) hw0c hε hεπ, hy0 f hf, hgap0 f hf]
    have hneg : ∀ f ∈ G, Real.sin (bb p.ε (y0 p w0 f) (rp w0 f) (rp g0 f) 0) < 0 := fun f hf => by
      rw [hbb f hf]; exact ha2
    have hxl : ∀ f ∈ G, Vh ((fun _ : CPath => (1:ℝ)) f) p.ε (y0 p w0 f) (rp w0 f) (rp g0 f) 0 =
        Real.cot (((a:ℝ) - w - x) / 2) - gDrift 1 0 ε ((a:ℝ) - w) := by
      intro f hf
      have hc : Continuous (rp w0 f) := continuous_rp hw0c f
      have hz : Zp p.ε (y0 p w0 f) (rp w0 f) 0 = gDrift 1 0 ε ((a:ℝ) - w) := by
        rw [Zp, Yp_zero hc (show 0 < p.ε from hε) (show p.ε < π from hεπ), hy0 f hf]
      rw [Vh, Ap_zero, Cp_zero, hbb f hf, hz]
      ring
    have hE := hW.isSLEEvolutionUpTo_left hρ hGQ hgap hneg hxl
    have hy4 : ∀ f ∈ G, y0 p w0 f ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε) := fun f hf => by
      rw [hy0 f hf]; exact ha1
    have hcappos : 0 < cap := by rw [hcap]; positivity
    have hTcap : ((T:ℝ).toNNReal : ℝ≥0) < cap / 2 := by
      have e : cap / 2 = (T:ℝ).toNNReal + 1 := by
        rw [hcap, ← NNReal.coe_inj]; push_cast; ring
      rw [e]; exact lt_add_one _
    have hTT : ((T:ℝ).toNNReal : ℝ) = T := Real.coe_toNNReal _ hTr
    set V : ℝ≥0 := (v:ℝ).toNNReal with hV
    have hVv : (V:ℝ) = v := Real.coe_toNNReal _ hvr
    have hM : ∀ M : ℕ, ∀ᵐ f ∂P, Cnd a n T v (R f) →
        (∀ s ∈ Icc (0:ℝ) T, 1 / ((M:ℝ) + 1) < Real.sin (gapR (R f) s / 2)) →
        drvC k a n T (R f) (hRC f).1 ∈ H v := by
      intro M
      have hMpos : (0:ℝ) < 1 / ((M:ℝ) + 1) := by positivity
      set φ : ℝ≥0 → CPath → ℝ := fun t f => Real.sin (g0 t f / 2) with hφ
      set U : CPath → ℝ≥0 := fun f =>
        min (S3 p w0 G cap f) (hittingBtwn φ (Iic (1 / ((M:ℝ) + 1))) 0 cap f) with hUd
      have hφa : Adapted 𝓕 φ := fun t =>
        Real.measurable_sin.comp ((hg0m t).measurable.div_const 2)
      have hφc : ∀ f, Continuous (φ · f) := fun f => Real.continuous_sin.comp ((hg0c f).div_const 2)
      have hU : IsStoppingTime 𝓕 (fun f => (U f : WithTop ℝ≥0)) := by
        have h1 : IsStoppingTime 𝓕 (fun f => (S3 p w0 G cap f : WithTop ℝ≥0)) :=
          isStoppingTime_Sx (p := p) hw0m hw0c hε hεπ hGm _ _
        have h2 := QuantumZipper.ItoLite.isStoppingTime_hittingBtwn_of_isClosed (𝓕 := 𝓕) hφa hφc
          (isClosed_Iic (a := 1 / ((M:ℝ) + 1))) cap
        have := h1.min h2
        simpa only [hUd, WithTop.coe_min] using this
      have hUS : ∀ f ∈ G, U f ≤ S2 p w0 G cap f := fun f hf =>
        (min_le_left _ _).trans (hW.S3_lt_S2 hcappos hy4 hf).le
      set τ : CPath → ℝ≥0∞ := fun f =>
        ((min (IGBlueprint.Lib.RadialChordalLaw.chartCut p (fun _ => 1) w0 G U f) (V + 1) : ℝ≥0) : ℝ≥0∞) with hτ
      set 𝓖 := Zhan.Retarget.timeChangeFilt 𝓕 hW.isStoppingTime_invClk hW.invClk_mono with h𝓖
      have hchart : IsStoppingTime 𝓖 (fun f =>
          (IGBlueprint.Lib.RadialChordalLaw.chartCut p (fun _ => 1) w0 G U f : WithTop ℝ≥0)) :=
        (IGBlueprint.Lib.RadialChordalLaw.WinHyp.toG hW).isStoppingTime_chartCut hU hUS
      have hτm : ∀ s : ℝ≥0, MeasurableSet[𝓖 s] {f | τ f ≤ s} := by
        intro s
        have h := (hchart.min (isStoppingTime_const 𝓖 (V + 1))) s
        have e : {f | τ f ≤ (s:ℝ≥0∞)} = {f | min
            ((IGBlueprint.Lib.RadialChordalLaw.chartCut p (fun _ => 1) w0 G U f : ℝ≥0) : WithTop ℝ≥0)
            (((V + 1 : ℝ≥0)) : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} := by
          ext f
          simp only [mem_ofPred_eq, hτ, ENNReal.coe_le_coe, ← WithTop.coe_min, WithTop.coe_le_coe]
        rw [e]
        exact h
      have hτζ : ∀ f, τ f ≤ τE p cap (fun _ => 1) w0 G f := by
        intro f
        refine (ENNReal.coe_le_coe.2 (min_le_left _ _)).trans ?_
        unfold IGBlueprint.Lib.RadialChordalLaw.chartCut τE
        split_ifs with hf
        · refine ENNReal.ofReal_le_ofReal ?_
          exact (up_strictMonoOn (y0 := y0 p w0 f) (A0 := 1) (continuous_rp hw0c f)
            (show 0 < p.ε from hε) (show p.ε < π from hεπ) one_pos).monotoneOn
            (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 (hUS f hf))
        · simp
      have hτT : ∀ f, τ f ≤ ((V + 1 : ℝ≥0) : ℝ≥0∞) := fun f => ENNReal.coe_le_coe.2 (min_le_right _ _)
      set δ : ℝ := Real.exp (-(1 / 2) * ((Zb ε ^ 2 + 1) * cap)) * (1 / ((M:ℝ) + 1)) with hδd
      have hδpos : 0 < δ := mul_pos (Real.exp_pos _) hMpos
      -- before the cut
      have hbefore : ∀ f ∈ G, ∀ t : ℝ≥0, (t:ℝ≥0∞) < τ f →
          (t:ℝ) ≤ ut p (fun _ => 1) w0 (S2 p w0 G cap f) f ∧
          tauW k (2 - k) p cap (fun _ => 1) w0 g0 βt G t f < U f := by
        intro f hf t ht
        have ht1 : t < IGBlueprint.Lib.RadialChordalLaw.chartCut p (fun _ => 1) w0 G U f :=
          (ENNReal.coe_lt_coe.1 ht).trans_le (min_le_left _ _)
        rw [IGBlueprint.Lib.RadialChordalLaw.chartCut, if_pos hf, Real.lt_toNNReal_iff_coe_lt] at ht1
        have hmo : StrictMonoOn (up 1 p.ε (y0 p w0 f) (rp w0 f)) (Ici 0) :=
          up_strictMonoOn (y0 := y0 p w0 f) (continuous_rp hw0c f)
            (show 0 < p.ε from hε) (show p.ε < π from hεπ) one_pos
        have ht2 : (t:ℝ) ≤ ut p (fun _ => 1) w0 (S2 p w0 G cap f) f :=
          ht1.le.trans (hmo.monotoneOn (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
            (NNReal.coe_le_coe.2 (hUS f hf)))
        refine ⟨ht2, ?_⟩
        have h3 := hW.ut_tauW (βt := βt) hf ht2
        rw [← NNReal.coe_lt_coe]
        refine (hmo.lt_iff_lt (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).1 ?_
        show ut p (fun _ => 1) w0 (tauW k (2 - k) p cap (fun _ => 1) w0 g0 βt G t f) f <
          ut p (fun _ => 1) w0 (U f) f
        rw [h3]; exact ht1
      have hgapG : ∀ᵐ f ∂Q, ∀ t : ℝ≥0, (t:ℝ≥0∞) < τ f →
          (∀ i : Fin 1, (![(0:ℝ)] : Fin 1 → ℝ) i ≠ (![2 - k] : Fin 1 → ℝ) i →
            δ ≤ |WE k (2 - k) p cap (fun _ => 1) w0 g0 βt G t f -
              VE k (2 - k) p cap (fun _ => 1) w0 g0 βt G t f|) ∧
          ∀ i : Fin 0, (![] : Fin 0 → ℝ) i ≠ (![] : Fin 0 → ℝ) i →
            δ ≤ |WE k (2 - k) p cap (fun _ => 1) w0 g0 βt G t f - (![] : Fin 0 → ℝ≥0 → CPath → ℝ) i t f| := by
        filter_upwards [hGQ] with f hf t ht
        refine ⟨fun _ _ => ?_, fun i => i.elim0⟩
        obtain ⟨ht2, ht3⟩ := hbefore f hf t ht
        set s := tauW k (2 - k) p cap (fun _ => 1) w0 g0 βt G t f with hs
        have hsS2 : s ≤ S2 p w0 G cap f := ht3.le.trans (hUS f hf)
        have hcp := hW.clockPath (βt := βt) hf (hgap f hf) (hneg f hf).ne
        have hsI : (s:ℝ) ∈ Icc (0:ℝ) (S2 p w0 G cap f) := ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hsS2⟩
        have hsub := hcp.Vh_sub_Wh_eq hsI
        have hY := hW.Y_mem_S3 hy4 hf (ht3.le.trans (min_le_left _ _))
        have hY' : Yp p.ε (y0 p w0 f) (rp w0 f) s ∈ Icc (3 * p.ε) (2 * π - 3 * p.ε) := hY
        have hsinY : 0 < Real.sin (Yp p.ε (y0 p w0 f) (rp w0 f) s / 2) := by
          have h3 : (0:ℝ) < p.ε := hε
          exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hY'.1]) (by linarith [hY'.2])
        have hsinb := hcp.sin_ne hsI
        have hnm : φ s f ∉ Iic (1 / ((M:ℝ) + 1)) :=
          notMem_of_lt_hittingBtwn (u := φ) (n := (0:ℝ≥0)) (m := cap) (ht3.trans_le (min_le_right _ _)) zero_le
        have hφs : 1 / ((M:ℝ) + 1) < Real.sin (g0 s f / 2) := not_le.1 hnm
        have hgs : rp g0 f s = g0 s f := rp_coe g0 f s
        have hA : Real.exp (-(1 / 2) * ((Zb ε ^ 2 + 1) * cap)) ≤ Ap 1 p.ε (y0 p w0 f) (rp w0 f) s := by
          have h1 := Ap_ge (y0 := y0 p w0 f) (A0 := 1) (continuous_rp hw0c f)
            (show 0 < p.ε from hε) (show p.ε < π from hεπ) zero_le_one s.coe_nonneg
          rw [one_mul] at h1
          refine le_trans (Real.exp_le_exp.2 ?_) h1
          have hsc : (s:ℝ) ≤ cap := NNReal.coe_le_coe.2 (hsS2.trans (Sx_le f))
          have hZ : (0:ℝ) ≤ Zb ε ^ 2 + 1 := by positivity
          have := mul_le_mul_of_nonneg_left hsc hZ
          have hpε : p.ε = ε := rfl
          rw [hpε]
          linarith
        have hden : |Real.sin (bb p.ε (y0 p w0 f) (rp w0 f) (rp g0 f) s) *
            Real.sin (Yp p.ε (y0 p w0 f) (rp w0 f) s / 2)| ≤ 1 := by
          rw [abs_mul]
          exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
        have hden0 : 0 < |Real.sin (bb p.ε (y0 p w0 f) (rp w0 f) (rp g0 f) s) *
            Real.sin (Yp p.ε (y0 p w0 f) (rp w0 f) s / 2)| := abs_pos.2 (mul_ne_zero hsinb hsinY.ne')
        have hApos : 0 < Ap 1 p.ε (y0 p w0 f) (rp w0 f) s := (Real.exp_pos _).trans_le hA
        have hnum : δ ≤ |Ap 1 p.ε (y0 p w0 f) (rp w0 f) s * Real.sin (rp g0 f s / 2)| := by
          rw [abs_mul, abs_of_pos hApos, hgs, abs_of_pos (hMpos.trans hφs)]
          exact mul_le_mul hA hφs.le hMpos.le hApos.le
        have hfin : δ ≤ |Vh 1 p.ε (y0 p w0 f) (rp w0 f) (rp g0 f) s - Wh 1 p.ε (y0 p w0 f) (rp w0 f) s| := by
          rw [hsub, abs_div, le_div_iff₀ hden0]
          exact (mul_le_of_le_one_right hδpos.le hden).trans hnum
        rw [abs_sub_comm]
        exact hfin
      obtain ⟨hQ2, hE2⟩ := hE.girsanov_changeWeights hq ![(0:ℝ)] ![] hτm hτζ (T := V + 1) hτT hδpos hgapG
      haveI := hQ2.isProb
      obtain ⟨b, hbm, hbc, -, hbB, hbe⟩ := QuantumZipper.RS.exists_good_version0 hE2.brownian.1
      have hlaw := IGBlueprint.Lib.ExtMillerWu.wiener_unique
        (QuantumZipper.RS.isBrownianReal_canonBM hbB.toIsPreBrownianReal hbm hbc) hPw
      have hbH := hHae v
      rw [← hlaw] at hbH
      have hbH' := ae_of_ae_map (measurable_toCPath hbm hbc).aemeasurable hbH
      refine hQ.ac'.ae_le (hQ2.ac'.ae_le ?_)
      filter_upwards [hbH', hbe, hE2.ae_path, hQ2.ac.ae_le hGQ] with f hfH hfe hfp hf hC hsin
      -- the driver of the chart agrees with a good path up to the horizon
      refine hHc v (toCPath b hbc f) _ (fun u hu => ?_) hfH
      have huV : u ≤ V := hu
      have hvU : (v:ℝ) < ut p (fun _ => 1) w0 (U f) f := by
        have hin : ∀ t ≤ (T:ℝ).toNNReal, Yt p w0 t f ∈ Ioo (3 * p.ε) (2 * π - 3 * p.ε) := by
          intro t ht
          have htT : (t:ℝ) ≤ T := by rw [← hTT]; exact NNReal.coe_le_coe.2 ht
          have h := hC.2.2.1 t ⟨t.coe_nonneg, htT⟩
          rw [hy0R f hf, hw0R f] at h
          have h3 : (0:ℝ) < ε := hε
          have h' : Yp p.ε (y0 p w0 f) (rp w0 f) t ∈ Icc (4 * ε) (2 * π - 4 * ε) := h
          show Yp p.ε (y0 p w0 f) (rp w0 f) t ∈ Ioo (3 * ε) (2 * π - 3 * ε)
          exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
        have hS3 : (T:ℝ).toNNReal < S3 p w0 G cap f :=
          lt_Sx hw0c hε hεπ hf hTcap hin
        have hlow : ∀ t ≤ (T:ℝ).toNNReal, φ t f ∉ Iic (1 / ((M:ℝ) + 1)) := by
          intro t ht
          have htT : (t:ℝ) ≤ T := by rw [← hTT]; exact NNReal.coe_le_coe.2 ht
          have h := hsin t ⟨t.coe_nonneg, htT⟩
          rw [hgapg f hf, Real.toNNReal_coe] at h
          exact not_le.2 h
        have hTc : (T:ℝ).toNNReal < cap := hTcap.trans_le (half_le_self zero_le)
        have hhit : (T:ℝ).toNNReal < hittingBtwn φ (Iic (1 / ((M:ℝ) + 1))) 0 cap f := by
          simp only [hittingBtwn]
          split_ifs with h
          · have hcl : IsClosed (Icc 0 cap ∩ {i | φ i f ∈ Iic (1 / ((M:ℝ) + 1))}) :=
              isClosed_Icc.inter (isClosed_Iic.preimage (hφc f))
            obtain ⟨j, hj1, hj2⟩ := h
            have hmem := hcl.csInf_mem ⟨j, hj1, hj2⟩ (OrderBot.bddBelow _)
            by_contra hle
            exact hlow _ (not_lt.1 hle) hmem.2
          · exact hTc
        have hTU : (T:ℝ).toNNReal < U f := lt_min hS3 hhit
        have hmo : StrictMonoOn (up 1 p.ε (y0 p w0 f) (rp w0 f)) (Ici 0) :=
          up_strictMonoOn (y0 := y0 p w0 f) (continuous_rp hw0c f)
            (show 0 < p.ε from hε) (show p.ε < π from hεπ) one_pos
        have h1 := hmo (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) (NNReal.coe_lt_coe.2 hTU)
        rw [hTT] at h1
        have h2 := hC.2.2.2.2
        rw [hy0R f hf, hw0R f] at h2
        exact h2.trans h1
      have huτ : (u:ℝ≥0∞) < τ f := by
        refine ENNReal.coe_lt_coe.2 (lt_min ?_ (huV.trans_lt (lt_add_one _)))
        rw [IGBlueprint.Lib.RadialChordalLaw.chartCut, if_pos hf, Real.lt_toNNReal_iff_coe_lt]
        exact ((NNReal.coe_le_coe.2 huV).trans_eq hVv).trans_lt hvU
      have hWeq : WE k (2 - k) p cap (fun _ => 1) w0 g0 βt G u f = Real.sqrt k * b u f := by
        have h := hfp.w_eq huτ
        rw [hfe u]
        rw [h]
        simp [Fin.sum_univ_one]
      have hchD : chD 1 ε (y0r a (R f)) (wr (R f)) ((T:ℝ).toNNReal : ℝ) u =
          WE k (2 - k) p cap (fun _ => 1) w0 g0 βt G u f := by
        rw [hy0R f hf, hw0R f, hTT]
        have hwc : Continuous (rp w0 f) := continuous_rp hw0c f
        have hmo : StrictMonoOn (up 1 p.ε (y0 p w0 f) (rp w0 f)) (Ici 0) :=
          up_strictMonoOn (y0 := y0 p w0 f) hwc (show 0 < p.ε from hε) (show p.ε < π from hεπ) one_pos
        have hcU : ContinuousOn (up 1 p.ε (y0 p w0 f) (rp w0 f)) (Icc 0 (T:ℝ)) := fun r hr =>
          (hasDerivWithinAt_up hwc (show 0 < p.ε from hε) (show p.ε < π from hεπ) hTr hr).continuousWithinAt
        have huT : (u:ℝ) ≤ up 1 p.ε (y0 p w0 f) (rp w0 f) T := by
          have h2 := hC.2.2.2.2
          rw [hy0R f hf, hw0R f] at h2
          exact ((NNReal.coe_le_coe.2 huV).trans_eq hVv).trans h2.le
        obtain ⟨hi1, hi2⟩ := invClock_spec hTr hcU up_zero ⟨u.coe_nonneg, huT⟩
        have hτu := hW.ut_tauW (βt := βt) hf (hbefore f hf u huτ).1
        have heq : (tauW k (2 - k) p cap (fun _ => 1) w0 g0 βt G u f : ℝ) =
            invClock (up 1 p.ε (y0 p w0 f) (rp w0 f)) T u :=
          hmo.injOn (mem_Ici.2 (NNReal.coe_nonneg _)) (mem_Ici.2 hi1.1) (Eq.trans hτu hi2.symm)
        have hpε : p.ε = ε := rfl
        rw [← hpε]
        simp only [WE]
        rw [chD, max_eq_right (le_min hTr hi1.1), min_eq_right hi1.2, heq]
        rfl
      show b u f = chD 1 (eps n) (y0r a (R f)) (wr (R f)) ((T:ℝ).toNNReal : ℝ) u / Real.sqrt k
      rw [← hε', hchD, hWeq, mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hq).ne']
    have hall : ∀ᵐ f ∂P, ∀ M : ℕ, Cnd a n T v (R f) →
        (∀ s ∈ Icc (0:ℝ) T, 1 / ((M:ℝ) + 1) < Real.sin (gapR (R f) s / 2)) →
        drvC k a n T (R f) (hRC f).1 ∈ H v := ae_all_iff.2 hM
    filter_upwards [hall] with f hf hC
    have hcont : Continuous fun s => Real.sin (gapR (R f) s / 2) :=
      Real.continuous_sin.comp ((continuous_gapR (hRC f).1 ((hRC f).2 0)).div_const 2)
    obtain ⟨s0, hs0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hTr) hcont.continuousOn
    have hpos : 0 < Real.sin (gapR (R f) s0 / 2) := by
      have h := hC.2.1 s0 hs0
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])
    obtain ⟨M, hM'⟩ := exists_nat_one_div_lt hpos
    exact hf M hC fun s hs => hM'.trans_le (isMinOn_iff.1 hmin s hs)
  have h1 : ∀ᵐ f ∂P, ∀ (a : ℚ) (n : ℕ) (T v : ℚ), Cnd a n T v (R f) → drvC k a n T (R f) (hRC f).1 ∈ H v := by
    simp only [ae_all_iff]
    exact fun a n T v => hdrv a n T v
  filter_upwards [hGE, h1] with f hf h
  exact ⟨hRC f, hFlow f hf, h⟩

end MoT.N23.CoverChart

namespace MoT.N23.Piece

open MoT.N23.Cover MoT.N23.CoverChart

theorem cover_chart (k : ℝ) (hk : flowing k) (B : ℝ≥0 → Set (ℝ≥0 → ℝ)) (hB : DriverSets k B) :
    ∃ G : Set Radial, MeasurableSet G ∧
      (∀ w v : ℝ, w - v ∈ Ioo 0 (2 * Real.pi) → ∀ᵐ r ∂radial k 0 (CircleWord.reciprocal w v (2 - k)), r ∈ G) ∧
      ∀ r ∈ G, r.life = ⊤ → ∀ t₀ d : ℝ, 0 < t₀ → 0 < d →
        (∀ t : ℝ≥0, (t : ℝ) ≤ t₀ + d → -(r.oneGap t) ∈ Ioo 0 (2 * Real.pi)) → ChartAt B r t₀ := by
  obtain ⟨P, hPp, hB0, hP0⟩ := RadTransfer.exists_wiener
  have hPw : IsBrownianReal canonBM P :=
    ⟨hB0.toIsPreBrownianReal.congr (fun t => by
      filter_upwards [hP0] with f hf
      simp [RadTransfer.canonBM0, canonBM, hf]), Eventually.of_forall fun f => f.2⟩
  have hex : ∀ v : ℚ, ∃ H : Set CPath, MeasurableSet H ∧ (∀ f ∈ H, Gd k B (v:ℝ).toNNReal f) ∧ (∀ᵐ f ∂P, f ∈ H) ∧
      ∀ f g : CPath, EqOn f.1 g.1 (Iic (v:ℝ).toNNReal) → f ∈ H → g ∈ H := fun v => exists_H hk hB P hPw _
  choose H hHm hHg hHae hHc using hex
  have hGm := measurableSet_good k H hHm
  refine ⟨good k H, hGm, fun w v hwv => ?_, fun r hr _ t₀ d ht hd hgap =>
    chartAt_of_good hk hHg hr ht hd hgap⟩
  have hx : v + 2 * π - w ∈ Icc 0 (2 * π) := ⟨by linarith [hwv.2], by linarith [hwv.1]⟩
  have hρ : -2 < 2 - k := by linarith [hk.2]
  rw [IGBlueprint.Lib.N20_0.reciprocal_radial_eq_map k (2 - k) 0 w v hρ hx,
    ae_map_iff (p := fun r => r ∈ good k H) (IGBlueprint.Lib.N20_1R.measurable_Sh _).aemeasurable hGm]
  unfold OneRadial
  exact RadTransfer.ae_radial_of_ae hk.1 hρ hx hB0 hP0
    (ae_good hk P hB0 H hPw hHae hHc w _ hx)

end MoT.N23.Piece
