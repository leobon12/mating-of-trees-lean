import MoT.LevRecord
import MoT.LevTests
import MoT.Pf.S02_C0
import MoT.Pf.S02_C0b
import MoT.Pf.S02_C2iii
import MoT.Pf.S02_C5

/-!
# 24.N3, part a: the Wiener measure of the statement and its Markov property in the sector

Any whitened correlated planar Brownian motion has the law `wienerC` (`map_toC_whiten`), and at a fixed time `s` the
path killed outside the sector restarts from the killed kernel (`wienerC_markov`).
-/

set_option autoImplicit false
noncomputable section

namespace MoT.Sec24N3

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Pf.S02_C0 InteractingSLE MoT.Pf.S02_C2i
open scoped NNReal ENNReal Real

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-! ## Paths as random elements of `C(ℝ≥0, E)` -/

/-- A process with measurable marginals and almost surely continuous paths is an almost everywhere measurable random
continuous path. -/
lemma exists_measurable_toC {E : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [Zero E] (B : ℝ≥0 → Ω → E) (hm : AEMeasurable (path B) P)
    (hc : ∀ᵐ ω ∂P, Continuous (path B ω)) :
    ∃ f : Ω → C(ℝ≥0, E), Measurable f ∧ f =ᵐ[P] fun ω => toC (path B ω) := by
  classical
  set g := hm.mk (path B) with hg
  set N := toMeasurable P {ω | ¬(path B ω = g ω ∧ Continuous (path B ω))} with hN
  have hN0 : P N = 0 := by
    rw [hN, measure_toMeasurable]; exact ae_iff.1 (hm.ae_eq_mk.and hc)
  have hgood : ∀ ω, ω ∉ N → path B ω = g ω ∧ Continuous (path B ω) := by
    intro ω hω
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  set f : Ω → C(ℝ≥0, E) := fun ω => if h : ω ∈ N then toC (fun _ => 0) else
    ⟨g ω, (hgood ω h).1 ▸ (hgood ω h).2⟩ with hf
  refine ⟨f, ContinuousMap.measurable_iff_eval.2 fun t => ?_, ?_⟩
  · have e : (fun ω => f ω t) = N.piecewise (fun _ => toC (fun _ : ℝ≥0 => (0 : E)) t) fun ω => g ω t := by
      funext ω
      by_cases h : ω ∈ N
      · simp only [hf, dite_eq_left h, piecewise_eq_of_mem _ _ _ h]
      · simp only [hf, dite_eq_right h, piecewise_eq_of_notMem _ _ _ h, ContinuousMap.coe_mk]
    rw [e]
    exact Measurable.piecewise (measurableSet_toMeasurable _ _) measurable_const
      ((measurable_pi_apply t).comp hm.measurable_mk)
  · have : ∀ᵐ ω ∂P, ω ∉ N := by rw [ae_iff]; simpa using hN0
    filter_upwards [this] with ω h
    obtain ⟨e, c⟩ := hgood ω h
    have c' : Continuous (g ω) := e ▸ c
    simp only [hf, dite_eq_right h, e, toC, dite_eq_left c']

/-- Two measurable random continuous paths with the same law as processes have the same law. -/
lemma map_eq_of_map_coe {Ω' Ω'' : Type*} [MeasurableSpace Ω'] [MeasurableSpace Ω''] {Q : Measure Ω'} {Q' : Measure Ω''}
    {V : Ω' → C(ℝ≥0, ℂ)} {W : Ω'' → C(ℝ≥0, ℂ)} (hV : Measurable V) (hW : Measurable W)
    (h : Q.map (fun ω t => V ω t) = Q'.map (fun ω t => W ω t)) : Q.map V = Q'.map W := by
  have key : (inferInstance : MeasurableSpace C(ℝ≥0, ℂ)) ≤
      MeasurableSpace.comap (fun (f : C(ℝ≥0, ℂ)) (t : ℝ≥0) => f t) MeasurableSpace.pi := by
    have h : @Measurable _ _ (MeasurableSpace.comap (fun (f : C(ℝ≥0, ℂ)) (t : ℝ≥0) => f t) MeasurableSpace.pi) _
        (id : C(ℝ≥0, ℂ) → C(ℝ≥0, ℂ)) := by
      refine (@ContinuousMap.measurable_iff_eval ℝ≥0 ℂ _ _ _ _ _ _ _ _ C(ℝ≥0, ℂ)
        (MeasurableSpace.comap (fun (f : C(ℝ≥0, ℂ)) (t : ℝ≥0) => f t) MeasurableSpace.pi) id).2 fun t => ?_
      exact (measurable_pi_apply t).comp (comap_measurable _)
    intro s hs
    exact h hs
  refine Measure.ext fun A hA => ?_
  obtain ⟨S, hS, rfl⟩ := key _ hA
  have mV : Measurable fun ω t => V ω t := Measurable.of_eval fun t => (continuous_eval_const t).measurable.comp hV
  have mW : Measurable fun ω t => W ω t := Measurable.of_eval fun t => (continuous_eval_const t).measurable.comp hW
  have := congrArg (fun μ : Measure (ℝ≥0 → ℂ) => μ S) h
  simp only [Measure.map_apply mV hS, Measure.map_apply mW hS] at this
  rw [Measure.map_apply hV hA, Measure.map_apply hW hA]
  exact this

/-! ## The Wiener measure -/

lemma wiener_coord : IsBrownianReal (fun t (c : C(ℝ≥0, ℝ)) => c t) wiener ∧ IsProbabilityMeasure wiener := by
  have hB := isBrownianReal_stdBM
  have hm : AEMeasurable (path stdBM) LQGDimension.ExistAsm.stdP := QuantumZipper.IsBrownianReal.aemeasurable_pathOf hB
  obtain ⟨f, hf, hfe⟩ := exists_measurable_toC stdBM hm hB.cont
  have hw : wiener = LQGDimension.ExistAsm.stdP.map f := (Measure.map_congr hfe).symm
  have : IsProbabilityMeasure (LQGDimension.ExistAsm.stdP) := hB.isGaussianProcess.isProbabilityMeasure
  have mc : Measurable fun (c : C(ℝ≥0, ℝ)) (t : ℝ≥0) => c t :=
    Measurable.of_eval fun t => (continuous_eval_const t).measurable
  refine ⟨{ hasLaw := fun I => ?_, cont := ?_ }, ?_⟩
  · have mI : Measurable fun c : C(ℝ≥0, ℝ) => I.restrict (fun t => c t) := (Finset.measurable_restrict I).comp mc
    refine ⟨mI.aemeasurable, ?_⟩
    rw [hw, Measure.map_map mI hf, ← (hB.hasLaw I).map_eq]
    refine Measure.map_congr ?_
    filter_upwards [hfe, hB.cont] with ω h c
    funext i
    simp only [Function.comp_apply, Finset.restrict, h, toC]
    rw [dite_eq_left (show Continuous (path stdBM ω) from c)]
    rfl
  · exact ae_of_all _ fun c => c.continuous
  · rw [hw]; exact (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance

instance : IsProbabilityMeasure wiener := wiener_coord.2

/-- The complex path of a pair of real paths. -/
def cpair (w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) : C(ℝ≥0, ℂ) := toC fun t => (w.1 t : ℂ) + (w.2 t : ℂ) * Complex.I

lemma cpair_apply (w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) (t : ℝ≥0) : cpair w t = (w.1 t : ℂ) + (w.2 t : ℂ) * Complex.I := by
  have : Continuous fun t => (w.1 t : ℂ) + (w.2 t : ℂ) * Complex.I := by fun_prop
  simp only [cpair, toC, dite_eq_left this, ContinuousMap.coe_mk]

lemma measurable_cpair : Measurable cpair := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  simp only [cpair_apply]
  have h1 : Measurable fun w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => w.1 t := (continuous_eval_const t).measurable.comp measurable_fst
  have h2 : Measurable fun w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => w.2 t := (continuous_eval_const t).measurable.comp measurable_snd
  exact (Complex.measurable_ofReal.comp h1).add ((Complex.measurable_ofReal.comp h2).mul_const _)

lemma wienerC_eq : wienerC = (wiener.prod wiener).map cpair := rfl

instance : IsProbabilityMeasure wienerC := by
  rw [wienerC_eq]; exact (Measure.isProbabilityMeasure_map_iff measurable_cpair.aemeasurable).2 inferInstance

/-- Pull-back along a measure preserving map. -/
lemma isPlanarBM_comp {Ω' Ω'' : Type*} [MeasurableSpace Ω'] [MeasurableSpace Ω''] {Q : Measure Ω''} {μ : Measure Ω'}
    {σ ρ : ℝ} (f : Ω'' → Ω') (hf : MeasurePreserving f Q μ) (Y : ℝ≥0 → Ω' → ℝ × ℝ) (hY : IsPlanarBM σ ρ Y μ)
    (hYm : ∀ t, Measurable (Y t)) : IsPlanarBM σ ρ (fun t q => Y t (f q)) Q := by
  have mI : ∀ I : Finset ℝ≥0, Measurable fun ω => I.restrict (fun t => Y t ω) := fun I =>
    Measurable.of_eval fun i => hYm i
  have int : ∀ (g : Ω' → ℝ), Measurable g → ∫ q, g (f q) ∂Q = ∫ ω, g ω ∂μ := fun g hg => by
    rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable]
  have cv : ∀ (g k : Ω' → ℝ), Measurable g → Measurable k →
      cov[fun q => g (f q), fun q => k (f q); Q] = cov[g, k; μ] := fun g k hg hk => by
    rw [← hf.map_eq, covariance_map hg.aestronglyMeasurable hk.aestronglyMeasurable hf.measurable.aemeasurable]
    rfl
  refine ⟨⟨fun I => ⟨((mI I).comp hf.measurable).aemeasurable, ?_⟩⟩, fun t => ?_, fun t => ?_, fun a b => ?_,
    fun a b => ?_, fun a b => ?_, hf.quasiMeasurePreserving.ae hY.cont⟩
  · have e : Q.map (fun q => I.restrict (fun t => Y t (f q))) = μ.map (fun ω => I.restrict (fun t => Y t ω)) := by
      rw [← hf.map_eq, Measure.map_map (mI I) hf.measurable]; rfl
    rw [e]
    exact (hY.gauss.hasGaussianLaw I).isGaussian_map
  · rw [int (fun ω => (Y t ω).1) (hYm t).fst]; exact hY.mean₁ t
  · rw [int (fun ω => (Y t ω).2) (hYm t).snd]; exact hY.mean₂ t
  · rw [cv (fun ω => (Y a ω).1) (fun ω => (Y b ω).1) (hYm a).fst (hYm b).fst]; exact hY.cov₁₁ a b
  · rw [cv (fun ω => (Y a ω).2) (fun ω => (Y b ω).2) (hYm a).snd (hYm b).snd]; exact hY.cov₂₂ a b
  · rw [cv (fun ω => (Y a ω).1) (fun ω => (Y b ω).2) (hYm a).fst (hYm b).snd]; exact hY.cov₁₂ a b

/-- **A whitened correlated planar Brownian motion has the law `wienerC`.** -/
theorem map_toC_whiten [IsProbabilityMeasure P] {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1)
    {Z : ℝ≥0 → Ω → ℝ × ℝ} (hZ : IsPlanarBM σ ρ Z P) (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) :
    P.map (fun ω => (⟨fun t => whiten σ ρ (Z t ω), (continuous_whiten σ ρ).comp (hc ω)⟩ : C(ℝ≥0, ℂ))) = wienerC := by
  set s : ℝ := √(1 - ρ ^ 2) with hs
  have hρ2 : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hs0 : 0 < s := Real.sqrt_pos.2 hρ2
  have hs2 : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt hρ2.le
  set X : ℝ≥0 → C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → ℝ × ℝ :=
    fun t w => (σ * (ρ * w.2 t + s * w.1 t), σ * w.2 t) with hX
  have hW := wiener_coord.1
  have hXm : ∀ t, Measurable (X t) := fun t => by
    have h1 : Measurable fun w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => w.1 t := (continuous_eval_const t).measurable.comp measurable_fst
    have h2 : Measurable fun w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => w.2 t := (continuous_eval_const t).measurable.comp measurable_snd
    exact (((h2.const_mul ρ).add (h1.const_mul s)).const_mul σ).prodMk (h2.const_mul σ)
  have hXc : ∀ w, Continuous fun t => X t w := fun w => by
    simp only [hX]; fun_prop
  have hXB : IsPlanarBM σ ρ X (wiener.prod wiener) := by
    have h₁ : IsBrownianReal (fun t (w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) => w.2 t) (wiener.prod wiener) :=
      { hasLaw := fun I => (hW.hasLaw I).comp measurePreserving_snd.hasLaw
        cont := measurePreserving_snd.quasiMeasurePreserving.ae hW.cont }
    have h₂ : IsBrownianReal (fun t (w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) => w.1 t) (wiener.prod wiener) :=
      { hasLaw := fun I => (hW.hasLaw I).comp measurePreserving_fst.hasLaw
        cont := measurePreserving_fst.quasiMeasurePreserving.ae hW.cont }
    have mc : Measurable (path fun t (c : C(ℝ≥0, ℝ)) => c t) :=
      Measurable.of_eval fun t => (continuous_eval_const t).measurable
    have hi : IndepFun (path fun t (w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) => w.2 t)
        (path fun t (w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) => w.1 t) (wiener.prod wiener) :=
      (indepFun_prod₀ (μ := wiener) (ν := wiener) mc.aemeasurable mc.aemeasurable).symm
    have h := isPlanarBM_of_indep h₁ h₂ hi σ (ρ := ρ) ⟨hρ.1.le, hρ.2.le⟩
    -- the two coordinates exchange
    have g := h.gauss
    refine ⟨⟨fun I => ?_⟩, fun t => h.mean₂ t, fun t => h.mean₁ t, fun a b => h.cov₂₂ a b, fun a b => h.cov₁₁ a b,
      fun a b => ?_, ae_of_all _ fun w => hXc w⟩
    · let L : (I → ℝ × ℝ) →L[ℝ] (I → ℝ × ℝ) := ContinuousLinearMap.pi fun i =>
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.proj i)).prod
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj i))
      exact (g.hasGaussianLaw I).map_fun L
    · rw [covariance_comm]
      have := h.cov₁₂ b a
      simp only [hX, hs] at this ⊢
      rw [this]
      congr 1
      simp only [bmCov, abs_sub_comm (a : ℝ) b]
      ring
  -- both on the product space
  set Q := P.prod (wiener.prod wiener)
  have fst : MeasurePreserving Prod.fst Q P := measurePreserving_fst
  have snd : MeasurePreserving Prod.snd Q (wiener.prod wiener) := measurePreserving_snd
  have h1 := isPlanarBM_comp Prod.fst fst Z hZ hm
  have h2 := isPlanarBM_comp Prod.snd snd X hXB hXm
  have id := MoT.Pf.S02_C5.identDistrib_pathC h1 h2 (fun t => (hm t).comp measurable_fst)
    (fun t => (hXm t).comp measurable_snd) (fun q => hc q.1) (fun q => hXc q.2)
  let g : C(ℝ × ℝ, ℂ) := ⟨whiten σ ρ, continuous_whiten σ ρ⟩
  have mg : Measurable fun c : C(ℝ≥0, ℝ × ℝ) => g.comp c := (ContinuousMap.continuous_postcomp g).measurable
  have key := (id.comp mg).map_eq
  set V : Ω → C(ℝ≥0, ℂ) := fun ω => ⟨fun t => whiten σ ρ (Z t ω), (continuous_whiten σ ρ).comp (hc ω)⟩ with hV
  have mV : Measurable V := ContinuousMap.measurable_iff_eval.2 fun t => (continuous_whiten σ ρ).measurable.comp (hm t)
  have e1 : (fun c : C(ℝ≥0, ℝ × ℝ) => g.comp c) ∘ MoT.Pf.S02_C5.pathC (fun t (q : Ω × (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ))) => Z t q.1) (fun q => hc q.1) =
      V ∘ Prod.fst := rfl
  have e2 : (fun c : C(ℝ≥0, ℝ × ℝ) => g.comp c) ∘ MoT.Pf.S02_C5.pathC (fun t (q : Ω × (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ))) => X t q.2) (fun q => hXc q.2) =
      cpair ∘ Prod.snd := by
    funext q
    ext1 t
    rw [Function.comp_apply, Function.comp_apply, cpair_apply]
    change whiten σ ρ (X t q.2) = _
    have hcos : Real.cos (angle ρ) = -ρ := Real.cos_arccos (by linarith [hρ.2]) (by linarith [hρ.1])
    have hsin : Real.sin (angle ρ) = s := by rw [angle, Real.sin_arccos, neg_sq]
    have e1 : (σ * (ρ * q.2.2 t + s * q.2.1 t) + σ * q.2.2 t * -ρ) / (σ * s) = q.2.1 t := by
      field_simp
      ring
    have e2 : σ * q.2.2 t / σ = q.2.2 t := by field_simp
    simp only [whiten, hX, hcos, hsin, e1, e2]
  rw [e1, e2, ← Measure.map_map mV measurable_fst, ← Measure.map_map measurable_cpair measurable_snd, fst.map_eq,
    snd.map_eq] at key
  exact key

/-! ## The Markov property of the killed path -/

/-- `y + w(· ∧ t)`. -/
def stopAdd (t : ℝ≥0) (y : ℂ) (w : C(ℝ≥0, ℂ)) : C(ℝ≥0, ℂ) :=
  ContinuousMap.const _ y + w.comp ⟨fun u => min u t, by fun_prop⟩

/-- `w(s + ·) - w(s)`. -/
def shiftC (s : ℝ≥0) (w : C(ℝ≥0, ℂ)) : C(ℝ≥0, ℂ) :=
  w.comp ⟨fun u => s + u, by fun_prop⟩ - ContinuousMap.const _ (w s)

lemma continuous_stopAdd (t : ℝ≥0) : Continuous fun p : ℂ × C(ℝ≥0, ℂ) => stopAdd t p.1 p.2 :=
  (ContinuousMap.continuous_const'.comp continuous_fst).add ((ContinuousMap.continuous_precomp _).comp continuous_snd)

lemma toC_stop (t : ℝ≥0) (y : ℂ) (w : C(ℝ≥0, ℂ)) : toC (fun u => y + w (min u t)) = stopAdd t y w := by
  have : Continuous fun u => y + w (min u t) := by fun_prop
  simp only [toC, dite_eq_left this]
  rfl

/-- The starting points and paths which stay in the sector up to time `t`. -/
def staySet (θ : ℝ) (t : ℝ≥0) : Set (ℂ × C(ℝ≥0, ℂ)) := {p | ∀ u ≤ t, p.1 + p.2 u ∈ sector θ}

lemma isOpen_sector (θ : ℝ) (hθ : θ ∈ Ioo 0 π) : IsOpen (sector θ) := by
  have e : sector θ = {w : ℂ | 0 < w.im ∧ w.im * Real.cos θ - w.re * Real.sin θ < 0} :=
    Set.ext fun w => mem_sector_iff hθ w
  rw [e]
  exact (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt ((Complex.continuous_im.mul continuous_const).sub (Complex.continuous_re.mul continuous_const))
      continuous_const)

lemma isOpen_staySet {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (t : ℝ≥0) : IsOpen (staySet θ t) := by
  have e : staySet θ t = (fun p : ℂ × C(ℝ≥0, ℂ) => stopAdd t p.1 p.2) ⁻¹' {f | MapsTo f (Icc 0 t) (sector θ)} := by
    ext p
    constructor
    · intro h u hu
      change p.1 + p.2 (min u t) ∈ sector θ
      exact h _ (min_le_right _ _)
    · intro h u hu
      have := h (show u ∈ Icc 0 t from ⟨zero_le, hu⟩)
      change p.1 + p.2 (min u t) ∈ sector θ at this
      rwa [min_eq_left hu] at this
  rw [e]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc (isOpen_sector θ hθ)).preimage (continuous_stopAdd t)

/-- **The Markov property at time `s` of the path killed outside the sector.** -/
theorem wienerC_markov [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℂ}
    (hB : IsPlanarBrownian 𝓕 B P) (hB0 : ∀ ω, B 0 ω = 0)
    (hlaw : ∀ V : Ω → C(ℝ≥0, ℂ), (∀ ω t, V ω t = B t ω) → P.map V = wienerC)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {x : ℂ} (hx : x ∈ sector θ) {s : ℝ≥0} (hs : 0 < s)
    {h : ℂ → C(ℝ≥0, ℂ) → ℝ≥0∞} (hh : Measurable fun p : ℂ × C(ℝ≥0, ℂ) => h p.1 p.2) :
    ∫⁻ w, {w : C(ℝ≥0, ℂ) | ∀ u ≤ s, x + w u ∈ sector θ}.indicator (fun w => h (x + w s) (shiftC s w)) w ∂wienerC =
      ∫⁻ y in sector θ, ENNReal.ofReal (coneKernel θ s x y) * ∫⁻ w, h y w ∂wienerC := by
  have hBm : ∀ t, Measurable (B t) := fun t => (hB.measurable t).mono (𝓕.le t) le_rfl
  set W : Ω → C(ℝ≥0, ℂ) := fun ω => ⟨fun t => B t ω, hB.continuous ω⟩ with hW
  have mW : Measurable W := ContinuousMap.measurable_iff_eval.2 hBm
  have hWlaw : P.map W = wienerC := hlaw W fun _ _ => rfl
  set V : Ω → C(ℝ≥0, ℂ) := fun ω => shiftC s (W ω) with hV
  have mV : Measurable V := ContinuousMap.measurable_iff_eval.2 fun u => (hBm (s + u)).sub (hBm s)
  have inc := incProc_planar hB
  have hVlaw : P.map V = wienerC := by
    rw [← hWlaw]
    refine map_eq_of_map_coe mV mW ?_
    have e1 : (fun ω t => V ω t) = incPath B s := rfl
    have e2 : (fun ω t => W ω t) = incPath B 0 := by
      funext ω u
      simp only [incPath, zero_add, hB0, sub_zero, hW, ContinuousMap.coe_mk]
    rw [e1, e2]
    exact inc.stat s
  set A : Set Ω := {ω | ∀ u ≤ s, x + B u ω ∈ sector θ} with hA
  set B' : ℝ≥0 → Ω → ℂ := fun t ω => x + B t ω with hB'
  have hPB' : IsPlanarBrownian 𝓕 B' P := by
    have e : ∀ a b : ℝ≥0, (fun ω => B' b ω - B' a ω) = fun ω => B b ω - B a ω := fun a b => by
      funext ω; simp only [hB']; ring
    refine ⟨fun t => (hB.measurable t).const_add x, fun ω => continuous_const.add (hB.continuous ω), fun a b hab => ?_,
      fun a b hab => ?_⟩
    · rw [e]; exact hB.indep a b hab
    · rw [e]; exact hB.map_sub a b hab
  have hAexit : A = {ω | (s : ℝ≥0∞) < exitTime (sector θ) (B' · ω)} := by
    ext ω
    have := exitTime_le_coe_iff (isOpen_sector θ hθ) (hPB'.continuous ω) s
    change (∀ u ≤ s, x + B u ω ∈ sector θ) ↔ (s : ℝ≥0∞) < exitTime (sector θ) (fun t => B' t ω)
    rw [← not_le, this]
    simp only [not_exists, not_and, not_not, hB']
  have hAs : MeasurableSet[𝓕 s] A := by
    have e : A = (fun ω => stopAdd s 0 (⟨fun t => B' (min t s) ω, (hPB'.continuous ω).comp (by fun_prop)⟩)) ⁻¹'
        {f | MapsTo f (Icc 0 s) (sector θ)} := by
      ext ω
      constructor
      · intro hω u _
        change 0 + B' (min (min u s) s) ω ∈ sector θ
        rw [zero_add]
        exact hω _ (min_le_right _ _ |>.trans le_rfl)
      · intro hω u hu
        have := hω (show u ∈ Icc 0 s from ⟨zero_le, hu⟩)
        change 0 + B' (min (min u s) s) ω ∈ sector θ at this
        rwa [zero_add, min_eq_left hu, min_eq_left hu] at this
    rw [e]
    have m : Measurable[𝓕 s] fun ω =>
        (⟨fun t => B' (min t s) ω, (hPB'.continuous ω).comp (by fun_prop)⟩ : C(ℝ≥0, ℂ)) :=
      (@ContinuousMap.measurable_iff_eval ℝ≥0 ℂ _ _ _ _ _ _ _ _ Ω (𝓕 s) _).2 fun t =>
        (hPB'.measurable (min t s)).mono (𝓕.mono (min_le_right _ _)) le_rfl
    have mst : Measurable fun c : C(ℝ≥0, ℂ) => stopAdd s 0 c :=
      ((continuous_stopAdd s).comp (Continuous.prodMk_right 0)).measurable
    exact (mst.comp m) (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc (isOpen_sector θ hθ)).measurableSet
  have hAm : MeasurableSet A := 𝓕.le s _ hAs
  set F : Ω → ℝ≥0∞ × ℂ := fun ω => (A.indicator 1 ω, x + B s ω) with hF
  have mFs : Measurable[𝓕 s] F := (measurable_const.indicator hAs).prodMk ((hB.measurable s).const_add x)
  have mF : Measurable F := mFs.mono (𝓕.le s) le_rfl
  have hind : IndepFun F V P := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left (inc.fut s) mFs.comap_le) ?_
    have m : @Measurable Ω _ (MeasurableSpace.comap (incPath B s) MeasurableSpace.pi) _ V :=
      (@ContinuousMap.measurable_iff_eval ℝ≥0 ℂ _ _ _ _ _ _ _ _ Ω
        (MeasurableSpace.comap (incPath B s) MeasurableSpace.pi) V).2 fun u =>
        (measurable_pi_apply u).comp (comap_measurable (incPath B s))
    exact m.comap_le
  set g : ℂ → ℝ≥0∞ := fun y => ∫⁻ w, h y w ∂wienerC with hg
  have mg : Measurable g := Measurable.lintegral_prod_right' (ν := wienerC) hh
  have mK : Measurable fun q : (ℝ≥0∞ × ℂ) × C(ℝ≥0, ℂ) => q.1.1 * h q.1.2 q.2 :=
    measurable_fst.fst.mul (hh.comp (measurable_fst.snd.prodMk measurable_snd))
  have lhs : ∫⁻ w, {w : C(ℝ≥0, ℂ) | ∀ u ≤ s, x + w u ∈ sector θ}.indicator (fun w => h (x + w s) (shiftC s w)) w
      ∂wienerC = ∫⁻ ω, (F ω).1 * h (F ω).2 (V ω) ∂P := by
    have mS : MeasurableSet {w : C(ℝ≥0, ℂ) | ∀ u ≤ s, x + w u ∈ sector θ} :=
      ((isOpen_staySet hθ s).preimage (Continuous.prodMk_right x)).measurableSet
    have msh : Measurable fun w : C(ℝ≥0, ℂ) => shiftC s w :=
      ContinuousMap.measurable_iff_eval.2 fun u =>
        ((continuous_eval_const (s + u)).sub (continuous_eval_const s)).measurable
    have mi : Measurable ({w : C(ℝ≥0, ℂ) | ∀ u ≤ s, x + w u ∈ sector θ}.indicator
        fun w => h (x + w s) (shiftC s w)) :=
      (hh.comp (((continuous_eval_const s).measurable.const_add x).prodMk msh)).indicator mS
    rw [← hWlaw, lintegral_map mi mW]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem (show W ω ∈ {w : C(ℝ≥0, ℂ) | ∀ u ≤ s, x + w u ∈ sector θ} from hω)]
      simp only [hF, indicator_of_mem hω, Pi.one_apply, one_mul, hV]
      rfl
    · rw [indicator_of_notMem (show W ω ∉ {w : C(ℝ≥0, ℂ) | ∀ u ≤ s, x + w u ∈ sector θ} from hω)]
      simp only [hF, indicator_of_notMem hω, zero_mul]
  have mid : ∫⁻ ω, (F ω).1 * h (F ω).2 (V ω) ∂P = ∫⁻ ω, (F ω).1 * g (F ω).2 ∂P := by
    have hp := (indepFun_iff_map_prod_eq_prod_map_map mF.aemeasurable mV.aemeasurable).1 hind
    have h1 : ∫⁻ ω, (F ω).1 * h (F ω).2 (V ω) ∂P = ∫⁻ q, q.1.1 * h q.1.2 q.2 ∂(P.map fun ω => (F ω, V ω)) :=
      (lintegral_map mK (mF.prodMk mV)).symm
    rw [h1, hp, hVlaw, lintegral_prod _ mK.aemeasurable]
    have h2 : ∀ a : ℝ≥0∞ × ℂ, ∫⁻ w, a.1 * h a.2 w ∂wienerC = a.1 * g a.2 := fun a =>
      lintegral_const_mul _ (hh.comp measurable_prodMk_left)
    simp only [h2]
    exact lintegral_map (measurable_fst.mul (mg.comp measurable_snd)) mF
  have rhs : ∫⁻ ω, (F ω).1 * g (F ω).2 ∂P = ∫⁻ y, g y ∂((P.restrict A).map (B' s)) := by
    rw [lintegral_map mg ((hPB'.measurable s).mono (𝓕.le s) le_rfl), ← lintegral_indicator hAm]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ A
    · simp only [hF, indicator_of_mem hω, Pi.one_apply, one_mul, hB']
    · simp only [hF, indicator_of_notMem hω, zero_mul]
  have hker := MoT.Pf.S02_C2iii.C2_killed_density hθ hPB' (x := x) (fun ω => by simp only [hB', hB0, add_zero]) hx s hs
  rw [lhs, mid, rhs, hAexit, hker]
  have mk : AEMeasurable (fun y => ENNReal.ofReal (coneKernel θ s x y)) (volume.restrict (sector θ)) :=
    ((MoT.Pf.S02_C2iii.continuousOn_coneKernel hθ (by exact_mod_cast hs) x).aemeasurable
      (isOpen_sector θ hθ).measurableSet).ennreal_ofReal
  exact lintegral_withDensity_eq_lintegral_mul₀ mk mg.aemeasurable

end MoT.Sec24N3
