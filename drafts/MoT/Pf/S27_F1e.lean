import MoT.Pf.S27_F1d
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# The path law of a Lévy process, and the jumps of the stable process

The path law of a Lévy process is determined by its one-time laws. Consequently the jumps of every spectrally positive strictly
stable process form a Poisson process, and the path is one measurable function of them.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.POIA Complex
open scoped NNReal ENNReal

namespace MoT.Pf.S27_F1

universe u v

/-- A process with cadlag paths has a modification all of whose coordinates are measurable. -/
lemma exists_modification {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {X : ℝ≥0 → Ω → E} (hm : ∀ t, AEMeasurable (X t) P)
    (hc : ∀ᵐ ω ∂P, IsCadlag (path X ω)) :
    ∃ Y : ℝ≥0 → Ω → E, (∀ t, Measurable (Y t)) ∧ ∀ᵐ ω ∂P, path X ω = path Y ω := by
  classical
  set d : ℕ × ℕ → ℝ≥0 := fun k => (k.1 : ℝ≥0) / 2 ^ k.2 with hd
  have h1 : ∀ᵐ ω ∂P, IsCadlag (path X ω) ∧ ∀ k, X (d k) ω = (hm (d k)).mk _ ω :=
    hc.and (ae_all_iff.2 fun k => (hm (d k)).ae_eq_mk)
  set B : Set Ω := toMeasurable P {ω | ¬ (IsCadlag (path X ω) ∧ ∀ k, X (d k) ω = (hm (d k)).mk _ ω)} with hB
  have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
  have hB0 : P B = 0 := by rw [hB, measure_toMeasurable]; exact h1
  have hgood : ∀ ω ∉ B, IsCadlag (path X ω) ∧ ∀ k, X (d k) ω = (hm (d k)).mk _ ω := by
    intro ω hω
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  refine ⟨fun t => Bᶜ.indicator (X t), fun t => ?_, ?_⟩
  · set q : ℕ → ℕ × ℕ := fun n => (⌈t * 2 ^ n⌉₊, n) with hq
    have hle : ∀ n, t ≤ d (q n) := fun n => by
      rw [hd, hq]
      dsimp only
      rw [le_div_iff₀ (by positivity)]
      exact Nat.le_ceil _
    have hlt : ∀ n, d (q n) ≤ t + (1 / 2) ^ n := fun n => by
      rw [hd, hq]
      dsimp only
      rw [div_le_iff₀ (by positivity), add_mul, ← mul_pow, one_div, inv_mul_cancel₀ two_ne_zero, one_pow]
      exact (Nat.ceil_lt_add_one zero_le).le
    have hdq : Tendsto (fun n => d (q n)) atTop (𝓝[≥] t) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hle⟩
      have h2 : Tendsto (fun n : ℕ => t + (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 (t + 0)) :=
        tendsto_const_nhds.add (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
      rw [add_zero] at h2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 hle hlt
    refine measurable_of_tendsto_metrizable (f := fun n => Bᶜ.indicator ((hm (d (q n))).mk _))
      (fun n => (hm (d (q n))).measurable_mk.indicator hBm.compl) (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases hω : ω ∈ B
    · simp only [indicator_of_notMem (show ω ∉ Bᶜ from fun h => h hω)]
      exact tendsto_const_nhds
    obtain ⟨hcad, heq⟩ := hgood ω hω
    simp only [indicator_of_mem (show ω ∈ Bᶜ from hω)]
    have hr : ContinuousWithinAt (path X ω) (Ici t) t :=
      continuousWithinAt_Ioi_iff_Ici.1 (hcad.isRightContinuous t)
    exact (hr.tendsto.comp hdq).congr fun n => heq (q n)
  · have : ∀ᵐ ω ∂P, ω ∉ B := measure_eq_zero_iff_ae_notMem.1 hB0
    filter_upwards [this] with ω hω
    funext t
    exact (indicator_of_mem (show ω ∈ Bᶜ from hω) _).symm

lemma aemeasurable_path {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {X : ℝ≥0 → Ω → E} (hm : ∀ t, AEMeasurable (X t) P)
    (hc : ∀ᵐ ω ∂P, IsCadlag (path X ω)) : AEMeasurable (path X) P := by
  obtain ⟨Y, hY, h⟩ := exists_modification hm hc
  exact ⟨path Y, measurable_pi_iff.2 hY, h⟩

/-- The law of finitely many values of a Lévy process, through its increments. -/
lemma map_restrict_of_isLevy {Ω₁ E : Type*} [MeasurableSpace Ω₁] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {Z : ℝ≥0 → Ω₁ → E} (hZ : IsLevy Z P₁)
    (I : Finset ℝ≥0) (n : ℕ) (t : Fin (n + 1) → ℝ≥0) (htm : Monotone t) (k : I → Fin (n + 1)) (hk : ∀ s : I, t (k s) = s)
    (ht0 : t 0 = 0) :
    P₁.map (fun ω => I.restrict (path Z ω))
      = (Measure.pi fun i : Fin n => P₁.map (Z (t i.succ - t i.castSucc))).map
        (fun y (s : I) => ∑ j ∈ Finset.range (k s), if hj : j < n then y ⟨j, hj⟩ else 0) := by
  classical
  set φ : (Fin n → E) → I → E := fun y s => ∑ j ∈ Finset.range (k s), if hj : j < n then y ⟨j, hj⟩ else 0 with hφ
  have hφm : Measurable φ := by
    refine measurable_pi_iff.2 fun s => Finset.measurable_sum _ fun j _ => ?_
    by_cases hj : j < n
    · simp only [dif_pos hj]
      exact measurable_pi_apply _
    · simp only [dif_neg hj]
      exact measurable_const
  set Y : Fin n → Ω₁ → E := fun i ω => Z (t i.succ) ω - Z (t i.castSucc) ω with hY
  have hYm : ∀ i, AEMeasurable (Y i) P₁ := fun i => (hZ.meas _).sub (hZ.meas _)
  have hind : iIndepFun Y P₁ := hZ.indep n t htm
  have h1 := (iIndepFun_iff_map_fun_eq_pi_map hYm).1 hind
  have h2 : (fun i : Fin n => P₁.map (Y i)) = fun i : Fin n => P₁.map (Z (t i.succ - t i.castSucc)) :=
    funext fun i => (hZ.stat _ _ (htm i.castSucc_lt_succ.le)).map_eq
  rw [← h2, ← h1, AEMeasurable.map_map_of_aemeasurable hφm.aemeasurable (aemeasurable_pi_iff.2 hYm)]
  refine Measure.map_congr ?_
  filter_upwards [hZ.zero] with ω h0
  funext s
  set g : ℕ → E := fun j => Z (t ⟨min j n, Nat.lt_succ_of_le (min_le_right _ _)⟩) ω with hg
  have hsum : φ (fun i => Y i ω) s = ∑ j ∈ Finset.range (k s), (g (j + 1) - g j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j < n := lt_of_lt_of_le (Finset.mem_range.1 hj) (Nat.le_of_lt_succ (k s).2)
    rw [dif_pos hjn]
    have e1 : (⟨min (j + 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)) = (⟨j, hjn⟩ : Fin n).succ :=
      Fin.ext (min_eq_left hjn)
    have e2 : (⟨min j n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)) = (⟨j, hjn⟩ : Fin n).castSucc :=
      Fin.ext (min_eq_left hjn.le)
    simp only [hg, hY, e1, e2]
  have hgk : g (k s) = Z s ω := by
    have e : (⟨min (k s : ℕ) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)) = k s :=
      Fin.ext (min_eq_left (Nat.le_of_lt_succ (k s).2))
    simp only [hg, e, hk]
  have hg0 : g 0 = 0 := by
    have e : (⟨min 0 n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)) = 0 := Fin.ext (Nat.zero_min n)
    simp only [hg, e, ht0, h0]
  rw [Function.comp_apply, hsum, Finset.sum_range_sub, hgk, hg0, sub_zero]
  rfl

/-- **The path law of a Lévy process is determined by its one-dimensional laws.** -/
theorem identDistrib_of_isLevy {Ω : Type*} [MeasurableSpace Ω] {Ω' E : Type*} [MeasurableSpace Ω'] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {X : ℝ≥0 → Ω → E} {X' : ℝ≥0 → Ω' → E} (h : IsLevy X P) (h' : IsLevy X' P')
    (hl : ∀ t, IdentDistrib (X t) (X' t) P P') : IdentDistrib (path X) (path X') P P' := by
  classical
  have hpX := aemeasurable_path h.meas h.cadlag
  have hpX' := aemeasurable_path h'.meas h'.cadlag
  refine ⟨hpX, hpX', ?_⟩
  have hfin : ∀ I : Finset ℝ≥0, P.map (fun ω => I.restrict (path X ω)) = P'.map (fun ω => I.restrict (path X' ω)) := by
    intro I
    set J : Finset ℝ≥0 := insert 0 I with hJ
    have h0J : (0 : ℝ≥0) ∈ J := Finset.mem_insert_self _ _
    obtain ⟨n, hn⟩ : ∃ n, J.card = n + 1 := ⟨J.card - 1, by
      have := Finset.card_pos.2 ⟨0, h0J⟩
      omega⟩
    set t : Fin (n + 1) ↪o ℝ≥0 := J.orderEmbOfFin hn with ht
    have hrange : range t = J := J.range_orderEmbOfFin hn
    have ht0 : t 0 = 0 := by
      obtain ⟨k, hk⟩ : (0 : ℝ≥0) ∈ range t := hrange ▸ h0J
      exact le_antisymm ((t.monotone (Fin.zero_le k)).trans hk.le) zero_le
    have hs : ∀ s : I, ∃ k : Fin (n + 1), t k = s := fun s => by
      have : (s : ℝ≥0) ∈ range t := hrange ▸ Finset.mem_insert_of_mem s.2
      exact this
    choose k hk using hs
    rw [map_restrict_of_isLevy h I n t t.monotone k hk ht0, map_restrict_of_isLevy h' I n t t.monotone k hk ht0]
    refine congrArg (Measure.map _) (congrArg Measure.pi (funext fun i => ?_))
    exact (hl _).map_eq
  have h1 : IsProjectiveLimit (P.map (path X)) (fun I => P.map (fun ω => I.restrict (path X ω))) :=
    isProjectiveLimit_map (X := X) hpX
  have h2 : IsProjectiveLimit (P'.map (path X')) (fun I => P'.map (fun ω => I.restrict (path X' ω))) :=
    isProjectiveLimit_map (X := X') hpX'
  simp_rw [← hfin] at h2
  exact h1.unique h2

lemma re_mem_interior_of_laplace {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} {Z : Ω₁ → ℝ}
    (hZ : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω => Real.exp (-l * Z ω)) P₁) (z : ℂ) (hz : z.re < 0) :
    z.re ∈ interior (integrableExpSet Z P₁) := by
  refine mem_interior.2 ⟨Iio 0, fun s hs => ?_, isOpen_Iio, hz⟩
  have := hZ (-s) (by have := hs.out; linarith)
  simpa [integrableExpSet] using this

/-- The complex moment generating function is continuous from the left half plane up to the imaginary axis. -/
lemma tendsto_complexMGF_axis {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {Z : Ω₁ → ℝ}
    (hZm : AEMeasurable Z P₁) (hZ : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω => Real.exp (-l * Z ω)) P₁) (θ : ℝ) :
    Tendsto (fun n : ℕ => complexMGF Z P₁ (((-(1 / ((n : ℝ) + 1)) : ℝ) : ℂ) + θ * I)) atTop
      (𝓝 (complexMGF Z P₁ (θ * I))) := by
  refine tendsto_integral_of_dominated_convergence (fun ω => 1 + Real.exp (-1 * Z ω)) (fun n => ?_)
    ((integrable_const 1).add (hZ 1 zero_le_one)) (fun n => Eventually.of_forall fun ω => ?_)
    (Eventually.of_forall fun ω => ?_)
  · exact (Complex.measurable_exp.comp_aemeasurable
      ((continuous_ofReal.measurable.comp_aemeasurable hZm).const_mul _)).aestronglyMeasurable
  · have hs0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    have hs1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_left (Nat.cast_nonneg n)
    rw [Complex.norm_exp]
    have hre : ((((-(1 / ((n : ℝ) + 1)) : ℝ) : ℂ) + θ * I) * (Z ω : ℂ)).re = -(1 / ((n : ℝ) + 1)) * Z ω := by
      rw [Complex.re_mul_ofReal, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
    rw [hre]
    rcases le_total 0 (Z ω) with hz | hz
    · have : Real.exp (-(1 / ((n : ℝ) + 1)) * Z ω) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      exact this.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · have : Real.exp (-(1 / ((n : ℝ) + 1)) * Z ω) ≤ Real.exp (-1 * Z ω) := Real.exp_le_exp.2 (by nlinarith)
      exact this.trans (le_add_of_nonneg_left zero_le_one)
  · have h0 : Tendsto (fun n : ℕ => (((-(1 / ((n : ℝ) + 1)) : ℝ) : ℂ) + θ * I)) atTop (𝓝 (θ * I)) := by
      have h1 : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      have := ((Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h1).add_const ((θ : ℂ) * I)
      rwa [Complex.ofReal_zero, zero_add] at this
    exact (Complex.continuous_exp.tendsto _).comp (h0.mul_const _)

/-- A real random variable is known from its Laplace transform on `[0,∞)`, where that is finite. -/
lemma identDistrib_of_laplace {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X : Ω → ℝ} {X' : Ω' → ℝ} (hX : AEMeasurable X P)
    (hX' : AEMeasurable X' P') (hi : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω => Real.exp (-l * X ω)) P)
    (hi' : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω => Real.exp (-l * X' ω)) P')
    (h : ∀ l : ℝ, 0 ≤ l → ∫ ω, Real.exp (-l * X ω) ∂P = ∫ ω, Real.exp (-l * X' ω) ∂P') : IdentDistrib X X' P P' := by
  refine ⟨hX, hX', ?_⟩
  have heq : EqOn (complexMGF X P) (complexMGF X' P') {z | z.re < 0} := by
    have hA : AnalyticOnNhd ℂ (complexMGF X P) {z | z.re < 0} := fun z hz => analyticAt_complexMGF (re_mem_interior_of_laplace hi z hz)
    have hB : AnalyticOnNhd ℂ (complexMGF X' P') {z | z.re < 0} := fun z hz => analyticAt_complexMGF (re_mem_interior_of_laplace hi' z hz)
    refine hA.eqOn_of_preconnected_of_frequently_eq hB (convex_halfSpace_re_lt 0).isPreconnected
      (z₀ := ((-1 : ℝ) : ℂ)) (by simp) ?_
    have hreal : ∀ x : ℝ, x < 0 → complexMGF X P x = complexMGF X' P' x := by
      intro x hx
      rw [complexMGF_ofReal, complexMGF_ofReal, mgf, mgf]
      have := h (-x) (by linarith)
      simp only [neg_neg] at this
      rw [this]
    have h1 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (-1 : ℝ)) (𝓝[≠] ((-1 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
      exact eventually_nhdsWithin_of_forall fun x hx h => hx (ofReal_injective h)
    refine h1.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (-1 : ℝ) < 0 by norm_num))] with x hx
    exact hreal x hx
  have : IsFiniteMeasure (P.map X) := inferInstance
  have : IsFiniteMeasure (P'.map X') := inferInstance
  refine Measure.ext_of_charFun (funext fun θ => ?_)
  rw [← complexMGF_mul_I hX, ← complexMGF_mul_I hX']
  refine tendsto_nhds_unique (tendsto_complexMGF_axis hX hi θ) ((tendsto_complexMGF_axis hX' hi' θ).congr fun n => (heq ?_).symm)
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  show ((((-(1 / ((n : ℝ) + 1)) : ℝ) : ℂ) + θ * I)).re < 0
  rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  linarith

section stable

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} {p c : ℝ}

omit [IsProbabilityMeasure P] in
lemma integrable_laplace (hX : IsPosStable p c X P) (t : ℝ≥0) (l : ℝ) (hl : 0 ≤ l) :
    Integrable (fun ω => Real.exp (-l * X t ω)) P := by
  by_contra h
  have h1 := hX.laplace t l hl
  rw [integral_undef h] at h1
  exact (Real.exp_pos _).ne h1

/-- Two spectrally positive strictly stable processes with the same constants have the same path law. -/
theorem identDistrib_of_isPosStable {Ω' : Type v} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X' : ℝ≥0 → Ω' → ℝ} (hX : IsPosStable p c X P) (hX' : IsPosStable p c X' P') :
    IdentDistrib (path X) (path X') P P' := by
  refine identDistrib_of_isLevy hX.toIsLevy hX'.toIsLevy fun t => ?_
  refine identDistrib_of_laplace (hX.meas t) (hX'.meas t) (integrable_laplace hX t) (integrable_laplace hX' t) fun l hl => ?_
  rw [hX.laplace t l hl, hX'.laplace t l hl]

/-- A stable process with measurable coordinates: its jump measure is Poisson and gives back the path. -/
lemma of_measurable (hX : IsPosStable p c X P) (hXm : ∀ t, Measurable (X t)) (hp : 1 < p ∧ p < 2) (hc : 0 < c) :
    IsPoisson (fun ω => Psi (path X ω)) (IntSt c p) P ∧
      ∀ᵐ ω ∂P, IsCadlag (path X ω) ∧ (∀ s, 0 ≤ jump (path X ω) s) ∧ path X ω = fun t => Phi c p (Psi (path X ω)) t := by
  obtain ⟨Ω', m, P', N, hP, hNm, hN⟩ := MoT.POIA.exists_poisson_type (IntSt c p)
  set X' : ℝ≥0 → Ω' → ℝ := fun t ω => Phi c p (N ω) t with hX'def
  have hX' : IsPosStable p c X' P' := posStable_Phi hN hNm hc hp
  have hid : IdentDistrib (path X') (path X) P' P := identDistrib_of_isPosStable hX' hX
  -- on the model space
  have hgood : ∀ᵐ ω ∂P', Psi (path X' ω) = N ω ∧ (∀ s, 0 ≤ jump (path X' ω) s) ∧ NoDown (path X' ω) := by
    filter_upwards [hX'.cadlag, ae_atoms hN hNm hc hp] with ω hcad hat
    have h1 : ∀ s, 0 ≤ jump (path X' ω) s := hat.1
    refine ⟨?_, h1, (noDown_iff hcad).2 h1⟩
    rw [Psi_eq hcad]
    exact hat.2.symm
  have hPsi : IdentDistrib N (fun ω => Psi (path X ω)) P' P :=
    (IdentDistrib.of_ae_eq hNm.aemeasurable (hgood.mono fun ω h => h.1.symm)).trans (hid.comp measurable_Psi)
  have hpois := MoT.POIA.of_identDistrib hN hPsi
  refine ⟨hpois, ?_⟩
  have hdown : ∀ᵐ ω ∂P, NoDown (path X ω) :=
    hid.ae_snd (p := fun x => NoDown x) measurableSet_noDown (hgood.mono fun ω h => h.2.2)
  set d : ℕ × ℕ → ℝ≥0 := fun k => (k.1 : ℝ≥0) / 2 ^ k.2 with hd
  have hm : Measurable fun x : ℝ≥0 → ℝ => fun t => Phi c p (Psi x) t :=
    measurable_pi_iff.2 fun t => (measurable_Phi c p t).comp measurable_Psi
  have hdy : ∀ᵐ ω ∂P, ∀ k, path X ω (d k) = Phi c p (Psi (path X ω)) (d k) := by
    refine hid.ae_snd (p := fun x => ∀ k, x (d k) = Phi c p (Psi x) (d k)) ?_ (hgood.mono fun ω h k => ?_)
    · rw [ofPred_forall]
      exact .iInter fun k => measurableSet_eq_fun (measurable_pi_apply _) ((measurable_pi_apply (d k)).comp hm)
    · rw [h.1]
      rfl
  have hNX : Measurable fun ω => Psi (path X ω) := measurable_Psi.comp (measurable_pi_iff.2 hXm)
  filter_upwards [hX.cadlag, cadlag_Phi hpois hNX hc hp, hdown, hdy] with ω hcad hcad' hdn h
  refine ⟨hcad, (noDown_iff hcad).1 hdn, funext fun t => ?_⟩
  set q : ℕ → ℕ × ℕ := fun n => (⌈t * 2 ^ n⌉₊, n) with hq
  have hle : ∀ n, t ≤ d (q n) := fun n => by
    rw [hd, hq]
    dsimp only
    rw [le_div_iff₀ (by positivity)]
    exact Nat.le_ceil _
  have hlt : ∀ n, d (q n) ≤ t + (1 / 2) ^ n := fun n => by
    rw [hd, hq]
    dsimp only
    rw [div_le_iff₀ (by positivity), add_mul, ← mul_pow, one_div, inv_mul_cancel₀ two_ne_zero, one_pow]
    exact (Nat.ceil_lt_add_one zero_le).le
  have hdq : Tendsto (fun n => d (q n)) atTop (𝓝[≥] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hle⟩
    have h2 : Tendsto (fun n : ℕ => t + (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 (t + 0)) :=
      tendsto_const_nhds.add (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
    rw [add_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 hle hlt
  have h1 : ContinuousWithinAt (path X ω) (Ici t) t := continuousWithinAt_Ioi_iff_Ici.1 (hcad.isRightContinuous t)
  have h2 : ContinuousWithinAt (fun t => Phi c p (Psi (path X ω)) t) (Ici t) t :=
    continuousWithinAt_Ioi_iff_Ici.1 (hcad'.isRightContinuous t)
  exact tendsto_nhds_unique (h1.tendsto.comp hdq) ((h2.tendsto.comp hdq).congr fun n => (h (q n)).symm)

/-- **The jumps of the stable process.** Almost surely there is no downward jump, the jump measure is `Psi` of the path, it is a
Poisson point measure with the stable intensity, and the path is `Phi` of it. -/
theorem stable_jumps (hX : IsPosStable p c X P) (hp : 1 < p ∧ p < 2) (hc : 0 < c) :
    ∃ N : Ω → Measure (ℝ≥0 × ℝ), Measurable N ∧ IsPoisson N (IntSt c p) P ∧
      ∀ᵐ ω ∂P, IsCadlag (path X ω) ∧ (∀ s, 0 ≤ jump (path X ω) s) ∧ (path X ω = fun t => Phi c p (N ω) t) ∧
        N ω = markMeasure (jumps (path X ω)) (jump (path X ω)) := by
  obtain ⟨Y, hYm, hXY⟩ := exists_modification hX.meas hX.cadlag
  have ht : ∀ t, X t =ᵐ[P] Y t := fun t => hXY.mono fun ω h => congrFun h t
  have hY : IsPosStable p c Y P := by
    have hcad : ∀ᵐ ω ∂P, IsCadlag (path Y ω) := by
      filter_upwards [hX.cadlag, hXY] with ω h1 h2
      exact h2 ▸ h1
    refine ⟨⟨fun t => (hYm t).aemeasurable, ?_, ?_, ?_, hcad⟩, ?_⟩
    · filter_upwards [hX.zero, ht 0] with ω h1 h2
      rw [← h2, h1]
    · intro n s hs
      refine (hX.indep n s hs).congr fun i => ?_
      exact (ht _).sub (ht _)
    · intro s t hst
      have h1 : IdentDistrib (fun ω => Y t ω - Y s ω) (fun ω => X t ω - X s ω) P P :=
        IdentDistrib.of_ae_eq ((hYm t).sub (hYm s)).aemeasurable ((ht t).symm.sub (ht s).symm)
      have h2 : IdentDistrib (X (t - s)) (Y (t - s)) P P := IdentDistrib.of_ae_eq (hX.meas _) (ht _)
      exact h1.trans ((hX.stat s t hst).trans h2)
    · intro t l hl
      rw [← hX.laplace t l hl]
      exact integral_congr_ae ((ht t).mono fun ω h => by simp only [h])
  obtain ⟨hpois, hae⟩ := of_measurable hY hYm hp hc
  refine ⟨fun ω => Psi (path Y ω), measurable_Psi.comp (measurable_pi_iff.2 hYm), hpois, ?_⟩
  filter_upwards [hae, hXY] with ω h h2
  rw [h2]
  exact ⟨h.1, h.2.1, h.2.2, Psi_eq h.1⟩

omit [IsProbabilityMeasure P] in
lemma setOf_jump_ne {x : ℝ≥0 → ℝ} (h : ∀ s, 0 ≤ jump x s) : {t | jump x t ≠ 0} = jumps x := by
  ext t
  exact ⟨fun ht => lt_of_le_of_ne (h t) (Ne.symm ht), fun ht => (show 0 < jump x t from ht).ne'⟩

/-- The jumps of the stable process as a Poisson process of times and sizes, intensity `dt c c_p z^{-1-p} dz`. -/
theorem jumps_isPoisson {p c : ℝ} (hp : 1 < p ∧ p < 2) (hc : 0 < c) {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsPosStable p c X P) :
    IsPoisson (fun ω => markMeasure {t | jump (path X ω) t ≠ 0} (jump (path X ω)))
      (leb.prod ((volume.restrict (Ioi (0 : ℝ))).withDensity fun z => ENNReal.ofReal (c * cStable p * z ^ (-1 - p)))) P := by
  obtain ⟨N, hNm, hN, hae⟩ := stable_jumps hX hp hc
  refine MoT.POIA.of_identDistrib hN (IdentDistrib.of_ae_eq hNm.aemeasurable (hae.mono fun ω h => ?_))
  dsimp only
  rw [setOf_jump_ne h.2.1]
  exact h.2.2.2

end stable

/-- The path is one measurable function of the point measure of its jumps. -/
theorem recovery {p c : ℝ} (hp : 1 < p ∧ p < 2) (hc : 0 < c) :
    ∃ Φ : Measure (ℝ≥0 × ℝ) → ℝ≥0 → ℝ, Measurable Φ ∧
      ∀ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (X : ℝ≥0 → Ω → ℝ), IsPosStable p c X P →
        ∀ᵐ ω ∂P, path X ω = Φ (markMeasure {t | jump (path X ω) t ≠ 0} (jump (path X ω))) := by
  refine ⟨fun ν t => Phi c p ν t, measurable_pi_iff.2 fun t => measurable_Phi c p t, fun Ω _ P _ X hX => ?_⟩
  obtain ⟨N, -, -, hae⟩ := stable_jumps hX hp hc
  filter_upwards [hae] with ω h
  rw [setOf_jump_ne h.2.1, ← h.2.2.2]
  exact h.2.2.1

end MoT.Pf.S27_F1
