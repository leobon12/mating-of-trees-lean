import MoT.Num.N23_ray_dens
import MoT.Num.N23_5_chaos
import MoT.S03A1AN
import MoT.S03A2MA
import MoT.S03A2C
import MoT.S08KC
import QuantumZipper.Proofs.LQG.VagueOpenExist

/-! # 23.6, first moment along a ray, a: the chaos over a fixed measure under the cone

`chaosSeqAll γ h ρ` is the scheme of averaged area densities of parameter `γ/2`, integrated against `ρ` instead of the volume
(`seqAll_eq`, `rep_all`). For a finite measure on a compact set with finite `p`-energy, `p > γ²/4`, it has a vague limit on every open
set for almost every pinned plane field (`ae_vg`, from `Chaos.conv` and a countable family of tests). The set of fields with a limit is
Borel (`lim_meas`), and adding a function which is continuous off the origin multiplies the limit (`vg_shift`). The pinned field and the
field of the cone have the same lateral part, so the limit exists for almost every field of the cone (`ae_cone`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.RayMom

open MoT.S03A1A MoT.S03A1B MoT.S03F1 MoT.S03A5 QuantumZipper.CameronMartin

/-- The scheme of the area densities of parameter `γ/2`. -/
abbrev Sg (γ : ℝ) : MoT.S03A2.Sch ℂ := MoT.S03A2.areaS (γ / 2)

theorem ok_top (γ s : ℝ) (z : ℂ) : (s, z) ∈ (Sg γ).ok ⊤ := by
  show Metric.closedBall _ _ ⊆ points ⊤
  exact fun _ _ => trivial

theorem densAll_S (γ : ℝ) (h : PlaneField) (s : ℝ) (z : ℂ) : chaosDensAll γ h s z = (Sg γ).D h s z := by
  rw [MoT.S03A2.areaS_D, Chaos.D_area]; rfl

theorem seqAll_eq (γ : ℝ) (h : PlaneField) (ρ : Measure ℂ) (j : ℕ) :
    chaosSeqAll γ h ρ j = ρ.withDensity fun z => ENNReal.ofReal ((Sg γ).den h (2 ^ j) z) := by
  unfold chaosSeqAll MoT.S03A2.Sch.den
  simp only [densAll_S]

theorem rep_all (γ : ℝ) (h : PlaneField) (ρ : Measure ℂ) (A : Set ℂ) :
    MoT.S03A2.Rep (Sg γ) ρ h A (chaosSeqAll γ h ρ) := fun K hK _ j => by
  rw [seqAll_eq, restrict_withDensity hK.measurableSet]

/-- The average of the densities is the variable of the second moment method. -/
theorem al_den {γ : ℝ} {K : Set ℂ} {Y : ℝ × ℂ → Fld ⊤ → ℝ} {m : ℝ × ℂ → ℝ} {s₀ C : ℝ} (H : Chaos.Rep γ K Y m s₀ C) {j : ℕ}
    (hjs : s₀ ≤ (2 : ℝ) ^ j) (h : Fld ⊤) {z : ℂ} (hz : z ∈ K) :
    Chaos.al Y m j h z = ENNReal.ofReal ((Sg γ).den h (2 ^ j) z) := by
  have hn : (((2 ^ j : ℕ)) : ℝ) = (2 : ℝ) ^ j := by push_cast; rfl
  have hle : (2 : ℝ) ^ j ≤ 2 * 2 ^ j := by
    have : (0 : ℝ) < 2 ^ j := by positivity
    linarith
  have hint : IntervalIntegrable (fun s => (Sg γ).D h s z) volume ((2 : ℝ) ^ j) (2 * 2 ^ j) :=
    (Sg γ).int_D h fun s _ => ok_top γ s z
  have h3 : Chaos.al Y m j h z = ∫⁻ s, ENNReal.ofReal ((Sg γ).D h s z) ∂MoT.S03A5.kap j := by
    refine lintegral_congr_ae ((kap_ae j).mono fun s hs => ?_)
    dsimp only
    rw [MoT.S03A2.areaS_D, Chaos.D_area]
    exact (H.eq s (hjs.trans hs) z hz h).symm
  rw [h3, MoT.S03A5.kap, lintegral_smul_measure, smul_eq_mul,
    ← ofReal_integral_eq_lintegral_ofReal (hint.1) (ae_of_all _ fun s => (Sg γ).D_nonneg h s z),
    ← ENNReal.ofReal_mul (by positivity)]
  unfold MoT.S03A2.Sch.den
  rw [hn, intervalIntegral.integral_of_le hle]

/-- The approximants of a finite measure on a compact set have finite mass. -/
theorem seq_fin (γ : ℝ) (h : PlaneField) (ρ : Measure ℂ) [IsFiniteMeasure ρ] {K : Set ℂ} (hK : IsCompact K) (hρ : ρ Kᶜ = 0) :
    ∀ᶠ j in atTop, IsFiniteMeasure (chaosSeqAll γ h ρ j) := by
  filter_upwards [(rep_all γ h ρ (points ⊤)).locFin (MoT.S03A2.areaS_fits (γ / 2) ⊤) K hK (fun _ _ => trivial)] with j hj
  have h0 : chaosSeqAll γ h ρ j Kᶜ = 0 := withDensity_absolutelyContinuous _ _ hρ
  refine ⟨?_⟩
  calc chaosSeqAll γ h ρ j univ = chaosSeqAll γ h ρ j (K ∪ Kᶜ) := by rw [union_compl_self]
    _ ≤ chaosSeqAll γ h ρ j K + chaosSeqAll γ h ρ j Kᶜ := measure_union_le _ _
    _ < ⊤ := by rw [h0, add_zero]; exact hj

/-- The integral of a nonnegative function against the approximants. -/
theorem int_seq {γ : ℝ} {K : Set ℂ} {Y : ℝ × ℂ → Fld ⊤ → ℝ} {m : ℝ × ℂ → ℝ} {s₀ C : ℝ} (H : Chaos.Rep γ K Y m s₀ C)
    (ρ : Measure ℂ) (hρK : ∀ᵐ z ∂ρ, z ∈ K) {j : ℕ} (hjs : s₀ ≤ (2 : ℝ) ^ j) (h : PlaneField) {f : ℂ → ℝ} (hf : Measurable f)
    (hf0 : ∀ z, 0 ≤ f z) :
    ∫ z, f z ∂chaosSeqAll γ h ρ j = (∫⁻ z, ENNReal.ofReal (f z) * Chaos.al Y m j h z ∂ρ).toReal := by
  have md : Measurable fun z => ENNReal.ofReal ((Sg γ).den h (2 ^ j) z) := ENNReal.measurable_ofReal.comp ((Sg γ).meas_den h _)
  have mp : Measurable fun z => (Sg γ).den h (2 ^ j) z * f z := ((Sg γ).meas_den h _).mul hf
  have h4 : (∫⁻ z, ENNReal.ofReal (f z) * Chaos.al Y m j h z ∂ρ) =
      ∫⁻ z, ENNReal.ofReal ((Sg γ).den h (2 ^ j) z * f z) ∂ρ := by
    refine lintegral_congr_ae (hρK.mono fun z hz => ?_)
    dsimp only
    rw [al_den H hjs h hz, ENNReal.ofReal_mul ((Sg γ).den_nonneg h _ z), mul_comm]
  rw [h4, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => mul_nonneg ((Sg γ).den_nonneg h _ z) (hf0 z))
    mp.aestronglyMeasurable, seqAll_eq,
    integral_withDensity_eq_integral_toReal_smul md (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal ((Sg γ).den_nonneg h _ z)]

/-- Convergence of the integrals of one bounded function, for almost every pinned field. -/
theorem con {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {K : Set ℂ} (hK : IsCompact K) (ρ : Measure ℂ) [IsFiniteMeasure ρ] (hρ : ρ Kᶜ = 0)
    {p : ℝ} (hp : γ ^ 2 / 4 < p) (hI : ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂ρ ∂ρ < ⊤) {f : ℂ → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ z, |f z| ≤ M) :
    ∀ᵐ h ∂MoT.N23.planeGFF, ∃ l, Tendsto (fun j => ∫ z, f z ∂chaosSeqAll γ h ρ j) atTop (𝓝 l) := by
  obtain ⟨Y, m, s₀, C, H⟩ := Chaos.rep γ hγ K hK
  have hρK : ∀ᵐ z ∂ρ, z ∈ K := by rw [ae_iff]; exact hρ
  have m1 : Measurable fun z => max (f z) 0 := hf.max measurable_const
  have m2 : Measurable fun z => max (-f z) 0 := hf.neg.max measurable_const
  have b1 : ∀ z, ENNReal.ofReal (max (f z) 0) ≤ (M.toNNReal : ℝ≥0∞) := fun z =>
    ENNReal.ofReal_le_ofReal (max_le ((le_abs_self _).trans (hM z)) ((abs_nonneg _).trans (hM z)))
  have b2 : ∀ z, ENNReal.ofReal (max (-f z) 0) ≤ (M.toNNReal : ℝ≥0∞) := fun z =>
    ENNReal.ofReal_le_ofReal (max_le ((neg_le_abs _).trans (hM z)) ((abs_nonneg _).trans (hM z)))
  filter_upwards [Chaos.conv hγ hp hK H (fun z => ENNReal.ofReal (max (f z) 0)) m1.ennreal_ofReal M.toNNReal b1 ρ hρK hI,
    Chaos.conv hγ hp hK H (fun z => ENNReal.ofReal (max (-f z) 0)) m2.ennreal_ofReal M.toNNReal b2 ρ hρK hI]
    with h ⟨l₁, h1⟩ ⟨l₂, h2⟩
  refine ⟨l₁ - l₂, (h1.sub h2).congr' ?_⟩
  filter_upwards [seq_fin γ h ρ hK hρ,
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_ge_atTop s₀] with j hj hjs
  rw [← int_seq H ρ hρK hjs h m1 fun _ => le_max_right _ _, ← int_seq H ρ hρK hjs h m2 fun _ => le_max_right _ _]
  have i1 : Integrable (fun z => max (f z) 0) (chaosSeqAll γ h ρ j) :=
    (integrable_const M).mono' m1.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans (hM z)) ((abs_nonneg _).trans (hM z)))
  have i2 : Integrable (fun z => max (-f z) 0) (chaosSeqAll γ h ρ j) :=
    (integrable_const M).mono' m2.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le ((neg_le_abs _).trans (hM z)) ((abs_nonneg _).trans (hM z)))
  rw [← integral_sub i1 i2]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  rcases le_total 0 (f z) with h | h
  · dsimp only; rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
  · dsimp only; rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]

/-- **The chaos of the pinned field over a fixed measure of finite energy has a vague limit.** -/
theorem ae_vg {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {K A : Set ℂ} (hK : IsCompact K) (hA : IsOpen A) (ρ : Measure ℂ) [IsFiniteMeasure ρ]
    (hρ : ρ Kᶜ = 0) {p : ℝ} (hp : γ ^ 2 / 4 < p) (hI : ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂ρ ∂ρ < ⊤) :
    ∀ᵐ h ∂MoT.N23.planeGFF, ∃ M, MoT.S03A2.Vg A (chaosSeqAll γ h ρ) M := by
  obtain ⟨E, χ, hE, hEx, hχ⟩ := exists_cut hA
  set d := TopologicalSpace.denseSeq C(ℂ, ℝ)
  have cc : ∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f →
      ∀ᵐ h ∂MoT.N23.planeGFF, ∃ l, Tendsto (fun j => ∫ z, f z ∂chaosSeqAll γ h ρ j) atTop (𝓝 l) := by
    intro f hf hc
    obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hc
    exact con hγ hK ρ hρ hp hI hf.measurable (M := M) fun z => by rw [← Real.norm_eq_abs]; exact hM z
  have c1 : ∀ m, ∀ᵐ h ∂MoT.N23.planeGFF, ∃ l, Tendsto (fun j => ∫ z, χ m z ∂chaosSeqAll γ h ρ j) atTop (𝓝 l) := fun m =>
    cc _ (χ m).continuous (hχ m).1
  have c2 : ∀ m k, ∀ᵐ h ∂MoT.N23.planeGFF, ∃ l, Tendsto (fun j => ∫ z, χ m z * d k z ∂chaosSeqAll γ h ρ j) atTop (𝓝 l) :=
    fun m k => cc _ ((χ m).continuous.mul (d k).continuous) (hχ m).1.mul_right
  filter_upwards [ae_all_iff.2 c1, ae_all_iff.2 fun m => ae_all_iff.2 (c2 m)] with h h2 h3
  have hfin : ∀ B, IsCompact B → B ⊆ A → ∀ᶠ j in atTop, chaosSeqAll γ h ρ j B < ∞ := fun B _ _ =>
    (seq_fin γ h ρ hK hρ).mono fun j hj => measure_lt_top _ _
  exact QuantumZipper.VagueOpen.exists_isVagueLimitOn_of_tendsto_open hA hfin fun f hf hc hs => by
    obtain ⟨m, hm⟩ := hEx _ hc.isCompact hs
    obtain ⟨m', hm'⟩ := hEx _ (hχ m).1.isCompact (hχ m).2.1
    have hsub : tsupport f ⊆ tsupport (χ m) := fun z hz => subset_tsupport _ (by
      rw [Function.mem_support, (hχ m).2.2.1 z (hm hz)]; exact one_ne_zero)
    refine QuantumZipper.VagueOpen.tendsto_of_approx (hχ m).1.isCompact (hfin _ (hχ m).1.isCompact (hχ m).2.1) hf hc hsub (φ := χ m')
      (χ m').continuous (hχ m').1 (hfin _ (hχ m').1.isCompact (hχ m').2.1) (fun z => ((hχ m').2.2.2 z).1)
      (fun z hz => ((hχ m').2.2.1 z (hm' hz)).ge) (h2 m') fun η hη => ?_
    obtain ⟨k, hk⟩ := exists_dense_near (hχ m).1.isCompact ⟨f, hf⟩ hη
    refine ⟨fun z => χ m z * d k z, (χ m).continuous.mul (d k).continuous, (hχ m).1.mul_right, tsupport_mul_subset_left,
      fun z => ?_, h3 m k⟩
    have e : f z = χ m z * f z := by
      by_cases hz : z ∈ tsupport f
      · rw [(hχ m).2.2.1 z (hm hz), one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
    have h5 := (hχ m).2.2.2 z
    change |f z - χ m z * d k z| ≤ η
    by_cases hz : z ∈ tsupport (χ m)
    · have h6 : |f z - d k z| ≤ η := hk z hz
      rw [e, ← mul_sub, abs_mul, abs_of_nonneg h5.1]
      nlinarith [h5.2, abs_nonneg (f z - d k z)]
    · rw [e, image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul, sub_zero, abs_zero]; exact hη.le

/-! ## The limit as a function of the field -/

/-- The limit on `A`, or `0` where there is none. -/
def lim (γ : ℝ) (ρ : Measure ℂ) (A : Set ℂ) (h : PlaneField) : Measure ℂ :=
  if H : ∃ M, MoT.S03A2.Vg A (chaosSeqAll γ h ρ) M then H.choose else 0

theorem lim_eq {γ : ℝ} {ρ : Measure ℂ} {A : Set ℂ} (hA : IsOpen A) {h : PlaneField} {M : Measure ℂ}
    (H : MoT.S03A2.Vg A (chaosSeqAll γ h ρ) M) : lim γ ρ A h = M := by
  have H' : ∃ M, MoT.S03A2.Vg A (chaosSeqAll γ h ρ) M := ⟨M, H⟩
  unfold lim
  rw [dite_eq_left H']
  exact MoT.S03A2.Vg.unique hA H'.choose_spec H

theorem lim_vg {γ : ℝ} {ρ : Measure ℂ} {A : Set ℂ} (hA : IsOpen A) {h : PlaneField} {M : Measure ℂ}
    (H : MoT.S03A2.Vg A (chaosSeqAll γ h ρ) M) : MoT.S03A2.Vg A (chaosSeqAll γ h ρ) (lim γ ρ A h) := by
  rw [lim_eq hA H]; exact H

/-- The limit is a Borel function of the field, and the fields with a limit are a Borel set. -/
theorem lim_meas (γ : ℝ) (ρ : Measure ℂ) [IsFiniteMeasure ρ] {A : Set ℂ} (hA : IsOpen A) : Measurable (lim γ ρ A) ∧
    MeasurableSet {h : PlaneField | MoT.S03A2.Vg A (chaosSeqAll γ h ρ) (lim γ ρ A h)} := by
  have hfit : (Sg γ).Fits ⊤ A := ⟨hA, fun K hK _ => (MoT.S03A2.areaS_fits (γ / 2) ⊤).2 K hK fun _ _ => trivial⟩
  refine MoT.S03A2M.meas_dens_seq (g := fun j (p : PlaneField × ℂ) => (Sg γ).den p.1 (2 ^ j) p.2) hA ρ
    (fun j => (Sg γ).meas_den2 ⊤ (2 ^ j)) (m := fun h => chaosSeqAll γ h ρ) (fun h j => seqAll_eq γ h ρ j)
    (fun h => (rep_all γ h ρ A).locFin hfit) (L := lim γ ρ A) (fun h μ H => lim_eq hA H) fun h H => ?_
  unfold lim; exact dite_eq_right H

/-- **A function which is continuous off the origin multiplies the limit.** -/
theorem vg_shift (γ : ℝ) (ρ : Measure ℂ) [IsFiniteMeasure ρ] {A : Set ℂ} (hA : IsOpen A) (hA0 : (0 : ℂ) ∉ A) {h : PlaneField}
    {M : Measure ℂ} (H : MoT.S03A2.Vg A (chaosSeqAll γ h ρ) M) {u : ℂ → ℝ} (hl : LocallyIntegrableOn u (points ⊤))
    (hu : ContinuousOn u (points deletedPlane)) :
    MoT.S03A2.Vg A (chaosSeqAll γ (h + regular ⊤ u) ρ) (M.withDensity fun z => ENNReal.ofReal (Real.exp (γ / 2 * u z))) := by
  have hAd : A ⊆ points deletedPlane := fun z hz => MoT.S08K.mem_del.2 fun h0 => hA0 (h0 ▸ hz)
  have hfit : (Sg γ).Fits deletedPlane A :=
    ⟨hA, fun K hK hKA => (MoT.S03A2.areaS_fits (γ / 2) deletedPlane).2 K hK (hKA.trans hAd)⟩
  set m₁ : ℕ → Measure ℂ := fun j => ρ.withDensity fun z =>
    ENNReal.ofReal ((Sg γ).den (restrictField deletedPlane h) (2 ^ j) z) with hm₁
  set m₂ : ℕ → Measure ℂ := fun j => ρ.withDensity fun z =>
    ENNReal.ofReal ((Sg γ).den (restrictField deletedPlane h + regular deletedPlane u) (2 ^ j) z) with hm₂
  have r1 : MoT.S03A2.Rep (Sg γ) ρ (restrictField deletedPlane h) A m₁ := fun K hK _ j => restrict_withDensity hK.measurableSet _
  have r2 : MoT.S03A2.Rep (Sg γ) ρ (restrictField deletedPlane h + regular deletedPlane u) A m₂ :=
    fun K hK _ j => restrict_withDensity hK.measurableSet _
  have v1 : MoT.S03A2.Vg A m₁ M := H.congr ((rep_all γ h ρ A).window le_top hfit subset_rfl r1)
  have hu' : ContinuousOn u (points deletedPlane ∪ (Sg γ).e '' A) := hu.mono (union_subset subset_rfl (by
    rintro _ ⟨z, hz, rfl⟩; exact hAd hz))
  have v2 : MoT.S03A2.Vg A m₂ (M.withDensity fun z => ENNReal.ofReal (Real.exp ((Sg γ).lam * u ((Sg γ).e z)))) :=
    r1.weyl hfit hu' r2 v1
  have e : restrictField deletedPlane (h + regular ⊤ u) = restrictField deletedPlane h + regular deletedPlane u := by
    rw [S03S2.rest_add le_top, S03S2.rest_reg le_top hl]
  have r3 : MoT.S03A2.Rep (Sg γ) ρ (restrictField deletedPlane (h + regular ⊤ u)) A m₂ := by rw [e]; exact r2
  exact v2.congr fun K hK hKA =>
    ((rep_all γ (h + regular ⊤ u) ρ A).window le_top hfit subset_rfl r3 K hK hKA).mono fun j hj => hj.symm

/-! ## The splitting of the pinned field -/

/-- The radial part of the pinned field. -/
def pinRad (b : TwoSided) (z : ℂ) : ℝ := S03F3.radPath 1 b (Real.log ‖z‖)

theorem pin_split : AEMeasurable (fun p : TwoSided × PlaneField => p.2 + regular ⊤ (pinRad p.1)) (fieldSample ⊤ latC) ∧
    (fieldSample ⊤ latC).map (fun p => p.2 + regular ⊤ (pinRad p.1)) = MoT.N23.planeGFF := by
  have hP := S04L4.pinned_law .cylinder (Or.inl ⟨rfl, rfl, rfl⟩)
  have hM : MeasurePreserving (Prod.map (S03F3.radPath 1) (id : PlaneField → PlaneField)) (fieldSample ⊤ latC)
      ((S03F3.radLaw 1).prod (gaussField ⊤ latC)) :=
    MeasurePreserving.prod ⟨S03F3.measurable_radPath 1, rfl⟩ (MeasurePreserving.id _)
  refine ⟨hP.1.comp_quasiMeasurePreserving hM.quasiMeasurePreserving, ?_⟩
  unfold MoT.N23.planeGFF
  rw [← hP.2, ← hM.map_eq, AEMeasurable.map_map_of_aemeasurable (hM.map_eq ▸ hP.1) hM.measurable.aemeasurable]; rfl

theorem pin_loc : ∀ᵐ b ∂twoSided, LocallyIntegrableOn (pinRad b) (points ⊤) := by
  obtain ⟨r, -, h⟩ := S03F3.exists_rad zero_le_one ⊤
  exact (ae_of_ae_map (S03F3.measurable_radPath 1).aemeasurable h).mono fun _ hb =>
    (S03F3.loc_of_ball hb.1).locallyIntegrableOn _

theorem pin_cont (b : TwoSided) : ContinuousOn (pinRad b) (points deletedPlane) :=
  (S03S2.log_cont (S03F3.radPath 1 b)).mono fun _ hz => MoT.S08K.mem_del.1 hz

/-- **The chaos over a fixed measure of finite energy off the origin has a vague limit for almost every field of the cone.** -/
theorem ae_cone {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (W : ℝ) {K A : Set ℂ} (hK : IsCompact K) (hA : IsOpen A) (hA0 : (0 : ℂ) ∉ A)
    (ρ : Measure ℂ) [IsFiniteMeasure ρ] (hρ : ρ Kᶜ = 0) {p : ℝ} (hp : γ ^ 2 / 4 < p)
    (hI : ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂ρ ∂ρ < ⊤) :
    ∀ᵐ h ∂coneField γ W, MoT.S03A2.Vg A (chaosSeqAll γ h ρ) (lim γ ρ A h) := by
  have h0 : ∀ᵐ G ∂MoT.N23.planeGFF, ∃ M, MoT.S03A2.Vg A (chaosSeqAll γ G ρ) M := ae_vg hγ hK hA ρ hρ hp hI
  rw [← pin_split.2] at h0
  refine (ae_map_iff (S08K.cone_meas γ W) (lim_meas γ ρ hA).2).2 ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae S03S2.good_ae, Measure.quasiMeasurePreserving_fst.ae pin_loc,
    ae_of_ae_map pin_split.1 h0] with q hb hr ⟨M, hM⟩
  obtain ⟨c1, c2⟩ := S08K.coneRad_loc (γ := γ) hb W ⊤
  have hr' : LocallyIntegrableOn (fun z => -pinRad q.1 z) (points ⊤) := hr.neg
  have hs : LocallyIntegrableOn (fun z => S08K.coneRad γ W q.1 z + -pinRad q.1 z) (points ⊤) := c1.add hr'
  have e : radField γ (firstHit 1 (coneDrift γ W) q.1) q.2 =
      q.2 + regular ⊤ (pinRad q.1) + regular ⊤ fun z => S08K.coneRad γ W q.1 z + -pinRad q.1 z := by
    rw [S08K.cone_field, add_assoc, ← S03S2.reg_add hr hs]
    congr 1
    exact S03S2.reg_congr fun z _ => by ring
  have h1 := vg_shift γ ρ hA hA0 hM hs (c2.add (pin_cont q.1).neg)
  show MoT.S03A2.Vg A (chaosSeqAll γ (radField γ (firstHit 1 (coneDrift γ W) q.1) q.2) ρ) _
  rw [e]
  exact lim_vg hA h1

end MoT.N23.RayMom
