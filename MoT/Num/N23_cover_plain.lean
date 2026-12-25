import MoT.Num.N23_cover_drivers
import IGBlueprint.Lib.StageLaw
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N1_3M3
import IGBlueprint.Lib.N15_1Back
import IGBlueprint.Lib.ExtWangWuLevelPath
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.PathMeasurable
import InteractingSLE.Frozen.Spec.IsIntegratedSLEEvolution_ae_exists_isGeneratingTrace
import InteractingSLE.Spec.Supplement.LPTrace
import QuantumZipper.Proofs.RS.HullBasics
import QuantumZipper.Proofs.RS.TransienceCanon

/-! # 23.6 (the rays), the covering: from a driver to the chord

A driver which a Brownian path cannot be told apart from, up to the time `v`, generates a trace which some curve of a set of
full chord measure runs through. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (fwdHull)
open QuantumZipper.RS (CPath canonBM)
open scoped NNReal ENNReal Real Classical unitInterval
open IGBlueprint IGBlueprint.Lib

namespace MoT.N23.Piece

open MoT.N23.Cover

namespace Plain

/-- A driver as a drive without force points which lives for ever. -/
def drive (w : ℝ≥0 → ℝ) : Drive := ⟨StageLaw.reg w, fun _ _ _ => 0, ⊤⟩

theorem measurable_drive : Measurable drive := by
  apply StageLaw.measurable_of_comap
  simp only [Function.comp_def]
  have hr : Measurable fun w : ℝ≥0 → ℝ => StageLaw.reg w :=
    StageLaw.measurable_reg (X := fun u (w : ℝ≥0 → ℝ) => w u) fun s => measurable_pi_apply s
  refine hr.prodMk (measurable_const.prodMk (measurable_const.prodMk ?_))
  convert measurable_const (a := true) using 1
  funext w
  exact decide_eq_true ⟨StageLaw.continuous_reg w, fun _ _ => continuous_const⟩

/-- The curve of a driver. -/
def curveOf (w : ℝ≥0 → ℝ) : Curve := N3_2.pathOf (drive w)

theorem measurable_curveOf : Measurable curveOf := N3_2.measurable_pathOf.comp measurable_drive

theorem bare_ordered : Word.bare.ordered :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- The past of a path up to the time `v`. -/
def past (v : ℝ≥0) : MeasurableSpace CPath :=
  MeasurableSpace.comap (fun f (s : Iic v) => canonBM s f) inferInstance

def natural : Filtration ℝ≥0 (inferInstance : MeasurableSpace CPath) where
  seq := past
  mono' s t h := by
    have e : (fun (f : CPath) (u : Iic s) => canonBM u f) =
        (fun (g : Iic t → ℝ) (u : Iic s) => g ⟨u, le_trans u.2 h⟩) ∘ fun f (u : Iic t) => canonBM u f := rfl
    show past s ≤ past t
    unfold past
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_iff_comap_le.1 (measurable_pi_iff.2 fun u => measurable_pi_apply _))
  le' t := measurable_iff_comap_le.1 (measurable_pi_iff.2 fun _ => QuantumZipper.RS.measurable_canonBM _)

theorem adapted_canon (t : ℝ≥0) : Measurable[natural t] (canonBM t) := by
  have h : Measurable[past t] fun f (s : Iic t) => canonBM s f := comap_measurable _
  exact (measurable_pi_apply (⟨t, self_mem_Iic⟩ : Iic t)).comp h

theorem filtered {ν : Measure CPath} (hν : IsBrownianReal canonBM ν) :
    InteractingSLE.IsFilteredBrownianReal natural canonBM ν := by
  refine ⟨hν, fun t => adapted_canon t, fun s t hst => ?_⟩
  have h : IndepFun (fun f u => canonBM (s + u) f - canonBM s f) (fun f (u : Iic s) => canonBM u f) ν :=
    hν.toIsPreBrownianReal.indepFun_shift s
  refine indep_of_indep_of_le_left h ?_
  have e : (fun f => canonBM t f - canonBM s f) =
      (fun g : ℝ≥0 → ℝ => g (t - s)) ∘ fun f u => canonBM (s + u) f - canonBM s f := by
    funext f
    simp only [Function.comp_apply, add_tsub_cancel_of_le hst]
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_iff_comap_le.1 (measurable_pi_apply _))

/-- The drive of a Brownian path of speed `k`. -/
def bm (k : ℝ) (f : CPath) : Drive := drive fun t => Real.sqrt k * f.1 t

theorem bm_W (k : ℝ) (f : CPath) : (bm k f).W = fun t => Real.sqrt k * f.1 t :=
  StageLaw.reg_eq (continuous_const.mul f.2)

theorem measurable_scale (c : ℝ) : Measurable fun (f : CPath) (t : ℝ≥0) => c * f.1 t :=
  measurable_pi_iff.2 fun t => (QuantumZipper.RS.measurable_canonBM t).const_mul c

theorem evolves (k : ℝ) {ν : Measure CPath} [IsProbabilityMeasure ν] (hν : IsBrownianReal canonBM ν) :
    Evolves k Word.bare ν natural (bm k) canonBM := by
  refine ⟨inferInstance, filtered hν, ?_, fun i => i.elim0, fun i => i.elim0, ?_⟩
  · intro t A hA
    have e : {f : CPath | (t : ℝ≥0∞) < (Drive.life ∘ bm k) f ∧ (bm k f).W t ∈ A} =
        (fun f => Real.sqrt k * canonBM t f) ⁻¹' A := by
      ext f
      rw [mem_setOf_eq, mem_preimage, bm_W]
      exact ⟨fun h => h.2, fun h => ⟨ENNReal.coe_lt_top, h⟩⟩
    rw [e]
    exact (adapted_canon t).const_mul _ hA
  · filter_upwards [hν.toIsPreBrownianReal.eval_zero_ae_eq_zero] with f h0
    have hW : ∀ t, (bm k f).W t = Real.sqrt k * f.1 t := fun t => by rw [bm_W]
    refine ⟨?_, fun i => i.elim0, fun i => i.elim0, ?_, fun i => i.elim0, fun i => i.elim0,
      fun _ _ i => i.elim0, fun _ _ i => i.elim0, fun _ _ i => i.elim0, fun _ _ i => i.elim0,
      fun _ _ i => i.elim0, fun _ _ i => i.elim0, ?_, fun _ _ i => i.elim0, fun _ _ i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, ?_, ?_, ?_⟩
    · show (bm k f).W 0 = 0
      rw [hW, show f.1 0 = 0 from h0, mul_zero]
    · show ContinuousOn (fun t => (bm k f).W t) _
      rw [bm_W]
      exact (continuous_const.mul f.2).continuousOn
    · intro t _
      show (bm k f).W t = _
      haveI : IsEmpty (Fin Word.bare.left.length) := inferInstanceAs (IsEmpty (Fin 0))
      haveI : IsEmpty (Fin Word.bare.right.length) := inferInstanceAs (IsEmpty (Fin 0))
      rw [hW]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      rfl
    · intro t _
      exact N1_3.not_threshold_zero (fun i => i.elim0) (fun i => i.elim0) _ _ _
    · intro h
      exact absurd h (by simp [bm, drive, Function.comp_def])
    · intro T _ hT
      exact absurd hT (by simp [bm, drive, Function.comp_def])

theorem killed_bm (k : ℝ) (f : CPath) : (bm k f).killed Word.bare = bm k f := by
  show (⟨_, _, _⟩ : Drive) = ⟨_, _, _⟩
  congr 1
  funext s i t
  refine if_neg fun h => ?_
  have h0 : (Word.bare.atSide s).length = 0 := by cases s <;> rfl
  have := h.1
  omega

/-- The chord law is the law of the curve of a Brownian driver, and that driver has a trace. -/
theorem chord_read (k : ℝ) (hk : flowing k) {ν : Measure CPath} [IsProbabilityMeasure ν]
    (hν : IsBrownianReal canonBM ν) :
    adjLaw k 0 0 = ν.map (fun f => curveOf fun t => Real.sqrt k * f.1 t) ∧
      ∀ᵐ f ∂ν, ∃ η : ℝ≥0 → ℂ, InteractingSLE.IsGeneratingTrace (fun t => Real.sqrt k * f.1 t) ⊤ η ∧
        Tendsto (fun t => ‖η t‖) atTop atTop := by
  have hk0 : 0 < k := hk.1
  have hE := evolves k hν
  constructor
  · have hz : ∀ (u : ℝ) (i : Fin (Word.adjacent 0 0).left.length), (Word.adjacent 0 0).ρL i = 0 := by
      intro _ i
      have h1 : (Word.adjacent 0 0).left.get i ∈ [((0 : ℝ), (0 : ℝ))] := List.get_mem _ i
      rw [List.mem_singleton] at h1
      exact congrArg Prod.snd h1
    have hz' : ∀ (i : Fin (Word.adjacent 0 0).right.length), (Word.adjacent 0 0).ρR i = 0 := by
      intro i
      have h1 : (Word.adjacent 0 0).right.get i ∈ [((0 : ℝ), (0 : ℝ))] := List.get_mem _ i
      rw [List.mem_singleton] at h1
      exact congrArg Prod.snd h1
    have hstA := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk0 (N3_2.ordered_adj 0 0))
    have h1 : adjLaw k 0 0 = chordal k .bare :=
      (N3_2.chordal_eq hk0 (N3_2.ordered_adj 0 0) hstA).trans (N1_3.hasLawOn_bare hk0 (hz 0) hz' hstA).2
    have hstB := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk0 bare_ordered)
    obtain ⟨D, hD, e⟩ := N3_2.map_path_of_isStageLaw hk0 bare_ordered hstB
    have h2 : chordal k .bare = D.map N3_2.pathOf := (N3_2.chordal_eq hk0 bare_ordered hstB).trans e
    have hD' : IsDrivingLaw k .bare (ν.map (bm k)) := by
      refine ⟨⟨CPath, inferInstance, ν⟩, bm k, natural, canonBM, hE, ?_⟩
      have hk' : AEMeasurable (fun f => (bm k f).killed Word.bare) ν :=
        ((n2_1 k .bare hk0 bare_ordered).2 ⟨CPath, inferInstance, ν⟩ (bm k) natural canonBM hE).1
      have he : (fun f => (bm k f).killed Word.bare) = bm k := funext (killed_bm k)
      refine ⟨hk', ?_⟩
      show ν.map (fun f => (bm k f).killed Word.bare) = ν.map (bm k)
      rw [he]
    have hbm : Measurable (bm k) := measurable_drive.comp (measurable_scale _)
    rw [h1, h2, (n2_1 k .bare hk0 bare_ordered).1.unique hD hD', Measure.map_map N3_2.measurable_pathOf hbm]
    rfl
  · have h := InteractingSLE.IsIntegratedSLEEvolution.ae_exists_isGeneratingTrace (hE := hE.2) hk0
      bare_ordered
    filter_upwards [h] with f hf
    obtain ⟨-, η, hη, hinf⟩ := hf
    have hW : (fun t => (bm k f).W t) = fun t => Real.sqrt k * f.1 t := bm_W k f
    exact ⟨η, by rw [← hW]; exact hη, hinf rfl⟩

/-! ### A Brownian path cut and continued by another one -/

/-- `f` up to the time `v`, then the increments of `g`. -/
def splice (v : ℝ≥0) (p : CPath × CPath) : CPath :=
  ⟨fun t => if t ≤ v then p.1.1 t else p.1.1 v + (p.2.1 (t - v) - p.2.1 0), by
    refine Continuous.if_le p.1.2 (continuous_const.add ((p.2.2.comp (continuous_id.sub continuous_const)).sub
      continuous_const)) continuous_id continuous_const fun t ht => ?_
    have ht' : t = v := ht
    simp [ht']⟩

theorem measurable_splice (v : ℝ≥0) : Measurable (splice v) := by
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun t => ?_)
  have h : ∀ s, Measurable fun f : CPath => f.1 s := fun s => QuantumZipper.RS.measurable_canonBM s
  by_cases ht : t ≤ v
  · simp only [if_pos ht]
    exact (h t).comp measurable_fst
  · simp only [if_neg ht]
    exact ((h v).comp measurable_fst).add (((h _).comp measurable_snd).sub ((h 0).comp measurable_snd))

theorem map_splice {ν : Measure CPath} [IsProbabilityMeasure ν] (hν : IsBrownianReal canonBM ν) (v : ℝ≥0) :
    (ν.prod ν).map (splice v) = ν := by
  have h : ∀ s, Measurable fun f : CPath => f.1 s := fun s => QuantumZipper.RS.measurable_canonBM s
  set P : CPath → (Iic v → ℝ) := fun f u => f.1 u with hP
  set Q : CPath → (ℝ≥0 → ℝ) := fun f u => f.1 (v + u) - f.1 v with hQ
  have mP : Measurable P := measurable_pi_iff.2 fun _ => h _
  have mQ : Measurable Q := measurable_pi_iff.2 fun _ => (h _).sub (h _)
  have mval : Measurable fun f : CPath => f.1 := measurable_subtype_coe
  have hind : IndepFun P Q ν := (hν.toIsPreBrownianReal.indepFun_shift v).symm
  have hsh : ν.map Q = ν.map fun f => f.1 := by
    have h1 : IsBrownianReal (fun t (f : CPath) => canonBM (v + t) f - canonBM v f) ν := hν.shift v
    have m1 : ∀ t, Measurable fun f : CPath => canonBM (v + t) f - canonBM v f := fun t => (h (v + t)).sub (h v)
    have c1 : ∀ f : CPath, Continuous fun t => canonBM (v + t) f - canonBM v f := fun f =>
      (f.2.comp (continuous_const.add continuous_id)).sub continuous_const
    have h2 := QuantumZipper.RS.map_toCPath_eq (P := ν) (P' := ν) h1.toIsPreBrownianReal hν.toIsPreBrownianReal
      m1 QuantumZipper.RS.measurable_canonBM c1 QuantumZipper.RS.continuous_canonBM
    have h3 := congrArg (Measure.map Subtype.val) h2
    rw [Measure.map_map measurable_subtype_coe (QuantumZipper.RS.measurable_toCPath m1 c1),
      Measure.map_map measurable_subtype_coe (QuantumZipper.RS.measurable_toCPath
        QuantumZipper.RS.measurable_canonBM QuantumZipper.RS.continuous_canonBM)] at h3
    exact h3
  let R : (Iic v → ℝ) × (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) := fun q t =>
    if ht : t ≤ v then q.1 ⟨t, ht⟩ else q.1 ⟨v, self_mem_Iic⟩ + q.2 (t - v)
  have mR : Measurable R := by
    refine measurable_pi_iff.2 fun t => ?_
    by_cases ht : t ≤ v
    · simp only [R, dif_pos ht]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [R, dif_neg ht]
      exact ((measurable_pi_apply _).comp measurable_fst).add ((measurable_pi_apply _).comp measurable_snd)
  refine QuantumZipper.RS.map_val_injective_rs ?_
  rw [Measure.map_map mval (measurable_splice v)]
  have e1 : (fun p => (splice v p).1) =ᵐ[ν.prod ν] R ∘ Prod.map P (fun g : CPath => g.1) := by
    have h0 : ∀ᵐ g ∂ν, g.1 0 = 0 := hν.toIsPreBrownianReal.eval_zero_ae_eq_zero
    have h0' : ∀ᵐ p ∂ν.prod ν, p.2.1 0 = 0 := Measure.quasiMeasurePreserving_snd.ae h0
    filter_upwards [h0'] with p hp
    funext t
    by_cases ht : t ≤ v
    · simp [splice, R, P, ht]
    · simp [splice, R, P, ht, hp]
  have e2 : (fun f : CPath => f.1) = R ∘ fun f => (P f, Q f) := by
    funext f t
    by_cases ht : t ≤ v
    · simp [R, P, ht]
    · simp [R, P, Q, ht, add_tsub_cancel_of_le (not_le.1 ht).le]
  show (ν.prod ν).map (fun p => (splice v p).1) = ν.map fun f => f.1
  rw [Measure.map_congr e1, ← Measure.map_map mR (mP.prodMap mval), ← Measure.map_prod_map ν ν mP mval]
  have h4 : (ν.map P).prod (ν.map fun g : CPath => g.1) = ν.map fun f => (P f, Q f) := by
    rw [← hsh, (indepFun_iff_map_prod_eq_prod_map_map mP.aemeasurable mQ.aemeasurable).1 hind]
  rw [h4, Measure.map_map mR (mP.prodMk mQ), ← e2]

/-! ### A filling is read off the set which is filled -/

theorem filling_unique {K₁ K₂ A : Set ℂ} (h1 : K₁ ⊆ QuantumZipper.H) (h2 : K₂ ⊆ QuantumZipper.H)
    (hA : Bornology.IsBounded A) (f1 : InteractingSLE.IsFilling K₁ A) (f2 : InteractingSLE.IsFilling K₂ A) :
    K₁ = K₂ := by
  obtain ⟨R, hR0, hR⟩ := hA.subset_closedBall_lt 0 0
  set E : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioi R ×ˢ Ioo 0 π) with hE
  have hEc : IsPreconnected E :=
    (isPreconnected_Ioi.prod isPreconnected_Ioo).image _ (by fun_prop : Continuous _).continuousOn
  have hmemE : ∀ z : ℂ, 0 < z.im → R < ‖z‖ → z ∈ E := fun z hz hzR => by
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    refine ⟨(‖z‖, z.arg), ⟨hzR, ?_, ?_⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · exact lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz.le) fun h => by
        have := Complex.arg_eq_zero_iff.1 h.symm
        linarith [this.2]
    · exact Complex.arg_lt_pi_iff.2 (Or.inr hz.ne')
  have hsub : E ⊆ QuantumZipper.H \ A := by
    rintro z ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
    have hr0 : 0 < r := lt_trans hR0 hr
    have hn : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    refine ⟨?_, fun hz => ?_⟩
    · show 0 < ((r : ℂ) * Complex.exp (θ * Complex.I)).im
      rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      exact mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
    · have h := hR hz
      rw [Metric.mem_closedBall, dist_zero_right, hn] at h
      exact absurd h (not_le.2 hr)
  have key : ∀ K : Set ℂ, InteractingSLE.IsFilling K A → ∀ e ∈ E,
      QuantumZipper.H \ K = connectedComponentIn (QuantumZipper.H \ A) e := by
    rintro K ⟨⟨z, -, hcc⟩, hunb⟩ e he
    obtain ⟨y, hy, hyR⟩ : ∃ y ∈ QuantumZipper.H \ K, R < ‖y‖ := by
      by_contra h
      push Not at h
      exact hunb ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset fun y hy => by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact h y hy)
    have hyE : y ∈ E := hmemE y hy.1 hyR
    have hE' : E ⊆ connectedComponentIn (QuantumZipper.H \ A) y := hEc.subset_connectedComponentIn hyE hsub
    have hy' : y ∈ connectedComponentIn (QuantumZipper.H \ A) z := by rw [hcc]; exact hy
    rw [← hcc, connectedComponentIn_eq hy', connectedComponentIn_eq (hE' he)]
  obtain ⟨e, he⟩ : E.Nonempty :=
    ⟨_, hmemE (((R + 1 : ℝ) : ℂ) * Complex.I) (by simp; linarith) (by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith)⟩
  have h := (key K₁ f1 e he).trans (key K₂ f2 e he).symm
  rw [← Set.diff_diff_cancel_left h1, ← Set.diff_diff_cancel_left h2, h]

/-- A generating trace of a continuous driver is constant on no interval. -/
theorem trace_not_const {w : ℝ≥0 → ℝ} {η : ℝ≥0 → ℂ} (hw : Continuous w) (hw0 : w 0 = 0)
    (hη : InteractingSLE.IsGeneratingTrace w ⊤ η) {a b : ℝ≥0} (hab : a < b) (hc : ∀ s ∈ Icc a b, η s = η a) :
    False := by
  have hW : Continuous fun s : ℝ => w s.toNNReal := hw.comp continuous_real_toNNReal
  have hW0 : (fun s : ℝ => w s.toNNReal) 0 = 0 := by simpa using hw0
  have hηc : Continuous η := by
    exact continuousOn_univ.1 (hη.2.1.mono fun t _ => show (t : ℝ≥0∞) ≤ ⊤ from le_top)
  have himg : η '' Icc 0 a = η '' Icc 0 b := by
    refine Subset.antisymm (image_mono (Icc_subset_Icc_right hab.le)) ?_
    rintro _ ⟨s, hs, rfl⟩
    rcases le_total s a with h | h
    · exact ⟨s, ⟨hs.1, h⟩, rfl⟩
    · exact ⟨a, ⟨bot_le, le_rfl⟩, (hc s ⟨h, hs.2⟩).symm⟩
  have hfa := hη.2.2 a ENNReal.coe_lt_top
  have hfb := hη.2.2 b ENNReal.coe_lt_top
  rw [← himg] at hfb
  have heq := filling_unique (fun z hz => hz.1) (fun z hz => hz.1) (isCompact_Icc.image hηc).isBounded hfa hfb
  exact (QuantumZipper.RS.fwdHull_ssubset hW hW0 a.2 (NNReal.coe_lt_coe.2 hab)).ne heq

/-! ### The curve of a driver runs along the trace -/

theorem tendsto_pole {η : ℝ≥0 → ℂ} (h : Tendsto (fun t => ‖η t‖) atTop atTop) :
    Tendsto (pt ∘ η) atTop (𝓝 pole) := by
  have h1 : Tendsto η atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    exact h
  rw [← coclosedCompact_eq_cocompact] at h1
  exact OnePoint.tendsto_coe_infty.comp h1

theorem chordStart_of {w w' : ℝ≥0 → ℝ} {η η' : ℝ≥0 → ℂ} {v : ℝ≥0} (hw : Continuous w) (hw0 : w 0 = 0)
    (hη : InteractingSLE.IsGeneratingTrace w v η) (hw' : Continuous w') (hww' : EqOn w w' (Iic v))
    (hη' : InteractingSLE.IsGeneratingTrace w' ⊤ η') (hinf : Tendsto (fun t => ‖η' t‖) atTop atTop)
    (hs : (curveOf w').Simple) : ChordStart (curveOf w') η v := by
  have hw'0 : w' 0 = 0 := (hww' (bot_le : (0 : ℝ≥0) ≤ v)).symm.trans hw0
  have htop : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ⊤ := fun t => ENNReal.coe_lt_top
  have hηc' : Continuous η' := continuousOn_univ.1 (hη'.2.1.mono fun t _ => show (t : ℝ≥0∞) ≤ ⊤ from le_top)
  have hlt : ∀ t : ℝ≥0, t < v → η t = η' t := fun t ht => by
    rw [← InteractingSLE.LP.traceAt_eq_of_isGeneratingTrace hη hw.continuousOn hw0 (ENNReal.coe_lt_coe.2 ht),
      ← InteractingSLE.LP.traceAt_eq_of_isGeneratingTrace hη' hw'.continuousOn hw'0 (htop t)]
    exact InteractingSLE.LP.traceAt_congr fun r hr => hww' (le_trans hr ht.le)
  have heq : ∀ t ∈ Icc 0 v, η t = η' t := by
    intro t ht
    rcases ht.2.lt_or_eq with h | h
    · exact hlt t h
    rw [h]
    rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ v) with h0 | h0
    · rw [← show (0 : ℝ≥0) = v from h0, hη.1, hη'.1]
    have hηv : ContinuousOn η (Icc 0 v) := hη.2.1.mono fun s hs => ENNReal.coe_le_coe.2 hs.2
    have h1 : EqOn η η' (Ico 0 v) := fun s hs => hlt s hs.2
    refine h1.of_subset_closure hηv hηc'.continuousOn Ico_subset_Icc_self ?_ ⟨h0.le, le_rfl⟩
    rw [closure_Ico (show (0 : ℝ≥0) < v from h0).ne]
  -- the raw curve of the driver
  have hW : (drive w').W = w' := StageLaw.reg_eq hw'
  have hct : StageLaw.ctrace (drive w') = η' := by
    have h := InteractingSLE.LP.drivingTrace_eq (w' := (drive w').W) (T := ⊤) hη' hw'.continuousOn hw'0
      (fun s _ => congrFun hW s)
    have h2 : (fun t : ℝ≥0 => η' (min (t : ℝ≥0∞) ⊤).toNNReal) = η' := funext fun t => by
      rw [min_eq_left le_top, ENNReal.toNNReal_coe]
    unfold StageLaw.ctrace
    rw [show (drive w').life = ⊤ from rfl, h]
    show StageLaw.creg (fun t : ℝ≥0 => η' (min (t : ℝ≥0∞) ⊤).toNNReal) = η'
    rw [h2]
    exact StageLaw.creg_eq hηc'
  set a : Stage := ⟨drive w', η'⟩ with ha
  have hgen : a.generated := by
    refine ⟨?_, fun t _ => ?_, fun t ht => ?_, fun _ => tendsto_pole hinf⟩
    · show InteractingSLE.IsGeneratingTrace (drive w').W ⊤ η'
      rw [hW]
      exact hη'
    · exact StageLaw.im_nonneg_of_isGeneratingTrace hη' hw'.continuousOn hw'0 le_top
    · exact absurd ht (not_le.2 (htop t))
  have hgood := PathMeasurable.good_of_generated hgen
  set q : RawCurve := PathMeasurable.raw a with hq
  have hC : curveOf w' = Curve.ofRaw q := by
    show Curve.ofRaw (PathMeasurable.raw (N3_2.stageOf (drive w'))) = _
    have : N3_2.stageOf (drive w') = a := by rw [ha, N3_2.stageOf, hct]
    rw [this]
  have hqu : ∀ u : I, q u = a.fromTime u := fun u => by rw [hq, PathMeasurable.raw_apply, if_pos hgood]
  have hu : ∀ s : ℝ≥0, (s : ℝ) / (1 + s) ∈ unitInterval := fun s => by
    have h0 := s.2
    have h1 : (0 : ℝ) < 1 + s := by positivity
    exact ⟨div_nonneg h0 h1.le, (div_le_one h1).2 (by linarith)⟩
  set u : ℝ≥0 → I := fun s => ⟨(s : ℝ) / (1 + s), hu s⟩ with hudef
  have hu1 : ∀ s : ℝ≥0, (u s : ℝ) < 1 := fun s => by
    have h1 : (0 : ℝ) < 1 + s := by positivity
    exact (div_lt_one h1).2 (by linarith)
  have hqs : ∀ s : ℝ≥0, q (u s) = pt (η' s) := fun s => by
    have h1 : (0 : ℝ) < 1 + s := by positivity
    have e : (s : ℝ) / (1 + s) / (1 - (s : ℝ) / (1 + s)) = s := by
      field_simp
      ring
    rw [hqu]
    show (if (u s : ℝ) < 1 then pt (a.η ((u s : ℝ) / (1 - (u s : ℝ))).toNNReal) else a.endPoint) = _
    rw [if_pos (hu1 s)]
    show pt (η' ((s : ℝ) / (1 + s) / (1 - (s : ℝ) / (1 + s))).toNNReal) = _
    rw [e, Real.toNNReal_coe]
  have hq1 : q 1 = pole := by
    rw [hqu]
    show (if ((1 : I) : ℝ) < 1 then _ else a.endPoint) = _
    rw [if_neg (by simp)]
    exact if_pos rfl
  have hq0 : q 0 = pt 0 := by
    have : (0 : I) = u 0 := Subtype.ext (by simp [hudef])
    rw [this, hqs, hη'.1]
  have hL : 0 < Curve.clock q 1 := N6_3.clock_pos_of_ne (u := 1) (by
    rw [hq1, hq0]
    exact OnePoint.infty_ne_coe 0)
  have hrun : ∀ t : I, (curveOf w').run (N4_3Rep.Phi q t) = q t := fun t => by
    rw [hC]
    exact N15_1.run_ofRaw_Phi hL t
  set τ : ℝ≥0 → ℝ := fun s => (N4_3Rep.Phi q (u s) : ℝ) with hτ
  have hτrun : ∀ s, (curveOf w').run (τ s) = pt (η' s) := fun s => (hrun (u s)).trans (hqs s)
  have humono : Monotone u := fun s t hst => by
    show (s : ℝ) / (1 + s) ≤ (t : ℝ) / (1 + t)
    have h1 : (0 : ℝ) < 1 + s := by positivity
    have h2 : (0 : ℝ) < 1 + t := by positivity
    have : (s : ℝ) ≤ t := hst
    rw [div_le_div_iff₀ h1 h2]
    nlinarith
  have hτmono : Monotone τ := fun s t hst => N4_3Rep.Phi_mono q (humono hst)
  have hτs : StrictMono τ := by
    intro s t hst
    refine (hτmono hst.le).lt_of_ne fun h => ?_
    refine trace_not_const hw' hw'0 hη' hst fun r hr => ?_
    have hr' : τ r = τ s := le_antisymm (le_trans (hτmono hr.2) h.ge) (hτmono hr.1)
    have h2 : pt (η' r) = pt (η' s) := by rw [← hτrun r, ← hτrun s, hr']
    exact OnePoint.coe_injective h2
  have hucont : Continuous u := by
    refine Continuous.subtype_mk ?_ _
    refine NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe) fun s => ?_
    positivity
  have hτc : Continuous τ := continuous_subtype_val.comp ((N4_3Rep.Phi_continuous q).comp hucont)
  have hτv : τ v < 1 := by
    refine lt_of_le_of_ne (N4_3Rep.Phi q (u v)).2.2 fun h => ?_
    have h1 : (curveOf w').run (τ v) = pole := by
      have : τ v = (N4_3Rep.Phi q 1 : ℝ) := by rw [N4_3Rep.Phi_one q hL]; exact h
      rw [this, hrun, hq1]
    rw [hτrun] at h1
    exact OnePoint.coe_ne_infty _ h1
  refine ⟨τ, hτs.strictMonoOn _, hτc.continuousOn, (N4_3Rep.Phi q (u 0)).2.1, hτv, ?_, fun t ht => ?_⟩
  · intro x hx y hy hxy
    obtain ⟨s, -, rfl⟩ := intermediate_value_Icc (bot_le : (0 : ℝ≥0) ≤ v) hτc.continuousOn hx
    obtain ⟨t, -, rfl⟩ := intermediate_value_Icc (bot_le : (0 : ℝ≥0) ≤ v) hτc.continuousOn hy
    have hval : ∀ r, point (curveOf w') (τ r) = η' r := fun r => by
      unfold point
      rw [hτrun]
      rfl
    rw [hval, hval] at hxy
    exact hs (N4_3Rep.Phi q (u s)).2 (N4_3Rep.Phi q (u t)).2 (by
      show (curveOf w').run (τ s) = (curveOf w').run (τ t)
      rw [hτrun, hτrun, hxy])
  · rw [hτrun, heq t ht]

end Plain

open Plain in
theorem cover_plain (k : ℝ) (hk : flowing k) (S : Set Curve) (hS : ∀ᵐ C ∂adjLaw k 0 0, C ∈ S) :
    ∃ B : ℝ≥0 → Set (ℝ≥0 → ℝ), DriverSets k B ∧
      ∀ (v : ℝ≥0) (w : ℝ≥0 → ℝ) (η : ℝ≥0 → ℂ), Continuous w → w 0 = 0 → w ∈ B v → InteractingSLE.IsGeneratingTrace w v η →
        ∃ C ∈ S, ChordStart C η v := by
  have hk0 : 0 < k := hk.1
  have hsq : (Real.sqrt k) ≠ 0 := (Real.sqrt_pos.2 hk0).ne'
  -- a Brownian law
  obtain ⟨ν, hν⟩ : ∃ ν : Measure CPath, IsBrownianReal canonBM ν := by
    obtain ⟨μ, e, X, ⟨-, ⟨F, B, hE⟩, -⟩, -, -⟩ := StageLaw.exists_isStageLaw hk0 bare_ordered
    haveI := hE.1
    obtain ⟨B', hm, hc, -, hB', -⟩ := QuantumZipper.RS.exists_good_version0 hE.2.1.1
    exact ⟨_, QuantumZipper.RS.isBrownianReal_canonBM hB'.toIsPreBrownianReal hm hc⟩
  haveI : IsProbabilityMeasure ν := hν.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hlaw, htr⟩ := chord_read k hk hν
  -- the curves of full measure
  have hchord : ∀ᵐ C ∂adjLaw k 0 0, C ∈ S ∧ C.Simple := by
    have hl : (Word.adjacent 0 0).legal := ExtWangWuLevel.legal_adjacent (by norm_num) (by norm_num)
    have h := N4_5I.C3a k (Word.adjacent 0 0) ⟨hk0, hk.2.le⟩ (N5_2.ready_of_legal hl) hl
    exact hS.and (h.mono fun _ hc => hc.1)
  set T : Set Curve := (toMeasurable (adjLaw k 0 0) {C | ¬ (C ∈ S ∧ C.Simple)})ᶜ with hT
  have hTm : MeasurableSet T := (measurableSet_toMeasurable _ _).compl
  have hTS : ∀ C ∈ T, C ∈ S ∧ C.Simple := fun C hC => by
    by_contra h
    exact hC (subset_toMeasurable _ _ h)
  have hTae : ∀ᵐ C ∂adjLaw k 0 0, C ∈ T := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [measure_toMeasurable]
    exact ae_iff.1 hchord
  have hcm : Measurable fun f : CPath => curveOf fun t => Real.sqrt k * f.1 t :=
    measurable_curveOf.comp (measurable_scale _)
  have hgood : ∀ᵐ f ∂ν, (curveOf fun t => Real.sqrt k * f.1 t) ∈ T ∧
      ∃ η : ℝ≥0 → ℂ, InteractingSLE.IsGeneratingTrace (fun t => Real.sqrt k * f.1 t) ⊤ η ∧
        Tendsto (fun t => ‖η t‖) atTop atTop := by
    rw [hlaw] at hTae
    exact (ae_of_ae_map hcm.aemeasurable hTae).and htr
  -- a measurable set of good drivers
  set G0 : Set CPath := (toMeasurable ν {f | ¬ ((curveOf fun t => Real.sqrt k * f.1 t) ∈ T ∧
      ∃ η : ℝ≥0 → ℂ, InteractingSLE.IsGeneratingTrace (fun t => Real.sqrt k * f.1 t) ⊤ η ∧
        Tendsto (fun t => ‖η t‖) atTop atTop)})ᶜ with hG0
  have hG0m : MeasurableSet G0 := (measurableSet_toMeasurable _ _).compl
  have hG0ae : ∀ᵐ f ∂ν, f ∈ G0 := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [measure_toMeasurable]
    exact ae_iff.1 hgood
  obtain ⟨M, hM, hMG⟩ := MeasurableSpace.measurableSet_comap.mp hG0m
  set G : Set (ℝ≥0 → ℝ) := {w | (fun t => w t / Real.sqrt k) ∈ M} with hG
  have hGm : MeasurableSet G :=
    (measurable_pi_iff.2 fun t => (measurable_pi_apply t).div_const _ : Measurable
      fun (w : ℝ≥0 → ℝ) t => w t / Real.sqrt k) hM
  have hdiv : ∀ f : CPath, (fun t => Real.sqrt k * f.1 t / Real.sqrt k) = f.1 := fun f =>
    funext fun t => mul_div_cancel_left₀ _ hsq
  have hG0G : ∀ f : CPath, f ∈ G0 → (fun t => Real.sqrt k * f.1 t) ∈ G := fun f hf => by
    show (fun t => Real.sqrt k * f.1 t / Real.sqrt k) ∈ M
    rw [hdiv]
    rw [← hMG] at hf
    exact hf
  -- continuing a driver after the time `v`
  set glue : ℝ≥0 → (ℝ≥0 → ℝ) → CPath → (ℝ≥0 → ℝ) := fun v w g t =>
    if t ≤ v then w t else w v + Real.sqrt k * (g.1 (t - v) - g.1 0) with hglue
  have hglm : ∀ v, Measurable fun p : (ℝ≥0 → ℝ) × CPath => glue v p.1 p.2 := fun v => by
    refine measurable_pi_iff.2 fun t => ?_
    have h : ∀ s, Measurable fun f : CPath => f.1 s := fun s => QuantumZipper.RS.measurable_canonBM s
    by_cases ht : t ≤ v
    · simp only [hglue, if_pos ht]
      exact (measurable_pi_apply t).comp measurable_fst
    · simp only [hglue, if_neg ht]
      exact ((measurable_pi_apply v).comp measurable_fst).add
        ((((h _).comp measurable_snd).sub ((h 0).comp measurable_snd)).const_mul _)
  refine ⟨fun v => {w | ∀ᵐ g ∂ν, glue v w g ∈ G}, ⟨fun v => ?_, fun v w w' hww' hw => ?_, fun ν' hν' v => ?_⟩,
    fun v w η hw hw0 hwB hη => ?_⟩
  · have hs : MeasurableSet {p : (ℝ≥0 → ℝ) × CPath | glue v p.1 p.2 ∉ G} := (hglm v hGm).compl
    have e : {w | ∀ᵐ g ∂ν, glue v w g ∈ G} =
        {w | ν (Prod.mk w ⁻¹' {p : (ℝ≥0 → ℝ) × CPath | glue v p.1 p.2 ∉ G}) = 0} := by
      ext w
      exact ae_iff
    rw [e]
    exact measurable_measure_prodMk_left hs (measurableSet_singleton 0)
  · have e : ∀ g : CPath, glue v w g = glue v w' g := fun g => by
      funext t
      simp only [hglue]
      split_ifs with ht
      · exact hww' ht
      · rw [hww' (show v ∈ Iic v from le_refl v)]
    have hw0 : ∀ᵐ g ∂ν, glue v w g ∈ G := hw
    show ∀ᵐ g ∂ν, glue v w' g ∈ G
    exact hw0.mono fun g hg => (e g) ▸ hg
  · have hν'ν : ν' = ν := by
      haveI : IsProbabilityMeasure ν' := hν'.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
      have h := QuantumZipper.RS.map_toCPath_eq (P := ν') (P' := ν) hν'.toIsPreBrownianReal
        hν.toIsPreBrownianReal QuantumZipper.RS.measurable_canonBM QuantumZipper.RS.measurable_canonBM
        QuantumZipper.RS.continuous_canonBM QuantumZipper.RS.continuous_canonBM
      have e : ∀ h, QuantumZipper.RS.toCPath canonBM h = id := fun _ => funext fun _ => Subtype.ext rfl
      rw [e, Measure.map_id, Measure.map_id] at h
      exact h
    rw [hν'ν]
    have h1 : ∀ᵐ p ∂ν.prod ν, splice v p ∈ G0 := by
      have h := hG0ae
      rw [← map_splice hν v] at h
      exact ae_of_ae_map (measurable_splice v).aemeasurable h
    have h2 := Measure.ae_ae_of_ae_prod h1
    filter_upwards [h2] with f hf
    filter_upwards [hf] with g hg
    have e : glue v (fun t => Real.sqrt k * f.1 t) g = fun t => Real.sqrt k * (splice v (f, g)).1 t := by
      funext t
      simp only [hglue, splice]
      split_ifs
      · rfl
      · ring
    rw [e]
    exact hG0G _ hg
  · have hwB' : ∀ᵐ g ∂ν, glue v w g ∈ G := hwB
    obtain ⟨g, hg⟩ := hwB'.exists
    set w' := glue v w g with hw'def
    have hww' : EqOn w w' (Iic v) := fun t ht => by
      simp only [hw'def, hglue, if_pos (show t ≤ v from ht)]
    have hw' : Continuous w' := by
      refine Continuous.if_le hw (continuous_const.add (continuous_const.mul
        ((g.2.comp (continuous_id.sub continuous_const)).sub continuous_const))) continuous_id
        continuous_const fun t ht => ?_
      have ht' : t = v := ht
      simp [ht']
    set f : CPath := ⟨fun t => w' t / Real.sqrt k, hw'.div_const _⟩ with hf
    have hfG : f ∈ G0 := by
      rw [← hMG]
      exact hg
    have hfw : (fun t => Real.sqrt k * f.1 t) = w' := funext fun t => mul_div_cancel₀ _ hsq
    have hP : (curveOf fun t => Real.sqrt k * f.1 t) ∈ T ∧
        ∃ η : ℝ≥0 → ℂ, InteractingSLE.IsGeneratingTrace (fun t => Real.sqrt k * f.1 t) ⊤ η ∧
          Tendsto (fun t => ‖η t‖) atTop atTop := by
      by_contra h
      exact hfG (subset_toMeasurable _ _ h)
    rw [hfw] at hP
    obtain ⟨hCT, η', hη', hinf⟩ := hP
    obtain ⟨hCS, hCs⟩ := hTS _ hCT
    exact ⟨_, hCS, chordStart_of hw hw0 hη hw' hww' hη' hinf hCs⟩

end MoT.N23.Piece
