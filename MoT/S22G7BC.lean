import MoT.S22G7BA
import MoT.S22G7BB
import MoT.Pf.S22_G2

/-!
# 22.G7b, part C: the restart

`Gd K N M`: the paths whose driver stays in `[-M, M]` up to `N + 1` and whose hull at `N` contains the disk `D(i, 1/2)`; an event (`measurableSet_Gd`),
positive for some `N`, `M` as soon as the hulls fill the half-plane (`exists_pos`). `main_prob`: with `c` so large that the gaps `≥ ε₀ c` of
`two_gaps_lower` exceed `M`, the strong Markov property at the stopping time of part B gives the lower bound `c₂ x^q`. No scaling and no rational disk
is needed.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open QuantumZipper QuantumZipper.RS InteractingSLE QuantumZipper.StrongMarkov
open MoT.Pf.S22_G2a
open scoped NNReal ENNReal

namespace MoT.S22G7B

/-- The driver of a path. -/
def dr (K : ℝ) (b : C(ℝ≥0, ℝ)) : ℝ → ℝ := drive K (fun t (b : C(ℝ≥0, ℝ)) => b t) b

/-- The good paths. -/
def Gd (K : ℝ) (N M : ℕ) : Set C(ℝ≥0, ℝ) :=
  {b | ∀ r : ℝ≥0, (r : ℝ) ≤ N + 1 → |√K * b r| ≤ M} ∩
    ⋂ n : ℕ, {b | TopologicalSpace.denseSeq ℂ n ∈ Metric.ball Complex.I (1 / 2) → TopologicalSpace.denseSeq ℂ n ∈ fwdHull (dr K b) N}

theorem meas_ev (t : ℝ≥0) : Measurable fun b : C(ℝ≥0, ℝ) => b t := (continuous_eval_const t).measurable

theorem measurableSet_Gd (K : ℝ) (N M : ℕ) : MeasurableSet (Gd K N M) := by
  refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun n => ?_)
  · have : IsClosed {b : C(ℝ≥0, ℝ) | ∀ r : ℝ≥0, (r : ℝ) ≤ N + 1 → |√K * b r| ≤ M} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun r => isClosed_iInter fun _ =>
        isClosed_le (continuous_const.mul (continuous_eval_const r)).abs continuous_const
    exact this.measurableSet
  · have h := measurable_prodMk_left (x := TopologicalSpace.denseSeq ℂ n)
      (NonSwallow.measurableSet_fwdHull_prod (B := fun t (b : C(ℝ≥0, ℝ)) => b t) meas_ev (fun b => b.continuous) K (N.cast_nonneg : (0 : ℝ) ≤ N))
    by_cases hn : TopologicalSpace.denseSeq ℂ n ∈ Metric.ball Complex.I (1 / 2)
    · simp only [hn, true_implies]; exact h
    · simp only [hn, false_implies]; exact MeasurableSet.univ

theorem ball_H : Metric.closedBall Complex.I (1 / 2) ⊆ H := by
  intro z hz
  rw [Metric.mem_closedBall, Complex.dist_eq] at hz
  have h1 := (abs_le.1 ((Complex.abs_im_le_norm (z - Complex.I)).trans hz)).1
  rw [Complex.sub_im, Complex.I_im] at h1
  show 0 < z.im
  linarith

theorem continuous_dr (K : ℝ) (b : C(ℝ≥0, ℝ)) : Continuous (dr K b) :=
  NonSwallow.continuous_drive_ns (B := fun t (b : C(ℝ≥0, ℝ)) => b t) (fun b => b.continuous) K b

/-- A good path fills the whole disk. -/
theorem Gd_fill {K : ℝ} {N M : ℕ} {b : C(ℝ≥0, ℝ)} (hb : b ∈ Gd K N M) : Metric.closedBall Complex.I (1 / 2) ⊆ fwdHull (dr K b) N := by
  intro z hz
  by_contra hn
  have ho := FwdHolo.isOpen_compl_fwdHull (continuous_dr K b) (N.cast_nonneg : (0 : ℝ) ≤ N)
  have hcl : z ∈ closure (Metric.ball Complex.I (1 / 2)) := by rwa [closure_ball _ (by norm_num)]
  have hne := mem_closure_iff.1 hcl _ ho ⟨ball_H hz, hn⟩
  obtain ⟨w, hw, n, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).inter_open_nonempty _ (ho.inter Metric.isOpen_ball) hne
  exact hw.1.2 (mem_iInter.1 hb.2 n hw.2)

/-- A measurable set of continuous paths is the trace of a measurable set of paths. -/
theorem lift_meas {A : Set C(ℝ≥0, ℝ)} (hA : MeasurableSet A) :
    ∃ C : Set (ℝ≥0 → ℝ), MeasurableSet C ∧ (fun f : C(ℝ≥0, ℝ) => ⇑f) ⁻¹' C = A := by
  have hle : (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) ≤
      MeasurableSpace.comap (fun f : C(ℝ≥0, ℝ) => ⇑f) MeasurableSpace.pi := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    exact le_rfl
  exact hle A hA

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The path of a sample. -/
def pth (hc : ∀ ω, Continuous (B · ω)) (ω : Ω) : C(ℝ≥0, ℝ) := ⟨fun t => B t ω, hc ω⟩

/-- **Some event `Gd` is positive** if the hulls fill the disk. -/
theorem exists_pos [IsProbabilityMeasure P] (K : ℝ) (hc : ∀ ω, Continuous (B · ω))
    (H : ∀ᵐ ω ∂P, ∃ N : ℕ, Metric.closedBall Complex.I (1 / 2) ⊆ fwdHull (sDrive (√K) B ω) N) :
    ∃ N M : ℕ, P {ω | pth hc ω ∈ Gd K N M} ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ᵐ ω ∂P, ∀ N M : ℕ, pth hc ω ∉ Gd K N M :=
    ae_all_iff.2 fun N => ae_all_iff.2 fun M => measure_eq_zero_iff_ae_notMem.1 (hcon N M)
  obtain ⟨ω, ⟨N, hN⟩, hω⟩ := (H.and h1).exists
  have hcω : Continuous fun r : ℝ≥0 => √K * B r ω := continuous_const.mul (hc ω)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := (N : ℝ≥0) + 1)).exists_bound_of_continuousOn hcω.continuousOn
  obtain ⟨M', hM'⟩ := exists_nat_ge M
  refine hω N M' ⟨fun r hr => ?_, mem_iInter.2 fun n hn => hN (Metric.ball_subset_closedBall hn)⟩
  exact (hM r ⟨zero_le, by exact_mod_cast hr⟩).trans hM'

/-- **The lower bound.** -/
theorem main_prob {K : ℝ} (hK : 4 < K) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (B · ω))
    (h0 : ∀ ω, B 0 ω = 0) (H : ∀ᵐ ω ∂P, ∃ N : ℕ, Metric.closedBall Complex.I (1 / 2) ⊆ fwdHull (sDrive (√K) B ω) N) :
    ∃ c c₂ : ℝ, 0 < c₂ ∧ ∀ x ∈ Ioo (0 : ℝ) (1 / 4), ∃ G : Set Ω, MeasurableSet G ∧ c₂ * x ^ (K / 2 - 2) ≤ P.real G ∧
      ∀ ω ∈ G, ∃ s : ℝ≥0, Sk22.alive (sDrive (√K) B ω) s x ∧ ∃ z ∈ ctr c, Metric.closedBall z (rad c) ⊆ fwdHull (sDrive (√K) B ω) s := by
  have hpre := hB.toIsPreBrownianReal
  have hP : IsProbabilityMeasure P := hpre.isGaussianProcess.isProbabilityMeasure
  obtain ⟨N, M, hNM⟩ := exists_pos K hc H
  obtain ⟨C, hC, hCG⟩ := lift_meas (measurableSet_Gd K N M)
  obtain ⟨ε, a, hε, ha, hlow⟩ := Pf.S22_G2.two_gaps_lower hK
  set q := K / 2 - 2 with hq
  set p : ℝ := P.real ((fun ω t => B t ω) ⁻¹' C) with hp
  have hset : (fun ω t => B t ω) ⁻¹' C = {ω | pth hc ω ∈ Gd K N M} := by rw [← hCG]; rfl
  have hp0 : 0 < p := by
    rw [hp, hset]
    exact ENNReal.toReal_pos hNM (measure_ne_top _ _)
  set c : ℝ := (M + 1) / ε + 1 with hcdef
  have hM0 : (0 : ℝ) ≤ M := M.cast_nonneg
  have hc1 : 1 ≤ c := by have : 0 ≤ (M + 1) / ε := by positivity
                         linarith
  have hc0 : 0 < c := by linarith
  have hML : (M : ℝ) < ε * c := by
    have : ε * c = M + 1 + ε := by rw [hcdef]; field_simp
    linarith
  refine ⟨c, a * (2 / c) ^ q / 2 * p, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := hx.1
  have hxc : 2 * x < c := by linarith [hx.2]
  have h1 : a * (2 * x / c) ^ q ≤ P.real (Ev B (√K) x c (ε * c)) := hlow hB hm hc x c hx0 hxc
  have h1' : 0 < a * (2 * x / c) ^ q := by positivity
  obtain ⟨δ, hS, hδ⟩ := exists_level hc hm h0 hx0 hxc h1' h1
  obtain ⟨hT, hF⟩ := stopping (c := c) (L := ε * c) hS (√K)
  set τ := stopTime B (√K) x δ c with hτ
  set A : Set Ω := {ω | stopped B (√K) x δ c ω ∈ F c (ε * c)} with hA
  have hind := fun t => indep_shift_of_le_past hpre (NonSwallow.bmFilt_le_past hm) t
  have hτm : Measurable τ := measurable_of_isStoppingTime hT
  have hsm : Measurable (smPath B τ) := measurable_smPath hc hm hτm
  have hAm : MeasurableSet A := (hS.measurable_stopped (√K)) (measurableSet_F c (ε * c))
  have hres := congrArg (fun μ : Measure (ℝ≥0 → ℝ) => μ C) (map_restrict_smPath_eq hpre hc hm hind hT hF)
  simp only [Measure.map_apply hsm hC, Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_path hm) hC,
    Measure.restrict_apply (hsm hC)] at hres
  refine ⟨smPath B τ ⁻¹' C ∩ A, (hsm hC).inter hAm, ?_, ?_⟩
  · have e : P.real (smPath B τ ⁻¹' C ∩ A) = P.real A * p := by
      unfold Measure.real at hp ⊢
      rw [hres, ENNReal.toReal_mul, hp]
    rw [e]
    have e2 : a * (2 / c) ^ q / 2 * p * x ^ q = a * (2 * x / c) ^ q / 2 * p := by
      rw [show 2 * x / c = 2 / c * x by ring, Real.mul_rpow (by positivity) hx0.le]; ring
    rw [e2]
    exact mul_le_mul_of_nonneg_right hδ hp0.le
  · rintro ω ⟨hω1, hω2⟩
    obtain ⟨⟨t0, t1, t2⟩, e1, e2⟩ := gaps_at_stop hS (√K) ω
    set W := sDrive (√K) B ω with hW
    have hWc : Continuous W := continuous_sDrive hc _ ω
    have hW0 : W 0 = 0 := by simp [hW, sDrive, h0 ω]
    set T : ℝ := (τ ω : ℝ) with hTdef
    set b : C(ℝ≥0, ℝ) := ⟨smPath B τ ω, ((hc ω).comp (continuous_const.add continuous_id)).sub continuous_const⟩ with hb
    have hbG : b ∈ Gd K N M := by rw [← hCG]; exact hω1
    have hagree : ∀ r : ℝ, 0 ≤ r → dr K b r = shiftD W T r := by
      intro r hr
      have ek : (T + r).toNNReal = τ ω + r.toNNReal := by rw [Real.toNNReal_add t0 hr, hTdef, Real.toNNReal_coe]
      show √K * (B (τ ω + r.toNNReal) ω - B (τ ω) ω) = √K * B (T + r).toNNReal ω - √K * B T.toNNReal ω
      rw [ek, hTdef, Real.toNNReal_coe]; ring
    have hTc : T ≤ c ^ 2 := by
      have : τ ω ≤ (c ^ 2).toNNReal := hittingBtwn_le ω
      rw [← Real.coe_toNNReal (c ^ 2) (sq_nonneg c)]
      exact_mod_cast this
    have hsh : Continuous (shiftD W T) := (hWc.comp (continuous_const.add continuous_id)).sub continuous_const
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    have key := fills (L := ε * c) (M := M) (N := N) hWc hW0 hx0 t0 hTc hN hML (by positivity) t1 t2
      (by rw [e1]; exact hω2.2.1) (by rw [e2]; exact neg_le_neg hω2.2.2) (by rw [e1, e2, sub_neg_eq_add]; exact hω2.1)
      (fun r hr => by
        rw [← hagree r hr.1]
        exact hbG.1 r.toNNReal (by rw [Real.coe_toNNReal _ hr.1]; exact hr.2))
      (by
        rw [← CharFunRhs.fwdHull_eq_of_eqOn (continuous_dr K b) hsh hN fun r hr => hagree r hr.1]
        exact Gd_fill hbG)
    exact ⟨τ ω + N, by push_cast; exact key.1, by push_cast; exact key.2⟩

end MoT.S22G7B
