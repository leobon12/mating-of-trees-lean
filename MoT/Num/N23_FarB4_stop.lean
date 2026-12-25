import MoT.Num.N23_FarB4_flow
import QuantumZipper.Proofs.Thm18.LWFarDefs
import QuantumZipper.Proofs.Thm11.AddendumAreaBound
import QuantumZipper.Proofs.Thm11.AddendumLeftLimit2Path

/-! # Both conformal radii get small: stopping

The state of two points is stopped when one of them leaves `{Im > c, |·| < R}`. Until then it stays in a compact set, on which the
inequality `FlowStep` between two stopping times holds. Where both radii are small the function is large. Almost surely no point is
swallowed, so that for a fixed final time there is no stopping when `c` is small and `R` is large. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped NNReal ENNReal

namespace MoT.N23.FarB4

open QuantumZipper QuantumZipper.FrozenMart

/-! ### Two lemmas on measures and stopping times -/

/-- If almost every point of `E` lies in `G n` for all large `n`, then `P E` is at most a common bound of the `P (G n)`. -/
theorem measure_le_of_eventually {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G : ℕ → Set Ω} {E : Set Ω} {M : ℝ≥0∞}
    (h : ∀ᶠ n in atTop, P (G n) ≤ M) (hE : ∀ᵐ ω ∂P, ω ∈ E → ∀ᶠ n in atTop, ω ∈ G n) : P E ≤ M := by
  have h1 : P E ≤ P (⋃ N, ⋂ n ≥ N, G n) := by
    refine measure_mono_ae ?_
    filter_upwards [hE] with ω hω hωE
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hω hωE)
    exact mem_iUnion.2 ⟨N, mem_iInter₂.2 hN⟩
  have hm : Monotone fun N => ⋂ n ≥ N, G n := fun N N' hNN => fun ω hω =>
    mem_iInter₂.2 fun n hn => mem_iInter₂.1 hω n (hNN.trans hn)
  refine h1.trans ?_
  rw [hm.measure_iUnion]
  refine iSup_le fun N => ?_
  obtain ⟨n, hn, hnN⟩ := (h.and (eventually_ge_atTop N)).exists
  exact (measure_mono (iInter₂_subset n hnN)).trans hn

/-- The minimum of two stopping times, and an event of the past of the first. -/
theorem exists_min_stop {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {σ ρ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0))) (hρ : IsStoppingTime 𝓕 (fun ω => (ρ ω : WithTop ℝ≥0)))
    {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A) :
    ∃ h : IsStoppingTime 𝓕 (fun ω => ((min (σ ω) (ρ ω) : ℝ≥0) : WithTop ℝ≥0)),
      MeasurableSet[h.measurableSpace] (A ∩ {ω | σ ω ≤ ρ ω}) := by
  have h2 := hσ.measurableSet_inter_le hρ A hA
  have es : {ω | (σ ω : WithTop ℝ≥0) ≤ (ρ ω : WithTop ℝ≥0)} = {ω | σ ω ≤ ρ ω} := by
    ext ω; exact WithTop.coe_le_coe
  rw [es] at h2
  have key : ∀ τ' : Ω → WithTop ℝ≥0, τ' = (fun ω => min (σ ω : WithTop ℝ≥0) (ρ ω : WithTop ℝ≥0)) →
      ∃ h : IsStoppingTime 𝓕 τ', MeasurableSet[h.measurableSpace] (A ∩ {ω | σ ω ≤ ρ ω}) := by
    rintro _ rfl
    exact ⟨hσ.min hρ, h2⟩
  exact key _ (funext fun ω => WithTop.coe_min _ _)

/-! ### The exit time -/

section Exit

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {κ c R : ℝ} {T : ℝ≥0}

/-- Leaving `{Im > c, |·| < R}`. -/
def exitCl (c R : ℝ) : Set ℂ := {z | z.im ≤ c} ∪ {z | R ≤ ‖z‖}

theorem isClosed_exitCl (c R : ℝ) : IsClosed (exitCl c R) :=
  (isClosed_le Complex.continuous_im continuous_const).union (isClosed_le continuous_const continuous_norm)

/-- The first time at which the flow of `z` leaves `{Im > c, |·| < R}`, at most `T`. -/
def exitT (κ c R : ℝ) (T : ℝ≥0) (B : ℝ≥0 → Ω → ℝ) (z : ℂ) (ω : Ω) : ℝ≥0 := hittingBtwn (fzZ κ c B z) (exitCl c R) 0 T ω

theorem exitT_le_frozenTime (z : ℂ) (ω : Ω) : exitT κ c R T B z ω ≤ frozenTime κ c c T B z ω :=
  hittingBtwn_apply_anti (fzZ κ c B z) 0 T ω subset_union_left

theorem isStoppingTime_exitT {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (hBc : ∀ ω, Continuous (B · ω))
    (hBad : ∀ t, Measurable[𝓕 t] (B t)) (hc : 0 < c) (z : ℂ) :
    IsStoppingTime 𝓕 (fun ω => (exitT κ c R T B z ω : WithTop ℝ≥0)) := by
  have hZad : Adapted 𝓕 (fzZ κ c B z) := fun t =>
    measurable_fst.comp (Dynkin.measurable_of_integralEq 𝓕 hBad hBc (lipschitzWith_fzDrift hc)
      (norm_fzDrift_le hc) (fzU_eq hBc hc z) (fun ω => continuous_fzU hBc hc z ω) t)
  exact ItoLite.isStoppingTime_hittingBtwn_of_isClosed hZad (continuous_fzZ hBc hc z) (isClosed_exitCl c R) T

/-- Up to the exit time the point is alive, its flow is the tamed one, and its state is bounded. -/
theorem state_of_le_exitT (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0) (hc : 0 < c) {z : ℂ} (hcz : c ≤ z.im)
    (hzR : ‖z‖ ≤ R) (ω : Ω) {t : ℝ≥0} (ht : t ≤ exitT κ c R T B z ω) :
    (∀ r ∈ Icc (0 : ℝ) t, fwdMap (drive κ B ω) r z = tamedZ (drive κ B ω) c z r ∧ c ≤ (fwdMap (drive κ B ω) r z).im) ∧
      ‖fwdMap (drive κ B ω) t z‖ ≤ R ∧
      |FwdClock.fwdLogCR (drive κ B ω) t z| ≤ |Real.log z.im| + 4 / c ^ 2 * T := by
  have hW := continuous_drive_path (κ := κ) hBc ω
  have hW0 : drive κ B ω 0 = 0 := by simp [drive, hB0 ω]
  have hz : 0 < z.im := hc.trans_le hcz
  obtain ⟨hsol, hal⟩ := Thm11Add.alive_of_le_frozenTime (κ := κ) hBc hc le_rfl hcz ω (ht.trans (exitT_le_frozenTime z ω))
  have h0t : (0 : ℝ) ∈ Icc (0 : ℝ) t := ⟨le_rfl, t.coe_nonneg⟩
  have htt : (t : ℝ) ∈ Icc (0 : ℝ) t := ⟨t.coe_nonneg, le_rfl⟩
  obtain ⟨u, hu⟩ := hsol
  have hsolf := FwdClock.isForwardSol_fwdMap hW hz hu
  have hf0 : fwdMap (drive κ B ω) 0 z = z := by
    have h := (hsolf.2 0 h0t).2
    simpa [hW0] using h
  refine ⟨fun r hr => ⟨(hal r hr).1, (hal r hr).2.2⟩, ?_, ?_⟩
  · rw [(hal t htt).1]
    refine mem_of_forall_lt_of_isClosed (p := fun s => fzZ κ c B z s ω) (S := {x : ℂ | ‖x‖ ≤ R}) (continuous_fzZ hBc hc z ω)
      (isClosed_le continuous_norm continuous_const) ?_ fun s hs => ?_
    · show ‖tamedZ (drive κ B ω) c z ((0 : ℝ≥0) : ℝ)‖ ≤ R
      rw [NNReal.coe_zero, ← (hal 0 h0t).1, hf0]
      exact hzR
    · have h := notMem_of_lt_hittingBtwn (hs.trans_le ht) zero_le
      have h2 : ¬ R ≤ ‖fzZ κ c B z s ω‖ := fun h' =>
        h (Set.mem_union_right _ (show fzZ κ c B z s ω ∈ {x : ℂ | R ≤ ‖x‖} from h'))
      show ‖fzZ κ c B z s ω‖ ≤ R
      exact (not_le.1 h2).le
  · have hd : ∀ r ∈ Icc (0 : ℝ) t, HasDerivWithinAt (fun s => FwdClock.fwdLogCR (drive κ B ω) s z)
        (-4 * (fwdMap (drive κ B ω) r z).im ^ 2 / ‖fwdMap (drive κ B ω) r z‖ ^ 4) (Icc 0 t) r := fun r hr =>
      FwdClock.hasDerivWithinAt_fwdLogCR hW hz ⟨u, hu⟩ hr
    have hb : ∀ r ∈ Icc (0 : ℝ) t, ‖-4 * (fwdMap (drive κ B ω) r z).im ^ 2 / ‖fwdMap (drive κ B ω) r z‖ ^ 4‖ ≤ 4 / c ^ 2 := by
      intro r hr
      have h1 := (hal r hr).2.2
      set Z := fwdMap (drive κ B ω) r z
      have h2 : Z.im ≤ ‖Z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm Z)
      have hZ : 0 < ‖Z‖ := by linarith
      rw [norm_div, norm_mul, norm_neg, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : Z.im ^ 2 ≤ ‖Z‖ ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
      have h4 : c ^ 2 ≤ ‖Z‖ ^ 2 := pow_le_pow_left₀ hc.le (h1.trans h2) 2
      calc 4 * Z.im ^ 2 * c ^ 2 ≤ 4 * ‖Z‖ ^ 2 * ‖Z‖ ^ 2 := by gcongr
        _ = 4 * ‖Z‖ ^ 4 := by ring
    have h := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb h0t htt
    have e0 : FwdClock.fwdLogCR (drive κ B ω) 0 z = Real.log z.im := by
      rw [FwdClock.fwdLogCR, hf0]; simp [logDerivFwd]
    simp only [e0, sub_zero, Real.norm_eq_abs, NNReal.abs_eq] at h
    have h5 : 4 / c ^ 2 * (t : ℝ) ≤ 4 / c ^ 2 * T := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact_mod_cast ht.trans (hittingBtwn_le ω)
    have h6 := abs_sub_abs_le_abs_sub (FwdClock.fwdLogCR (drive κ B ω) t z) (Real.log z.im)
    linarith

/-- For small `c` and large `R` there is no exit before `T`, if the point is alive at `T`. -/
theorem eventually_exitT_eq (hBc : ∀ ω, Continuous (B · ω)) {z : ℂ} (hz : 0 < z.im) (ω : Ω)
    (hal : z ∉ fwdHull (drive κ B ω) T) : ∀ᶠ m : ℕ in atTop, exitT κ (1 / ((m : ℝ) + 1)) m T B z ω = T := by
  have hW := continuous_drive_path (κ := κ) hBc ω
  have hcont := FwdHolo.continuousOn_fwdMap_time hW T.coe_nonneg ⟨hz, hal⟩
  have hsol := exists_isForwardSol_of_not_mem_fwdHull T.coe_nonneg hz hal
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, T.coe_nonneg⟩
  obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne (Complex.continuous_im.comp_continuousOn hcont)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  obtain ⟨u, hu⟩ := hsol
  have hpos : 0 < (fwdMap (drive κ B ω) r₀ z).im := FwdClock.sol_im_pos hW hz (FwdClock.isForwardSol_fwdMap hW hz hu) hr₀
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hpos),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop M)] with m hm1 hm2
  have hc : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have hge : ∀ t ∈ Icc (0 : ℝ) T, 1 / ((m : ℝ) + 1) < (fwdMap (drive κ B ω) t z).im := fun t ht => hm1.trans_le (hmin ht)
  have heq := tamedZ_eq_fwdMap hW hc T.coe_nonneg hz ⟨u, hu⟩ fun t ht => (hge t ht).le
  refine le_antisymm (hittingBtwn_le ω) (not_lt.1 fun hlt => ?_)
  obtain ⟨j, hj, hjm⟩ := (hittingBtwn_lt_iff (u := fzZ κ (1 / ((m : ℝ) + 1)) B z) (s := exitCl (1 / ((m : ℝ) + 1)) m)
    (n := 0) (ω := ω) T le_rfl).1 hlt
  have hj' : (j : ℝ) ∈ Icc (0 : ℝ) T := ⟨j.coe_nonneg, by exact_mod_cast hj.2.le⟩
  have hjm' : fwdMap (drive κ B ω) j z ∈ exitCl (1 / ((m : ℝ) + 1)) m := by
    rw [← heq j hj']; exact hjm
  rcases hjm' with h | h
  · exact absurd h (not_le.2 (hge j hj'))
  · exact absurd (h.trans (hM j hj')) (not_le.2 hm2)

end Exit

/-! ### The compact set -/

/-- The states with both imaginary parts at least `c`, norms at most `L`, and the points at distance at least `d`. -/
def farK (c d L : ℝ) : Set E2 := {x | c ≤ x.1.1.im ∧ c ≤ x.2.1.im ∧ d ≤ ‖x.1.1 - x.2.1‖ ∧ ‖x‖ ≤ L}

theorem isCompact_farK (c d L : ℝ) : IsCompact (farK c d L) := by
  refine isCompact_of_isClosed_isBounded ?_ (isBounded_closedBall (x := (0 : E2)) (r := L) |>.subset fun x hx => by
    simpa using hx.2.2.2)
  have h1 : Continuous fun x : E2 => x.1.1.im := Complex.continuous_im.comp (continuous_fst.comp continuous_fst)
  have h2 : Continuous fun x : E2 => x.2.1.im := Complex.continuous_im.comp (continuous_fst.comp continuous_snd)
  have h3 : Continuous fun x : E2 => ‖x.1.1 - x.2.1‖ :=
    ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).norm
  exact (isClosed_le continuous_const h1).inter ((isClosed_le continuous_const h2).inter
    ((isClosed_le continuous_const h3).inter (isClosed_le continuous_norm continuous_const)))

theorem farK_subset {c d L : ℝ} (hc : 0 < c) (hd : 0 < d) : farK c d L ⊆ fzO2 := fun x hx =>
  ⟨hc.trans_le hx.1, hc.trans_le hx.2.1, fun e => by
    have := hx.2.2.1
    rw [e, sub_self, norm_zero] at this
    linarith⟩

/-! ### The bound -/

section Main

variable {κ η : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The Brownian motion is adapted to its filtration. -/
theorem adapted_of_setup {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hS : Thm18Asm.LWFar.SMSetup P B 𝓕) :
    ∀ t, Measurable[𝓕 t] (B t) := by
  intro t
  rw [hS.natural t]
  have h1 : Measurable[MeasurableSpace.comap (fun ω (r : Set.Iic t) => B r ω) MeasurableSpace.pi]
      (fun ω (r : Set.Iic t) => B r ω) := comap_measurable _
  exact (measurable_pi_apply (⟨t, Set.mem_Iic.2 le_rfl⟩ : Set.Iic t)).comp h1

/-- The bound of the state up to the exit times. -/
def farL (c R : ℝ) (T : ℝ≥0) (z w : ℂ) : ℝ := max R (|Real.log z.im| + |Real.log w.im| + 4 / c ^ 2 * T)

/-- Up to the exit times of both points the state lies in a compact set. -/
theorem state_mem_farK {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hS : Thm18Asm.LWFar.SMSetup P B 𝓕)
    {z w : ℂ} {c R : ℝ} (hc : 0 < c) (hcz : c ≤ z.im) (hcw : c ≤ w.im) (hzR : ‖z‖ ≤ R) (hwR : ‖w‖ ≤ R) {T : ℝ≥0} {ω : Ω}
    {t : ℝ≥0} (htz : t ≤ exitT κ c R T B z ω) (htw : t ≤ exitT κ c R T B w ω) :
    farState (drive κ B ω) z w t ∈ farK c (fzSep c T z w) (farL c R T z w) := by
  obtain ⟨z1, z2, z3⟩ := state_of_le_exitT hS.cont hS.zero hc hcz hzR ω htz
  obtain ⟨w1, w2, w3⟩ := state_of_le_exitT hS.cont hS.zero hc hcw hwR ω htw
  have htt : (t : ℝ) ∈ Icc (0 : ℝ) t := ⟨t.coe_nonneg, le_rfl⟩
  have htT : t ≤ T := htz.trans (hittingBtwn_le ω)
  refine ⟨(z1 t htt).2, (w1 t htt).2, ?_, ?_⟩
  · have hsep := norm_sub_tamedZ_ge (continuous_drive_path (κ := κ) hS.cont ω) hc t.coe_nonneg
      (fun s hs => (z1 s hs).1 ▸ (z1 s hs).2) (fun s hs => (w1 s hs).1 ▸ (w1 s hs).2)
    show fzSep c T z w ≤ ‖fwdMap (drive κ B ω) t z - fwdMap (drive κ B ω) t w‖
    rw [(z1 t htt).1, (w1 t htt).1]
    refine le_trans ?_ hsep
    unfold fzSep
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have : 2 / c ^ 2 * (t : ℝ) ≤ 2 / c ^ 2 * T :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast htT) (by positivity)
    linarith
  · have hr : |Real.log z.im| + |Real.log w.im| + 4 / c ^ 2 * T ≤ farL c R T z w := le_max_right _ _
    have hRL : R ≤ farL c R T z w := le_max_left _ _
    have := abs_nonneg (Real.log z.im)
    have := abs_nonneg (Real.log w.im)
    simp only [farState, Prod.norm_def, Real.norm_eq_abs]
    refine max_le (max_le (z2.trans hRL) (by linarith)) (max_le (w2.trans hRL) (by linarith))

/-- The inequality between two stopping times for the function `F` of the state of `z`, `w`. -/
def FlowStep (κ : ℝ) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (F : E2 → ℝ) (z w : ℂ) : Prop :=
  ∀ K : Set E2, IsCompact K → K ⊆ fzO2 → ∀ (σ τ : Ω → ℝ≥0) (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0))),
    IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0)) → ∀ T : ℝ≥0, (∀ ω, σ ω ≤ τ ω) → (∀ ω, τ ω ≤ T) →
    ∀ A : Set Ω, MeasurableSet[hσ.measurableSpace] A →
    (∀ ω ∈ A, ∀ t : ℝ≥0, σ ω ≤ t → t ≤ τ ω → farState (drive κ B ω) z w t ∈ K) →
    IntegrableOn (fun ω => F (farState (drive κ B ω) z w (σ ω))) A P ∧
      IntegrableOn (fun ω => F (farState (drive κ B ω) z w (τ ω))) A P ∧
      ∫ ω in A, F (farState (drive κ B ω) z w (τ ω)) ∂P ≤ ∫ ω in A, F (farState (drive κ B ω) z w (σ ω)) ∂P

/-- Where both radii are small, `F` is large. -/
theorem le_farF (h : FarRange κ η) (hone : ∀ z w : ℂ, 0 < z.im → 0 < w.im → 1 ≤ farH κ η z w) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x : E2} (h1 : 0 < x.1.1.im) (h2 : 0 < x.2.1.im) (hxa : Real.exp x.1.2 ≤ a) (hxb : Real.exp x.2.2 ≤ b) :
    (a * b) ^ (-(1 - κ / 8 - η)) ≤ farF κ η x := by
  have hl1 : x.1.2 ≤ Real.log a := (Real.le_log_iff_exp_le ha).2 hxa
  have hl2 : x.2.2 ≤ Real.log b := (Real.le_log_iff_exp_le hb).2 hxb
  have he : 0 < 1 - κ / 8 - η := by linarith [h.2.2.2.1]
  rw [Real.rpow_def_of_pos (mul_pos ha hb), Real.log_mul ha.ne' hb.ne', farF]
  refine le_trans (Real.exp_le_exp.2 ?_) (le_mul_of_one_le_right (Real.exp_pos _).le (hone _ _ h1 h2))
  nlinarith

theorem farF_nonneg (hone : ∀ z w : ℂ, 0 < z.im → 0 < w.im → 1 ≤ farH κ η z w) {x : E2} (h1 : 0 < x.1.1.im)
    (h2 : 0 < x.2.1.im) : 0 ≤ farF κ η x :=
  mul_nonneg (Real.exp_pos _).le (zero_le_one.trans (hone _ _ h1 h2))

/-- **The bound at a fixed final time `T`**, on the event that neither point leaves `{Im > c, |·| < R}` before `T`. -/
theorem far_fixed (h : FarRange κ η) {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hS : Thm18Asm.LWFar.SMSetup P B 𝓕) {z w : ℂ} (hzw : z ≠ w)
    (hone : ∀ z w : ℂ, 0 < z.im → 0 < w.im → 1 ≤ farH κ η z w) (hflow : FlowStep κ P B 𝓕 (farF κ η) z w)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0)))
    {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {c R : ℝ} (hc : 0 < c) (hcz : c ≤ z.im) (hcw : c ≤ w.im) (hzR : ‖z‖ ≤ R) (hwR : ‖w‖ ≤ R) (T : ℝ≥0) :
    P (A ∩ {ω | σ ω ≤ T ∧ exitT κ c R T B z ω = T ∧ exitT κ c R T B w ω = T ∧
        Real.exp (FwdClock.fwdLogCR (drive κ B ω) T z) ≤ a ∧ Real.exp (FwdClock.fwdLogCR (drive κ B ω) T w) ≤ b}) ≤
      ENNReal.ofReal ((a * b) ^ (1 - κ / 8 - η)) *
        ∫⁻ ω in A, ENNReal.ofReal (farF κ η (farState (drive κ B ω) z w (σ ω))) ∂P := by
  have hBad := adapted_of_setup hS
  set ρ : Ω → ℝ≥0 := fun ω => min (exitT κ c R T B z ω) (exitT κ c R T B w ω) with hρdef
  have hz' := isStoppingTime_exitT (P := P) (κ := κ) (R := R) (T := T) hS.cont hBad hc z
  have hw' := isStoppingTime_exitT (P := P) (κ := κ) (R := R) (T := T) hS.cont hBad hc w
  obtain ⟨hρ, -⟩ := exists_min_stop hz' hw' (A := ∅) (@MeasurableSet.empty _ hz'.measurableSpace)
  obtain ⟨hσρ, hA'⟩ := exists_min_stop hσ hρ hA
  set A' : Set Ω := A ∩ {ω | σ ω ≤ ρ ω} with hA'def
  have hA'm : MeasurableSet A' := hσρ.measurableSpace_le _ hA'
  have hd : 0 < fzSep c T z w := mul_pos (norm_pos_iff.2 (sub_ne_zero.2 hzw)) (Real.exp_pos _)
  -- the state stays in the compact set up to `ρ`
  have hK : ∀ (ω : Ω) (t : ℝ≥0), t ≤ ρ ω → farState (drive κ B ω) z w t ∈ farK c (fzSep c T z w) (farL c R T z w) :=
    fun ω t ht => state_mem_farK hS hc hcz hcw hzR hwR (ht.trans (min_le_left _ _)) (ht.trans (min_le_right _ _))
  obtain ⟨i1, i2, i3⟩ := hflow _ (isCompact_farK c (fzSep c T z w) (farL c R T z w)) (farK_subset hc hd) _ ρ hσρ hρ T
    (fun ω => min_le_right _ _) (fun ω => (min_le_left _ _).trans (hittingBtwn_le ω)) A' hA' (fun ω _ t _ ht => hK ω t ht)
  have hnn : ∀ (ω : Ω) (t : ℝ≥0), t ≤ ρ ω → 0 ≤ farF κ η (farState (drive κ B ω) z w t) := fun ω t ht =>
    farF_nonneg hone (hc.trans_le (hK ω t ht).1) (hc.trans_le (hK ω t ht).2.1)
  -- the integral at `ρ` is at most the integral at `σ`
  have hI : ∫⁻ ω in A', ENNReal.ofReal (farF κ η (farState (drive κ B ω) z w (ρ ω))) ∂P ≤
      ∫⁻ ω in A, ENNReal.ofReal (farF κ η (farState (drive κ B ω) z w (σ ω))) ∂P := by
    rw [← ofReal_integral_eq_lintegral_ofReal i2 (Eventually.of_forall fun ω => hnn ω _ le_rfl)]
    refine (ENNReal.ofReal_le_ofReal i3).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal i1 (Eventually.of_forall fun ω => hnn ω _ (min_le_right _ _))]
    refine le_trans (le_of_eq (setLIntegral_congr_fun hA'm fun ω hω => ?_)) (lintegral_mono_set inter_subset_left)
    show ENNReal.ofReal (farF κ η (farState (drive κ B ω) z w ((min (σ ω) (ρ ω) : ℝ≥0) : ℝ))) = _
    rw [min_eq_left hω.2]
  -- Markov's inequality
  have hM := mul_meas_ge_le_lintegral₀ i2.aemeasurable.ennreal_ofReal (ENNReal.ofReal ((a * b) ^ (-(1 - κ / 8 - η))))
  set G : Set Ω := A ∩ {ω | σ ω ≤ T ∧ exitT κ c R T B z ω = T ∧ exitT κ c R T B w ω = T ∧
        Real.exp (FwdClock.fwdLogCR (drive κ B ω) T z) ≤ a ∧ Real.exp (FwdClock.fwdLogCR (drive κ B ω) T w) ≤ b} with hG
  have hGle : P G ≤ (P.restrict A') {ω | ENNReal.ofReal ((a * b) ^ (-(1 - κ / 8 - η))) ≤
      ENNReal.ofReal (farF κ η (farState (drive κ B ω) z w (ρ ω)))} := by
    refine le_trans (measure_mono ?_) (Measure.le_restrict_apply _ _)
    rintro ω ⟨hωA, h1, h2, h3, h4, h5⟩
    have hρT : ρ ω = T := by simp only [hρdef, h2, h3, min_self]
    refine ⟨?_, hωA, ?_⟩
    · have hm := hK ω (ρ ω) le_rfl
      show ENNReal.ofReal _ ≤ ENNReal.ofReal _
      rw [hρT] at hm ⊢
      exact ENNReal.ofReal_le_ofReal (le_farF h hone ha hb (hc.trans_le hm.1) (hc.trans_le hm.2.1) h4 h5)
    · show σ ω ≤ ρ ω
      rw [hρT]; exact h1
  have hab : 0 < a * b := mul_pos ha hb
  have h1 : ENNReal.ofReal ((a * b) ^ (1 - κ / 8 - η)) * ENNReal.ofReal ((a * b) ^ (-(1 - κ / 8 - η))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hab.le _), ← Real.rpow_add hab, add_neg_cancel, Real.rpow_zero,
      ENNReal.ofReal_one]
  calc P G = ENNReal.ofReal ((a * b) ^ (1 - κ / 8 - η)) * (ENNReal.ofReal ((a * b) ^ (-(1 - κ / 8 - η))) * P G) := by
        rw [← mul_assoc, h1, one_mul]
    _ ≤ _ := by
        gcongr
        exact (mul_le_mul_right hGle _).trans (hM.trans hI)

/-- **Both conformal radii get small after `σ`**, from the inequality between two stopping times and `1 ≤ h`. -/
theorem far_logCR_of (h : FarRange κ η) {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hS : Thm18Asm.LWFar.SMSetup P B 𝓕) {z w : ℂ} (hz : 0 < z.im)
    (hw : 0 < w.im) (hzw : z ≠ w) (hone : ∀ z w : ℂ, 0 < z.im → 0 < w.im → 1 ≤ farH κ η z w)
    (hflow : FlowStep κ P B 𝓕 (farF κ η) z w) {σ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0)))
    {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    P (A ∩ {ω | ∃ t : ℝ, σ ω ≤ t ∧ z ∉ fwdHull (drive κ B ω) t ∧ w ∉ fwdHull (drive κ B ω) t ∧
        Real.exp (FwdClock.fwdLogCR (drive κ B ω) t z) ≤ a ∧ Real.exp (FwdClock.fwdLogCR (drive κ B ω) t w) ≤ b}) ≤
      ENNReal.ofReal ((a * b) ^ (1 - κ / 8 - η)) *
        ∫⁻ ω in A, ENNReal.ofReal (farF κ η (farState (drive κ B ω) z w (σ ω))) ∂P := by
  have hκ : κ ∈ Ioo (0 : ℝ) 4 := ⟨h.1, h.2.1⟩
  have hcm : ∀ y : ℝ, 0 < y → ∀ᶠ m : ℕ in atTop, 1 / ((m : ℝ) + 1) ≤ y := fun y hy =>
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hy)).mono fun m hm => hm.le
  have hRm : ∀ y : ℝ, ∀ᶠ m : ℕ in atTop, y ≤ (m : ℝ) := fun y =>
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop y)
  refine measure_le_of_eventually (G := fun n : ℕ => A ∩ {ω | σ ω ≤ (n : ℝ≥0) ∧ z ∉ fwdHull (drive κ B ω) ((n : ℝ≥0) : ℝ) ∧
    w ∉ fwdHull (drive κ B ω) ((n : ℝ≥0) : ℝ) ∧ Real.exp (FwdClock.fwdLogCR (drive κ B ω) ((n : ℝ≥0) : ℝ) z) ≤ a ∧
    Real.exp (FwdClock.fwdLogCR (drive κ B ω) ((n : ℝ≥0) : ℝ) w) ≤ b}) (Eventually.of_forall fun n => ?_) ?_
  · refine measure_le_of_eventually (G := fun m : ℕ => A ∩ {ω | σ ω ≤ (n : ℝ≥0) ∧
      exitT κ (1 / ((m : ℝ) + 1)) m (n : ℝ≥0) B z ω = (n : ℝ≥0) ∧ exitT κ (1 / ((m : ℝ) + 1)) m (n : ℝ≥0) B w ω = (n : ℝ≥0) ∧
      Real.exp (FwdClock.fwdLogCR (drive κ B ω) ((n : ℝ≥0) : ℝ) z) ≤ a ∧
      Real.exp (FwdClock.fwdLogCR (drive κ B ω) ((n : ℝ≥0) : ℝ) w) ≤ b}) ?_ ?_
    · filter_upwards [hcm _ hz, hcm _ hw, hRm ‖z‖, hRm ‖w‖] with m h1 h2 h3 h4
      exact far_fixed h hS hzw hone hflow hσ hA ha hb (by positivity) h1 h2 h3 h4 (n : ℝ≥0)
    · refine Eventually.of_forall ?_
      rintro ω ⟨hωA, h1, h2, h3, h4, h5⟩
      filter_upwards [eventually_exitT_eq hS.cont hz ω h2, eventually_exitT_eq hS.cont hw ω h3] with m e1 e2
      exact ⟨hωA, h1, e1, e2, h4, h5⟩
  · filter_upwards [ae_notMem hκ hS.brownian hz, ae_notMem hκ hS.brownian hw] with ω hnz hnw
    rintro ⟨hωA, t, h1, -, -, h4, h5⟩
    have hW := continuous_drive_path (κ := κ) hS.cont ω
    have ht0 : 0 ≤ t := (σ ω).coe_nonneg.trans h1
    have hmon : ∀ (q : ℂ) (s : ℝ), 0 < q.im → (∀ t : ℝ, q ∉ fwdHull (drive κ B ω) t) → t ≤ s →
        FwdClock.fwdLogCR (drive κ B ω) s q ≤ FwdClock.fwdLogCR (drive κ B ω) t q := fun q s hq hnq hts =>
      Thm11Area.antitoneOn_fwdLogCR hW hq (exists_isForwardSol_of_not_mem_fwdHull (ht0.trans hts) hq (hnq s))
        ⟨ht0, hts⟩ ⟨ht0.trans hts, le_rfl⟩ hts
    filter_upwards [hRm t] with n hn
    have hn' : t ≤ ((n : ℝ≥0) : ℝ) := by rw [NNReal.coe_natCast]; exact hn
    exact ⟨hωA, NNReal.coe_le_coe.1 (h1.trans hn'), hnz _, hnw _, (Real.exp_le_exp.2 (hmon z _ hz hnz hn')).trans h4,
      (Real.exp_le_exp.2 (hmon w _ hw hnw hn')).trans h5⟩

end Main

end MoT.N23.FarB4
