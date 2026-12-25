import MoT.Num.N30_LatticeSum

/-!
# The clock at time one has a finite mean

`mean_finite`: `E m[0,1] < ∞`. The number of disks of area above `ε` is bounded by the sum over the balls (`count_Xs`), whose mean is at most `M ε^{-q}`; Fatou's lemma
gives the clock.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.N30

open MoT.S29N0 MoT.S03A5

variable {γ CA : ℝ} {ρ : ℂ → ℝ}

/-- Disks of large area are counted by the sum over the lattice points. -/
theorem count_Xs {h : HField} {v : HalfPath} (hv : v ∈ Dr) (H : Good γ (h, crv v)) (hf : ∀ ε : ℝ, 0 < ε → (bigDisks γ (h, crv v) 1 ε).Finite)
    {c₁ : ℝ} (hc1 : c₁ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ((bigDisks γ (h, crv v) 1 ε).ncard : ℝ≥0∞) ≤ Xs γ c₁ (-Real.log ε) (h, v) := by
  have hdr : Zip.Drives (Zip.capOf (crv v)) (crv v) := H.drv
  have he : (Zip.capOf (crv v)).η = (ofW v).η := (hdr.unique (drives_crv hv) 0).1
  have hl : ex (-Real.log ε) * ENNReal.ofReal ε = 1 := by
    unfold ex
    rw [Real.exp_neg, Real.exp_log hε, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hε.ne', ENNReal.ofReal_one]
  have key := count_le (fun i : ℤ × ℤ × ℤ => Metric.ball (pt i) (rn i.1)) (fun i => ⟨pt i, Metric.mem_ball_self (rn_pos i.1)⟩) {i | v ∈ Ev c₁ i}
    (hf ε hε) (D := bigDisks γ (h, crv v) 1 ε) (by
      rintro _ ⟨⟨z, -, rfl⟩, -⟩ _ ⟨⟨w, -, rfl⟩, -⟩ hne
      exact (InteractingSLE.connectedComponentIn_eq_or_disjoint z w).resolve_left hne) (qArea γ h) (l := ex (-Real.log ε))
    (fun U hU => by rw [← hl]; exact mul_le_mul' le_rfl hU.2.2.le)
    (fun U hU w hw => by
      obtain ⟨i, h1, h2, h3, ⟨s, hs, h4⟩, h5⟩ := whitney hdr hU.1 (H.cls U hU.1).2 hU.2.1 hw
      have hr := rn_pos i.1
      refine ⟨i, ⟨h3, ?_⟩, h1, h2⟩
      rw [he] at h4 h5
      by_cases h6 : c₁ * (pt i).im < 200 * rn i.1
      · refine Or.inl ⟨h6, s, hs, ?_⟩
        have h7 : 0 < ‖pt i‖ := lt_of_lt_of_le (by linarith) ((le_abs_self _).trans (Complex.abs_im_le_norm (pt i)))
        linarith
      · have h6 := not_lt.1 h6
        refine Or.inr ⟨h6, h5.resolve_left fun h8 => ?_⟩
        nlinarith)
  refine key.trans (le_of_eq (tsum_congr fun i => ?_))
  by_cases hi : v ∈ Ev c₁ i
  · rw [indicator_of_mem hi, indicator_of_mem (show i ∈ {i | v ∈ Ev c₁ i} from hi)]
  · rw [indicator_of_notMem hi, indicator_of_notMem (show i ∉ {i | v ∈ Ev c₁ i} from hi)]

/-- The scales of the limit. -/
def ep (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

theorem ep_pos (j : ℕ) : 0 < ep j := by unfold ep; positivity

theorem ep_tau (j : ℕ) : 0 ≤ -Real.log (ep j) := by
  have : ep j ≤ 1 := by unfold ep; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  linarith [Real.log_nonpos (ep_pos j).le this]

/-- The majorant at the scale `j`. -/
def Mj (γ CA c₁ : ℝ) (j : ℕ) (q : HField × HalfPath) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (2 * CA)) * (ex (-(qN γ * -Real.log (ep j))) * Xs γ c₁ (-Real.log (ep j)) q)

theorem clock_le (hCA : 0 < CA) {h : HField} {v : HalfPath} (hv : v ∈ Dr) (H : Good γ (h, crv v))
    (hm : IsAreaClock γ CA (h, crv v) (areaClock γ CA (h, crv v))) {c₁ : ℝ} (hc1 : c₁ ≤ 1) :
    areaClock γ CA (h, crv v) (Iic 1) ≤ liminf (fun j => Mj γ CA c₁ j (h, v)) atTop := by
  have h1 : Tendsto (fun ε => areaCountApp γ CA (h, crv v) 1 ε) (𝓝[>] 0) (𝓝 (areaClock γ CA (h, crv v) (Iic 1)).toReal) :=
    (tendstoLocallyUniformlyOn_univ.2 hm.lim).tendsto_at (mem_univ 1)
  have h2 : Tendsto ep atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall ep_pos⟩
  have h3 := (ENNReal.continuous_ofReal.tendsto _).comp (h1.comp h2)
  rw [ENNReal.ofReal_toReal (hm.fin 1).ne] at h3
  rw [← h3.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun j => ?_)
  have hj := ep_pos j
  have e1 : ep j ^ qN γ = Real.exp (-(qN γ * -Real.log (ep j))) := by
    rw [Real.rpow_def_of_pos hj]; congr 1; ring
  have e2 : areaCountApp γ CA (h, crv v) 1 (ep j) =
      1 / (2 * CA) * (Real.exp (-(qN γ * -Real.log (ep j))) * ((bigDisks γ (h, crv v) 1 (ep j)).ncard : ℝ)) := by
    unfold areaCountApp; rw [e1]; ring
  show ENNReal.ofReal (areaCountApp γ CA (h, crv v) 1 (ep j)) ≤ _
  rw [e2, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_natCast]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (count_Xs hv H (hm.cnt 1) hc1 hj))

theorem meas_Mj (γ CA c₁ : ℝ) (j : ℕ) : Measurable (Mj γ CA c₁ j) := ((meas_Xs γ c₁ _).const_mul _).const_mul _

/-- **The clock at time one has a finite mean.** -/
theorem mean_finite {γ : ℝ} (hγ : Zip.Range γ) {ρ : ℂ → ℝ} (hρ : IsSigma ρ) {CA : ℝ} (hCA : 0 < CA) :
    ∫⁻ x, areaClock γ CA x (Iic 1) ∂pairLaw γ ρ < ⊤ := by
  obtain ⟨c₁, M, -, hc1, hM, HM⟩ := mean_Xs hγ hρ
  have hK := (ctr_eq hγ).1
  have pH := lawH_prob γ ρ
  have eK : adjLaw (Zip.ctr γ) 0 0 = (PK (Zip.ctr γ)).map crv := by
    rw [PK_eq, Measure.map_map measurable_crv (measurable_scl _)]; exact (chord_law hK).2
  have hmap : Measurable (Prod.map (id : HField → HField) crv) := measurable_id.prodMap measurable_crv
  have e : pairLaw γ ρ = ((lawH γ ρ).prod (PK (Zip.ctr γ))).map (Prod.map id crv) := by
    unfold pairLaw
    rw [← Measure.map_prod_map _ _ measurable_id measurable_crv, Measure.map_id, eK]
  have h1 := N30.ae_nice hγ hρ hCA
  rw [e] at h1 ⊢
  have h2 : ∀ᵐ q ∂(lawH γ ρ).prod (PK (Zip.ctr γ)), areaClock γ CA (Prod.map id crv q) (Iic 1) ≤ liminf (fun j => Mj γ CA c₁ j q) atTop := by
    filter_upwards [ae_of_ae_map hmap.aemeasurable h1, Measure.quasiMeasurePreserving_snd.ae (ae_Dr hK)] with q a2 a3
    exact clock_le hCA a3 a2.1 (a2.isArea hCA) hc1
  calc ∫⁻ x, areaClock γ CA x (Iic 1) ∂((lawH γ ρ).prod (PK (Zip.ctr γ))).map (Prod.map id crv)
      ≤ ∫⁻ q, areaClock γ CA (Prod.map id crv q) (Iic 1) ∂(lawH γ ρ).prod (PK (Zip.ctr γ)) := lintegral_map_le _ hmap.aemeasurable
    _ ≤ ∫⁻ q, liminf (fun j => Mj γ CA c₁ j q) atTop ∂(lawH γ ρ).prod (PK (Zip.ctr γ)) := lintegral_mono_ae h2
    _ ≤ liminf (fun j => ∫⁻ q, Mj γ CA c₁ j q ∂(lawH γ ρ).prod (PK (Zip.ctr γ))) atTop := lintegral_liminf_le fun j => meas_Mj γ CA c₁ j
    _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal (1 / (2 * CA)) * M) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun j => ?_)
        unfold Mj
        rw [lintegral_const_mul _ ((meas_Xs γ c₁ _).const_mul _), lintegral_const_mul _ (meas_Xs γ c₁ _)]
        refine mul_le_mul' le_rfl ((mul_le_mul' le_rfl (HM _ (ep_tau j))).trans_eq ?_)
        rw [← mul_assoc, ← ex_add, neg_add_cancel, ex_zero, one_mul]
    _ = ENNReal.ofReal (1 / (2 * CA)) * M := liminf_const _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM.lt_top

end MoT.N30
