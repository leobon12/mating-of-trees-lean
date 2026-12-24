import MoT.Anc5Def

/-!
# Tests of the words and statements of Sections 4 and 5

Paths are continuous (so `toR` is not the default), values at zero, the exponents lie in the ranges asked, the mass of `{H ≥ r}`, simple cases of
half-neighbourhoods, Jordan domains, records.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

variable {γ : ℝ}

/-! ## Paths -/

theorem condPos_zero (v d : ℝ) (b : Fin 3 → HalfPath) (hb : ∀ i, b i 0 = 0) : condPos v d b 0 = 0 := by
  simp [condPos, hb]

theorem glue {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : f 0 = g 0) :
    Continuous fun x : ℝ => if 0 ≤ x then f x else g x :=
  Continuous.if_le hf hg continuous_const continuous_id fun x hx => by
    have : x = 0 := hx.symm
    rw [this, h]

theorem cont_cond (v d : ℝ) (b : Fin 3 → HalfPath) : Continuous fun x : ℝ => condPos v d b (-x).toNNReal :=
  (continuous_condPos v d b).comp (continuous_real_toNNReal.comp continuous_neg)

theorem cont_path (b : HalfPath) : Continuous fun x : ℝ => b x.toNNReal := b.continuous.comp continuous_real_toNNReal

/-- For paths starting at zero (almost all) the radial paths are continuous, so `toR` is the path itself. -/
theorem continuous_paths (v d r : ℝ) (b : TwoSided) (h1 : b.1 0 = 0) (h2 : ∀ i, b.2.1 i 0 = 0) :
    Continuous (firstHit v d b) ∧ Continuous (lastZero v d b) ∧ Continuous (firstDown v d r b) := by
  have c1 : condPos v d b.2.1 0 = 0 := condPos_zero v d _ h2
  refine ⟨?_, ?_, ?_⟩
  · exact glue (((cont_path b.1).const_mul (√v)).add (continuous_id.const_mul d)) (cont_cond v d b.2.1).neg (by simp [h1, c1])
  · refine glue ((continuous_condPos v d b.2.1).comp continuous_real_toNNReal)
      ((((cont_path b.1).comp continuous_neg).const_mul (√v)).add (continuous_id.const_mul d)) (by simp [h1, c1])
  · exact glue ((((cont_path b.1).const_mul (√v)).const_add r).sub (continuous_id.const_mul d))
      (continuous_const.sub (cont_cond v d b.2.1)) (by simp [h1, c1])

theorem toR_apply {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) : toR f x = f x := by simp [toR, hf]

/-- All three charts have the height zero (`r`) at time zero. -/
theorem paths_zero (v d r : ℝ) (b : TwoSided) (h1 : b.1 0 = 0) (h2 : ∀ i, b.2.1 i 0 = 0) :
    firstHit v d b 0 = 0 ∧ lastZero v d b 0 = 0 ∧ firstDown v d r b 0 = r := by
  simp [firstHit, lastZero, firstDown, h1, condPos_zero v d _ h2]

/-! ## Exponents and the maximum -/

/-- The ordinary disk is in the range of `anc_4_text_tails` (length) and `anc_4_text_disk`; its exponent is `4/k - 1`. -/
theorem disk_range (hγ : γ ∈ Ioo 0 2) : wedgeDrift γ 2 ∈ Ioo 0 (2 / γ) ∧ 2 * wedgeDrift γ 2 / γ = 4 / γ ^ 2 - 1 ∧
    γ ^ 2 / 2 < 2 ∧ (2 : ℝ) < 2 + γ ^ 2 / 2 := by
  obtain ⟨h0, h2⟩ := hγ
  have h4 : γ ^ 2 < 4 := by nlinarith
  have hp : 0 < γ ^ 2 := by positivity
  refine ⟨⟨div_pos (by linarith) h0, ?_⟩, ?_, by linarith, by linarith⟩
  · exact (div_lt_div_iff_of_pos_right h0).2 (by linarith)
  · unfold wedgeDrift; field_simp; ring

/-- The beads of a thin wedge are in both ranges of `anc_4_text_tails`. -/
theorem bead_range (hγ : γ ∈ Ioo 0 2) {w : ℝ} (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    -wedgeDrift γ w ∈ Ioo 0 (γ / 2) ∧ -wedgeDrift γ w ∈ Ioo 0 (2 / γ) ∧ -wedgeDrift γ w = γ / 2 - w / γ := by
  obtain ⟨h0, h2⟩ := hγ
  have e : -wedgeDrift γ w = γ / 2 - w / γ := by unfold wedgeDrift; field_simp; ring
  have p1 : 0 < w / γ := div_pos hw h0
  have p2 : w / γ < γ / 2 := by rw [div_lt_iff₀ h0]; nlinarith
  have p3 : γ / 2 < 2 / γ := by rw [lt_div_iff₀ h0]; nlinarith
  rw [e]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, rfl⟩

/-- The first clause of `anc_4_text_excursion`: `n(H ≥ r) = exp (-2cr/v)`. -/
theorem maxInt_Ici {v c : ℝ} (hv : 0 < v) (hc : 0 < c) (r : ℝ) :
    maxInt v c (Ici r) = ENNReal.ofReal (Real.exp (-(2 * c * r / v))) := by
  have ha : 0 < 2 * c / v := by positivity
  have hi : IntegrableOn (fun m => 2 * c / v * Real.exp (-(2 * c / v) * m)) (Ioi r) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.2 ha) r).const_mul _
  unfold maxInt
  rw [withDensity_apply _ measurableSet_Ici, setLIntegral_congr Ioi_ae_eq_Ici.symm,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun m => by positivity), integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.2 ha)]
  congr 1
  rw [show -(2 * c / v) * r = -(2 * c * r / v) by ring]
  field_simp

theorem rate_pos (hγ : γ ∈ Ioo 0 2) (g : Gauge) : 0 < g.rate γ := by
  cases g <;> simp [Gauge.rate, hγ.1]

/-! ## Section 5 -/

theorem halfNbhd_id : HalfNbhd id hWin univ :=
  ⟨isOpen_univ, fun _ _ => ⟨1, one_pos, by rintro _ ⟨z, hz, rfl⟩; exact hz.2⟩⟩

theorem HalfNbhd.mono {F : ℂ → ℂ} {W W' : Window} {I : Set ℝ} (h : HalfNbhd F W I) (hW : W ≤ W') : HalfNbhd F W' I :=
  ⟨h.1, fun x hx => (h.2 x hx).imp fun _ hr => ⟨hr.1, hr.2.trans hW⟩⟩

/-- The unit disk is a Jordan domain in the sense of `IsJordan`. -/
theorem isJordan_disk : IsJordan (ballW 0 1) (fun z : Circle => (z : ℂ)) where
  cont := continuous_subtype_val
  inj := Subtype.val_injective
  conn := (convex_ball (0 : ℂ) 1).isConnected ⟨0, by simp⟩
  bdd := Metric.isBounded_ball
  front := by
    show frontier (Metric.ball (0 : ℂ) 1) = _
    rw [frontier_ball _ one_ne_zero]
    ext z
    simp [Circle, Submonoid.unitSphere]

/-- The empty chain is a record of itself, without beads; its pinches are the whole bank. -/
theorem empty_record : IsRecord γ (fun _ => none) ∧ ∀ s, pinches γ (fun _ => none) s = Ici 0 :=
  ⟨fun n h => by simp at h, fun s => by ext x; simp [pinches]⟩

/-- In a chain with one bead the bead begins at zero. -/
theorem single_prefix (h : HField) (s : Side) : prefixLen γ (RawChain.single h) s 0 = 0 ∧
    endLen γ (RawChain.single h) s 0 = bankTotal γ h s := by
  have h0 : prefixLen γ (RawChain.single h) s 0 = 0 := by
    unfold prefixLen
    refine ENNReal.tsum_eq_zero.2 fun j => ?_
    by_cases hj : j = 0 <;> simp [RawChain.single, lab, hj]
  exact ⟨h0, by rw [endLen, h0, zero_add]; simp [fieldAt, RawChain.single]⟩

end MoT.Anc
