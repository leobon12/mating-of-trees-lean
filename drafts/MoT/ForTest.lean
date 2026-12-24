import MoT.ForItems
import IGBlueprint.Lib.N12_1FinEnd

/-!
# Tests of the words, 1: measurability, the jumps, the line alone, the laws of the curves
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.For

variable {γ : ℝ} {s : Side}

/-! ## The maps which define the surfaces are measurable, so the laws of the surfaces are not point masses -/

theorem measurable_only (s : Side) : Measurable (only s : Forest γ s → Forests γ) := by
  refine measurable_pi_iff.2 fun t => ?_
  by_cases h : t = s
  · subst h
    simpa only [only, Function.update_self] using measurable_some
  · simpa only [only, Function.update_of_ne h] using measurable_const

theorem measurable_lineSurf : Measurable (lineSurf : Forest γ s → FSurf γ) :=
  FSurf.measurable_mk.comp (measurable_const.prodMk (measurable_only s))

theorem measurable_forested : Measurable (forested : Chain (Bead γ) × Forest γ s → FSurf γ) :=
  FSurf.measurable_mk.comp (measurable_fst.prodMk ((measurable_only s).comp measurable_snd))

theorem measurable_doubly : Measurable (doubly : Chain (Bead γ) × Forest γ .left × Forest γ .right → FSurf γ) := by
  refine FSurf.measurable_mk.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun t => ?_))
  cases t
  · exact measurable_some.comp (measurable_fst.comp measurable_snd)
  · exact measurable_some.comp (measurable_snd.comp measurable_snd)

/-! ## The jumps -/

theorem cStable_pos {p : ℝ} (hp : 1 < p ∧ p < 2) : 0 < Lev.cStable p :=
  div_pos (mul_pos (by linarith) (by linarith)) (Real.Gamma_pos_of_pos (by linarith))

theorem jumpMeas_apply (p : ℝ) {ε : ℝ} (hε : 0 < ε) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z in Ioi ε, f z ∂jumpMeas p = ∫⁻ z in Ioi ε, ENNReal.ofReal (Lev.cStable p * z ^ (-1 - p)) * f z := by
  have hm : Measurable fun z : ℝ => ENNReal.ofReal (Lev.cStable p * z ^ (-1 - p)) := by fun_prop
  rw [jumpMeas, setLIntegral_withDensity_eq_setLIntegral_mul _ hm hf measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_eq_self_of_subset_left (Ioi_subset_Ioi hε.le)]
  rfl

/-- `Π(ε, ∞) = c_p ε^{-p} / p`: so `Forest.count` divides the number of the jumps above `δ` by its mean. -/
theorem jumpMeas_Ioi {p : ℝ} (hp : 1 < p ∧ p < 2) {ε : ℝ} (hε : 0 < ε) :
    jumpMeas p (Ioi ε) = ENNReal.ofReal (Lev.cStable p * ε ^ (-p) / p) := by
  have h := jumpMeas_apply p hε (fun _ => 1) measurable_const
  simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter, mul_one] at h
  have hi : IntegrableOn (fun z : ℝ => Lev.cStable p * z ^ (-1 - p)) (Ioi ε) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hε).const_mul _
  rw [h, ← ofReal_integral_eq_lintegral_ofReal hi, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hε]
  · congr 1
    rw [show -1 - p + 1 = -p by ring, neg_div_neg_eq]; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact mul_nonneg (cStable_pos hp).le (Real.rpow_nonneg (hε.trans hz).le _)

/-- The compensator of `compSum`: `∫_ε^∞ z Π(dz) = c_p ε^{1-p} / (p-1)`. -/
theorem lintegral_jumpMeas {p : ℝ} (hp : 1 < p ∧ p < 2) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ z in Ioi ε, ENNReal.ofReal z ∂jumpMeas p = ENNReal.ofReal (Lev.cStable p * ε ^ (1 - p) / (p - 1)) := by
  have hi : IntegrableOn (fun z : ℝ => Lev.cStable p * z ^ (-p)) (Ioi ε) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hε).const_mul _
  have h : ∫⁻ z in Ioi ε, ENNReal.ofReal (Lev.cStable p * z ^ (-1 - p)) * ENNReal.ofReal z =
      ∫⁻ z in Ioi ε, ENNReal.ofReal (Lev.cStable p * z ^ (-p)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    have h0 : 0 < z := hε.trans hz
    show ENNReal.ofReal _ * ENNReal.ofReal z = ENNReal.ofReal _
    rw [← ENNReal.ofReal_mul (mul_nonneg (cStable_pos hp).le (Real.rpow_nonneg h0.le _)), mul_assoc]
    congr 2
    rw [show -p = (-1 - p) + 1 by ring, Real.rpow_add_one h0.ne']
  rw [jumpMeas_apply p hε _ ENNReal.measurable_ofReal, h, ← ofReal_integral_eq_lintegral_ofReal hi, integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) hε]
  · congr 1
    rw [show -p + 1 = 1 - p by ring, show p - 1 = -(1 - p) by ring, div_neg, neg_div]; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact mul_nonneg (cStable_pos hp).le (Real.rpow_nonneg (hε.trans hz).le _)

/-- There are infinitely many small jumps, so a forested line has infinitely many disks: the intensity is infinite. -/
theorem jumpMeas_univ {p : ℝ} (hp : 1 < p ∧ p < 2) : jumpMeas p univ = ⊤ := by
  have hc := cStable_pos hp
  have h0 : 0 < p := by linarith
  refine ENNReal.eq_top_of_forall_nnreal_le fun N => ?_
  have hM : 0 < p * (N + 1) / Lev.cStable p := by positivity
  have hε : 0 < (p * (N + 1) / Lev.cStable p) ^ (-(1 / p)) := Real.rpow_pos_of_pos hM _
  refine le_trans ?_ (measure_mono (subset_univ (Ioi ((p * (N + 1) / Lev.cStable p) ^ (-(1 / p))))))
  rw [jumpMeas_Ioi hp hε, ← Real.rpow_mul hM.le, show -(1 / p) * -p = 1 by field_simp, Real.rpow_one,
    show Lev.cStable p * (p * (N + 1) / Lev.cStable p) / p = N + 1 by field_simp, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ## The line alone -/

theorem jumps_line : Lev.jumps (fun t : ℝ≥0 => -(t : ℝ)) = ∅ := by
  have hc : Continuous fun t : ℝ≥0 => -(t : ℝ) := by fun_prop
  refine eq_empty_of_forall_notMem fun r hr => ?_
  have h : 0 < Lev.jump (fun t : ℝ≥0 => -(t : ℝ)) r := hr
  rw [Lev.jump, hc.continuousWithinAt.leftLim_eq, sub_self] at h
  exact lt_irrefl _ h

theorem lineCoord_line (t : ℝ≥0) : Lev.lineCoord (fun t : ℝ≥0 => -(t : ℝ)) t = t := by
  have h : Lev.infOn (fun t : ℝ≥0 => -(t : ℝ)) 0 t = -(t : ℝ) := by
    refine IsLeast.csInf_eq ⟨⟨t, ⟨bot_le, le_rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact neg_le_neg (NNReal.coe_le_coe.2 hs.2)
  rw [Lev.lineCoord, h, neg_neg]

theorem contourPt_line (t : ℝ≥0) :
    contourPt γ bare (default : Forest γ s) t = ((t : ℝ), fun _ => pt 0, fun _ _ => pole) := by
  have h1 : Lev.lineCoord (default : Forest γ s).path t = t := lineCoord_line t
  have h2 : (default : Forest γ s).vec t = fun _ => pole := by
    funext r
    have : r ∉ Lev.jumps (default : Forest γ s).path := by
      show r ∉ Lev.jumps fun t : ℝ≥0 => -(t : ℝ)
      rw [jumps_line]; exact notMem_empty r
    simp only [Forest.vec, Forest.onCircle, ite_eq_right this]
  have h3 : Function.update (fun (_ : Side) (_ : ℝ≥0) => pole) s (fun _ => pole) = fun _ _ => pole :=
    Function.update_eq_self s _
  simp only [contourPt, h1, h2, h3, onBank, bare, implies_true, ite_true]

/-- **Without jumps the filled forest is the bare line.** -/
theorem filled_line : filled (default : Forest γ s) = {x | ∃ y : ℝ, 0 ≤ y ∧ x = (y, fun _ => pt 0, fun _ _ => pole)} := by
  ext x
  constructor
  · rintro (rfl | ((⟨i, z, hi, -⟩ | ⟨S, ⟨-, i, hi, -⟩, -⟩) | ⟨t, G, v, hG, rfl⟩) | ⟨t, G, v, z, hG, hv, -⟩)
    · exact ⟨0, le_rfl, rfl⟩
    · simp [bare] at hi
    · simp [bare] at hi
    · by_cases h : t = s
      · subst h
        rw [only, Function.update_self] at hG
        obtain rfl := Option.some.inj hG
        exact ⟨v, v.2, contourPt_line v⟩
      · simp [only, Function.update_of_ne h, noForest] at hG
    · by_cases h : t = s
      · subst h
        rw [only, Function.update_self] at hG
        obtain rfl := Option.some.inj hG
        have : v ∈ Lev.jumps fun t : ℝ≥0 => -(t : ℝ) := hv
        rw [jumps_line] at this
        exact this.elim
      · simp [only, Function.update_of_ne h, noForest] at hG
  · rintro ⟨y, hy, rfl⟩
    exact Or.inr (Or.inl (Or.inr ⟨s, default, ⟨y, hy⟩, by simp [only], (contourPt_line ⟨y, hy⟩).symm⟩))

/-- The line alone is a good path, but not in natural time: no disks are counted. So `Good` is a true restriction. -/
theorem line_not_timed : ¬ (default : Forest γ s).Timed := by
  intro h
  have h0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (0 : ℝ) = (default : Forest γ s).count δ 1 := by
    filter_upwards [self_mem_nhdsWithin] with δ hd
    have hc : Continuous fun t : ℝ≥0 => -(t : ℝ) := by fun_prop
    have he : {r | r ≤ 1 ∧ δ < Lev.jump (default : Forest γ s).path r} = ∅ := by
      refine eq_empty_of_forall_notMem fun r hr => ?_
      have h2 : δ < Lev.jump (fun t : ℝ≥0 => -(t : ℝ)) r := hr.2
      rw [Lev.jump, hc.continuousWithinAt.leftLim_eq, sub_self] at h2
      exact lt_asymm h2 hd
    rw [Forest.count, he]; simp
  have h1 := tendsto_nhds_unique (tendsto_const_nhds.congr' h0) (h 1)
  simp at h1

/-! ## A chain without forests -/

/-- **The empty chain is one point.** -/
theorem pts_bare : pts γ bare (noForest γ) = {origin} := by
  ext x
  constructor
  · rintro (rfl | ((⟨i, z, hi, -⟩ | ⟨S, ⟨-, i, hi, -⟩, -⟩) | ⟨t, G, v, hG, -⟩) | ⟨t, G, v, z, hG, -⟩)
    · rfl
    · simp [bare] at hi
    · simp [bare] at hi
    · simp [noForest] at hG
    · simp [noForest] at hG
  · rintro rfl; exact mem_insert _ _

/-- **One bead without forests is the closed half-plane**; `∞` is not a point. -/
theorem pts_single (h : HField) : pts γ (RawChain.single h) (noForest γ) =
    {x | ∃ z : ℂ, 0 ≤ z.im ∧ x = (0, fun j => if j = 0 then pt z else pt 0, fun _ _ => pole)} := by
  have hs : ∀ j, ((RawChain.single h) j).isSome ↔ j = 0 := fun j => by
    by_cases hj : j = 0 <;> simp [RawChain.single, hj]
  have hb : ∀ z, beadPt (RawChain.single h) 0 (pt z) = (0, fun j => if j = 0 then pt z else pt 0, fun _ _ => pole) := fun z => by
    simp only [beadPt, hs]
    congr 2
    funext j
    by_cases hj : j = 0
    · simp [hj]
    · simp [hj]
  have ho : origin = (0, fun j : ℕ => if j = 0 then pt 0 else pt 0, fun _ _ => pole) := by simp [origin]
  ext x
  constructor
  · rintro (rfl | ((⟨i, z, hi, hz, rfl⟩ | ⟨S, ⟨-, i, hi, hS⟩, rfl⟩) | ⟨t, G, v, hG, -⟩) | ⟨t, G, v, z, hG, -⟩)
    · exact ⟨0, le_rfl, ho⟩
    · obtain rfl := (hs i).1 hi
      exact ⟨z, hz, hb z⟩
    · obtain rfl := (hs i).1 hi
      refine ⟨0, le_rfl, ?_⟩
      rw [← ho]
      simp only [cutPt, hs, origin]
      congr 2
      funext j
      rw [ite_eq_right]
      rintro ⟨rfl, hj⟩; exact hS hj
    · simp [noForest] at hG
    · simp [noForest] at hG
  · rintro ⟨z, hz, rfl⟩
    exact Or.inr (Or.inl (Or.inl (Or.inl ⟨0, z, (hs 0).2 rfl, hz, (hb z).symm⟩)))

/-! ## `SameRec` -/

theorem plainBeads_surjective : Function.Surjective (plainBeads γ) := by
  intro q
  obtain ⟨r, rfl⟩ := Quotient.exists_rep q
  have h : ∀ b : Bead γ, ∃ h, Bead.of γ h = b := fun b => by
    obtain ⟨⟨h, c⟩, rfl⟩ := Quot.exists_rep b
    exact ⟨h, by rw [Bead.of, DBead.mk]; congr 2; exact Subsingleton.elim _ _⟩
  choose f hf using h
  refine ⟨r.map f, ?_⟩
  show Chain.mk _ = Chain.mk r
  congr 1
  funext n
  simp only [RawChain.map, Option.map_map]
  cases r n with
  | none => rfl
  | some a => simp [hf]

theorem SameRec.refl (R : Rec γ) : SameRec γ R R := by
  obtain ⟨r, hr⟩ := plainBeads_surjective R.1
  exact ⟨r, r, hr, hr, SameBeaded.refl γ _⟩

theorem SameRec.symm {R R' : Rec γ} (h : SameRec γ R R') : SameRec γ R' R := by
  obtain ⟨r, r', h1, h2, h3⟩ := h
  exact ⟨r', r, h2, h1, h3.symm⟩

/-! ## The laws of the curves are probability measures, so `asProb` changes nothing -/

theorem dual_gt {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : 4 < dual (γ ^ 2) := by
  have h : 0 < γ ^ 2 := by have := hγ.1; positivity
  rw [dual, lt_div_iff₀ h]; nlinarith [hγ.1, hγ.2]

theorem crit_gt {γ ρ : ℝ} (hγ : γ ∈ Ioo 0 2) (h : crit (dual (γ ^ 2)) ≤ ρ) : -2 < ρ := by
  have := dual_gt hγ
  unfold crit at h; linarith

theorem isProb_chord {γ ρ₁ ρ₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    IsProbabilityMeasure (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂) :=
  Lib.StageLaw.isProbabilityMeasure_chordal (by linarith [dual_gt hγ]) (Lib.N7_1.legal_adj (crit_gt hγ h₁) (crit_gt hγ h₂)).1

theorem asProb_chord {γ ρ₁ ρ₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    asProb (oneCurve (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂)) = oneCurve (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂) := by
  have := isProb_chord hγ h₁ h₂
  have : IsProbabilityMeasure (oneCurve (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂)) := by unfold oneCurve; infer_instance
  exact asProb_eq _

theorem asProb_inwardCrit {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    Measurable (fun c : Curve => c.map exchange) ∧ asProb (oneCurve (inwardCrit γ)) = oneCurve (inwardCrit γ) := by
  have := isProb_chord hγ le_rfl le_rfl
  have : IsProbabilityMeasure (oneCurve (inwardCrit γ)) := by
    unfold oneCurve inwardCrit inChart critical; infer_instance
  exact ⟨Lib.N12_1Fin.measurable_exch, asProb_eq _⟩

theorem isProb_cone {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : midW γ ≤ W) : IsProbabilityMeasure (counterCone γ W) := by
  have h : 0 < γ ^ 2 := by have := hγ.1; positivity
  have h4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hW0 : 0 < W := lt_of_lt_of_le (by unfold midW; linarith) hW
  have hρ : -2 < 4 * W / γ ^ 2 - 2 := by have : 0 < 4 * W / γ ^ 2 := by positivity
                                         linarith
  have := (Lib.N73_1Fin.wp_law (ρ := 4 * W / γ ^ 2 - 2) 0 (by linarith [dual_gt hγ] : 0 < dual (γ ^ 2)) hρ).1
  unfold counterCone oneCurve wpTrace; infer_instance

end MoT.For
