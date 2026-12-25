import MoT.Num.N15Far
import MoT.Num.N15Limits

/-!
# 15.2: the records at the contacts of a block for all pushed fields, and the event that the path misses the strip

* `at_all`: at almost every contact of a block, the record for the field `push f t k` with height `b` is for large `b` the record of the family after the label of the contact with the constant `b + (c + t)`,
  for all `t` at once.
* `misses`: the path up to `T a` misses `farStrip ε`; a Borel event, which holds for all small `ε`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N15

open MoT.Anc MoT.Anc8 MoT.S08A MoT.S15A6 MoT.Sk15

variable {γ w L : ℝ}

/-- **All the fields `push f t k` at once**, at almost every contact of a block. -/
theorem at_all {a : Stage} {T : ℝ≥0} {k : HField} {lam : ℝ≥0 → ℝ≥0} {ρ K c ε : ℝ} {f : Test hWin} (hε : 0 < ε)
    (hs : ∀ z, z ∉ farStrip ε → f z = 0) (hT : ∀ t ≤ T, a.η t ∉ farStrip ε)
    (hq : ∀ t, qLen γ (push f t k) = ENNReal.ofReal (Real.exp (γ / 2 * t)) • qLen γ k)
    {sz : ArcGap a T → ℝ≥0∞} {m : Measure ℝ} {r : RawChain HField} {e : ArcGap a T → ℕ} (B : Block γ w a T k lam ρ K sz) (S : Sits γ a T k c lam r e)
    (hm : IsContactCount γ w a k m)
    (hl : ∀ s : ℝ, 0 ≤ s → ∀ δ : ℝ, 0 < δ → ∀ L : ℝ, ∀ᶠ b in atTop, ENNReal.ofReal L ≤ tot γ (s + δ) b (fut s r))
    {G : ((Stage × HField) × ℝ) × ℝ → Chain (Bead γ)} (hG : ∀ (a : Stage) (k : HField) (t : ℝ≥0) (b : ℝ), Chord a → t ∈ zeros a → 0 < t →
      recordB γ L (chainAt γ (a, k) (a.η t).re b) = G (((a, k), (a.η t).re), b)) {A : Set ℝ} (hA : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), s ∉ A) :
    ∀ᵐ x ∂m.restrict (Ioo 0 (a.η T).re), (massConst γ w ρ K)⁻¹ * (m (Ioo x (a.η T).re)).toReal ∉ A ∧
      0 < (massConst γ w ρ K)⁻¹ * (m (Ioo x (a.η T).re)).toReal ∧
      ∀ t, ∀ᶠ b in atTop, G (((a, push f t k), x), b) = recAfter γ L ((massConst γ w ρ K)⁻¹ * (m (Ioo x (a.η T).re)).toReal, r, b + (c + t)) := by
  refine B.ae_loc hm ?_
  have h1 : ∀ᵐ s ∂volume.restrict (Ioo 0 (lam 0 : ℝ)), s ∉ A := ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) hA
  filter_upwards [h1, ae_not_label r _, ae_restrict_mem measurableSet_Ioo] with s h2 h3 h4
  rw [B.rank hm h4]
  refine ⟨h2, h4.1, fun t => ?_⟩
  filter_upwards [read (L := L) (Block.push hq B t) (Sits.push B.ch hε hT hs S t) h4 h3 (fun δ hδ L => hl s h4.1.le δ hδ L)] with b hb
  exact (hG a _ _ b B.ch (B.timeOf_zero h4) (B.timeOf_pos h4)).symm.trans hb

/-- The path up to `T a` misses the strip, tested at rational times. -/
def misses (T : Stage → ℝ≥0) (ε : ℝ) : Set Stage := {a | ∀ q : ℚ, Real.toNNReal q ≤ T a → et a (Real.toNNReal q) ∉ farStrip ε}

/-- The event is Borel. -/
theorem misses_meas {T : Stage → ℝ≥0} (hT : Measurable T) (ε : ℝ) : MeasurableSet (misses T ε) := by
  have e : misses T ε = ⋂ q : ℚ, ({a | Real.toNNReal q ≤ T a} ∩ {a | et a (Real.toNNReal q) ∈ farStrip ε})ᶜ := by
    ext a; simp [misses]
  rw [e]
  exact MeasurableSet.iInter fun q => ((measurableSet_le measurable_const hT).inter
    ((et_meas.comp (measurable_const.prodMk measurable_id)) (farStrip_open ε).measurableSet)).compl

/-- It gives the same for all times. -/
theorem misses_all {T : Stage → ℝ≥0} {ε : ℝ} {a : Stage} (h : Chord a) (ha : a ∈ misses T ε) : ∀ t ≤ T a, a.η t ∉ farStrip ε := fun t ht hf => by
  have e : et a = a.η := by funext t; simp only [et, ite_eq_left h.cont]
  have h0 : 0 < (t : ℝ) := by
    refine NNReal.coe_pos.2 (pos_iff_ne_zero.2 fun e => ?_)
    rw [e, h.start] at hf
    exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hf.2.1)
  have hc : Continuous fun u : ℝ => a.η u.toNNReal := h.cont.comp continuous_real_toNNReal
  have h1 : (fun u : ℝ => a.η u.toNNReal) ⁻¹' farStrip ε ∈ 𝓝 (t : ℝ) := ((farStrip_open ε).preimage hc).mem_nhds (by
    show a.η _ ∈ farStrip ε; rwa [Real.toNNReal_coe])
  obtain ⟨u, hu, hu'⟩ := exists_Ioc_subset_of_mem_nhds h1 ⟨0, h0⟩
  obtain ⟨p, hp, hp'⟩ := exists_rat_btwn hu
  refine ha p ((Real.toNNReal_le_iff_le_coe.2 hp'.le).trans ht) ?_
  rw [e]; exact hu' ⟨hp, hp'.le⟩

/-- Small strips are missed. -/
theorem misses_eventually (T : Stage → ℝ≥0) {a : Stage} (h : Chord a) : ∀ᶠ n : ℕ in atTop, a ∈ misses T (1 / ((n : ℝ) + 1)) := by
  have e : et a = a.η := by funext t; simp only [et, ite_eq_left h.cont]
  set Z : Set ℝ≥0 := Icc 0 (T a) ∩ {t | (a.η t).re ≤ -(1 / 2)} with hZ
  have hZc : IsCompact Z := isCompact_Icc.inter_right (isClosed_le (Complex.continuous_re.comp h.cont) continuous_const)
  obtain ⟨δ, hδ, hd⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Z, δ ≤ (a.η t).im ∨ (a.η t).im ≤ 0 := by
    rcases Z.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun t ht => by rw [h0] at ht; exact ht.elim⟩
    · obtain ⟨t, ht, hm⟩ := hZc.exists_isMinOn h0 (Complex.continuous_im.comp h.cont).continuousOn
      by_cases hp : 0 < (a.η t).im
      · exact ⟨_, hp, fun s hs => .inl (hm hs)⟩
      · exfalso
        have ht2 : (a.η t).re ≤ -(1 / 2) := ht.2
        have h1 : 0 < t := pos_iff_ne_zero.2 fun e0 => by
          rw [e0, h.start, Complex.zero_re] at ht2; linarith
        have := h.re_pos h1 (le_antisymm (not_lt.1 hp) (h.im_nonneg t))
        linarith
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with n hn q hq hf
  rw [e] at hf
  rcases hd _ ⟨⟨zero_le, hq⟩, hf.1.le⟩ with h1 | h1
  · exact absurd (h1.trans_lt hf.2.2) hn.not_gt
  · exact absurd hf.2.1 h1.not_gt

end MoT.Num.N15
