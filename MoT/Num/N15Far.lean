import MoT.Num.N15Bump
import MoT.Num.N15Read

/-!
# 15.2: the excursions before a contact do not meet the bump (deterministic)

If the path up to `T` misses the strip `farStrip ε`, no excursion before `T` meets it (`far`): the strip is unbounded and connected, and the domain cut off by an excursion is bounded. So the block of the
excursions for the field `k` is also one for `push f t k`, with the constant `c + t` in place of `c` (`Block.push`, `Sits.push`), and `m_h` is multiplied by a constant (`count_push`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N15

open MoT.Anc MoT.Anc8 MoT.S08A MoT.S15A6 MoT.Sk15

variable {γ w ε t : ℝ} {a : Stage} {T : ℝ≥0} {f : Test hWin} {k : HField}

/-- The strip is connected. -/
theorem far_conn (ε : ℝ) : IsPreconnected (farStrip ε) :=
  ((convex_halfSpace_re_lt _).inter ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))).isPreconnected

/-- **No excursion meets the strip.** -/
theorem far (h : Chord a) (hε : 0 < ε) (hT : ∀ t ≤ T, a.η t ∉ farStrip ε) (g : ArcGap a T) : Disjoint g.inside (farStrip ε) := by
  refine disjoint_left.2 fun z hz hz' => ?_
  obtain ⟨z₀, -, he⟩ := isComp_inside h g
  have h1 : farStrip ε ⊆ QuantumZipper.H \ a.track T := fun x hx => ⟨hx.2.1, by
    rintro ⟨t, ht, rfl⟩; exact hT t ht.2 hx⟩
  have h2 : farStrip ε ⊆ g.inside := by
    have hz2 := hz
    rw [he] at hz2 ⊢
    rw [connectedComponentIn_eq hz2]
    exact (far_conn ε).subset_connectedComponentIn hz' h1
  obtain ⟨R, hR⟩ := (bounded_inside h g).exists_norm_le
  have h3 : (⟨-(|R| + 1), ε / 2⟩ : ℂ) ∈ farStrip ε := ⟨by show -(|R| + 1) < _; linarith [abs_nonneg R], by show 0 < ε / 2; linarith,
    by show ε / 2 < ε; linarith⟩
  have h4 := (Complex.abs_re_le_norm _).trans (hR _ (h2 h3))
  have h5 : |-(|R| + 1)| ≤ R := h4
  rw [abs_neg, abs_of_pos (by positivity)] at h5
  linarith [le_abs_self R]

/-- In the chart of an excursion which misses the strip, `push` adds the constant `t`. -/
theorem chart_push (h : Chord a) (hs : ∀ z, z ∉ farStrip ε → f z = 0) {g : ArcGap a T} (hd : Disjoint g.inside (farStrip ε)) {F : ℂ → ℂ} {x y : ℝ → ℝ}
    (hF : ArcChart g F x y) (t : ℝ) (k : HField) : chartField γ (push f t k) F = shift (chartField γ k F) t := by
  have hc : Conf (F ∘ Complex.log) hWin hWin := ⟨hF.conf.diff.comp conf_log'.diff conf_log'.maps, hF.conf.inj.comp conf_log'.inj conf_log'.maps,
    hF.conf.maps.comp conf_log'.maps⟩
  have e : ∀ g : HField, chartField γ g F = chg γ hWin (F ∘ Complex.log) g := fun g => by
    rw [chartField, Anc6.ofStrip, chg_comp γ hF.conf conf_log']
  rw [e, e]
  unfold push
  rw [S03S2.chg_add γ hc k (pushFun_cont f t).continuousOn]
  show _ = _ + regular hWin fun _ => t
  congr 1
  refine S03S2.reg_congr fun z hz => ?_
  have h1 : F (Complex.log z) ∈ g.inside := (S08B.chart_bij h g hF).mapsTo (S08G.log_mem_S hz)
  show pushFun f t (F (Complex.log z)) = t
  unfold pushFun
  rw [hs _ (disjoint_left.1 hd h1), mul_zero, sub_zero]

/-- The push commutes with constants. -/
theorem push_shift (f : Test hWin) (t c : ℝ) (k : HField) : shift (push f t k) c = push f t (shift k c) := add_right_comm _ _ _

variable {lam : ℝ≥0 → ℝ≥0} {ρ K c : ℝ} {sz : ArcGap a T → ℝ≥0∞} {r : RawChain HField} {e : ArcGap a T → ℕ}

/-- The excursions sit in the same family, for the pushed field with the constant `c + t`. -/
theorem Sits.push (h : Chord a) (hε : 0 < ε) (hT : ∀ t ≤ T, a.η t ∉ farStrip ε) (hs : ∀ z, z ∉ farStrip ε → f z = 0) (S : Sits γ a T k c lam r e) (t : ℝ) :
    Sits γ a T (push f t k) (c + t) lam r e := by
  refine ⟨S.init, S.chart, fun F x y hF => ?_, S.label⟩
  have h1 := S.sits F x y hF
  have h2 : ∀ g, chartField γ (shift (MoT.Num.N15.push f t k) (-(c + t))) (F g) = chartField γ (shift k (-c)) (F g) := fun g => by
    rw [push_shift, chart_push h hs (far h hε hT g) (hF g), ← chartField_shift (hF g).conf, S11T.shift_shift]
    congr 2; ring
  simpa only [h2] using h1

/-- The same block for the pushed field. -/
theorem Block.push (hl : ∀ t, qLen γ (push f t k) = ENNReal.ofReal (Real.exp (γ / 2 * t)) • qLen γ k) (B : Block γ w a T k lam ρ K sz) (t : ℝ) :
    Block γ w a T (push f t k) lam (ρ * Real.exp (-(γ / 2 * t))) K sz := by
  refine ⟨B.ch, B.pos, B.end_, B.cont, B.anti, B.zero, B.flat, mul_pos B.rho (Real.exp_pos _), fun g => ?_, B.kpos, B.fin, B.count⟩
  rw [B.size g, hl, Measure.smul_apply, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (mul_pos B.rho (Real.exp_pos _)).le, mul_assoc,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- `m_h` for the new field. -/
theorem count_push {m : Measure ℝ} (hl : ∀ t, qLen γ (push f t k) = ENNReal.ofReal (Real.exp (γ / 2 * t)) • qLen γ k)
    (hm : IsContactCount γ w a k m) (t : ℝ) :
    IsContactCount γ w a (push f t k) (ENNReal.ofReal (Real.exp (γ / 2 * t) ^ (1 - 2 * w / γ ^ 2)) • m) := by
  set E := Real.exp (γ / 2 * t) with hE
  have hE0 : 0 < E := Real.exp_pos _
  obtain ⟨h1, h2, h3⟩ := hm
  refine ⟨by simp [h1], fun R => by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h2 R), fun g hg hc hs => ?_⟩
  have e : Tendsto (fun ε : ℝ => ε / E) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun ε : ℝ => ε / E) (𝓝 0) (𝓝 (0 / E)) := tendsto_id.div_const E
      rw [zero_div] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε using div_pos hε hE0
  have h4 := ((h3 g hg hc hs).comp e).const_mul (E ^ (1 - 2 * w / γ ^ 2))
  rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.rpow_nonneg hE0.le _), smul_eq_mul]
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : (0 : ℝ) < ε := hε
  have h5 : ∀ J : ℝ × ℝ, ENNReal.ofReal (ε / E) < qLen γ k (Ioo J.1 J.2) ↔ ENNReal.ofReal ε < qLen γ (push f t k) (Ioo J.1 J.2) := fun J => by
    rw [hl, Measure.smul_apply, smul_eq_mul, ← ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 hE0).ne' ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul hE0.le, mul_div_cancel₀ _ hE0.ne']
  have h6 : {J | J ∈ gapsOf (contactsOf a) ∧ ENNReal.ofReal (ε / E) < qLen γ k (Ioo J.1 J.2)} =
      {J | J ∈ gapsOf (contactsOf a) ∧ ENNReal.ofReal ε < qLen γ (push f t k) (Ioo J.1 J.2)} := by
    ext J; exact and_congr Iff.rfl (h5 J)
  show E ^ _ * ((ε / E) ^ _ * ∑' J : {J | J ∈ gapsOf (contactsOf a) ∧ ENNReal.ofReal (ε / E) < qLen γ k (Ioo J.1 J.2)}, g J.1.1) = _
  rw [h6, ← mul_assoc, ← Real.mul_rpow hE0.le (div_pos hε hE0).le, mul_div_cancel₀ _ hE0.ne']

end MoT.Num.N15
