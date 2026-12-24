import IGBlueprint.Lib.N11_4SriLan
import IGBlueprint.Lib.N36_3Pair
import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.S48Reverse
import IGBlueprint.S51Boundary
import IGBlueprint.S53Dual
import IGBlueprint.S60Lap
import MoT.S33P1D
import MoT.S26BA

/-!
# 26.Tr11, part O: the fields of one sample

Fields `g n` whose observables at the tag, with the areas over `R²` and the lengths over `R`, converge to those of `h₀`: then the area and the length of the
centred field of `g n` in units of `R` converge to those of the centred field of `h₀` (24.N10 and 3.A2, 3.A4).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR11

open MoT.Sfc MoT.Lev MoT.Pf.S24_N10 MoT.Sk24t
open MoT.Anc MoT.For MoT.S03A1B

variable {γ : ℝ}

/-- The area and the length of `g` exist, are finite, and the length has no mass at the mark. -/
structure Tame (γ : ℝ) (g : HField) : Prop where
  good : Sk03.AreaGood γ g
  half : IsHalfArea (qArea γ g)
  ev : EdgeEvent γ univ g
  len : rootLen γ g = qLen γ g
  fin : qLen γ g univ < ⊤

theorem rootLen_shift {h : HField} (H : EdgeEvent γ univ h) (c : ℝ) :
    rootLen γ (IGBlueprint.shift h c) = ENNReal.ofReal (Real.exp (γ / 2 * c)) • rootLen γ h := by
  have h1 : QuantumZipper.IsVagueLimitOnR univ (edgeSeq γ (IGBlueprint.shift h c)) (ENNReal.ofReal (Real.exp (γ / 2 * c)) • edgeLen γ univ h) :=
    vague_smul edgeSeq_shift H.lim.1 H.lim.2.1 H.lim.2.2
  have h2 := S33P1.edgeLen_univ γ (IGBlueprint.shift h c)
  rw [← h2, ← S33P1.edgeLen_univ γ h]
  exact S03A2.Vg.unique isOpen_univ (S03A2.edgeLen_spec h1) h1

theorem chart_aff (a t : ℝ) : chart a t = affChart a t := rfl

theorem tame_area (hγ : γ ∈ Ioo 0 2) {g : HField} (H : Tame γ g) {a : ℝ} (t s : ℝ) (ha : 0 < a) :
    qArea γ (chg γ hWin (chart a t) (IGBlueprint.shift g s)) = ENNReal.ofReal (Real.exp (γ * s)) • (qArea γ g).map (chart a⁻¹ (-t / a)) := by
  have h1 := fun B => S09D2.area_shift hγ H.good s B
  have h2 : qArea γ (IGBlueprint.shift g s) = ENNReal.ofReal (Real.exp (γ * s)) • qArea γ g := Measure.ext fun B _ => by
    rw [(h1 B).2]; rfl
  rw [S26B.area_aff hγ (h1 univ).1 t ha, h2, Measure.map_smul]
  exact (continuous_chart_map _ _).measurable.aemeasurable

theorem tame_len (hγ : γ ∈ Ioo 0 2) {g : HField} (H : Tame γ g) {a : ℝ} (t s : ℝ) (ha : 0 < a) :
    rootLen γ (chg γ hWin (chart a t) (IGBlueprint.shift g s)) = ENNReal.ofReal (Real.exp (γ / 2 * s)) • (rootLen γ g).map fun x => (x - t) / a := by
  rw [chart_aff, (S33P1.root_aff hγ (shift_edge H.ev s) t ha).2, rootLen_shift H.ev, Measure.map_smul]
  exact Measurable.aemeasurable (by fun_prop)

theorem qLen_zero (γ : ℝ) (h : HField) : qLen γ h {0} = 0 := by
  unfold qLen qLenOn
  split_ifs with H
  · have := H.choose_spec.1; rwa [compl_compl] at this
  · rfl

/-- The length in the chart of the tag. -/
theorem tame_dil (hγ : γ ∈ Ioo 0 2) {g : HField} (H : Tame γ g) {a : ℝ} (ha : 0 < a) :
    qLen γ (chg γ hWin (mulChart (a : ℂ)) g) = (qLen γ g).map (fun x => x / a) ∧ ∀ s, bankTotal γ (chg γ hWin (mulChart (a : ℂ)) g) s = bankTotal γ g s := by
  have h1 := S33P1.root_aff hγ H.ev 0 ha
  simp only [sub_zero] at h1
  have hc : Measurable fun x : ℝ => x / a := by fun_prop
  have h2 : rootLen γ (chg γ hWin (affChart a 0) g) {0} = 0 := by
    rw [h1.2, Measure.map_apply hc (measurableSet_singleton 0), H.len]
    have : (fun x : ℝ => x / a) ⁻¹' {0} = {0} := by ext x; simp [ha.ne']
    rw [this]; exact qLen_zero γ g
  have h3 := (S33P1.root_eq h1.1 h2).symm.trans h1.2
  rw [H.len, S33P1.aff_zero] at h3
  refine ⟨h3, fun s => ?_⟩
  have hs : MeasurableSet s.ray := measurableSet_lt measurable_const (by fun_prop)
  rw [bankTotal_eq, bankTotal_eq, h3, Measure.map_apply hc hs]
  congr 1
  ext x
  show 0 < s.sign * (x / a) ↔ 0 < s.sign * x
  rw [← mul_div_assoc, div_pos_iff_of_pos_right ha]

/-- A continuous function of the sphere along affine maps of the line which converge. -/
theorem aff_uniform (f : C(Sph, ℝ)) {a b : ℕ → ℝ} {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : ℝ, |f (realPt (a n * x + b n)) - f (realPt (a₀ * x + b₀))| ≤ ε := by
  intro ε hε
  have hF : Continuous fun x : ℝ => f (realPt x) := f.continuous.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
  have hL : Tendsto (fun x : ℝ => f (realPt x)) (cocompact ℝ) (𝓝 (f pole)) := by
    refine (f.continuous.tendsto _).comp ?_
    have h1 : Tendsto (fun x : ℝ => (x : ℂ)) (cocompact ℝ) (cocompact ℂ) := Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact
    have h2 : Tendsto ((↑) : ℂ → OnePoint ℂ) (cocompact ℂ) (𝓝 OnePoint.infty) := by
      rw [← coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty
    exact h2.comp h1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ x, K ≤ |x| → |f (realPt x) - f pole| < ε / 2 := by
    have h1 := (Metric.tendsto_nhds.1 hL) (ε / 2) (half_pos hε)
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap, eventually_atTop] at h1
    obtain ⟨K, hK⟩ := h1
    exact ⟨K, fun x hx => hK _ hx x rfl⟩
  set T : ℝ := (max K 0 + |b₀| + 1) / (a₀ / 2) with hT
  have ha2 : 0 < a₀ / 2 := half_pos ha₀
  have hT0 : 0 ≤ T := by positivity
  have hfar : ∀ c d x : ℝ, a₀ / 2 ≤ c → |d| ≤ |b₀| + 1 → T ≤ |x| → K ≤ |c * x + d| := fun c d x hc hd hx => by
    have h1 : max K 0 + |b₀| + 1 ≤ c * |x| := by
      rw [hT, div_le_iff₀ ha2] at hx
      nlinarith [abs_nonneg x]
    have h2 : |c * x| = c * |x| := by rw [abs_mul, abs_of_pos (ha2.trans_le hc)]
    have h3 := abs_sub_abs_le_abs_add (c * x) d
    linarith [le_max_left K 0]
  have hU : UniformContinuousOn (fun x : ℝ => f (realPt x)) (Icc (-(2 * a₀ * T + |b₀| + 1)) (2 * a₀ * T + |b₀| + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hF.continuousOn
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.1 hU ε hε
  have e1 : ∀ᶠ n in atTop, |a n - a₀| * T + |b n - b₀| < δ := by
    have : Tendsto (fun n => |a n - a₀| * T + |b n - b₀|) atTop (𝓝 (|a₀ - a₀| * T + |b₀ - b₀|)) :=
      ((ha.sub_const _).abs.mul_const _).add (hb.sub_const _).abs
    simp only [sub_self, abs_zero, zero_mul, add_zero] at this
    exact this.eventually_lt_const hδ
  filter_upwards [e1, ha.eventually_const_le (show a₀ / 2 < a₀ by linarith), ha.eventually_le_const (show a₀ < 2 * a₀ by linarith),
    hb.abs.eventually_le_const (show |b₀| < |b₀| + 1 by linarith)] with n h1 h2 h3 h4 x
  rcases le_or_gt T |x| with hx | hx
  · have k1 := hK _ (hfar _ _ x h2 h4 hx)
    have k2 := hK _ (hfar a₀ b₀ x (by linarith) (by linarith) hx)
    rw [abs_sub_comm] at k2
    calc _ = |(f (realPt (a n * x + b n)) - f pole) + (f pole - f (realPt (a₀ * x + b₀)))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ ε := by linarith
  · have hin : ∀ c d : ℝ, 0 ≤ c → c ≤ 2 * a₀ → |d| ≤ |b₀| + 1 → c * x + d ∈ Icc (-(2 * a₀ * T + |b₀| + 1)) (2 * a₀ * T + |b₀| + 1) :=
      fun c d hc0 hc hd => abs_le.1 (by
        calc _ ≤ |c * x| + |d| := abs_add_le _ _
          _ ≤ _ := by rw [abs_mul, abs_of_nonneg hc0]; nlinarith [abs_nonneg x])
    refine (hU _ (hin _ _ (by linarith) h3 h4) _ (hin a₀ b₀ ha₀.le (by linarith) (by linarith)) ?_).le
    rw [Real.dist_eq]
    calc |a n * x + b n - (a₀ * x + b₀)| = |(a n - a₀) * x + (b n - b₀)| := by ring_nf
      _ ≤ |a n - a₀| * |x| + |b n - b₀| := (abs_add_le _ _).trans (by rw [abs_mul])
      _ ≤ |a n - a₀| * T + |b n - b₀| := by gcongr
      _ < δ := h1

theorem continuous_affSph {a : ℝ} (b : ℝ) (ha : 0 < a) : Continuous (atInfinity (affChart a b)) := by
  have h0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  refine OnePoint.continuous_map ((continuous_const.mul continuous_id).add continuous_const) ?_
  rw [coclosedCompact_eq_cocompact]
  exact ((Homeomorph.mulLeft₀ (a : ℂ) h0).trans (Homeomorph.addRight (b : ℂ))).isClosedEmbedding.tendsto_cocompact

theorem aff_pt (a b y : ℝ) : atInfinity (affChart a b) (realPt y) = realPt (a * y + b) := by
  show OnePoint.some (affChart a b y) = _
  unfold affChart realPt pt
  push_cast; rfl

end MoT.S26TR11
