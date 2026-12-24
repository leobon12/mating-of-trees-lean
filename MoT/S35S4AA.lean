import MoT.S34J1J

/-!
# Piece 35.S4a, part A: the boundary coordinate of a disk, and the continuity of an inverse distribution function (deterministic)

* `z_bdry`: the coordinate `z ∈ (0, l)` runs continuously through the whole real line; `z_chart`: it does not depend on the affine chart.
* `inv_cont`: the position on a bank, as a point of `[0,∞]`, is a continuous function of the length; `toS_cont`: so is the point of the sphere.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S4A

open MoT.For MoT.S34J1

variable {γ : ℝ} {g : HField} {e : Side}

/-! ## The boundary coordinate -/

section Quant
variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem quant_dist (h : diffuseSupport univ μ) (x : ℝ) : quant μ (ENNReal.ofReal (μ (Iic x)).toReal) = x := by
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact IsLeast.csInf_eq ⟨show μ (Iic x) ≤ μ (Iic x) from le_rfl, fun y hy => not_lt.1 fun hlt => not_lt.2 hy (dist_lt h hlt)⟩

theorem quant_mono : MonotoneOn (fun v : ℝ => quant μ (ENNReal.ofReal v)) (Ioo 0 (μ univ).toReal) := fun v hv w hw hvw => by
  have key : ∀ {v : ℝ}, v ∈ Ioo 0 (μ univ).toReal → {s | ENNReal.ofReal v ≤ μ (Iic s)}.Nonempty ∧ BddBelow {s | ENNReal.ofReal v ≤ μ (Iic s)} :=
    fun {v} hv => quant_set (ENNReal.ofReal_pos.2 hv.1) ((ENNReal.ofReal_lt_iff_lt_toReal hv.1.le (measure_ne_top _ _)).2 hv.2)
  exact csInf_le_csInf (key hv).2 (key hw).1 fun s hs => (ENNReal.ofReal_le_ofReal hvw).trans hs

theorem quant_image (h : diffuseSupport univ μ) : (fun v : ℝ => quant μ (ENNReal.ofReal v)) '' Ioo 0 (μ univ).toReal = univ :=
  eq_univ_of_forall fun x => ⟨_, ⟨dist_pos h x, dist_top h x⟩, quant_dist h x⟩

theorem quant_cont (h : diffuseSupport univ μ) : ContinuousOn (fun v : ℝ => quant μ (ENNReal.ofReal v)) (Ioo 0 (μ univ).toReal) := fun v hv =>
  (continuousAt_of_monotoneOn_of_image_mem_nhds quant_mono (Ioo_mem_nhds hv.1 hv.2) (by rw [quant_image h]; exact univ_mem)).continuousWithinAt

end Quant

theorem bdry_in (hfin : rootLen γ g univ < ⊤) {v : ℝ} (hv : v ∈ Ioo 0 (Zip.perim γ g)) :
    bdryPt γ g v = realPt (quant (rootLen γ g) (ENNReal.ofReal v)) :=
  ite_eq_left ⟨hv.1, (ENNReal.ofReal_lt_iff_lt_toReal hv.1.le hfin.ne).2 hv.2⟩

theorem realPt_cont : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal

theorem bdry_cont (H : Nice γ g) : ContinuousOn (bdryPt γ g) (Ioo 0 (Zip.perim γ g)) := by
  have := (⟨H.fin⟩ : IsFiniteMeasure (rootLen γ g))
  exact (realPt_cont.comp_continuousOn (quant_cont H.diffuse)).congr fun v hv => bdry_in H.fin hv

theorem bdry_image (H : Nice γ g) : bdryPt γ g '' Ioo 0 (Zip.perim γ g) = range realPt := by
  have := (⟨H.fin⟩ : IsFiniteMeasure (rootLen γ g))
  rw [image_congr fun v hv => bdry_in H.fin hv, ← image_univ, ← quant_image H.diffuse, image_image]
  rfl

theorem sel_mem (e : Side) {l z : ℝ} (hz : z ∈ Ioo 0 l) : e.select z (l - z) ∈ Ioo 0 l := by
  cases e
  · exact hz
  · exact ⟨sub_pos.2 hz.2, sub_lt_self _ hz.1⟩

theorem sel_sel (e : Side) (l z : ℝ) : e.select (e.select z (l - z)) (l - e.select z (l - z)) = z := by
  cases e
  · rfl
  · exact sub_sub_cancel l z

theorem z_bdry (H : Nice γ g) (e : Side) :
    ContinuousOn (Zip.zPt γ e g) (Ioo 0 (Zip.perim γ g)) ∧ Zip.zPt γ e g '' Ioo 0 (Zip.perim γ g) = range realPt := by
  have hc : Continuous fun z : ℝ => e.select z (Zip.perim γ g - z) := by
    cases e
    · exact continuous_id
    · exact continuous_const.sub continuous_id
  refine ⟨(bdry_cont H).comp hc.continuousOn fun z hz => sel_mem e hz, ?_⟩
  rw [← bdry_image H]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨_, sel_mem e hz, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, sel_mem e hv, congrArg (bdryPt γ g) (sel_sel e _ v)⟩

theorem rule_aff (H : Nice γ g) {a : ℝ} (b : ℝ) (ha : 0 < a) :
    rootLen γ (chg γ hWin (affChart a b) g) = (rootLen γ g).map fun x => (x - b) / a := by
  rw [aff_eq, H.rule a b 0 1 (by simpa using ha)]
  congr 1
  funext x
  simp [lineMob, sub_eq_add_neg]

theorem perim_aff (H : Nice γ g) {a : ℝ} (b : ℝ) (ha : 0 < a) : Zip.perim γ (chg γ hWin (affChart a b) g) = Zip.perim γ g := by
  unfold Zip.perim
  rw [rule_aff H b ha, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]

theorem bdry_chart (H : Nice γ g) {a : ℝ} (b : ℝ) (ha : 0 < a) (v : ℝ) :
    bdryPt γ g v = atInfinity (affChart a b) (bdryPt γ (chg γ hWin (affChart a b) g) v) := by
  have := (⟨H.fin⟩ : IsFiniteMeasure (rootLen γ g))
  have hu : rootLen γ (chg γ hWin (affChart a b) g) univ = rootLen γ g univ := by
    rw [rule_aff H b ha, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]
  have hI : ∀ x, rootLen γ (chg γ hWin (affChart a b) g) (Iic x) = rootLen γ g (Iic (a * x + b)) := fun x => by
    rw [rule_aff H b ha, Measure.map_apply (by fun_prop) measurableSet_Iic]
    congr 1
    ext y
    simp only [mem_preimage, mem_Iic, div_le_iff₀ ha]
    constructor <;> intro h <;> linarith
  unfold bdryPt
  rw [hu]
  split_ifs with hv
  · obtain ⟨h1, h2⟩ := quant_set (ν := rootLen γ g) (ENNReal.ofReal_pos.2 hv.1) hv.2
    set S := {x : ℝ | ENNReal.ofReal v ≤ rootLen γ g (Iic x)} with hS
    set T := {x : ℝ | ENNReal.ofReal v ≤ rootLen γ (chg γ hWin (affChart a b) g) (Iic x)} with hT
    have e1 : (fun x => a * x + b) '' T = S := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩; rw [hT, mem_ofPred_eq, hI] at hx; exact hx
      · intro hy
        refine ⟨(y - b) / a, ?_, by field_simp; ring⟩
        rw [hT, mem_ofPred_eq, hI, mul_div_cancel₀ _ ha.ne', sub_add_cancel]; exact hy
    have hm : Monotone fun x : ℝ => a * x + b := fun x y h => by
      have := mul_le_mul_of_nonneg_left h ha.le
      show a * x + b ≤ a * y + b
      linarith
    have n1 : T.Nonempty := by rw [← e1] at h1; exact h1.of_image
    have n2 : BddBelow T := by
      obtain ⟨m, hm'⟩ := h2
      refine ⟨(m - b) / a, fun x hx => ?_⟩
      have := hm' (e1 ▸ mem_image_of_mem _ hx)
      rw [div_le_iff₀ ha]; linarith
    have e2 : sInf S = a * sInf T + b := by
      rw [← e1]
      exact (hm.map_csInf_of_continuousAt (by fun_prop : Continuous fun x : ℝ => a * x + b).continuousAt n1 n2).symm
    rw [e2]
    show pt _ = pt _
    congr 1
    simp [affChart]
  · rfl

theorem z_chart (H : Nice γ g) (e : Side) {a : ℝ} (b : ℝ) (ha : 0 < a) (z : ℝ) :
    Zip.zPt γ e g z = atInfinity (affChart a b) (Zip.zPt γ e (chg γ hWin (affChart a b) g) z) := by
  unfold Zip.zPt
  rw [perim_aff H b ha]
  exact bdry_chart H b ha _

/-! ## Inverting the length along a bank -/

/-- The position at which the increasing function `B` reaches the value `y`, in `[0,∞]`. -/
def inv (B : ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ :=
  if ENNReal.ofReal y ≤ B 0 then 0
  else if ∃ x > 0, ENNReal.ofReal y ≤ B x then ENNReal.ofReal (sInf {x | 0 < x ∧ ENNReal.ofReal y ≤ B x}) else ⊤

theorem inv_at {B : ℝ → ℝ≥0∞} (hs : ∀ x x', 0 ≤ x → x < x' → B x < B x') {x : ℝ} (hx : 0 < x) :
    inv B (B x).toReal = ENNReal.ofReal x := by
  have h1 : ENNReal.ofReal (B x).toReal = B x := ENNReal.ofReal_toReal (hs x (x + 1) hx.le (by linarith)).ne_top
  unfold inv
  rw [h1, ite_eq_right (not_le.2 (hs 0 x le_rfl hx)), ite_eq_left ⟨x, hx, le_rfl⟩]
  congr 1
  exact IsLeast.csInf_eq ⟨⟨hx, le_rfl⟩, fun y hy => not_lt.1 fun h => not_lt.2 hy.2 (hs y x hy.1.le h)⟩

theorem inv_top {B : ℝ → ℝ≥0∞} (hs : ∀ x x', 0 ≤ x → x < x' → B x < B x') {C : ℝ≥0∞} (hB : ∀ x, B x ≤ C) {y : ℝ} (hy : C ≤ ENNReal.ofReal y) :
    inv B y = ⊤ := by
  have h1 : ∀ x, 0 ≤ x → ¬ ENNReal.ofReal y ≤ B x := fun x hx => not_le.2 ((hs x (x + 1) hx (by linarith)).trans_le ((hB _).trans hy))
  unfold inv
  rw [ite_eq_right (h1 0 le_rfl), ite_eq_right fun ⟨x, hx, h⟩ => h1 x hx.le h]

theorem inv_mono (B : ℝ → ℝ≥0∞) : Monotone (inv B) := fun y y' h => by
  have hy := ENNReal.ofReal_le_ofReal h
  unfold inv
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  all_goals first
    | exact zero_le
    | exact le_top
    | exact absurd (hy.trans ‹ENNReal.ofReal y' ≤ B 0›) ‹¬ ENNReal.ofReal y ≤ B 0›
    | skip
  · obtain ⟨x, hx, hx'⟩ := ‹∃ x > 0, ENNReal.ofReal y' ≤ B x›
    exact ENNReal.ofReal_le_ofReal (csInf_le_csInf ⟨0, fun z hz => hz.1.le⟩ ⟨x, hx, hx'⟩ fun z hz => ⟨hz.1, hy.trans hz.2⟩)
  · obtain ⟨x, hx, hx'⟩ := ‹∃ x > 0, ENNReal.ofReal y' ≤ B x›
    exact absurd ⟨x, hx, hy.trans hx'⟩ ‹¬ ∃ x > 0, ENNReal.ofReal y ≤ B x›

theorem inv_cont {B : ℝ → ℝ≥0∞} (hs : ∀ x x', 0 ≤ x → x < x' → B x < B x') {C : ℝ≥0∞} (hC : C ≠ ⊤) (hB : ∀ x, B x ≤ C) : Continuous (inv B) := by
  refine (inv_mono B).continuous_of_surjective fun v => ?_
  rcases eq_or_ne v ⊤ with rfl | hv
  · exact ⟨C.toReal, inv_top hs hB (ENNReal.ofReal_toReal hC).ge⟩
  rcases eq_or_ne v 0 with rfl | h0
  · exact ⟨0, ite_eq_left (by simp)⟩
  · exact ⟨_, (inv_at hs (ENNReal.toReal_pos h0 hv)).trans (ENNReal.ofReal_toReal hv)⟩

/-- The point of the bank `t` at distance `v` from the opening. -/
def toS (t : Side) (v : ℝ≥0∞) : Sph := if v = ⊤ then pole else realPt (t.sign * v.toReal)

theorem toS_cont (t : Side) : Continuous (toS t) := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  have h1 : ∀ w : ℝ≥0∞, w ≠ ⊤ → toS t w = realPt (t.sign * w.toReal) := fun w hw => ite_eq_right hw
  rcases eq_or_ne v ⊤ with rfl | hv
  · rw [continuousAt_iff_punctured_nhds]
    have h2 : toS t ⊤ = pole := ite_eq_left rfl
    rw [h2]
    have h3 : Tendsto (fun w : ℝ≥0∞ => w.toReal) (𝓝[≠] ⊤) atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (ENNReal.ofReal_lt_top (r := b)))] with w hw hb
      exact (ENNReal.ofReal_le_iff_le_toReal hw).1 (le_of_lt hb)
    have h4 : Tendsto (fun w : ℝ≥0∞ => ((t.sign * w.toReal : ℝ) : ℂ)) (𝓝[≠] ⊤) (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      refine h3.congr' (Eventually.of_forall fun w => ?_)
      show _ = ‖((t.sign * w.toReal : ℝ) : ℂ)‖
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      cases t <;> simp [Side.sign]
    have h5 : Tendsto (OnePoint.some : ℂ → OnePoint ℂ) (cocompact ℂ) (𝓝 OnePoint.infty) := by
      rw [← coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty
    refine (h5.comp h4).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw using (h1 w hw).symm
  · have h2 : ContinuousAt (fun w : ℝ≥0∞ => realPt (t.sign * w.toReal)) v :=
      realPt_cont.continuousAt.comp ((ENNReal.continuousAt_toReal hv).const_mul t.sign)
    refine h2.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hv] with w hw using (h1 w hw).symm

end MoT.S35S4A
