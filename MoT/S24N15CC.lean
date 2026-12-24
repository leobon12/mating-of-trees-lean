import MoT.Sk24tDef
import MoT.S04C1H

/-!
# 24.N15c, part C: area and length in the coordinate `e^L (ζ - e)`

`Good`: one event for the sample of a bead, for all maxima at once: area and length are good and multiplied by `e^{λm}`.
`zoom_area`, `zoom_len`: if the field `k` is, in the coordinate `e^L (ζ - e)`, a field `B` plus a continuous function `g` on `|z| < e^L`, then the image of
the area (length) of `k` is there `e^{λg}` times that of `B`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N15C

open MoT.Anc MoT.For MoT.Sk24t MoT.S06O2

variable {γ : ℝ}

/-! ## Measures -/

theorem push {E : Type} [MeasurableSpace E] {χ ψ : E → E} (hχ : Measurable χ) (h1 : ∀ x, χ (ψ x) = x) {μ ν : Measure E}
    {N W : Set E} (hN : MeasurableSet N) (hW : MeasurableSet W) (hWN : W ⊆ N) {d : E → ℝ≥0∞} (hμ : μ (χ ⁻¹' (N \ W)) = 0) (hν : ν (N \ W) = 0)
    (h : ∀ D ⊆ χ ⁻¹' W, MeasurableSet D → μ D = ((ν.restrict W).withDensity d) (χ '' D)) :
    (μ.map χ).restrict N = (ν.restrict N).withDensity d := by
  have hr : ν.restrict N = ν.restrict W := Measure.restrict_congr_set (by
    have : ∀ᵐ x ∂ν, x ∉ N \ W := measure_eq_zero_iff_ae_notMem.1 hν
    filter_upwards [this] with x hx
    exact propext ⟨fun h => by_contra fun h' => hx ⟨h, h'⟩, fun h => hWN h⟩)
  ext C hC
  rw [Measure.restrict_apply hC, Measure.map_apply hχ (hC.inter hN), hr]
  have e1 : μ (χ ⁻¹' (C ∩ N)) = μ (χ ⁻¹' (C ∩ W)) := by
    refine le_antisymm ?_ (measure_mono (preimage_mono (inter_subset_inter_right _ hWN)))
    refine (measure_mono (t := χ ⁻¹' (C ∩ W) ∪ χ ⁻¹' (N \ W)) fun x hx => ?_).trans ((measure_union_le _ _).trans (by rw [hμ, add_zero]))
    by_cases h : χ x ∈ W
    exacts [Or.inl ⟨hx.1, h⟩, Or.inr ⟨hx.2, h⟩]
  have e2 : χ '' (χ ⁻¹' (C ∩ W)) = C ∩ W := image_preimage_eq _ fun x => ⟨ψ x, h1 x⟩
  rw [e1, h _ (preimage_mono inter_subset_right) (hχ (hC.inter hW)), e2, withDensity_apply _ hC, withDensity_apply _ (hC.inter hW),
    Measure.restrict_restrict hC, Measure.restrict_restrict (hC.inter hW), inter_assoc, inter_self]

/-! ## The good event for the sample of a bead -/

structure Good (γ : ℝ) (s : TwoSided × HField) : Prop where
  two : GoodTwo s.1
  base : S04C1.Base γ s.2
  loc : Sk03.LocTest (latField γ s.2)
  edge : Sk03.EdgeTest {0}ᶜ (latField γ s.2)

theorem good_ae (hγ : γ ∈ Ioo 0 2) : ∀ᵐ s ∂fieldSample hWin latH, Good γ s := by
  have h1 := ae_of_ae_map (S04C1.aem_lat γ) (S03A2M.class_test.1 _ _ (S04C1.lat_class γ).1)
  have h2 := ae_of_ae_map (S04C1.aem_lat γ) (S03A2M.class_test.2.1 _ _ _ S04C1.flat0 (S04C1.lat_class γ).2)
  filter_upwards [S04C1.sample_ae hγ, Measure.quasiMeasurePreserving_snd.ae h1, Measure.quasiMeasurePreserving_snd.ae h2] with s a b c
    using ⟨a.1, a.2, b, c⟩

/-- 3.A2d: the Weyl rule for the length, for one good field. -/
theorem edge_add {U : Window} {J : Set ℝ} (hJ : FlatEdge U J) {h : Fld U} (H : Sk03.EdgeGood γ J h) {u : ℂ → ℝ}
    (hu : ContinuousOn u (points U ∪ onLine J)) : Sk03.EdgeGood γ J (h + regular U u) ∧
      edgeLen γ J (h + regular U u) = (edgeLen γ J h).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x)) := by
  have W := S03A2.edge_event hJ (γ := γ) (h := h) ⟨H.lim, H.bands⟩
  exact ⟨⟨(W.add u hu).lim, (W.add u hu).bands, S03A2M.class_test.2.2.2 U J h u hJ hu H.test⟩, W.weyl u hu⟩

variable {s : TwoSided × HField}

theorem Good.area (hγ : γ ∈ Ioo 0 2) (H : Good γ s) (d m : ℝ) : Sk03.AreaGood γ (beadOf γ d 2 (s, m)) := by
  rw [show beadOf γ d 2 (s, m) = _ from S04C1.bead_eq d H.two s.2 m]
  exact (S03A2M.area_add hγ ⟨H.base.area.self.lim, H.base.area.self.bands, H.loc⟩ ((S04C1.u_cont d m H.two).mono subset_union_left)).1

theorem Good.len (H : Good γ s) (d m : ℝ) : Sk03.EdgeGood γ {0}ᶜ (beadOf γ d 2 (s, m)) := by
  rw [show beadOf γ d 2 (s, m) = _ from S04C1.bead_eq d H.two s.2 m]
  exact (edge_add S04C1.flat0 ⟨H.base.edge.self.lim, H.base.edge.self.bands, H.edge⟩ (S04C1.u_cont d m H.two)).1

theorem dens_scale {E : Type} [MeasurableSpace E] (μ : Measure E) (lam m : ℝ) (w : E → ℝ) :
    (μ.withDensity fun x => ENNReal.ofReal (Real.exp (lam * (m + w x)))) =
      ENNReal.ofReal (Real.exp (lam * m)) • μ.withDensity fun x => ENNReal.ofReal (Real.exp (lam * (0 + w x))) := by
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1; funext x
  rw [Pi.smul_apply, smul_eq_mul, zero_add, S04C1.ofReal_split]

theorem Good.area_scale (H : Good γ s) (d m : ℝ) :
    qArea γ (beadOf γ d 2 (s, m)) = ENNReal.ofReal (Real.exp (γ * m)) • qArea γ (beadOf γ d 2 (s, 0)) := by
  have h : ∀ m, qArea γ (beadOf γ d 2 (s, m)) = (qArea γ (latField γ s.2)).withDensity
      fun z => ENNReal.ofReal (Real.exp (γ * (m + hat 2 d s.1 (Real.log ‖z‖)))) := fun m => by
    rw [show beadOf γ d 2 (s, m) = _ from S04C1.bead_eq d H.two s.2 m]
    exact H.base.area.weyl _ ((S04C1.u_cont d m H.two).mono subset_union_left)
  rw [h, h, dens_scale]

theorem Good.len_scale (H : Good γ s) (d m : ℝ) :
    qLen γ (beadOf γ d 2 (s, m)) = ENNReal.ofReal (Real.exp (γ / 2 * m)) • qLen γ (beadOf γ d 2 (s, 0)) := by
  have h : ∀ m, qLen γ (beadOf γ d 2 (s, m)) = (edgeLen γ {0}ᶜ (latField γ s.2)).withDensity
      fun x => ENNReal.ofReal (Real.exp (γ / 2 * (m + hat 2 d s.1 (Real.log ‖(x : ℂ)‖)))) := fun m => by
    rw [S04C1.qLen_eq, show beadOf γ d 2 (s, m) = _ from S04C1.bead_eq d H.two s.2 m]
    exact H.base.edge.weyl _ (S04C1.u_cont d m H.two)
  rw [h, h, dens_scale]

/-! ## The charts -/

/-- `ζ ↦ e^L (ζ - e)`. -/
def toTag (L : ℝ) : ℂ → ℂ := affChart (Real.exp L) (-(Real.exp L * Real.exp 1))
/-- The same on the line. -/
def toTagR (L x : ℝ) : ℝ := Real.exp L * (x - Real.exp 1)
def ofTagR (L x : ℝ) : ℝ := Real.exp (-L) * x + Real.exp 1

theorem toTag_eq (L : ℝ) (z : ℂ) : toTag L z = (Real.exp L : ℂ) * (z - (Real.exp 1 : ℝ)) := by
  unfold toTag affChart; push_cast; ring

theorem toTag_of (L : ℝ) (z : ℂ) : toTag L (affChart (Real.exp (-L)) (Real.exp 1) z) = z := by
  rw [toTag_eq]; unfold affChart
  rw [add_sub_cancel_right, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]

theorem of_toTag (L : ℝ) (z : ℂ) : affChart (Real.exp (-L)) (Real.exp 1) (toTag L z) = z := by
  rw [toTag_eq]; unfold affChart
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul, sub_add_cancel]

theorem toTagR_of (L x : ℝ) : toTagR L (ofTagR L x) = x := by
  unfold toTagR ofTagR
  rw [add_sub_cancel_right, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

theorem of_toTagR (L x : ℝ) : ofTagR L (toTagR L x) = x := by
  unfold toTagR ofTagR
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, sub_add_cancel]

theorem toTag_real (L x : ℝ) : toTag L x = (toTagR L x : ℂ) := by rw [toTag_eq]; unfold toTagR; push_cast; ring

theorem norm_toTag (L : ℝ) (z : ℂ) : ‖toTag L z‖ = Real.exp L * ‖z - (Real.exp 1 : ℝ)‖ := by
  rw [toTag_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem norm_toTagR (L x : ℝ) : ‖toTagR L x‖ = Real.exp L * |x - Real.exp 1| := by
  unfold toTagR; rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem toTag_ball {L : ℝ} {z : ℂ} : toTag L z ∈ Metric.ball 0 (Real.exp L) ↔ ‖z - (Real.exp 1 : ℝ)‖ < 1 := by
  rw [mem_ball_zero_iff, norm_toTag]; exact mul_lt_iff_lt_one_right (Real.exp_pos _)

theorem toTagR_ball {L x : ℝ} : toTagR L x ∈ Metric.ball 0 (Real.exp L) ↔ |x - Real.exp 1| < 1 := by
  rw [mem_ball_zero_iff, norm_toTagR]; exact mul_lt_iff_lt_one_right (Real.exp_pos _)

theorem conf_aff {a : ℝ} (ha : 0 < a) (b : ℝ) : Conf (affChart a b) hWin hWin where
  diff := ((differentiable_id.const_mul (a : ℂ)).add_const (b : ℂ)).differentiableOn
  inj := fun x _ y _ h => mul_right_injective₀ (Complex.ofReal_ne_zero.2 ha.ne') (add_right_cancel h)
  maps z hz := by
    have hz' : 0 < z.im := hz
    show 0 < ((a : ℂ) * z + b).im
    simpa using mul_pos ha hz'

theorem Conf.mono_maps {f : ℂ → ℂ} {U V V' U' : Window} (h : Conf f V U) (hV : V' ≤ V) (hm : MapsTo f (points V') (points U')) : Conf f V' U' :=
  ⟨h.diff.mono hV, h.inj.mono hV, hm⟩

/-- The half-disk of radius `e^L`. -/
abbrev bigW (L : ℝ) : Window := ballWin hWin (Real.exp L)
/-- The half-disk about the tag. -/
abbrev tagW : Window := halfBallW (Real.exp 1) 1

theorem points_bigW (L : ℝ) : points (bigW L) = Metric.ball 0 (Real.exp L) ∩ points hWin :=
  (Metric.isOpen_ball.inter hWin.isOpen : IsOpen (Metric.ball (0 : ℂ) (Real.exp L) ∩ points hWin)).interior_eq

theorem bigW_eq (L : ℝ) : bigW L = halfBallW 0 (Real.exp L) := by
  refine TopologicalSpace.Opens.ext ?_
  show points (bigW L) = Metric.ball ((0 : ℝ) : ℂ) (Real.exp L) ∩ points hWin
  rw [points_bigW, Complex.ofReal_zero]

theorem bigW_le (L : ℝ) : bigW L ≤ hWin := fun z hz => by
  have : z ∈ points (bigW L) := hz
  rw [points_bigW] at this; exact this.2

theorem im_toTag (L : ℝ) (z : ℂ) : (toTag L z).im = Real.exp L * z.im := by
  rw [toTag_eq, Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im, sub_zero]

theorem mem_tagW {L : ℝ} {z : ℂ} : toTag L z ∈ points (bigW L) ↔ z ∈ points tagW := by
  rw [points_bigW]
  refine and_congr (toTag_ball.trans (by rw [← dist_eq_norm]; rfl)) ?_
  show 0 < (toTag L z).im ↔ 0 < z.im
  rw [im_toTag]; exact mul_pos_iff_of_pos_left (Real.exp_pos _)

theorem conf_toTag (L : ℝ) : Conf (toTag L) tagW (bigW L) :=
  Conf.mono_maps (conf_aff (Real.exp_pos L) _) inf_le_right fun _ hz => mem_tagW.2 hz

/-- The field near the tag is the field `zoomFld` in the old coordinate. -/
theorem back (L : ℝ) (k : HField) : chg γ tagW (toTag L) (zoomFld γ L k) = restrictField tagW k := by
  have hψ := conf_aff (Real.exp_pos (-L)) (Real.exp 1)
  have hψ' : Conf (affChart (Real.exp (-L)) (Real.exp 1)) (bigW L) hWin := Conf.mono_maps hψ (bigW_le L) (hψ.maps.mono_left (bigW_le L))
  have hi : Conf id tagW hWin := ⟨differentiableOn_id, injOn_id _, fun _ hz => hz.2⟩
  unfold zoomFld
  rw [S03S2.rest_chg γ hψ (bigW_le L), chg_comp γ hψ' (conf_toTag L),
    show affChart (Real.exp (-L)) (Real.exp 1) ∘ toTag L = id from funext fun z => of_toTag L z]
  have := S03S2.rest_chg γ (f := id) (U := hWin) (V := hWin) (W := tagW) ⟨differentiableOn_id, injOn_id _, fun _ hz => hz⟩ inf_le_right k
  rw [← this, chg_id]

end MoT.S24N15C
