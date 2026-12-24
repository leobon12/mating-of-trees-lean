import MoT.Pf.S24_N7a
import MoT.Anc4Def
import MoT.Anc_3_text2Def

/-!
# 24.N7: the lifted bead measure (radial paths only)

The statements are those of the typed piece. The lift is written as the image of `a⁻¹ e^{-au} du` times the two-sided Brownian
motion on the line (`muW`); the density on `[-T, T]` and the shift invariance are Cameron-Martin and stationary increments.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S24_N7

/-- `a⁻¹ e^{-au} du`. -/
def expLift (a : ℝ) : Measure ℝ := volume.withDensity fun u => ENNReal.ofReal (a⁻¹ * Real.exp (-(a * u)))

/-- The lifted measure `Λ_a`. -/
def liftLaw (a : ℝ) : Measure C(ℝ, ℝ) :=
  ((expLift a).prod twoSided).map fun q => toR fun t => q.1 + twoBM 2 q.2 t - a * |t|

/-- The reference measure: Lebesgue for the value at zero, two-sided Brownian motion of variance rate two around it. -/
def liftRef : Measure C(ℝ, ℝ) :=
  (volume.prod twoSided).map fun q => toR fun t => q.1 + twoBM 2 q.2 t

instance (a : ℝ) : SFinite (expLift a) := by unfold expLift; infer_instance

/-! ## The lift over the line -/

/-- The path `u + √2 w + g`. -/
def chi (g : C(ℝ, ℝ)) (p : ℝ × C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun t => p.1 + √2 * p.2 t + g t, by fun_prop⟩

theorem meas_chi (g : C(ℝ, ℝ)) : Measurable (chi g) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  exact (measurable_fst.add ((((continuous_eval_const t).measurable).comp measurable_snd).const_mul _)).add_const _

def tri (a : ℝ) : C(ℝ, ℝ) := ⟨fun t => -(a * |t|), by fun_prop⟩

theorem toR_coe (F : C(ℝ, ℝ)) : toR F = F := by
  unfold toR
  rw [dif_pos F.continuous]
  ext t
  rfl

/-- The two half paths used by `twoBM`. -/
def prj (b : TwoSided) : HalfPath × HalfPath := (b.1, b.2.1 0)

theorem mp_prj : MeasurePreserving prj twoSided W2 := by
  unfold twoSided W2
  exact (MeasurePreserving.id wiener).prod
    ((measurePreserving_eval (fun _ : Fin 3 => wiener) 0).comp measurePreserving_fst)

theorem muW_eq : muW = twoSided.map (gc ∘ prj) := by
  unfold muW
  rw [← mp_prj.map_eq, Measure.map_map meas_gc mp_prj.measurable]

theorem base (m : Measure ℝ) [SFinite m] (g : C(ℝ, ℝ)) :
    (m.prod twoSided).map (fun q => toR fun t => q.1 + twoBM 2 q.2 t + g t) = (m.prod muW).map (chi g) := by
  have mf : Measurable (gc ∘ prj) := meas_gc.comp mp_prj.measurable
  have h1 : m.prod muW = (m.prod twoSided).map (Prod.map id (gc ∘ prj)) := by
    rw [muW_eq, ← Measure.map_prod_map m twoSided measurable_id mf, Measure.map_id]
  rw [h1, Measure.map_map (meas_chi g) (measurable_id.prodMap mf)]
  refine Measure.map_congr ?_
  have hz : ∀ᵐ q ∂m.prod twoSided, (prj q.2).1 0 = (prj q.2).2 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := m) (ν := twoSided)).ae (mp_prj.quasiMeasurePreserving.ae W2_eq)
  filter_upwards [hz] with q hq
  have e : (fun t => q.1 + twoBM 2 q.2 t + g t) = chi g (q.1, gc (prj q.2)) := by
    funext t
    change _ = q.1 + √2 * gc (prj q.2) t + g t
    rw [gc_apply hq]
    rfl
  change toR _ = chi g (q.1, gc (prj q.2))
  rw [e, toR_coe]

theorem liftLaw_eq (a : ℝ) : liftLaw a = ((expLift a).prod muW).map (chi (tri a)) := by
  rw [← base (expLift a) (tri a)]
  unfold liftLaw
  rfl

theorem liftRef_eq : liftRef = (volume.prod muW).map (chi 0) := by
  rw [← base volume 0]
  unfold liftRef
  congr 1
  funext q
  congr 1
  funext t
  simp

/-! ## The value at zero -/

theorem n7_value (a : ℝ) (ha : 0 < a) : (liftLaw a).map (fun X => X 0) = expLift a := by
  rw [liftLaw_eq, Measure.map_map (continuous_eval_const (0 : ℝ)).measurable (meas_chi _)]
  have : (fun X : C(ℝ, ℝ) => X 0) ∘ chi (tri a) =ᵐ[(expLift a).prod muW] Prod.fst := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := expLift a) (ν := muW)).ae muW_zero] with p hp
    change p.1 + √2 * p.2 0 + -(a * |(0 : ℝ)|) = p.1
    rw [hp]
    simp
  rw [Measure.map_congr this, Measure.map_fst_prod, measure_univ, one_smul]

/-! ## The density on `[-T, T]` -/

theorem withDensity_map' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) {f : α → β}
    (hf : Measurable f) {g : β → ℝ≥0∞} (hg : Measurable g) :
    (μ.map f).withDensity g = (μ.withDensity (g ∘ f)).map f := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hf hs, withDensity_apply _ (hf hs), setLIntegral_map hs hg hf]
  rfl

/-- The path `w + β min(|·|, T)`. -/
def driftLine (β T : ℝ) (w : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun t => w t + β * min |t| T, by fun_prop⟩

theorem meas_driftLine (β T : ℝ) : Measurable (driftLine β T) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  exact (continuous_eval_const t).measurable.add_const _

def densLine (β T : ℝ) (w : C(ℝ, ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (β * w T - β ^ 2 * T / 2)) * ENNReal.ofReal (Real.exp (β * w (-T) - β ^ 2 * T / 2))

theorem meas_densLine (β T : ℝ) : Measurable (densLine β T) :=
  ((((continuous_eval_const T).measurable.const_mul β).sub_const _).exp.ennreal_ofReal).mul
    ((((continuous_eval_const (-T)).measurable.const_mul β).sub_const _).exp.ennreal_ofReal)

theorem muW_driftLine (β T : ℝ) (hT : 0 ≤ T) : muW.withDensity (densLine β T) = muW.map (driftLine β T) := by
  set S := T.toNNReal with hS
  have hST : (S : ℝ) = T := Real.coe_toNNReal T hT
  have h1 : W2.withDensity (densLine β T ∘ gc) = W2.map (Prod.map (addDrift β S) (addDrift β S)) := by
    have e : densLine β T ∘ gc =ᵐ[W2] fun z => dens β S z.1 * dens β S z.2 := by
      filter_upwards [W2_eq] with z hz
      have a1 : gc z T = z.1 S := by
        rw [gc_apply hz]
        unfold val
        rw [if_pos hT]
      have a2 : gc z (-T) = z.2 S := by
        rw [gc_apply hz]
        unfold val
        split_ifs with h
        · have h0 : T = 0 := by linarith
          have hS0 : S = 0 := by rw [hS, h0, Real.toNNReal_zero]
          rw [h0, neg_zero, Real.toNNReal_zero, hS0, hz]
        · rw [neg_neg]
      change densLine β T (gc z) = _
      unfold densLine dens
      rw [a1, a2, hST]
    rw [withDensity_congr_ae e]
    unfold W2
    rw [← prod_withDensity (meas_dens β S) (meas_dens β S), wiener_tilt,
      Measure.map_prod_map wiener wiener (meas_addDrift β S) (meas_addDrift β S)]
  unfold muW
  rw [withDensity_map' _ meas_gc (meas_densLine β T), h1,
    Measure.map_map meas_gc ((meas_addDrift β S).prodMap (meas_addDrift β S)),
    Measure.map_map (meas_driftLine β T) meas_gc]
  refine Measure.map_congr ?_
  filter_upwards [W2_eq] with z hz
  have hz' : (addDrift β S z.1) 0 = (addDrift β S z.2) 0 := by
    change z.1 0 + _ = z.2 0 + _
    rw [hz]
  ext t
  change gc (addDrift β S z.1, addDrift β S z.2) t = gc z t + β * min |t| T
  rw [gc_apply (z := (addDrift β S z.1, addDrift β S z.2)) hz', gc_apply hz]
  unfold val
  split_ifs with h
  · change z.1 t.toNNReal + β * min (t.toNNReal : ℝ) S = _
    rw [Real.coe_toNNReal t h, hST, abs_of_nonneg h]
  · have h' : t < 0 := not_le.mp h
    change z.2 (-t).toNNReal + β * min ((-t).toNNReal : ℝ) S = _
    rw [Real.coe_toNNReal (-t) (by linarith), hST, abs_of_neg h']

theorem n7_density (a : ℝ) (ha : 0 < a) (T : ℝ) (hT : 0 ≤ T) :
    (liftLaw a).map (ContinuousMap.restrict (Icc (-T) T)) =
      (liftRef.withDensity fun X =>
          ENNReal.ofReal (a⁻¹ * Real.exp (-(a / 2) * (X (-T) + X T) - a ^ 2 * T / 2))).map
        (ContinuousMap.restrict (Icc (-T) T)) := by
  set β : ℝ := -(a * √2 / 2) with hβ
  have hr : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  set ρ : C(ℝ, ℝ) → ℝ≥0∞ := fun X =>
    ENNReal.ofReal (a⁻¹ * Real.exp (-(a / 2) * (X (-T) + X T) - a ^ 2 * T / 2)) with hρdef
  have hρ : Measurable ρ :=
    ((((((continuous_eval_const (-T)).measurable.add (continuous_eval_const T).measurable).const_mul _).sub_const
      _).exp).const_mul _).ennreal_ofReal
  have hf : Measurable fun u : ℝ => ENNReal.ofReal (a⁻¹ * Real.exp (-(a * u))) := by fun_prop
  have key : liftRef.withDensity ρ =
      ((expLift a).prod muW).map (chi 0 ∘ Prod.map id (driftLine β T)) := by
    rw [liftRef_eq, withDensity_map' _ (meas_chi 0) hρ]
    have e : ρ ∘ chi 0 = fun p : ℝ × C(ℝ, ℝ) =>
        ENNReal.ofReal (a⁻¹ * Real.exp (-(a * p.1))) * densLine β T p.2 := by
      funext p
      change ENNReal.ofReal (a⁻¹ * Real.exp (-(a / 2) * ((p.1 + √2 * p.2 (-T) + 0) + (p.1 + √2 * p.2 T + 0))
        - a ^ 2 * T / 2)) = _
      unfold densLine
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity), mul_assoc,
        ← Real.exp_add, ← Real.exp_add]
      congr 3
      rw [hβ]
      linear_combination (a ^ 2 * T / 4) * hr
    have h2 : (volume.prod muW).withDensity (ρ ∘ chi 0) = (expLift a).prod (muW.map (driftLine β T)) := by
      rw [e, ← prod_withDensity hf (meas_densLine β T), muW_driftLine β T hT]
      rfl
    have h3 : (expLift a).prod (muW.map (driftLine β T)) =
        ((expLift a).prod muW).map (Prod.map id (driftLine β T)) := by
      rw [← Measure.map_prod_map (expLift a) muW measurable_id (meas_driftLine β T), Measure.map_id]
    rw [h2, h3, Measure.map_map (meas_chi 0) (measurable_id.prodMap (meas_driftLine β T))]
  have mr : Measurable (ContinuousMap.restrict (Icc (-T) T) : C(ℝ, ℝ) → C(Icc (-T) T, ℝ)) :=
    (ContinuousMap.continuous_restrict _).measurable
  rw [key, liftLaw_eq, Measure.map_map mr (meas_chi _),
    Measure.map_map mr ((meas_chi 0).comp (measurable_id.prodMap (meas_driftLine β T)))]
  congr 1
  funext p
  ext t
  change p.1 + √2 * p.2 t + -(a * |(t : ℝ)|) = p.1 + √2 * (p.2 t + β * min |(t : ℝ)| T) + 0
  have ht : |(t : ℝ)| ≤ T := abs_le.mpr t.2
  rw [min_eq_left ht, hβ]
  linear_combination (a * |(t : ℝ)| / 2) * hr

/-! ## Shift invariance -/

theorem expLift_preimage (a c : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    expLift a ((fun u => u + c) ⁻¹' B) = ENNReal.ofReal (Real.exp (a * c)) * expLift a B := by
  have hf : Measurable fun u : ℝ => ENNReal.ofReal (a⁻¹ * Real.exp (-(a * u))) := by fun_prop
  unfold expLift
  rw [withDensity_apply _ (hB.preimage (measurable_add_const c)), withDensity_apply _ hB,
    ← lintegral_const_mul _ hf, ← lintegral_indicator (hB.preimage (measurable_add_const c)),
    ← lintegral_indicator hB]
  rw [← lintegral_add_right_eq_self (μ := volume)
    (B.indicator fun v => ENNReal.ofReal (Real.exp (a * c)) * ENNReal.ofReal (a⁻¹ * Real.exp (-(a * v)))) c]
  refine lintegral_congr fun u => ?_
  by_cases h : u + c ∈ B
  · rw [indicator_of_mem (show u ∈ (fun u => u + c) ⁻¹' B from h), indicator_of_mem h,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  · rw [indicator_of_notMem (show u ∉ (fun u => u + c) ⁻¹' B from h), indicator_of_notMem h]

theorem shear (a : ℝ) (ν : Measure C(ℝ, ℝ)) [SFinite ν] {h : C(ℝ, ℝ) → ℝ} (mh : Measurable h) :
    ((expLift a).prod ν).map (fun p => (p.1 + h p.2, p.2)) =
      (expLift a).prod (ν.withDensity fun w => ENNReal.ofReal (Real.exp (a * h w))) := by
  have me : Measurable fun w => ENNReal.ofReal (Real.exp (a * h w)) := (mh.const_mul a).exp.ennreal_ofReal
  have ms : Measurable fun p : ℝ × C(ℝ, ℝ) => (p.1 + h p.2, p.2) :=
    (measurable_fst.add (mh.comp measurable_snd)).prodMk measurable_snd
  ext A hA
  rw [Measure.map_apply ms hA, Measure.prod_apply_symm (hA.preimage ms), Measure.prod_apply_symm hA,
    lintegral_withDensity_eq_lintegral_mul _ me (measurable_measure_prodMk_right hA)]
  refine lintegral_congr fun w => ?_
  change expLift a ((fun u => u + h w) ⁻¹' ((fun u => (u, w)) ⁻¹' A)) = _
  rw [expLift_preimage a (h w) (measurable_prodMk_right hA)]
  rfl

/-- The path `w + β min(·⁺, s)`. -/
def driftPos (β s : ℝ) (w : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun t => w t + β * min (max t 0) s, by fun_prop⟩

theorem meas_driftPos (β s : ℝ) : Measurable (driftPos β s) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  exact (continuous_eval_const t).measurable.add_const _

theorem muW_driftPos (β s : ℝ) (hs : 0 ≤ s) :
    muW.withDensity (fun w => ENNReal.ofReal (Real.exp (β * w s - β ^ 2 * s / 2))) = muW.map (driftPos β s) := by
  set S := s.toNNReal with hS
  have hSs : (S : ℝ) = s := Real.coe_toNNReal s hs
  have md : Measurable fun w : C(ℝ, ℝ) => ENNReal.ofReal (Real.exp (β * w s - β ^ 2 * s / 2)) :=
    (((continuous_eval_const s).measurable.const_mul β).sub_const _).exp.ennreal_ofReal
  have h1 : W2.withDensity ((fun w : C(ℝ, ℝ) => ENNReal.ofReal (Real.exp (β * w s - β ^ 2 * s / 2))) ∘ gc)
      = W2.map (Prod.map (addDrift β S) id) := by
    have e : (fun w : C(ℝ, ℝ) => ENNReal.ofReal (Real.exp (β * w s - β ^ 2 * s / 2))) ∘ gc
        =ᵐ[W2] fun z => dens β S z.1 := by
      filter_upwards [W2_eq] with z hz
      have a1 : gc z s = z.1 S := by
        rw [gc_apply hz]
        unfold val
        rw [if_pos hs]
      change ENNReal.ofReal (Real.exp (β * gc z s - β ^ 2 * s / 2)) = _
      unfold dens
      rw [a1, hSs]
    rw [withDensity_congr_ae e]
    unfold W2
    rw [← prod_withDensity_left (meas_dens β S), wiener_tilt,
      ← Measure.map_prod_map wiener wiener (meas_addDrift β S) measurable_id, Measure.map_id]
  unfold muW
  rw [withDensity_map' _ meas_gc md, h1, Measure.map_map meas_gc ((meas_addDrift β S).prodMap measurable_id),
    Measure.map_map (meas_driftPos β s) meas_gc]
  refine Measure.map_congr ?_
  filter_upwards [W2_eq] with z hz
  have hz' : (addDrift β S z.1) 0 = z.2 0 := by
    change z.1 0 + β * min 0 (S : ℝ) = z.2 0
    rw [min_eq_left S.coe_nonneg, mul_zero, add_zero, hz]
  ext t
  change gc (addDrift β S z.1, z.2) t = gc z t + β * min (max t 0) s
  rw [gc_apply (z := (addDrift β S z.1, z.2)) hz', gc_apply hz]
  unfold val
  split_ifs with h
  · change z.1 t.toNNReal + β * min (t.toNNReal : ℝ) S = _
    rw [Real.coe_toNNReal t h, hSs, max_eq_left h]
  · have h' : t < 0 := not_le.mp h
    rw [max_eq_right h'.le, min_eq_left hs, mul_zero, add_zero]

/-- The path seen from the time `s`, as a map of paths. -/
def shiftC (s : ℝ) (X : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun t => X (t + s), by fun_prop⟩

theorem meas_shiftC (s : ℝ) : Measurable (shiftC s) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  exact (continuous_eval_const (t + s)).measurable

theorem tri_id (t s : ℝ) (hs : 0 ≤ s) : 2 * min (max (t + s) 0) s - |t + s| - s = -|t| := by
  rcases le_or_gt 0 t with h | h
  · rw [max_eq_left (by linarith), min_eq_right (by linarith), abs_of_nonneg h, abs_of_nonneg (by linarith)]
    ring
  · rcases le_or_gt 0 (t + s) with h2 | h2
    · rw [max_eq_left h2, min_eq_left (by linarith), abs_of_neg h, abs_of_nonneg h2]
      ring
    · rw [max_eq_right h2.le, min_eq_left hs, abs_of_neg h, abs_of_neg h2]
      ring

theorem shift_pos (a s : ℝ) (hs : 0 ≤ s) : (liftLaw a).map (shiftC s) = liftLaw a := by
  have hr : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  set β : ℝ := a * √2 with hβ
  set h : C(ℝ, ℝ) → ℝ := fun w => √2 * w s - a * s with hh
  have mh : Measurable h := ((continuous_eval_const s).measurable.const_mul _).sub_const _
  set Φ : ℝ × C(ℝ, ℝ) → C(ℝ, ℝ) := fun p =>
    ⟨fun t => p.1 + √2 * (p.2 (t + s) - p.2 s) - a * |t + s| + a * s, by fun_prop⟩ with hΦ
  have mΦ : Measurable Φ := by
    rw [ContinuousMap.measurable_iff_eval]
    intro t
    exact ((measurable_fst.add ((((continuous_eval_const (t + s)).measurable.comp measurable_snd).sub
      ((continuous_eval_const s).measurable.comp measurable_snd)).const_mul _)).sub_const _).add_const _
  have ms : Measurable fun p : ℝ × C(ℝ, ℝ) => (p.1 + h p.2, p.2) :=
    (measurable_fst.add (mh.comp measurable_snd)).prodMk measurable_snd
  have e1 : shiftC s ∘ chi (tri a) = Φ ∘ fun p => (p.1 + h p.2, p.2) := by
    funext p
    ext t
    change p.1 + √2 * p.2 (t + s) + -(a * |t + s|) =
      p.1 + (√2 * p.2 s - a * s) + √2 * (p.2 (t + s) - p.2 s) - a * |t + s| + a * s
    ring
  have e2 : Φ ∘ Prod.map id (driftPos β s) = chi (tri a) ∘ Prod.map id (incr s) := by
    funext p
    ext t
    change p.1 + √2 * ((p.2 (t + s) + β * min (max (t + s) 0) s) - (p.2 s + β * min (max s 0) s))
      - a * |t + s| + a * s = p.1 + √2 * (p.2 (t + s) - p.2 s) + -(a * |t|)
    rw [max_eq_left hs, min_self, hβ]
    linear_combination (a * (min (max (t + s) 0) s - s)) * hr + a * tri_id t s hs
  have e3 : muW.withDensity (fun w => ENNReal.ofReal (Real.exp (a * h w))) = muW.map (driftPos β s) := by
    rw [← muW_driftPos β s hs]
    congr 1
    funext w
    congr 2
    rw [hh, hβ]
    change a * (√2 * w s - a * s) = a * √2 * w s - (a * √2) ^ 2 * s / 2
    linear_combination (a ^ 2 * s / 2) * hr
  have h4 : (expLift a).prod (muW.map (driftPos β s)) =
      ((expLift a).prod muW).map (Prod.map id (driftPos β s)) := by
    rw [← Measure.map_prod_map (expLift a) muW measurable_id (meas_driftPos β s), Measure.map_id]
  have h5 : ((expLift a).prod muW).map (Prod.map id (incr s)) = (expLift a).prod muW := by
    rw [← Measure.map_prod_map (expLift a) muW measurable_id (meas_incr s), Measure.map_id, muW_incr]
  rw [liftLaw_eq, Measure.map_map (meas_shiftC s) (meas_chi _), e1, ← Measure.map_map mΦ ms, shear a muW mh, e3, h4,
    Measure.map_map mΦ (measurable_id.prodMap (meas_driftPos β s)), e2,
    ← Measure.map_map (meas_chi _) (measurable_id.prodMap (meas_incr s)), h5]

theorem n7_shift (a : ℝ) (ha : 0 < a) (s : ℝ) : (liftLaw a).map (fun X => toR fun t => X (t + s)) = liftLaw a := by
  have e : (fun X : C(ℝ, ℝ) => toR fun t => X (t + s)) = shiftC s := funext fun X => toR_coe (shiftC s X)
  rw [e]
  rcases le_or_gt 0 s with h | h
  · exact shift_pos a s h
  · have h1 := shift_pos a (-s) (by linarith)
    conv_lhs => rw [← h1]
    rw [Measure.map_map (meas_shiftC s) (meas_shiftC (-s))]
    have : shiftC s ∘ shiftC (-s) = id := by
      funext X
      ext t
      change X (t + s + -s) = X t
      rw [add_neg_cancel_right]
    rw [this, Measure.map_id]

end MoT.Pf.S24_N7
