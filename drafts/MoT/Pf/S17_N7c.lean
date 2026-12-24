import MoT.Pf.S17_N7b
import MoT.SrfGroup
import MoT.Anc_3_text
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N21_2
import IGBlueprint.Lib.PlaneFieldChartCore

/-!
# 17.N17.7: the area clock and the path under dilations and added constants

The area of `(h + b) ∘ (a ·) + Q log |a|` is `e^{γ b}` times the area of `h` read through `a ·`. From this: the clock of `h + b`,
the clock of the dilated field along the dilated path, and the decorated field of the dilated pair.

Rests on 3.1 (`MoT.Anc.anc_3_1`, the rule of the area) and on `MoT.Anc.anc_3_text_fields` (the field of the cone belongs to its class).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S17_N7

open MoT MoT.Sfc MoT.Anc

/-! ### The area -/

theorem restr_eq (γ : ℝ) {U V : Window} (hVU : V ≤ U) (h : Fld U) : restrictField V h = chg γ V id h := by
  unfold chg
  rw [Lib.N21_2Fin.pullAdd_congr_window (b := fun _ => 0) h (fun _ _ => rfl)
    (fun z _ => by simp [corr, deriv_id]), Lib.N21_2.pullAdd_id_restrict hVU]

theorem chg_shift' {γ : ℝ} {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) (h : Fld U) (c : ℝ) :
    chg γ V f (shift h c) = shift (chg γ V f h) c := by
  have := Lib.PlaneTurn.pullAdd_shift hf.diff hf.inj hf.maps
    (g := corr γ f) (g' := corr γ f) (hf.corr_cont γ) c 0 (fun z _ => by simp) h
  simpa [chg] using this

theorem conf_id : Conf id deletedPlane ⊤ :=
  ⟨differentiableOn_id, injOn_id _, fun _ _ => trivial⟩

theorem conf_mul_top {a : ℂ} (ha : a ≠ 0) : Conf (mulChart a) deletedPlane ⊤ :=
  ⟨(differentiable_id.const_mul a).differentiableOn, (mul_right_injective₀ ha).injOn, fun _ _ => trivial⟩

theorem conf_mul_del {a : ℂ} (ha : a ≠ 0) : Conf (mulChart a) deletedPlane deletedPlane :=
  ⟨(differentiable_id.const_mul a).differentiableOn, (mul_right_injective₀ ha).injOn, fun z hz => by
    rw [points_deleted] at hz ⊢
    exact mul_ne_zero ha hz⟩

theorem restr_chg (γ : ℝ) {a : ℂ} (ha : a ≠ 0) (b : ℝ) (g : PlaneField) :
    restrictField deletedPlane (chg γ ⊤ (mulChart a) (shift g b)) =
      chg γ deletedPlane (mulChart a) (shift (restrictField deletedPlane g) b) := by
  have e1 : restrictField deletedPlane (chg γ ⊤ (mulChart a) (shift g b)) =
      chg γ deletedPlane (mulChart a) (shift g b) := by
    rw [restr_eq γ le_top, chg_comp γ (conf_mul_plane ha) conf_id]
    rfl
  have e2 : chg γ deletedPlane (mulChart a) (restrictField deletedPlane g) =
      chg γ deletedPlane (mulChart a) g := by
    rw [restr_eq γ le_top, chg_comp γ conf_id (conf_mul_del ha)]
    rfl
  rw [e1, chg_shift' (conf_mul_top ha), chg_shift' (conf_mul_del ha), e2]

/-- The area of the moved field is the moved area. -/
def Moves (γ : ℝ) (g : PlaneField) : Prop :=
  ∀ a : ℂ, a ≠ 0 → ∀ b : ℝ, ∀ B : Set ℂ, MeasurableSet B →
    planeArea γ (chg γ ⊤ (mulChart a) (shift g b)) B =
      ENNReal.ofReal (Real.exp (γ * b)) * planeArea γ g (mulChart a '' B)

theorem moves_of_areaRule {γ : ℝ} {g : PlaneField}
    (hg : AreaRule γ deletedPlane (restrictField deletedPlane g)) : Moves γ g := by
  intro a ha b B hB
  have key := (hg (fun _ => b) continuousOn_const deletedPlane (mulChart a) (conf_mul_del ha)).2.2
    (B ∩ points deletedPlane) inter_subset_right (hB.inter deletedPlane.isOpen.measurableSet)
  have e1 : planeArea γ (chg γ ⊤ (mulChart a) (shift g b)) B =
      planeArea γ (chg γ ⊤ (mulChart a) (shift g b)) (B ∩ points deletedPlane) := by
    refine (measure_inter_conull ?_).symm
    rw [points_deleted, compl_compl]
    exact planeArea_zero γ _
  have e2 : planeArea γ g (mulChart a '' (B ∩ points deletedPlane)) = planeArea γ g (mulChart a '' B) := by
    have : mulChart a '' (B ∩ points deletedPlane) = mulChart a '' B ∩ ({0} : Set ℂ)ᶜ := by
      rw [points_deleted]
      ext z
      constructor
      · rintro ⟨w, ⟨hw, hw0⟩, rfl⟩
        exact ⟨mem_image_of_mem _ hw, mul_ne_zero ha hw0⟩
      · rintro ⟨⟨w, hw, rfl⟩, h0⟩
        exact ⟨w, ⟨hw, fun e => h0 (by simp [mulChart, show w = 0 from e])⟩, rfl⟩
    rw [this]
    refine measure_inter_conull ?_
    rw [compl_compl]
    exact planeArea_zero γ _
  rw [e1, ← e2]
  unfold planeArea
  rw [restr_chg γ ha]
  exact key.trans (setLIntegral_const _ _)

theorem ae_moves {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : ∀ᵐ g ∂coneField γ (4 - γ ^ 2), Moves γ g := by
  have hW : (0 : ℝ) < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  have hm := ((anc_3_text_fields hγ).2.2.2.2.2.2.2 _ hW).1.1
  have key : ∀ U : Window, U = deletedPlane →
      LocGFF U ((coneField γ (4 - γ ^ 2)).map (restrictField U)) →
      LocGFF deletedPlane ((coneField γ (4 - γ ^ 2)).map (restrictField deletedPlane)) := by
    rintro U rfl h
    exact h
  have e : offMarks ![0] = deletedPlane := by
    unfold offMarks deletedPlane
    congr 2
    simp
  have h1 := (anc_3_1 hγ).1 deletedPlane _ (key _ e hm)
  have h2 := ae_of_ae_map (Lib.N2_3R.measurable_restrictField (U := ⊤) (V := deletedPlane) le_top).aemeasurable h1
  filter_upwards [h2] with g hg
  exact moves_of_areaRule hg

theorem mulChart_one : mulChart 1 = id := funext fun z => one_mul z

theorem Moves.area_shift {γ : ℝ} {g : PlaneField} (hg : Moves γ g) (b : ℝ) {B : Set ℂ} (hB : MeasurableSet B) :
    planeArea γ (shift g b) B = ENNReal.ofReal (Real.exp (γ * b)) * planeArea γ g B := by
  have := hg 1 one_ne_zero b B hB
  rwa [mulChart_one, chg_id, image_id] at this

theorem Moves.area_chg {γ : ℝ} {g : PlaneField} (hg : Moves γ g) {a : ℂ} (ha : a ≠ 0) {B : Set ℂ}
    (hB : MeasurableSet B) : planeArea γ (chg γ ⊤ (mulChart a) g) B = planeArea γ g (mulChart a '' B) := by
  have := hg a ha 0 B hB
  rwa [Lib.N21_2.shift_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul] at this

theorem Moves.shift {γ : ℝ} {g : PlaneField} (hg : Moves γ g) (b : ℝ) : Moves γ (IGBlueprint.shift g b) := by
  intro a ha b' B hB
  have hm : MeasurableSet (mulChart a '' B) :=
    (MeasurableEquiv.mulLeft₀ a ha).measurableEmbedding.measurableSet_image.2 hB
  rw [Lib.N21_2.shift_shift, hg a ha (b + b') B hB, hg.area_shift b hm, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 3
  ring

/-! ### The clock -/

theorem measurableSet_interval {c : Contour} (hc : Continuous c.η) (s t : ℝ) : MeasurableSet (c.interval s t) :=
  (isCompact_Icc.image hc).measurableSet

theorem good_shift {γ : ℝ} {g : PlaneField} {c : Contour} (hg : Moves γ g) (hc : Good γ g c) (b : ℝ) :
    Good γ (shift g b) c ∧
      quantumCurve γ (shift g b) c = retime (quantumCurve γ g c) (fun t => Real.exp (-γ * b) * t) := by
  obtain ⟨hp, τ, hτ⟩ := hc
  set e : ℝ := Real.exp (γ * b) with he
  have he0 : 0 < e := Real.exp_pos _
  let τ' : ℝ ≃o ℝ := τ.trans (OrderIso.mulLeft₀ e he0)
  have hτ' : ∀ t, τ' t = clock (planeArea γ (shift g b)) c t := by
    intro t
    have key : ∀ s u, (planeArea γ (shift g b) (c.interval s u)).toReal =
        e * (planeArea γ g (c.interval s u)).toReal := fun s u => by
      rw [hg.area_shift b (measurableSet_interval hp.1 s u), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    change e * τ t = _
    rw [hτ]
    unfold clock
    split_ifs
    · rw [key]
    · rw [key, mul_neg]
  refine ⟨⟨hp, τ', hτ'⟩, ?_⟩
  rw [quantumCurve_eq τ' hτ', quantumCurve_eq τ hτ]
  have e1 : ∀ t, τ'.symm t = τ.symm (Real.exp (-γ * b) * t) := fun t => by
    refine τ'.injective ?_
    rw [τ'.apply_symm_apply]
    change t = e * τ (τ.symm _)
    rw [τ.apply_symm_apply, he, ← mul_assoc, ← Real.exp_add, show γ * b + -γ * b = 0 by ring, Real.exp_zero,
      one_mul]
  unfold retime
  congr 1
  funext t
  simp only [Function.comp, e1]

/-- The path dilated by `a⁻¹` in the clock of its area. -/
def dil (a : ℂ) (c : Contour) : Contour := retime (dilate a⁻¹ c) (fun t => Complex.normSq a * t)

theorem image_inv_mul {a : ℂ} (ha : a ≠ 0) (s : Set ℂ) : mulChart a '' (mulChart a⁻¹ '' s) = s := by
  rw [image_image]
  simp [mulChart, ha]

theorem interval_dil (a : ℂ) (c : Contour) (s t : ℝ) :
    (dil a c).interval s t = mulChart a⁻¹ '' c.interval (Complex.normSq a * s) (Complex.normSq a * t) ∨ a = 0 := by
  by_cases ha : a = 0
  · exact Or.inr ha
  refine Or.inl ?_
  have hn : 0 < Complex.normSq a := Complex.normSq_pos.2 ha
  have e : (fun u => Complex.normSq a * u) '' Icc s t = Icc (Complex.normSq a * s) (Complex.normSq a * t) :=
    (OrderIso.mulLeft₀ _ hn).image_Icc s t
  unfold Contour.interval
  rw [← e, image_image, image_image]
  rfl

theorem proper_dilate {c : Contour} (hc : c.proper) {a : ℂ} (ha : a ≠ 0) : (dilate a c).proper := by
  rw [proper_iff] at hc ⊢
  have h : Tendsto (fun z : ℂ => a * z) (cocompact ℂ) (cocompact ℂ) :=
    (Homeomorph.mulLeft₀ a ha).isClosedEmbedding.tendsto_cocompact
  exact ⟨continuous_const.mul hc.1, h.comp hc.2.1, h.comp hc.2.2⟩

theorem good_dil {γ : ℝ} {g : PlaneField} {c : Contour} (hg : Moves γ g) (hc : Good γ g c) {a : ℂ} (ha : a ≠ 0) :
    Good γ (chg γ ⊤ (mulChart a) g) (dil a c) ∧
      quantumCurve γ (chg γ ⊤ (mulChart a) g) (dil a c) = dilate a⁻¹ (quantumCurve γ g c) := by
  obtain ⟨hp, τ, hτ⟩ := hc
  set n : ℝ := Complex.normSq a with hn
  have hn0 : 0 < n := Complex.normSq_pos.2 ha
  have hp' : (dil a c).proper :=
    proper_retime (proper_dilate hp (inv_ne_zero ha)) (OrderIso.mulLeft₀ n hn0)
  let τ' : ℝ ≃o ℝ := (OrderIso.mulLeft₀ n hn0).trans τ
  have hτ' : ∀ t, τ' t = clock (planeArea γ (chg γ ⊤ (mulChart a) g)) (dil a c) t := by
    intro t
    have key : ∀ s u, planeArea γ (chg γ ⊤ (mulChart a) g) ((dil a c).interval s u) =
        planeArea γ g (c.interval (n * s) (n * u)) := fun s u => by
      rw [hg.area_chg ha (measurableSet_interval hp'.1 s u), (interval_dil a c s u).resolve_right ha,
        image_inv_mul ha]
    change τ (n * t) = _
    rw [hτ]
    unfold clock
    have hs : 0 ≤ n * t ↔ 0 ≤ t := mul_nonneg_iff_of_pos_left hn0
    by_cases ht : 0 ≤ t
    · rw [if_pos (hs.2 ht), if_pos ht, key, mul_zero]
    · rw [if_neg (mt hs.1 ht), if_neg ht, key, mul_zero]
  refine ⟨⟨hp', τ', hτ'⟩, ?_⟩
  rw [quantumCurve_eq τ' hτ', quantumCurve_eq τ hτ]
  have e1 : ∀ t, n * τ'.symm t = τ.symm t := fun t => by
    refine τ.injective ?_
    rw [τ.apply_symm_apply]
    exact τ'.apply_symm_apply t
  unfold retime dil dilate
  congr 1
  funext t
  simp only [retime, Function.comp]
  rw [← hn, e1]

/-- For a curve in its area clock the dilated curve reparametrized by area is `dil`. -/
theorem clocked_dil {c : Contour} (hc : c.atArea) {a : ℂ} (ha : a ≠ 0) :
    clocked volume (dilate a⁻¹ c) = dil a c := by
  set m : ℝ := Complex.normSq a⁻¹ with hm
  have hm0 : 0 < m := Complex.normSq_pos.2 (inv_ne_zero ha)
  have hvol : ∀ s : Set ℂ, volume (mulChart a⁻¹ '' s) = ENNReal.ofReal m * volume s := fun s => by
    have h := Measure.addHaar_image_linearMap (volume : Measure ℂ) (LinearMap.mulLeft ℝ a⁻¹) s
    have hd : LinearMap.det (LinearMap.mulLeft ℝ a⁻¹) = m := by
      rw [hm, ← Algebra.norm_complex_apply, Algebra.norm_apply]
      rfl
    rw [hd, abs_of_pos hm0] at h
    exact h
  have hτ : ∀ t, OrderIso.mulLeft₀ m hm0 t = clock volume (dilate a⁻¹ c) t := by
    intro t
    have key : ∀ s u : ℝ, s ≤ u → (volume ((dilate a⁻¹ c).interval s u)).toReal = m * (u - s) := fun s u hsu => by
      have e : (dilate a⁻¹ c).interval s u = mulChart a⁻¹ '' c.interval s u := by
        unfold Contour.interval
        rw [image_image]
        rfl
      rw [e, hvol, hc.2.2 s u hsu, ENNReal.toReal_mul, ENNReal.toReal_ofReal hm0.le,
        ENNReal.toReal_ofReal (sub_nonneg.2 hsu)]
    change m * t = _
    unfold clock
    split_ifs with ht
    · rw [key 0 t ht, sub_zero]
    · rw [key t 0 (not_le.1 ht).le]
      ring
  unfold clocked dil
  have e : clock volume (dilate a⁻¹ c) = OrderIso.mulLeft₀ m hm0 := funext fun t => (hτ t).symm
  rw [e]
  have e1 : Function.invFun (OrderIso.mulLeft₀ m hm0) = fun t => Complex.normSq a * t := by
    funext t
    have h1 : OrderIso.mulLeft₀ m hm0 (Complex.normSq a * t) = t := by
      change m * (Complex.normSq a * t) = t
      rw [← mul_assoc, hm, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
    conv_lhs => rw [← h1]
    exact Function.leftInverse_invFun (OrderIso.mulLeft₀ m hm0).injective _
  rw [e1]

/-! ### The decorated field -/

/-- The loop of a proper path as a raw curve. -/
def rawLoop (c : Contour) (hc : c.proper) : RawCurve :=
  ⟨fun u => lp c.η u, (continuous_lp hc).comp continuous_subtype_val⟩

theorem loop_eq_ofRaw (c : Contour) (hc : c.proper) : loop c = Curve.ofRaw (rawLoop c hc) :=
  Lib.N1_2.ofFun_eq_ofRaw (q := rawLoop c hc) fun _ => rfl

theorem loop_dilate (c : Contour) (hc : c.proper) {a : ℂ} (ha : a ≠ 0) :
    loop (dilate a c) = (loop c).map (atInfinity (mulChart a)) := by
  rw [loop_eq_ofRaw _ (proper_dilate hc ha), loop_eq_ofRaw _ hc,
    Lib.N17_2Chart.map_ofRaw (K := univ) isCompact_univ (fun _ => mem_univ _) (continuous_mulSph ha).continuousOn]
  refine congrArg Curve.ofRaw (ContinuousMap.ext fun u => ?_)
  change lp (dilate a c).η u = atInfinity (mulChart a) (lp c.η u)
  unfold lp
  split_ifs <;> rfl

theorem dec_dil (γ : ℝ) (g : PlaneField) (c : Contour) (hc : c.proper) {a : ℂ} (ha : a ≠ 0) :
    dec (chg γ ⊤ (mulChart a) g) (dilate a⁻¹ c) = mulDec γ a (dec g c) := by
  unfold dec mulDec
  exact Prod.ext rfl (funext fun _ => loop_dilate c hc (inv_ne_zero ha))

end MoT.Pf.S17_N7
