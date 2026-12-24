import IGBlueprint.Lib.N48_1FinLens
import IGBlueprint.Lib.N50_2FinYSim
import IGBlueprint.Lib.N60_1FinNst
import IGBlueprint.S36Jordan
import MoT.GEN

/-!
# 17.N17.7: a scale invariant property at almost every time holds at every time

`n17_7_meas`, `n17_7_time`, `n17_7_pair`, `n17_7_tuple`.

Through `MoT.Sfc.curveLaw_good` (32.2 of the blueprint) they also rest on two results of the
literature which are assumed there: `IGBlueprint.External.WangWuLevel.two_level_lines` and `IGBlueprint.External.Yu.prop_2_1`.

The point of the two times statement: the probability `f u` of the property at the difference `u` does not change under
`u ↦ e^{γ b} u`, since adding `b` to the field multiplies the clock by `e^{γ b}`, the property is kept and the law of the field
is that of `h` up to a similarity. Since `f = 1` almost everywhere, `f = 1` at every `u ≠ 0`; then stationarity moves the
time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S17_N7

open MoT MoT.Anc

/-! ### Functions of the field of the cone which do not see similarities -/

theorem volume_preimage_mul {b : ℂ} (hb : b ≠ 0) (s : Set ℂ) :
    volume (mulChart b ⁻¹' s) = 0 ↔ volume s = 0 := by
  have hd : LinearMap.det (LinearMap.mulLeft ℝ b) = Complex.normSq b := by
    rw [← Algebra.norm_complex_apply, Algebra.norm_apply]
    rfl
  have hd0 : LinearMap.det (LinearMap.mulLeft ℝ b) ≠ 0 := by
    rw [hd]
    exact (Complex.normSq_pos.2 hb).ne'
  have h := Measure.addHaar_preimage_linearMap (volume : Measure ℂ) hd0 s
  change volume (LinearMap.mulLeft ℝ b ⁻¹' s) = 0 ↔ _
  rw [h, mul_eq_zero, ENNReal.ofReal_eq_zero]
  exact or_iff_right (not_le.2 (abs_pos.2 (inv_ne_zero hd0)))

theorem chg_chg (γ : ℝ) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (g : PlaneField) :
    (chg γ ⊤ (mulChart a) (chg γ ⊤ (mulChart b) g) : PlaneField) = chg γ ⊤ (mulChart (b * a)) g := by
  rw [chg_comp γ (conf_mul_plane hb) (conf_mul_plane ha)]
  congr 1
  funext z
  exact (mul_assoc b a z).symm

theorem measurable_chg_mul (γ : ℝ) :
    Measurable fun p : ℂ × PlaneField => (chg γ ⊤ (mulChart (if p.1 = 0 then 1 else p.1)) p.2 : PlaneField) := by
  set F : ℂ → ℂ → ℂ := fun a z => (if a = 0 then 1 else a) * z with hF
  have hne : ∀ a : ℂ, (if a = 0 then (1 : ℂ) else a) ≠ 0 := fun a => by
    split_ifs with h
    exacts [one_ne_zero, h]
  have hcorr : ∀ a : ℂ, corr γ (F a) = fun _ => Q γ * Real.log ‖if a = 0 then (1 : ℂ) else a‖ := fun a => by
    funext z
    have : deriv (F a) z = if a = 0 then 1 else a := by
      simpa [hF] using ((hasDerivAt_id z).const_mul (if a = 0 then (1 : ℂ) else a)).deriv
    rw [corr, this]
  have hm : Measurable fun a : ℂ => if a = 0 then (1 : ℂ) else a :=
    Measurable.ite (measurableSet_singleton 0) measurable_const measurable_id
  have e : (fun p : ℂ × PlaneField => (chg γ ⊤ (mulChart (if p.1 = 0 then 1 else p.1)) p.2 : PlaneField)) =
      fun p => pullAdd ⊤ (F p.1) (fun _ => Q γ * Real.log ‖if p.1 = 0 then (1 : ℂ) else p.1‖) p.2 := by
    funext p
    rw [chg]
    exact congrArg (fun c => pullAdd ⊤ (F p.1) c p.2) (hcorr p.1)
  rw [e]
  refine Lib.N4_6FieldRandom.measurable_pullAdd_family (Ω := ℂ) (U := ⊤) (V := ⊤) (F := F)
    (G := fun a w => (if a = 0 then 1 else a)⁻¹ * w)
    (b := fun a _ => Q γ * Real.log ‖if a = 0 then (1 : ℂ) else a‖)
    (fun a => (differentiable_id.const_mul _).differentiableOn) (fun a => (mul_right_injective₀ (hne a)).injOn)
    (fun a _ _ => trivial) (fun _ => continuousOn_const)
    (fun a z _ => inv_mul_cancel_left₀ (hne a) z) (fun z => ?_) (fun z => hm.inv.mul measurable_const)
    ((measurable_const.mul (Real.measurable_log.comp hm.norm)).comp measurable_fst)
  have e2 : {a : ℂ | z ∈ F a '' points (⊤ : Window)} = univ :=
    eq_univ_of_forall fun a => ⟨(if a = 0 then 1 else a)⁻¹ * z, trivial, mul_inv_cancel_left₀ (hne a) z⟩
  rw [e2]
  exact MeasurableSet.univ

/-- A function of the field which is almost surely unchanged by every similarity, both at `h` and at `h + b`, has the same law
at `h` and at `h + b`. -/
theorem map_shift_eq {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (b : ℝ) (F : PlaneField → ℝ≥0∞) (hF : Measurable F)
    (h0 : ∀ᵐ g ∂coneField γ (4 - γ ^ 2), ∀ a : ℂ, a ≠ 0 → F (chg γ ⊤ (mulChart a) g) = F g)
    (hb : ∀ᵐ g ∂coneField γ (4 - γ ^ 2),
      ∀ a : ℂ, a ≠ 0 → F (chg γ ⊤ (mulChart a) (shift g b)) = F (shift g b)) :
    (coneField γ (4 - γ ^ 2)).map (fun g => F (shift g b)) = (coneField γ (4 - γ ^ 2)).map F := by
  have hW : (0 : ℝ) < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  set H := coneField γ (4 - γ ^ 2) with hH
  have msh : Measurable fun g : PlaneField => shift g b := Lib.N25_2.measurable_add_fld _
  refine Measure.ext fun T hT => ?_
  rw [Measure.map_apply (f := fun g => F (shift g b)) (hF.comp msh) hT, Measure.map_apply hF hT]
  -- the fields for which `F` takes a value in `T` after many similarities
  set E : PlaneField → Set ℂ := fun g => {a | a ≠ 0 ∧ F (chg γ ⊤ (mulChart a) g) ∈ T} with hE
  set A : Set PlaneField := {g | volume (E g) ≠ 0} with hA
  have mA : MeasurableSet A := by
    set S : Set (PlaneField × ℂ) := {p | p.2 ≠ 0 ∧
      F (chg γ ⊤ (mulChart (if p.2 = 0 then 1 else p.2)) p.1) ∈ T} with hS
    have mS : MeasurableSet S :=
      (measurable_snd (measurableSet_singleton (0 : ℂ))).compl.inter
        ((hF.comp ((measurable_chg_mul γ).comp measurable_swap)) hT)
    have e : A = (fun g => volume (Prod.mk g ⁻¹' S)) ⁻¹' {0}ᶜ := by
      ext g
      have : E g = Prod.mk g ⁻¹' S := by
        ext a
        by_cases ha : a = 0
        · simp [hE, hS, ha]
        · simp [hE, hS, ha]
      simp [hA, this]
    rw [e]
    exact measurable_measure_prodMk_left mS (measurableSet_singleton 0).compl
  have invA : ∀ (c : ℂ), c ≠ 0 → ∀ g, (chg γ ⊤ (mulChart c) g : PlaneField) ∈ A ↔ g ∈ A := by
    intro c hc g
    have e : E (chg γ ⊤ (mulChart c) g) = mulChart c ⁻¹' E g := by
      ext a
      by_cases ha : a = 0
      · simp [hE, ha, mulChart]
      · simp only [hE, mem_setOf_eq, mem_preimage]
        rw [chg_chg γ ha hc]
        simp [mulChart, ha, hc]
    simp only [hA, mem_setOf_eq, e, ne_eq, volume_preimage_mul hc]
  have mem : ∀ g : PlaneField, (∀ a : ℂ, a ≠ 0 → F (chg γ ⊤ (mulChart a) g) = F g) →
      (g ∈ A ↔ F g ∈ T) := by
    intro g hg
    by_cases ht : F g ∈ T
    · have e : E g = ({0} : Set ℂ)ᶜ := by
        ext a
        simp only [hE, mem_setOf_eq, mem_compl_iff, mem_singleton_iff, and_iff_left_iff_imp]
        intro ha
        rwa [hg a ha]
      have : volume (E g) ≠ 0 := by
        rw [e, measure_compl (measurableSet_singleton 0) (by simp), measure_singleton, tsub_zero]
        exact NeZero.ne _
      exact iff_of_true this ht
    · have e : E g = ∅ := by
        refine eq_empty_of_forall_notMem fun a ha => ht ?_
        rw [← hg a ha.1]
        exact ha.2
      have : volume (E g) = 0 := by rw [e, measure_empty]
      exact iff_of_false (fun h => h this) ht
  have e1 : H ((fun g => F (shift g b)) ⁻¹' T) = H ((fun g => shift g b) ⁻¹' A) := by
    refine measure_congr ?_
    filter_upwards [hb] with g hg
    exact propext (mem _ hg).symm
  have e2 : H (F ⁻¹' T) = H A := by
    refine measure_congr ?_
    filter_upwards [h0] with g hg
    exact propext (mem _ hg).symm
  rw [e1, e2]
  -- `A` is an event of the surface
  set φ : DSphere γ 0 → Prop := Quot.lift (fun p : Dec ⊤ 0 => p.1 ∈ A) (by
    rintro p q ⟨c, hc, rfl⟩
    exact propext (invA c hc p.1).symm) with hφ
  have mφ : MeasurableSet {y : DSphere γ 0 | φ y} := by
    change MeasurableSet (Prod.fst ⁻¹' A : Set (Dec ⊤ 0))
    exact measurable_fst mA
  have key : ∀ c : ℝ, H ((fun g => shift g c) ⁻¹' A) = cone γ (4 - γ ^ 2) {y | φ y} := by
    intro c
    have h4 := MoT.GEN.cone_shift hγ hW c
    rw [← h4.2, Measure.map_apply_of_aemeasurable h4.1 mφ]
    rfl
  have e3 : H A = H ((fun g => shift g 0) ⁻¹' A) := by
    congr 1
    ext g
    simp only [mem_preimage, Lib.N21_2.shift_zero]
  rw [key b, e3, key 0]

/-! ### The probability of the property at a given difference -/

theorem measurable_shift_field (b : ℝ) : Measurable fun g : PlaneField => shift g b :=
  Lib.N25_2.measurable_add_fld _

end MoT.Pf.S17_N7
