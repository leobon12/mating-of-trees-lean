import LQGMetric
import IGBlueprint.Lib.N10_7Launch
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S32Walls
import IGBlueprint.S76WeldingData
import MoT.Pf.S17_N17_2
import MoT.Pf.S17_N17_3a

/-!
# S17BR, first part: the area-timed curve as a Borel function of the curve

`Timed c`: the curve `c` is a change of clock of a curve in area time. `readClock` is a Borel function with
`readClock c = clocked volume c` for every such `c`. The words here are rules for `reroot`, `dilate`, `retime`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc
open IGBlueprint.Lib.N32_2Fin (pole_iff meas_eval Hit hit_iff meas_hit meas_area)
open IGBlueprint.Lib.N32_3Fin (Gd meas_gd cur meas_cur fst through_lt)

namespace MoT.S17BR

/-! ## Changes of clock of curves in area time -/

/-- The curve is a change of clock, with the time zero kept, of a curve in area time. -/
def Timed (c : Contour) : Prop := ∃ (a : Contour) (τ : ℝ ≃o ℝ), a.atArea ∧ τ 0 = 0 ∧ c = retime a τ

theorem retime_retime (c : Contour) (σ τ : ℝ → ℝ) : retime (retime c σ) τ = retime c (σ ∘ τ) := rfl

theorem retime_symm (c : Contour) (τ : ℝ ≃o ℝ) : retime (retime c τ) τ.symm = c := by
  cases c with | mk η =>
  exact congrArg Contour.mk (funext fun t => congrArg η (τ.apply_symm_apply t))

theorem retime_symm' (c : Contour) (τ : ℝ ≃o ℝ) : retime (retime c τ.symm) τ = c := by
  cases c with | mk η =>
  exact congrArg Contour.mk (funext fun t => congrArg η (τ.symm_apply_apply t))

theorem symm_zero {τ : ℝ ≃o ℝ} (h : τ 0 = 0) : τ.symm 0 = 0 := by rw [← h, τ.symm_apply_apply, h]

/-- The area-timed curve of a changed clock. -/
theorem clocked_retime {a : Contour} (ha : a.atArea) {τ : ℝ ≃o ℝ} (h : τ 0 = 0) : clocked volume (retime a τ) = a :=
  clocked_unique (μ := volume) ha.2.2 τ h rfl

theorem Timed.gd {c : Contour} (h : Timed c) : c ∈ Gd := by
  obtain ⟨a, τ, ha, -, rfl⟩ := h
  exact ⟨MoT.Pf.S17_N17_3a.proper_time (c := a) ha.1 τ.symm, ha.2.1.comp τ.surjective⟩

theorem Timed.retime {c : Contour} (h : Timed c) {σ : ℝ ≃o ℝ} (hσ : σ 0 = 0) :
    Timed (retime c σ) ∧ clocked volume (Sfc.retime c σ) = clocked volume c := by
  obtain ⟨a, τ, ha, h0, rfl⟩ := h
  have h1 : (σ.trans τ) 0 = 0 := by simp [hσ, h0]
  exact ⟨⟨a, σ.trans τ, ha, h1, rfl⟩, (clocked_retime ha h1).trans (clocked_retime ha h0).symm⟩

theorem atArea_reroot {a : Contour} (ha : a.atArea) (t : ℝ) : (reroot a t).atArea := by
  have h : ∀ {l : Filter ℝ}, Tendsto (fun s => t + s) l l → Tendsto (pt ∘ a.η) l (𝓝 pole) →
      Tendsto (pt ∘ (reroot a t).η) l (𝓝 pole) := fun hl hp => pole_iff.2
    ((Homeomorph.subRight (a.η t)).isClosedEmbedding.tendsto_cocompact.comp ((pole_iff.1 hp).comp hl))
  refine ⟨⟨(ha.1.1.comp (continuous_const.add continuous_id)).sub continuous_const,
    h (tendsto_atBot_add_const_left _ t tendsto_id) ha.1.2.1, h (tendsto_atTop_add_const_left _ t tendsto_id) ha.1.2.2⟩,
    fun z => ?_, areaTime_reroot ha.2.2 t⟩
  obtain ⟨s, hs⟩ := ha.2.1 (z + a.η t)
  exact ⟨s - t, by show a.η (t + (s - t)) - a.η t = z; rw [add_sub_cancel, hs, add_sub_cancel_right]⟩

/-- Re-rooting a changed clock: the area-timed curve is re-rooted at the area time. -/
theorem clocked_reroot {a : Contour} (ha : a.atArea) (τ : ℝ ≃o ℝ) (t : ℝ) :
    Timed (reroot (retime a τ) t) ∧ clocked volume (reroot (retime a τ) t) = reroot a (τ t) := by
  obtain ⟨σ, h0, h1⟩ := reroot_retime a τ t
  rw [h1]
  exact ⟨⟨_, σ, atArea_reroot ha _, h0, rfl⟩, clocked_retime (atArea_reroot ha _) h0⟩

theorem Timed.reroot {c : Contour} (h : Timed c) (t : ℝ) : Timed (reroot c t) := by
  obtain ⟨a, τ, ha, -, rfl⟩ := h
  exact (clocked_reroot ha τ t).1

/-! ## The inverse of the clock -/

/-- The signed area between `0` and the rational time `q`, a Borel function of the curve. -/
def areaTo (c : Contour) (q : ℚ) : ℝ :=
  if 0 < q then (volume {z | Hit c.η 0 q z}).toReal else -(volume {z | Hit c.η q 0 z}).toReal

theorem meas_areaTo (q : ℚ) : Measurable fun c : Contour => areaTo c q := by
  unfold areaTo
  split_ifs
  · exact (meas_area _ _).ennreal_toReal
  · exact (meas_area _ _).ennreal_toReal.neg

theorem areaTo_eq {a : Contour} (ha : a.atArea) {τ : ℝ ≃o ℝ} (h0 : τ 0 = 0) (q : ℚ) : areaTo (retime a τ) q = τ q := by
  have hc : Continuous (retime a τ).η := ha.1.1.comp τ.continuous
  have key : ∀ s t : ℝ, s < t → volume {z | Hit (retime a τ).η s t z} = ENNReal.ofReal (τ t - τ s) := fun s t hst => by
    rw [MoT.Pf.S17_N17_2.hit_set hc hst, interval_retime, ha.2.2 _ _ (τ.monotone hst.le)]
  unfold areaTo
  rcases lt_trichotomy 0 q with h | h | h
  · have h' : (0 : ℝ) < q := by exact_mod_cast h
    rw [ite_eq_left h, key _ _ h', h0, sub_zero, ENNReal.toReal_ofReal]
    rw [← h0]; exact τ.monotone h'.le
  · subst h
    have e : {z | Hit (retime a τ).η ((0 : ℚ) : ℝ) 0 z} ⊆ {a.η 0} := fun z hz => by
      by_contra hne
      have hd : 0 < dist z (a.η 0) := dist_pos.2 hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
      obtain ⟨s, hs, h1⟩ := hz n
      have hs0 : (s : ℝ) = 0 := le_antisymm hs.2 (by simpa using hs.1)
      have h2 : (retime a τ).η s = a.η 0 := by show a.η (τ s) = _; rw [hs0, h0]
      rw [h2] at h1
      linarith
    rw [ite_eq_right (lt_irrefl _), measure_mono_null e (measure_singleton _)]
    simp [h0]
  · have h' : (q : ℝ) < 0 := by exact_mod_cast h
    rw [ite_eq_right (not_lt.2 h.le), key _ _ h', h0, zero_sub, ENNReal.toReal_ofReal, neg_neg]
    have := τ.monotone h'.le
    rw [h0] at this; linarith

/-- The time at which the signed area `t` is reached. -/
def timeOf (c : Contour) (t : ℝ) : ℝ := (⨅ q : ℚ, if t ≤ areaTo c q then ((q : ℝ) : EReal) else ⊤).toReal

theorem meas_timeOf (t : ℝ) : Measurable fun c : Contour => timeOf c t :=
  (Measurable.iInf fun q => Measurable.ite (measurableSet_le measurable_const (meas_areaTo q)) measurable_const
    measurable_const).ereal_toReal

theorem timeOf_eq {a : Contour} (ha : a.atArea) {τ : ℝ ≃o ℝ} (h0 : τ 0 = 0) (t : ℝ) : timeOf (retime a τ) t = τ.symm t := by
  have e : (⨅ q : ℚ, if t ≤ areaTo (retime a τ) q then ((q : ℝ) : EReal) else ⊤) = ((τ.symm t : ℝ) : EReal) := by
    simp only [areaTo_eq ha h0]
    refine le_antisymm ?_ (le_iInf fun q => ?_)
    · refine le_of_forall_gt fun b hb => ?_
      obtain ⟨q, h1, h2⟩ := EReal.lt_iff_exists_rat_btwn.1 hb
      have h1' : τ.symm t < q := by exact_mod_cast h1
      refine lt_of_le_of_lt (iInf_le _ q) ?_
      rw [ite_eq_left (by rw [← τ.symm_apply_le]; exact h1'.le)]
      exact h2
    · split_ifs with h
      · exact EReal.coe_le_coe_iff.2 (τ.symm_apply_le.2 h)
      · exact le_top
  unfold timeOf
  rw [e, EReal.toReal_coe]

/-! ## The Borel function -/

/-- A Borel function which reads the area-timed curve. -/
theorem exists_readClock : ∃ g : Contour → Contour, Measurable g ∧ ∀ c, Timed c → g c = clocked volume c := by
  have : PolishSpace C(ℝ, ℂ) := LQGMetric.polishSpace_continuousMap ℝ ℂ
  let _ : MeasurableSpace C(ℝ, ℂ) := borel _
  have : BorelSpace C(ℝ, ℂ) := ⟨rfl⟩
  set r : C(ℝ, ℂ) → ℚ → ℂ := fun f q => f q with hr
  have hrm : Measurable r := measurable_pi_iff.2 fun q => (continuous_eval_const (q : ℝ)).measurable
  have hri : Function.Injective r := fun f g h => by
    refine ContinuousMap.ext fun x => ?_
    exact congrFun (Rat.denseRange_cast.equalizer f.continuous g.continuous (funext fun q => congrFun h q)) x
  have hre : MeasurableEmbedding r := hrm.measurableEmbedding hri
  obtain ⟨E, hE, hE'⟩ := hre.exists_measurable_extend (g := fun f : C(ℝ, ℂ) => f) measurable_id fun _ => ⟨0⟩
  have hK : Measurable fun f : C(ℝ, ℂ) => (⟨f⟩ : Contour) := by
    refine MoT.Pf.S17_N17_2.meas_contour _ (fun t => (continuous_eval_const t).measurable) ?_
    have : (fun f : C(ℝ, ℂ) => decide (Continuous (⟨f⟩ : Contour).η)) = fun _ => true :=
      funext fun f => decide_eq_true f.continuous
    rw [this]; exact measurable_const
  refine ⟨fun c => ⟨E fun q => cur (timeOf c q) c⟩, hK.comp (hE.comp (measurable_pi_iff.2 fun q =>
    meas_cur.comp ((meas_timeOf _).prodMk measurable_id))), fun c hc => ?_⟩
  have hG := hc.gd
  obtain ⟨a, τ, ha, h0, rfl⟩ := hc
  rw [clocked_retime ha h0]
  have e : (fun q : ℚ => cur (timeOf (retime a τ) q) (retime a τ)) = r ⟨a.η, ha.1.1⟩ := by
    funext q
    rw [timeOf_eq ha h0]
    show (if _ then a.η (τ (τ.symm q)) else 0) = a.η q
    rw [ite_eq_left hG, τ.apply_symm_apply]
  have h1 : E (r ⟨a.η, ha.1.1⟩) = ⟨a.η, ha.1.1⟩ := congrFun hE' _
  show (⟨E fun q => cur (timeOf (retime a τ) q) (retime a τ)⟩ : Contour) = a
  rw [e, h1]
  rfl

/-- Changing a curve by a map which is measurable at each time. -/
theorem aemeas_contour {X : Type} [MeasurableSpace X] {P : Measure X} (F : X → Contour) (G : X → ℝ → ℂ)
    (hG : ∀ t, Measurable fun x => G x t) (h : ∀ᵐ x ∂P, F x = ⟨G x⟩ ∧ Continuous (G x)) : AEMeasurable F P := by
  obtain ⟨S, hS, hSm, hS0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hin : ∀ x ∉ S, F x = ⟨G x⟩ ∧ Continuous (G x) := fun x hx => by
    by_contra hc
    exact hx (hS hc)
  refine ⟨fun x => ⟨fun t => if x ∈ S then 0 else G x t⟩, ?_, ?_⟩
  · refine MoT.Pf.S17_N17_2.meas_contour _ (fun t => Measurable.ite hSm measurable_const (hG t)) ?_
    have : (fun x => decide (Continuous (⟨fun t => if x ∈ S then 0 else G x t⟩ : Contour).η)) = fun _ => true := by
      funext x
      refine decide_eq_true ?_
      by_cases hx : x ∈ S
      · simpa only [ite_eq_left hx] using continuous_const
      · simpa only [ite_eq_right hx] using (hin x hx).2
    rw [this]; exact measurable_const
  · have h1 : ∀ᵐ x ∂P, x ∉ S := measure_eq_zero_iff_ae_notMem.1 hS0
    filter_upwards [h1] with x hx
    rw [(hin x hx).1]
    simp only [ite_eq_right hx]

/-- Re-rooting at a random time. -/
theorem aemeas_reroot {X : Type} [MeasurableSpace X] {P : Measure X} {η : X → Contour} {τ : X → ℝ} (hη : AEMeasurable η P)
    (hτ : AEMeasurable τ P) (hG : ∀ᵐ x ∂P, η x ∈ Gd) : AEMeasurable (fun x => reroot (η x) (τ x)) P := by
  refine aemeas_contour _ (fun x t => cur (hτ.mk τ x + t) (hη.mk η x) - cur (hτ.mk τ x) (hη.mk η x)) (fun t => ?_) ?_
  · exact (meas_cur.comp ((hτ.measurable_mk.add_const t).prodMk hη.measurable_mk)).sub
      (meas_cur.comp (hτ.measurable_mk.prodMk hη.measurable_mk))
  · filter_upwards [hη.ae_eq_mk, hτ.ae_eq_mk, hG] with x h1 h2 h3
    rw [← h1, ← h2]
    have e : ∀ t, cur t (η x) = (η x).η t := fun t => ite_eq_left h3
    simp only [e]
    exact ⟨rfl, (h3.1.1.comp (continuous_const.add continuous_id)).sub continuous_const⟩

end MoT.S17BR
