import MoT.S33M1B
import MoT.Pf.S02_B3bL
import MoT.S27F4
import MoT.S33M1A

/-!
# 33.M1, part C: the running minimum after a fixed time misses the null set of levels known at this time

`ae_off_after`: almost surely, for a rational time `q` and almost every `t > q`, the level `inf_[q,t] X` is `Off` at `q`.
The levels which are not off are a null set known at time `q`; the later increments are independent, and their running infimum at an independent
exponential time has a density (`Pf.S27_F3.f3_depth_at_exp`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.S33M1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-! ## Measurability -/

theorem measurableSet_off {α : Type*} [MeasurableSpace α] (q : ℚ≥0) {f : α → ℚ≥0 → ℝ} {z : α → ℝ} (hf : Measurable f) (hz : Measurable z) :
    MeasurableSet {a | Off q (f a) (z a)} := by
  have hf' : ∀ t, Measurable fun a => f a t := fun t => (measurable_pi_apply t).comp hf
  unfold Off
  simp only [ofPred_exists, ofPred_forall, ofPred_or, ofPred_and]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ => MeasurableSet.union ?_ ?_
  · exact MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le (hz.add_const _) (hf' t)
  · exact MeasurableSet.iUnion fun t => (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (measurableSet_le (hf' t) (hz.sub_const _)))

/-- The running infimum over `[0,u]`, from the rational times. -/
def runInf (g : ℚ≥0 → ℝ) (u : ℝ) : ℝ := ⨅ v : ℚ≥0, if (v : ℝ) ≤ u then g v else g 0

theorem measurable_runInf : Measurable fun a : (ℚ≥0 → ℝ) × ℝ => runInf a.1 a.2 := by
  unfold runInf
  refine Measurable.iInf fun v => Measurable.ite ?_ ?_ ?_
  · exact measurableSet_le measurable_const measurable_snd
  · exact (measurable_pi_apply v).comp measurable_fst
  · exact (measurable_pi_apply 0).comp measurable_fst

theorem runInf_eq {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (hup : ∀ t, 0 ≤ jump x t) {u : ℝ≥0} (hu : 0 < u) :
    runInf (fun v => x v) u = infOn x 0 u := by
  have hmem : ∀ v : ℚ≥0, infOn x 0 u ≤ if (v : ℝ) ≤ (u : ℝ) then x v else x (0 : ℚ≥0) := fun v => by
    split_ifs with h
    · exact S33J1.inf_le hx ⟨zero_le, by exact_mod_cast h⟩
    · exact S33J1.inf_le hx ⟨zero_le, by simp⟩
  have hbdd : BddBelow (range fun v : ℚ≥0 => if (v : ℝ) ≤ (u : ℝ) then x v else x (0 : ℚ≥0)) :=
    ⟨_, by rintro _ ⟨v, rfl⟩; exact hmem v⟩
  refine le_antisymm (le_infOn zero_le fun s hs => ?_) (le_ciInf hmem)
  -- first `s < u`, then `s = u` by the left limit
  have key : ∀ s < u, runInf (fun v => x v) u ≤ x s := by
    intro s hs
    by_contra h
    obtain ⟨b, hb, hb'⟩ := right_near' hx s (not_le.1 h)
    obtain ⟨v, h1, h2⟩ := exists_rat (lt_min hb hs)
    have h3 : (v : ℝ) ≤ (u : ℝ) := by
      have : (v : ℝ≥0) ≤ u := (h2.trans_le (min_le_right _ _)).le
      exact_mod_cast this
    have h4 : runInf (fun v => x v) u ≤ x v := (ciInf_le hbdd v).trans_eq (by rw [ite_eq_left h3])
    exact absurd h4 (not_le.2 (hb' v h1.le (h2.trans_le (min_le_left _ _))))
  rcases hs.2.eq_or_lt with h | h
  · rw [h]
    have h1 : runInf (fun v => x v) u ≤ Function.leftLim x u := S33J1.le_left hx hu fun w hw => key w hw.2
    have := hup u
    rw [jump] at this
    linarith
  · exact key s h

/-! ## The level after a fixed time -/

theorem exp_ac : volume.restrict (Ioi (0 : ℝ)) ≪ expMeasure 1 := by
  have h : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), exponentialPDF 1 u ≠ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [exponentialPDF_of_nonneg (le_of_lt hu)]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine (withDensity_absolutelyContinuous' (measurable_exponentialPDFReal 1).ennreal_ofReal.aemeasurable h).trans ?_
  have h2 : (volume.restrict (Ioi (0 : ℝ))).withDensity (fun u => ENNReal.ofReal (exponentialPDFReal 1 u)) =
      (expMeasure 1).restrict (Ioi 0) := (restrict_withDensity measurableSet_Ioi _).symm
  rw [h2]
  exact Measure.restrict_le_self.absolutelyContinuous

theorem expMeasure_ac (r : ℝ) : expMeasure r ≪ volume := withDensity_absolutelyContinuous _ _

theorem ae_off_after (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (q : ℚ≥0) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂leb, (q : ℝ≥0) < t → Off q (fun s => path X ω s) (infOn (path X ω) q t) := by
  set X' : ℝ≥0 → Ω → ℝ := fun u ω => X (q + u) ω - X q ω with hX'
  have hS : IsPosStable p 1 X' P := shift_stable hX q
  set A : Ω → ℚ≥0 → ℝ := fun ω s => X (min s q : ℚ≥0) ω with hA
  set B : Ω → ℚ≥0 → ℝ := fun ω v => X' v ω with hB
  have mA : AEMeasurable A P := aemeasurable_pi_iff.2 fun s => hX.meas _
  have mB : AEMeasurable B P := aemeasurable_pi_iff.2 fun s => hS.meas _
  have hind : IndepFun A B P := by
    have h1 := MoT.Pf.S02_B3bL.indep_past hX.meas hX.indep hX.zero (q : ℝ≥0)
    refine h1.comp (φ := fun f (s : ℚ≥0) => f ⟨((min s q : ℚ≥0) : ℝ≥0), by simp⟩) (ψ := fun g (v : ℚ≥0) => g v) ?_ ?_
    · exact measurable_pi_iff.2 fun s => measurable_pi_apply _
    · exact measurable_pi_iff.2 fun s => measurable_pi_apply _
  have hoffA : ∀ ω z, Off q (A ω) z ↔ Off q (fun s => path X ω s) z := fun ω z => by
    have : ∀ t ≤ q, A ω t = path X ω t := fun t ht => by simp only [hA, min_eq_left ht, path]
    unfold Off
    refine exists_congr fun n => forall_congr' fun s => imp_congr_right fun _ => or_congr ?_ ?_
    · refine forall_congr' fun t => imp_congr_right fun _ => forall_congr' fun ht => ?_
      rw [this t ht]
    · refine exists_congr fun t => and_congr_right fun _ => and_congr_right fun ht => ?_
      rw [this t ht]
  have hAq : ∀ ω, A ω q = X q ω := fun ω => by simp only [hA, min_self]
  -- the level of the past alone
  have h1 : ∀ᵐ f ∂P.map A, ∀ᵐ z : ℝ, Off q f z := by
    refine (ae_map_iff mA ?_).2 ?_
    · have h := measurableSet_off (α := (ℚ≥0 → ℝ) × ℝ) q measurable_fst measurable_snd
      have h2 := measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) h.compl
      exact h2 (measurableSet_singleton 0)
    · filter_upwards [MoT.S27F4.ae_isGoodPath hp one_pos hX] with ω hω
      filter_upwards [ae_off hω q] with z hz using (hoffA ω z).2 hz
  -- one past, the future at an exponential time
  have hmeas3 : MeasurableSet {a : ((ℚ≥0 → ℝ) × (ℚ≥0 → ℝ)) × ℝ | Off q a.1.1 (a.1.1 q + runInf a.1.2 a.2)} := by
    refine measurableSet_off q (measurable_fst.comp measurable_fst) (Measurable.add ?_ ?_)
    · exact (measurable_pi_apply q).comp (measurable_fst.comp measurable_fst)
    · exact measurable_runInf.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hmeas2 : MeasurableSet {a : (ℚ≥0 → ℝ) × (ℚ≥0 → ℝ) | ∀ᵐ u ∂expMeasure 1, Off q a.1 (a.1 q + runInf a.2 u)} :=
    measurable_measure_prodMk_left (ν := expMeasure 1) hmeas3.compl (measurableSet_singleton 0)
  have h2 : ∀ᵐ f ∂P.map A, ∀ᵐ g ∂P.map B, ∀ᵐ u ∂expMeasure 1, Off q f (f q + runInf g u) := by
    filter_upwards [h1] with f hf
    refine (ae_map_iff mB (measurable_prodMk_left hmeas2)).2 ?_
    have h3 : ∀ᵐ v : ℝ, Off q f (f q - v) := (Measure.measurePreserving_sub_left volume (f q)).quasiMeasurePreserving.ae hf
    have hlaw := MoT.Pf.S27_F3.f3_depth_at_exp hp hS 1 one_pos
    have h4 : ∀ᵐ v ∂(P.prod (expMeasure 1)).map (fun z : Ω × ℝ => -infOn (path X' z.1) 0 z.2.toNNReal), Off q f (f q - v) := by
      rw [hlaw.map_eq]
      exact (expMeasure_ac _).ae_le h3
    have h5 := Measure.ae_ae_of_ae_prod (ae_of_ae_map hlaw.aemeasurable h4)
    filter_upwards [h5, MoT.S27F4.ae_isGoodPath hp one_pos hS] with ω h6 h7
    have hpos : ∀ᵐ u ∂expMeasure 1, 0 < u := by
      have : ∀ᵐ u ∂expMeasure 1, 0 ≤ u ∧ u ≠ 0 := by
        refine Filter.Eventually.and ?_ ((expMeasure_ac 1).ae_le (ae_iff.2 (by simp) : ∀ᵐ u : ℝ, u ≠ 0))
        rw [ae_iff]
        have hs : {u : ℝ | ¬ 0 ≤ u} = Iio 0 := by ext u; simp
        rw [hs, expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
        exact lintegral_gammaPDF_of_nonpos le_rfl
      filter_upwards [this] with u hu using lt_of_le_of_ne hu.1 (Ne.symm hu.2)
    filter_upwards [h6, hpos] with u h8 h9
    have h10 : runInf (B ω) u = infOn (path X' ω) 0 u.toNNReal := by
      have := runInf_eq h7.cadlag h7.up (Real.toNNReal_pos.2 h9)
      rwa [Real.coe_toNNReal _ h9.le] at this
    show Off q f (f q + runInf (B ω) u)
    rw [h10]
    simpa using h8
  have h3 : ∀ᵐ ω ∂P, ∀ᵐ u ∂expMeasure 1, Off q (A ω) (A ω q + runInf (B ω) u) := by
    have h4 := (Measure.ae_prod_iff_ae_ae hmeas2).2 h2
    rw [← (indepFun_iff_map_prod_eq_prod_map_map mA mB).1 hind] at h4
    exact ae_of_ae_map (mA.prodMk mB) h4
  filter_upwards [h3, MoT.S27F4.ae_isGoodPath hp one_pos hS, hX.cadlag] with ω h4 h5 h6
  filter_upwards [ae_after (exp_ac.ae_le h4) q] with t ht hqt
  have h7 := ht hqt
  have h8 : (t : ℝ) - ((q : ℝ≥0) : ℝ) = ((t - q : ℝ≥0) : ℝ) := (NNReal.coe_sub hqt.le).symm
  have h9 : runInf (B ω) ((t - q : ℝ≥0) : ℝ) = infOn (path X' ω) 0 (t - q) := runInf_eq h5.cadlag h5.up (tsub_pos_of_lt hqt)
  rw [hoffA, hAq, h8, h9] at h7
  convert h7 using 1
  -- the infimum of the path is the value at `q` plus the infimum of the increments
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add']
    refine le_infOn zero_le fun v hv => ?_
    have : infOn (path X ω) q t ≤ path X ω (q + v) :=
      S33J1.inf_le h6 ⟨le_self_add, (add_le_add_right hv.2 _).trans_eq (add_tsub_cancel_of_le hqt.le)⟩
    simp only [hX', path] at this ⊢
    linarith
  · refine le_infOn hqt.le fun v hv => ?_
    have : infOn (path X' ω) 0 (t - q) ≤ path X' ω (v - q) := S33J1.inf_le h5.cadlag ⟨zero_le, tsub_le_tsub_right hv.2 _⟩
    simp only [hX', path, add_tsub_cancel_of_le hv.1] at this ⊢
    linarith

end MoT.S33M1
