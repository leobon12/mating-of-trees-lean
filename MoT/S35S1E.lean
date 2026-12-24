import MoT.S35S1C
import MoT.Pf.S27_F1e

/-!
# 35.S1, part E: Lévy processes on the whole line

`TwoStable p S P`: `S` is a Lévy process on `ℝ` without jumps at fixed times, and `-S` has after zero the Laplace transform of 27.F1. This is
kept by a shift, the two halves `zp`, `zm` are spectrally positive stable, and the two-sided process of the text is one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S1

open MoT.Lev MoT.Sk35 MoT.Pf.S27_F1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ}

/-- A two-sided stable process with downward jumps. -/
structure TwoStable (p : ℝ) (S : Ω → ℝ → ℝ) (P : Measure Ω) : Prop where
  levy : IsLevy (fun t ω => S ω t) P
  nojump : ∀ t : ℝ, ∀ᵐ ω ∂P, jump (S ω) t = 0
  lap : ∀ (t : ℝ≥0) (l : ℝ), 0 ≤ l → ∫ ω, Real.exp (-l * -S ω t) ∂P = Real.exp (1 * t * l ^ p)

/-- Increments along decreasing times are independent. -/
theorem indep_antitone {T : Type*} [Preorder T] {X : T → Ω → ℝ} (h : HasIndepIncrements X P) {n : ℕ} (r : Fin (n + 1) → T)
    (hr : Antitone r) : iIndepFun (fun (i : Fin n) ω => X (r i.succ) ω - X (r i.castSucc) ω) P := by
  have h1 := h n (r ∘ Fin.rev) (hr.comp Fin.rev_anti)
  have h2 := (h1.precomp Fin.rev_injective).comp (fun _ x => -x) fun _ => measurable_neg
  convert h2 using 2 with i
  funext ω
  simp only [Function.comp_apply, Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev, neg_sub]

/-- Sums of two independent families of independent variables. -/
theorem iIndepFun_add [IsProbabilityMeasure P] {n : ℕ} {U V : Fin n → Ω → ℝ} (hU : ∀ i, AEMeasurable (U i) P) (hV : ∀ i, AEMeasurable (V i) P)
    (h1 : iIndepFun U P) (h2 : iIndepFun V P) (h : IndepFun (fun ω i => U i ω) (fun ω i => V i ω) P) :
    iIndepFun (fun i ω => U i ω + V i ω) P := by
  have hUp : AEMeasurable (fun ω i => U i ω) P := aemeasurable_pi_iff.2 hU
  have hVp : AEMeasurable (fun ω i => V i ω) P := aemeasurable_pi_iff.2 hV
  have : ∀ i, IsProbabilityMeasure (P.map (U i)) := fun i => (Measure.isProbabilityMeasure_map_iff (hU i)).2 inferInstance
  have : ∀ i, IsProbabilityMeasure (P.map (V i)) := fun i => (Measure.isProbabilityMeasure_map_iff (hV i)).2 inferInstance
  have hpair : iIndepFun (fun i ω => (U i ω, V i ω)) P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (hU i).prodMk (hV i)]
    have h3 := (indepFun_iff_map_prod_eq_prod_map_map hUp hVp).1 h
    rw [(iIndepFun_iff_map_fun_eq_pi_map hU).1 h1, (iIndepFun_iff_map_fun_eq_pi_map hV).1 h2] at h3
    have h4 := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun i => P.map (U i)) fun i => P.map (V i)).symm
    have h5 : ∀ i, P.map (fun ω => (U i ω, V i ω)) = (P.map (U i)).prod (P.map (V i)) := fun i =>
      (indepFun_iff_map_prod_eq_prod_map_map (hU i) (hV i)).1 (h.comp (measurable_pi_apply i) (measurable_pi_apply i))
    simp_rw [h5]
    rw [← h4.map_eq, ← h3, AEMeasurable.map_map_of_aemeasurable h4.measurable.aemeasurable (hUp.prodMk hVp)]
    rfl
  exact hpair.comp (fun _ q => q.1 + q.2) fun _ => measurable_fst.add measurable_snd

/-- A stable process has no jump at a fixed time. -/
theorem jump_ae_zero [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, jump (path X ω) t = 0 := by
  obtain ⟨N, hNm, hN, hae⟩ := stable_jumps hX hp one_pos
  have hA : MeasurableSet (({t} : Set ℝ≥0) ×ˢ (univ : Set ℝ)) := (measurableSet_singleton t).prod MeasurableSet.univ
  have hleb : leb {t} = 0 := by
    rw [leb_apply (measurableSet_singleton t)]
    refine measure_mono_null (t := {(t : ℝ)}) (fun x hx => ?_) Real.volume_singleton
    have : x.toNNReal = t := hx.1
    rw [mem_singleton_iff, ← this, Real.coe_toNNReal _ hx.2]
  have h1 := MoT.POIA.lintegral_lintegral hN (measurable_one.indicator hA : Measurable (indicator _ (1 : ℝ≥0 × ℝ → ℝ≥0∞)))
  simp_rw [lintegral_indicator_one hA] at h1
  rw [IntSt, Measure.prod_prod, hleb, zero_mul] at h1
  replace h1 := (lintegral_eq_zero_iff ((Measure.measurable_coe hA).comp hNm)).1 h1
  filter_upwards [h1, hae] with ω h2 h3
  by_contra hne
  have hj : t ∈ jumps (path X ω) := lt_of_le_of_ne (h3.2.1 t) (Ne.symm hne)
  have h4 : N ω ({t} ×ˢ univ) = 0 := h2
  rw [h3.2.2.2, MoT.POIA.markMeasure_singleton hj MeasurableSet.univ] at h4
  simp at h4

namespace TwoStable
variable {S : Ω → ℝ → ℝ} (h : TwoStable p S P)
include h

/-- A backward increment. -/
theorem back (s t : ℝ) (hst : s ≤ t) : IdentDistrib (fun ω => S ω s - S ω t) (fun ω => -S ω (t - s)) P P := by
  have := (h.levy.stat s t hst).comp measurable_neg
  refine (IdentDistrib.of_ae_eq ((h.levy.meas s).sub (h.levy.meas t)) (Eventually.of_forall fun ω => ?_)).trans this
  simp

theorem shift (u : ℝ) : TwoStable p (fun ω t => S ω (u + t) - S ω u) P := by
  refine ⟨⟨fun t => (h.levy.meas _).sub (h.levy.meas _), Eventually.of_forall fun ω => by simp, fun n t ht => ?_, fun s t hst => ?_, ?_⟩,
    fun t => ?_, fun t l hl => ?_⟩
  · have := h.levy.indep n (fun i => u + t i) fun i j hij => add_le_add_right (ht hij) u
    simpa only [sub_sub_sub_cancel_right] using this
  · have h1 := h.levy.stat (u + s) (u + t) (by linarith)
    have h2 := h.levy.stat u (u + (t - s)) (by linarith)
    rw [add_sub_add_left_eq_sub] at h1
    rw [add_sub_cancel_left] at h2
    simpa only [sub_sub_sub_cancel_right] using h1.trans h2.symm
  · filter_upwards [h.levy.cadlag] with ω hω
    exact shift_cadlag hω u
  · filter_upwards [h.levy.cadlag, h.nojump (u + t)] with ω hω h1
    exact (jump_shift (w := S ω) hω u t).trans h1
  · rw [← h.lap t l hl]
    have h2 := h.levy.stat u (u + t) (by linarith [t.2])
    rw [add_sub_cancel_left] at h2
    exact (h2.comp (u := fun x => Real.exp (-l * -x)) (by fun_prop)).integral_eq

/-- The half after zero. -/
theorem zp_stable : IsPosStable p 1 (fun t ω => zp (S ω) t) P := by
  refine ⟨⟨fun t => (h.levy.meas _).neg, ?_, fun n t ht => ?_, fun s t hst => ?_, ?_⟩, fun t l hl => h.lap t l hl⟩
  · filter_upwards [h.levy.zero] with ω h0
    simp [zp, h0]
  · have := (h.levy.indep n (fun i => (t i : ℝ)) fun i j hij => NNReal.coe_le_coe.2 (ht hij)).comp (fun _ x => -x) fun _ => measurable_neg
    convert this using 2 with i
    funext ω
    simp only [zp, Function.comp_apply]
    ring
  · have := (h.levy.stat s t (NNReal.coe_le_coe.2 hst)).comp measurable_neg
    rw [← NNReal.coe_sub hst] at this
    refine (IdentDistrib.of_ae_eq ((h.levy.meas _).neg.sub (h.levy.meas _).neg) (Eventually.of_forall fun ω => ?_)).trans this
    show -S ω t - -S ω s = -(S ω t - S ω s)
    ring
  · filter_upwards [h.levy.cadlag] with ω hω
    exact zp_cadlag hω

theorem zm_ae (t : ℝ≥0) : ∀ᵐ ω ∂P, zm (S ω) t = S ω (-(t : ℝ)) := by
  filter_upwards [h.nojump (-(t : ℝ))] with ω h1
  exact (sub_eq_zero.1 h1).symm

/-- The half before zero. -/
theorem zm_stable : IsPosStable p 1 (fun t ω => zm (S ω) t) P := by
  have hm : ∀ t, AEMeasurable (fun ω => zm (S ω) t) P := fun t => (h.levy.meas _).congr ((h.zm_ae t).mono fun ω h1 => h1.symm)
  have hd : ∀ t : ℝ≥0, IdentDistrib (fun ω => zm (S ω) t) (fun ω => -S ω t) P P := fun t => by
    refine (IdentDistrib.of_ae_eq (hm t) ?_).trans ((h.back (-(t : ℝ)) 0 (by simp)).trans (by
      rw [sub_neg_eq_add, zero_add]
      exact IdentDistrib.refl (h.levy.meas _).neg))
    filter_upwards [h.zm_ae t, h.levy.zero] with ω h1 h0
    have h0' : S ω 0 = 0 := h0
    rw [h1, h0', sub_zero]
  refine ⟨⟨hm, ?_, fun n t ht => ?_, fun s t hst => ?_, ?_⟩, fun t l hl => ?_⟩
  · filter_upwards [h.levy.zero, h.zm_ae 0] with ω h0 h1
    rw [h1]
    simpa using h0
  · have := indep_antitone h.levy.indep (fun i => -(t i : ℝ)) fun i j hij => neg_le_neg (NNReal.coe_le_coe.2 (ht hij))
    refine this.congr fun i => ?_
    filter_upwards [h.zm_ae (t i.succ), h.zm_ae (t i.castSucc)] with ω h1 h2
    rw [h1, h2]
  · have h1 := h.back (-(t : ℝ)) (-(s : ℝ)) (neg_le_neg (NNReal.coe_le_coe.2 hst))
    rw [neg_sub_neg, ← NNReal.coe_sub hst] at h1
    refine (IdentDistrib.of_ae_eq ((hm t).sub (hm s)) ?_).trans (h1.trans (hd _).symm)
    filter_upwards [h.zm_ae t, h.zm_ae s] with ω h1 h2
    show zm (S ω) t - zm (S ω) s = _
    rw [h1, h2]
  · filter_upwards [h.levy.cadlag] with ω hω
    exact zm_cadlag hω
  · rw [← h.lap t l hl]
    exact ((hd t).comp (u := fun x => Real.exp (-l * x)) (by fun_prop)).integral_eq

end TwoStable

end MoT.S35S1
