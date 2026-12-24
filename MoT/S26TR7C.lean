import MoT.S26TR7B
import MoT.S26FA
import MoT.Pf.S19_N19_Ub
import MoT.S04B3BB
import MoT.Sec23Records

/-!
# 26.Tr7, part C: the candidates for the curve of a mark form a Borel relation

`Cand M Δ Φ m β`: `β` is a curve of the closed half-plane which could be the timed curve of the gap with the mark `m = (e, ζ)`: its records at the starts
`Δ + i`, `i` rational, are those which the decoder `Φ` reads from `e`. `meas_cand`: this is a Borel condition on `(m, β)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric IGBlueprint
open scoped ENNReal NNReal unitInterval

namespace MoT.S26TR7

open MoT.Sfc MoT.Sk26 MoT.Lev
open MoT.S02C9 (Mk)
open MoT.Pf.S24_N10

/-- The path of a mark, with real time. -/
def ext (e : C(ℝ≥0, ℝ × ℝ)) : C(ℝ, ℝ × ℝ) := e.comp ⟨Real.toNNReal, continuous_real_toNNReal⟩

abbrev Pt : Type := Mk × C(ℝ≥0, Sph)

/-! ## Projection along a compact space -/

theorem closed_proj {X K : Type*} [TopologicalSpace X] [TopologicalSpace K] [CompactSpace K] {C : Set (X × K)} (hC : IsClosed C) :
    IsClosed {x | ∃ k, (x, k) ∈ C} := by
  have e : {x | ∃ k, (x, k) ∈ C} = Prod.fst '' C := by
    ext x; simp
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ hC

theorem meas_proj {X K : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace K] [TopologicalSpace.MetrizableSpace K] [CompactSpace K] {C O : Set (X × K)} (hC : IsClosed C) (hO : IsOpen O) :
    MeasurableSet {x | ∃ k, (x, k) ∈ C ∧ (x, k) ∈ O} := by
  let _ := TopologicalSpace.metrizableSpaceMetric X
  let _ := TopologicalSpace.metrizableSpaceMetric K
  obtain ⟨F, hF, -, hU, -⟩ := hO.exists_iUnion_isClosed
  have e : {x | ∃ k, (x, k) ∈ C ∧ (x, k) ∈ O} = ⋃ n, {x | ∃ k, (x, k) ∈ C ∩ F n} := by
    ext x
    simp only [mem_ofPred_eq, ← hU, mem_iUnion, mem_inter_iff]
    exact ⟨fun ⟨k, h1, n, h2⟩ => ⟨n, k, h1, h2⟩, fun ⟨n, k, h1, h2⟩ => ⟨k, h1, n, h2⟩⟩
  rw [e]
  exact MeasurableSet.iUnion fun n => (closed_proj (hC.inter (hF n))).measurableSet

/-! ## The curve in the disk -/

theorem continuousOn_cayley : ContinuousOn cayley (closure half) := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  induction p using OnePoint.rec with
  | infty =>
    refine OnePoint.continuousAt_infty'.2 ?_
    have h1 : Tendsto (fun z : ℂ => 1 - 2 * Complex.I * (z + Complex.I)⁻¹) (coclosedCompact ℂ) (𝓝 (1 - 2 * Complex.I * 0)) := by
      refine tendsto_const_nhds.sub (tendsto_const_nhds.mul ?_)
      rw [coclosedCompact_eq_cocompact]
      exact tendsto_inv₀_cobounded.comp (Metric.cobounded_eq_cocompact (α := ℂ) ▸
        (Homeomorph.addRight Complex.I).isClosedEmbedding.tendsto_cocompact)
    rw [mul_zero, sub_zero] at h1
    refine h1.congr' ?_
    have h2 : ∀ᶠ z : ℂ in coclosedCompact ℂ, z ≠ -Complex.I := by
      rw [coclosedCompact_eq_cocompact]
      exact (finite_singleton (-Complex.I)).isCompact.compl_mem_cocompact
    filter_upwards [h2] with z hz
    have h0 : z + Complex.I ≠ 0 := fun h => hz (eq_neg_of_add_eq_zero_left h)
    show _ = (z - Complex.I) / (z + Complex.I)
    field_simp
    ring
  | coe z =>
    refine OnePoint.continuousAt_coe.2 ?_
    have hz := S26TR2.im_nonneg hp
    have h0 : z + Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this; linarith
    show ContinuousAt (fun z : ℂ => (z - Complex.I) / (z + Complex.I)) z
    exact (by fun_prop : ContinuousAt (fun z : ℂ => z - Complex.I) z).div (by fun_prop) h0

theorem continuous_crv {β : C(ℝ≥0, Sph)} (h : ∀ u, β u ∈ closure half) : Continuous (crv β) :=
  continuousOn_cayley.comp_continuous (β.continuous.comp continuous_real_toNNReal) fun _ => h _

theorem crv_eq {β : C(ℝ≥0, Sph)} (h : ∀ u, β u ∈ closure half) (s t : ℝ) : crv β s = crv β t ↔ β s.toNNReal = β t.toNNReal :=
  ⟨fun e => S26F.cayley_inj (h _) (h _) e, fun e => congrArg cayley e⟩

theorem crv_lt {β : C(ℝ≥0, Sph)} (h : ∀ u, β u ∈ closure half) (s : ℝ) : ‖crv β s‖ < 1 ↔ β s.toNNReal ∈ half :=
  ⟨half_of_norm (h _), norm_cayley⟩

theorem isOpen_half : IsOpen half := Pf.S19_N19_U.isOpen_half

theorem measurable_cayley : Measurable cayley := by
  classical
  have h : cayley = fun p => if p = pole then 1 else (value p - Complex.I) / (value p + Complex.I) := by
    funext p
    induction p using OnePoint.rec with
    | infty => rw [ite_eq_left (show OnePoint.infty = pole from rfl)]; rfl
    | coe z => rw [ite_eq_right (show (z : Sph) ≠ pole from OnePoint.coe_ne_infty z)]; rfl
  rw [h]
  have hv := Lib.N34_4.OfChordMeas.measurable_value
  exact Measurable.ite (measurableSet_singleton pole) measurable_const ((hv.sub_const _).div (hv.add_const _))

/-! ## The conditions one by one -/

/-- The time `ζ v`, `v ∈ [0,1]`. -/
def tm (x : Pt) (v : I) : ℝ≥0 := x.1.2 * (v : ℝ).toNNReal

theorem tm_le (x : Pt) (v : I) : tm x v ≤ x.1.2 :=
  mul_le_of_le_one_right bot_le (Real.toNNReal_le_one.2 v.2.2)

theorem exists_tm (x : Pt) {u : ℝ≥0} (hu : u ≤ x.1.2) : ∃ v, tm x v = u := by
  rcases eq_or_ne x.1.2 0 with h | h
  · exact ⟨0, by unfold tm; rw [h, zero_mul]; exact (le_antisymm (hu.trans h.le) bot_le).symm⟩
  · refine ⟨⟨((u / x.1.2 : ℝ≥0) : ℝ), ⟨NNReal.coe_nonneg _, by exact_mod_cast div_le_one_of_le₀ hu bot_le⟩⟩, ?_⟩
    unfold tm
    rw [Real.toNNReal_coe, mul_div_cancel₀ _ h]

theorem continuous_tm : Continuous fun q : Pt × I => tm q.1 q.2 := by
  unfold tm
  exact (by fun_prop : Continuous fun q : Pt × I => q.1.1.2).mul
    (continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_snd))

theorem continuous_at_tm : Continuous fun q : Pt × I => q.1.2 (tm q.1 q.2) :=
  (by fun_prop : Continuous fun q : Pt × ℝ≥0 => q.1.2 q.2).comp (continuous_fst.prodMk continuous_tm)

theorem closed_stop : IsClosed {x : Pt | ∀ u, x.1.2 ≤ u → x.2 u = pole} := by
  have e : {x : Pt | ∀ u, x.1.2 ≤ u → x.2 u = pole} = ⋂ u : ℝ≥0, {x : Pt | x.2 (x.1.2 + u) = pole} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h u => h _ (le_add_of_nonneg_right bot_le), fun h u hu => ?_⟩
    rw [← add_tsub_cancel_of_le hu]; exact h _
  rw [e]
  refine isClosed_iInter fun u => isClosed_eq ?_ continuous_const
  exact (by fun_prop : Continuous fun q : Pt × ℝ≥0 => q.1.2 q.2).comp (continuous_id.prodMk (by fun_prop))

/-- The times which are not the only visit of their point. -/
def Mult : Set (Pt × ℝ≥0) := {q | ∃ v : I, q.1.2 (tm q.1 v) = q.1.2 q.2 ∧ tm q.1 v ≠ q.2}

theorem meas_mult : MeasurableSet Mult := by
  have h1 : Continuous fun r : (Pt × ℝ≥0) × I => tm r.1.1 r.2 :=
    continuous_tm.comp (by fun_prop : Continuous fun r : (Pt × ℝ≥0) × I => (r.1.1, r.2))
  have h2 : Continuous fun r : (Pt × ℝ≥0) × I => r.1.1.2 (tm r.1.1 r.2) :=
    continuous_at_tm.comp (by fun_prop : Continuous fun r : (Pt × ℝ≥0) × I => (r.1.1, r.2))
  exact meas_proj (C := {r : (Pt × ℝ≥0) × I | r.1.1.2 (tm r.1.1 r.2) = r.1.1.2 r.1.2}) (O := {r | tm r.1.1 r.2 ≠ r.1.2})
    (isClosed_eq h2 (by fun_prop)) (isOpen_ne_fun h1 (by fun_prop))

theorem meas_once : MeasurableSet {x : Pt | leb {t | t ≤ x.1.2 ∧ (x, t) ∈ Mult} = 0} := by
  have h : MeasurableSet {q : Pt × ℝ≥0 | q.2 ≤ q.1.1.2 ∧ q ∈ Mult} :=
    (measurableSet_le (by fun_prop) (by fun_prop)).inter meas_mult
  exact measurable_measure_prodMk_left (ν := leb) h (measurableSet_singleton 0)

theorem measurable_ext : Measurable ext := ContinuousMap.measurable_iff_eval.2 fun t => by
  exact (by fun_prop : Continuous fun e : C(ℝ≥0, ℝ × ℝ) => e t.toNNReal).measurable

end MoT.S26TR7
