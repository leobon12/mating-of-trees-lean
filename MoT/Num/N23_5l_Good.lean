import MoT.Num.N23_5l_Glue
import MoT.Num.N23_5e_WedgeChaos
import MoT.Num.N23_5e_Chord

/-! # Lemma 23.5, local form: the good event

Nothing random. `Good γ c m V k A` says that the chaos of the field `k` on `V` over the content of the chord `A` is `c` times the length of `A` in
`V`. It passes to smaller windows (`good_restrict`), to fields with a continuous addition (`good_add`), and from the windows of a countable
cover to their union (`good_glue`), always with the same `c`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Anc

namespace MoT.N23.Local

/-- **The good event** for a field `k` on `V` and a curve `A`: the chaos of `k` over the content of `A` exists, with the bounds which make it
stable (`ChaosGood`); the length of `A` in `V` exists; and the chaos is `c` times the length. -/
def Good (γ : ℝ) (c : ℝ≥0) (m : Curve → Measure ℝ) (V : Window) (k : Fld V) (A : Curve) : Prop :=
  OpenChord A ∧ ∃ (M : Measure ℂ) (ν : Measure ℝ), ChaosGood γ k ((m A).map (point A)) M ∧ IsLengthIn γ k A ν ∧
    M = (c : ℝ≥0∞) • ν.map (point A)

/-- A time is in the window if the point is. -/
theorem mem_times {A : Curve} (hA : OpenChord A) {W : Window} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : t ∈ timesIn A W ↔ point A t ∈ points W := by
  obtain ⟨z, -, e⟩ := hA.inside ⟨t, ht, rfl⟩
  have h1 : point A t = z := by show value (A.run t) = z; rw [← e]; rfl
  rw [h1]
  constructor
  · rintro ⟨-, w, hw, e'⟩
    have : w = z := OnePoint.coe_injective (e'.trans e.symm)
    exact this ▸ hw
  · exact fun h => ⟨ht, z, h, e⟩

/-- The image of a measure on times, restricted to a window of the plane. -/
theorem image_window {A : Curve} (hA : OpenChord A) {V W : Window} {ν : Measure ℝ} (h : ν (timesIn A V)ᶜ = 0) (c : ℝ≥0∞) :
    (c • ν.map (point A)).restrict (points W) = c • (ν.restrict (timesIn A W)).map (point A) := by
  have h1 : (ν.map (point A)).restrict (points W) = (ν.restrict (point A ⁻¹' points W)).map (point A) :=
    Measure.restrict_map (ChordChaos.measurable_point A) W.isOpen.measurableSet
  rw [Measure.restrict_smul, h1]
  congr 2
  refine Measure.restrict_congr_set ?_
  have h' : ∀ᵐ t ∂ν, t ∈ timesIn A V := ae_iff.2 h
  filter_upwards [h'] with t ht
  exact propext (mem_times hA ht.1).symm

/-- The good event passes to smaller windows. -/
theorem good_restrict {γ : ℝ} {c : ℝ≥0} {m : Curve → Measure ℝ} (W V : Window) (k : Fld V) (A : Curve) (hW : W ≤ V)
    (H : Good γ c m V k A) : Good γ c m W (restrictField W k) A := by
  obtain ⟨hA, M, ν, h1, h2, h3⟩ := H
  refine ⟨hA, _, _, h1.restrict hW, h2.restrict hA hW, ?_⟩
  rw [h3, image_window hA h2.supp]

/-- The good event passes to the field with a continuous addition: both sides get the same density. -/
theorem good_add {γ : ℝ} {c : ℝ≥0} {m : Curve → Measure ℝ} (V : Window) (k : Fld V) (A : Curve) (φ : ℂ → ℝ)
    (hφ : ContinuousOn φ (points V)) (H : Good γ c m V k A) : Good γ c m V (k + regular V φ) A := by
  obtain ⟨hA, M, ν, h1, h2, h3⟩ := H
  refine ⟨hA, _, _, h1.add hφ, h2.add hA hφ, ?_⟩
  set Φ : ℂ → ℝ≥0∞ := (points V).piecewise (fun z => ENNReal.ofReal (Real.exp (γ / 2 * φ z))) 0 with hΦ
  have hΦm : Measurable Φ := ContinuousOn.measurable_piecewise (ENNReal.continuous_ofReal.comp_continuousOn
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hφ))) continuousOn_const V.isOpen.measurableSet
  have e1 : (M.withDensity fun z => ENNReal.ofReal (Real.exp (γ / 2 * φ z))) = M.withDensity Φ := by
    refine withDensity_congr_ae ?_
    have : ∀ᵐ z ∂M, z ∈ points V := ae_iff.2 h1.lim.1
    filter_upwards [this] with z hz
    rw [hΦ, piecewise_eq_of_mem _ _ _ hz]
  rw [e1, h3, withDensity_smul_measure, map_dens (ChordChaos.measurable_point A).aemeasurable hΦm (w := dens γ A V φ) ?_]
  have h' : ∀ᵐ t ∂ν, t ∈ timesIn A V := ae_iff.2 h2.supp
  filter_upwards [h'] with t ht
  rw [hΦ, dens, piecewise_eq_of_mem _ _ _ ht, piecewise_eq_of_mem _ _ _ ((mem_times hA ht.1).1 ht)]

/-- Two measures in the plane which vanish off `V` and agree on a countable open cover of `V`. -/
theorem eq_of_cover {V : Window} {W : ℕ → Window} (hc : points V ⊆ ⋃ i, points (W i)) {M M' : Measure ℂ} (h : M (points V)ᶜ = 0)
    (h' : M' (points V)ᶜ = 0) (H : ∀ i, M.restrict (points (W i)) = M'.restrict (points (W i))) : M = M' := by
  have h1 : M.restrict (⋃ i, points (W i)) = M'.restrict (⋃ i, points (W i)) := Measure.restrict_iUnion_congr.2 H
  have h2 : ∀ {N : Measure ℂ}, N (points V)ᶜ = 0 → N.restrict (⋃ i, points (W i)) = N := fun {N} hN =>
    Measure.restrict_eq_self_of_ae_mem (ae_iff.2 (measure_mono_null (fun z (hz : ¬ z ∈ ⋃ i, points (W i)) hzV => hz (hc hzV)) hN))
  rw [← h2 h, h1, h2 h']

/-- The good event for countably many windows which cover `V` gives the good event for `V`. -/
theorem good_glue {γ : ℝ} {c : ℝ≥0} {m : Curve → Measure ℝ} (V : Window) (k : Fld V) (A : Curve) (W : ℕ → Window)
    (ht : Sk03.LocTest k) (hW : ∀ i, W i ≤ V) (hc : points V ⊆ ⋃ i, points (W i))
    (H : ∀ i, Good γ c m (W i) (restrictField (W i) k) A) : Good γ c m V k A := by
  have hA := (H 0).1
  choose M ν h1 h2 h3 using fun i => (H i).2
  have hfin : ∀ K, IsCompact K → K ⊆ points V → (m A).map (point A) K < ⊤ := fun K hK hKV => by
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover _ (fun i => (W i).isOpen) (hKV.trans hc)
    obtain ⟨L, hL, hLW, rfl⟩ := hK.finite_compact_cover t _ (fun i _ => (W i).isOpen) ht
    exact (measure_biUnion_finset_le t L).trans_lt (ENNReal.sum_lt_top.2 fun i _ => (h1 i).fin _ (hL i) (hLW i))
  obtain ⟨M', hM'⟩ := ChordChaos.good_glue hfin ht hW hc fun i => ⟨M i, h1 i⟩
  obtain ⟨N, hN, hr⟩ := IsLengthIn.glue hA hW hc h2
  refine ⟨hA, M', N, hM', hN, eq_of_cover hc hM'.lim.1 ?_ fun i => ?_⟩
  · have e : (N.map (point A)) (points V)ᶜ = 0 := by
      refine (Measure.map_apply (ChordChaos.measurable_point A) (show MeasurableSet (points V)ᶜ from V.isOpen.measurableSet.compl)).trans ?_
      exact measure_mono_null (fun t (ht : ¬ point A t ∈ points V) h => ht ((mem_times hA h.1).1 h)) hN.supp
    rw [Measure.smul_apply, e, smul_zero]
  · rw [image_window hA hN.supp, hr i, ← h3 i]
    exact (hM'.restrict (hW i)).unique (h1 i)

end MoT.N23.Local
