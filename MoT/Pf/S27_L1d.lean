import MoT.Pf.S27_L1
import MoT.Pf.S27_F1d

/-!
The entry of a raw forest with a given label, and what almost every raw forest looks like: the labels of
its entries are the jump times of its path, each once, and the sizes are the jumps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S27_L1

open MoT.For MoT.Pf.S27_F1

/-- The entry `n` of `r` is occupied and has the label `v`. -/
def Has (v : ℝ≥0) (r : RawForest) (n : ℕ) : Prop := ∃ j, r n = some j ∧ j.1 = (v : ℝ)

theorem measurable_option_elim {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (d : Y) {f : X → Y}
    (hf : Measurable f) : Measurable fun o : Option X => o.elim d f := by
  intro B hB
  have hn : MeasurableSet ({none} : Set (Option X)) := MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  have e : (fun o : Option X => o.elim d f) ⁻¹' B = some '' (f ⁻¹' B) ∪ ({none} ∩ {_o | d ∈ B}) := by
    ext o
    cases o <;> simp
  rw [e]
  exact (measurableSet_some (hf hB)).union (hn.inter (MeasurableSet.const _))

/-- The labels of the entries are the jump times of the path, each once, and the sizes are the jumps. -/
structure Nice (p : ℝ) (r : RawForest) : Prop where
  mem : ∀ v ∈ Lev.jumps (rawPath p r), ∃ n j, r n = some j ∧ j.1 = (v : ℝ) ∧ j.2.1 = Lev.jump (rawPath p r) v
  uniq : ∀ (v : ℝ≥0) (n m : ℕ), Has v r n → Has v r m → n = m

/-- Almost surely no label is negative. -/
theorem ae_label_nonneg (γ : ℝ) : ∀ᵐ r ∂rawForest γ, ∀ n j, r n = some j → 0 ≤ j.1 := by
  set μ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod (jumpMeas (4 / γ ^ 2)) with hμ
  have : SFinite (jumpMeas (4 / γ ^ 2)) := by unfold jumpMeas; infer_instance
  have hA : MeasurableSet (Iio (0 : ℝ) ×ˢ (univ : Set ℝ)) := measurableSet_Iio.prod MeasurableSet.univ
  have hM : μ (Iio (0 : ℝ) ×ˢ univ) = 0 := by
    have : (volume.restrict (Ioi (0 : ℝ))) (Iio 0) = 0 := by
      rw [Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi, Ioo_self, measure_empty]
    rw [hμ, Measure.prod_prod, this, zero_mul]
  have h0 : ∀ᵐ q ∂poissonSeq μ, pointMeasure q (Iio (0 : ℝ) ×ˢ univ) = 0 := by
    have h1 := POIA.mean_set (isPoisson_poissonSeq μ) hA (by rw [hM]; exact ENNReal.zero_ne_top)
    rw [hM] at h1
    exact (lintegral_eq_zero_iff ((Measure.measurable_coe hA).comp measurable_pointMeasure)).1 h1
  have hq : ∀ᵐ q ∂poissonSeq μ, ∀ n x, q n = some x → 0 ≤ x.1 := by
    filter_upwards [h0] with q hq n x hn
    by_contra hx
    have h1 : (q n).elim 0 Measure.dirac ≤ pointMeasure q := Measure.le_sum (fun m => (q m).elim 0 Measure.dirac) n
    have h2 := h1 (Iio (0 : ℝ) ×ˢ univ)
    rw [hn, hq] at h2
    change Measure.dirac x (Iio (0 : ℝ) ×ˢ univ) ≤ 0 at h2
    rw [Measure.dirac_apply_of_mem (show x ∈ Iio (0 : ℝ) ×ˢ univ from ⟨not_le.1 hx, mem_univ _⟩)] at h2
    exact one_ne_zero (nonpos_iff_eq_zero.1 h2)
  set D : Measure (ℕ → HField) := Measure.infinitePi fun _ : ℕ => asProb (diskSeed γ) with hD
  have hraw : rawForest γ = ((poissonSeq μ).prod D).map (attachDisk γ) := rfl
  have hmeas : MeasurableSet {r : RawForest | ∀ n j, r n = some j → 0 ≤ j.1} := by
    have e : {r : RawForest | ∀ n j, r n = some j → 0 ≤ j.1} =
        ⋂ n, (fun r : RawForest => r n) ⁻¹' (some '' {j : ℝ × (ℝ × HField) | j.1 < 0})ᶜ := by
      ext r
      simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_compl_iff, mem_image, not_exists, not_and]
      constructor
      · intro h n j hj he
        exact absurd (h n j he.symm) (not_le.2 hj)
      · intro h n j hj
        by_contra hc
        exact h n j (not_le.1 hc) hj.symm
    rw [e]
    exact MeasurableSet.iInter fun n => measurable_pi_apply n
      (measurableSet_some (measurableSet_lt measurable_fst measurable_const)).compl
  rw [hraw, ae_map_iff (measurable_attachDisk γ).aemeasurable hmeas]
  refine Measure.quasiMeasurePreserving_fst.ae hq |>.mono fun x hx n j hj => ?_
  unfold attachDisk at hj
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hj
  exact hx n y hy

theorem ae_nice {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) : ∀ᵐ r ∂rawForest γ, Nice (4 / γ ^ 2) r := by
  set p := 4 / γ ^ 2 with hp
  filter_upwards [ae_atoms (isPoisson_jumpPoints γ) measurable_jumpPoints one_pos (index_mem hγ),
    ae_label_nonneg γ] with r hr h0
  obtain ⟨-, hatoms⟩ := hr
  have epath : (fun t => Phi 1 p (jumpPoints r) t) = rawPath p r := funext fun t => (rawPath_eq p r t).symm
  rw [← hp, epath] at hatoms
  set J := Lev.jumps (rawPath p r)
  set m := Lev.jump (rawPath p r)
  have hmark : ∀ (B : Set (ℝ≥0 × ℝ)), MeasurableSet B →
      jumpPoints r B = ∑' v : J, B.indicator 1 ((v : ℝ≥0), m v) := by
    intro B hB
    rw [hatoms]
    unfold Lev.markMeasure
    rw [Measure.sum_apply _ hB]
    exact tsum_congr fun v => Measure.dirac_apply' _ hB
  have hjp : ∀ (B : Set (ℝ≥0 × ℝ)), MeasurableSet B →
      jumpPoints r B = ∑' n, (some '' (labelSize ⁻¹' B) : Set (Option (ℝ × (ℝ × HField)))).indicator 1 (r n) := by
    intro B hB
    unfold jumpPoints
    rw [Measure.sum_apply _ hB]
    exact tsum_congr fun n => elim_dirac labelSize _ hB
  refine ⟨fun v hv => ?_, fun v n n' hn hn' => ?_⟩
  · have hB : MeasurableSet ({(v, m v)} : Set (ℝ≥0 × ℝ)) := measurableSet_singleton _
    have h1 : jumpPoints r {(v, m v)} ≠ 0 := by
      rw [hmark _ hB]
      intro hz
      have h2 := ENNReal.tsum_eq_zero.1 hz ⟨v, hv⟩
      rw [indicator_of_mem (mem_singleton _), Pi.one_apply] at h2
      exact one_ne_zero h2
    rw [hjp _ hB] at h1
    obtain ⟨n, hn⟩ := not_forall.1 fun h => h1 (ENNReal.tsum_eq_zero.2 h)
    obtain ⟨j, hj, he⟩ := mem_of_indicator_ne_zero hn
    have he' : labelSize j = (v, m v) := hj
    have h3 : j.1.toNNReal = v := congrArg Prod.fst he'
    refine ⟨n, j, he.symm, ?_, congrArg Prod.snd he'⟩
    rw [← h3, Real.coe_toNNReal _ (h0 n j he.symm)]
  · have hB : MeasurableSet ({v} ×ˢ (univ : Set ℝ)) := (measurableSet_singleton v).prod MeasurableSet.univ
    have h1 : jumpPoints r ({v} ×ˢ univ) ≤ 1 := by
      rw [hmark _ hB]
      by_cases hv : v ∈ J
      · rw [tsum_eq_single (⟨v, hv⟩ : J)]
        · exact indicator_le_self' (fun _ _ => zero_le) _
        · intro w hw
          refine indicator_of_notMem (fun h => hw (Subtype.ext ?_)) _
          exact h.1
      · refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun w => ?_) zero_le_one
        refine indicator_of_notMem (fun h => hv ?_) _
        have e : (w : ℝ≥0) = v := h.1
        exact e ▸ w.2
    by_contra hne
    rw [hjp _ hB] at h1
    have h1' : ∀ k, Has v r k →
        (some '' (labelSize ⁻¹' ({v} ×ˢ univ)) : Set (Option (ℝ × (ℝ × HField)))).indicator (1 : Option (ℝ × (ℝ × HField)) → ℝ≥0∞) (r k) = 1 := by
      rintro k ⟨j, hj, hjv⟩
      rw [indicator_of_mem]
      · rfl
      refine ⟨j, ⟨?_, mem_univ _⟩, hj.symm⟩
      show j.1.toNNReal = v
      rw [hjv, Real.toNNReal_coe]
    have h2 := (ENNReal.sum_le_tsum {n, n'}).trans h1
    rw [Finset.sum_pair hne, h1' n hn, h1' n' hn', one_add_one_eq_two] at h2
    exact absurd h2 (by norm_num)

end MoT.Pf.S27_L1
