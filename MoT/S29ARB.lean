import MoT.S26QA
import MoT.S35S1G
import MoT.Sk33Join

/-!
# Lemma 29.2, part B: the tail of the areas and the strong law

* `area_tail`: a jump of size `l` of intensity `c_p l^{-1-p} dl` with a disk of perimeter `l`: the area is above `ε` with intensity `C_A ε^{-p/2}`,
  `C_A = (c_p/p) E V^{p/2}`, `V` the area of the disk of perimeter one (text, the display for `E V^q < ∞`).
* `list_law`: the disks of one side of the chord, by disconnection, are a Poisson process (33.2).
* `area_clock`: the strong law for the areas of the list.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S29AR

open MoT.For MoT.Zip MoT.Lev MoT.Pf.S27_F1 MoT.S26TR16
open MoT.S27CD (rootKer rootKer_apply)
open MoT.Sec27 (levyUp)

variable {γ : ℝ}

/-- The size and the disk of an entry: the area is above `δ`. -/
def bigArea (γ δ : ℝ) : Set (ℝ × RDisk γ) := {y | ENNReal.ofReal δ < S29N1.affArea γ y.2.rep}

theorem meas_big (γ δ : ℝ) : MeasurableSet (bigArea γ δ) :=
  measurableSet_lt measurable_const ((S29N1.measurable_disk_area γ).comp measurable_snd)

/-- Sizes `l` for which `l² a > δ`. -/
theorem size_tail {p : ℝ} (hp : 1 < p ∧ p < 2) {δ : ℝ} (hδ : 0 < δ) {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    PiSt 1 p {l | ENNReal.ofReal δ < ENNReal.ofReal (l ^ 2) * a} = ENNReal.ofReal (cStable p / p * δ ^ (-(p / 2))) * a ^ (p / 2) := by
  have hp0 : 0 < p := by linarith [hp.1]
  have hc := Pf.S27_F1.cStable_pos hp
  rcases eq_or_ne a 0 with rfl | h0
  · simp [ENNReal.zero_rpow_of_pos (half_pos hp0)]
  obtain ⟨b, rfl⟩ : ∃ b : ℝ≥0, a = b := ⟨a.toNNReal, (ENNReal.coe_toNNReal ha).symm⟩
  have hb : 0 < (b : ℝ) := by exact_mod_cast pos_iff_ne_zero.2 (fun h => h0 (by rw [h]; rfl))
  set u : ℝ := Real.sqrt (δ / b) with hu
  have hu0 : 0 < u := Real.sqrt_pos.2 (div_pos hδ hb)
  have h1 : {l : ℝ | ENNReal.ofReal δ < ENNReal.ofReal (l ^ 2) * b} =ᵐ[PiSt 1 p] Ioi u := by
    have hpos : ∀ᵐ l ∂PiSt 1 p, 0 < l := (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hpos] with l hl
    refine propext ?_
    show ENNReal.ofReal δ < ENNReal.ofReal (l ^ 2) * b ↔ u < l
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (sq_nonneg l), ENNReal.ofReal_lt_ofReal_iff (by positivity), hu,
      Real.sqrt_lt' hl, div_lt_iff₀ hb]
  have h2 := tail_pow one_pos hp hu0 0 (by simpa using hp0)
  simp only [pow_zero, setLIntegral_one] at h2
  rw [measure_congr h1, h2, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos hb, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h3 : u ^ (-p) = δ ^ (-(p / 2)) * (b : ℝ) ^ (p / 2) := by
    rw [hu, Real.sqrt_eq_rpow, ← Real.rpow_mul (div_pos hδ hb).le, show 1 / 2 * -p = -(p / 2) by ring, Real.div_rpow hδ.le hb.le,
      Real.rpow_neg hb.le, div_inv_eq_mul]
  simp only [Nat.cast_zero, zero_sub, sub_zero, one_mul]
  rw [h3]; ring

/-- Almost every disk of perimeter `l` has an area which does not depend on the chart. -/
theorem ae_inv (hγ : γ ∈ Ioo 0 2) (l : ℝ) : ∀ᵐ g ∂diskAt γ 2 l, S29N1.affArea γ (RDisk.mk γ g).rep = qArea γ g univ := by
  have := GEN.isProb_diskSeed hγ
  obtain ⟨A, -, h2, h3, -, h5⟩ := S26QA.exists_set hγ
  rw [diskAt_eq_resize]
  exact S34J1.ae_map' (measurable_size γ l) (h3.mono fun h hh => disk_eq (h2 _ (h5 _ h hh)))

/-- **The tail of the areas.** -/
theorem area_tail (hγ : γ ∈ Ioo (√2) 2) : ∃ C : ℝ, 0 < C ∧ ∀ δ, 0 < δ →
    (levyUp (pIdx γ) ⊗ₘ rootKer hγ) (bigArea γ δ) = ENNReal.ofReal (C * δ ^ (-(pIdx γ / 2))) := by
  have hγ' := (MoT.S26TR16.range_facts hγ).1
  have hp := (pIdx_eq hγ).2
  have hp0 : 0 < pIdx γ := by linarith [hp.1]
  have hc := Pf.S27_F1.cStable_pos hp
  obtain ⟨h1, h2, h3⟩ := n26_Tr16b hγ
  have hA := measurable_area γ
  set D := diskAt γ 2 1 with hD
  have hDp : IsProbabilityMeasure D := by
    have := GEN.isProb_diskSeed hγ'
    rw [hD, diskAt_eq_resize]
    exact ⟨by rw [Measure.map_apply (measurable_size γ 1) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  set M := ∫⁻ g, qArea γ g univ ^ (pIdx γ / 2) ∂D with hM
  have hM1 : M ≠ ⊤ := (h2 _ (half_pos hp0) (by show pIdx γ / 2 < pIdx γ; linarith)).ne
  have hM0 : M ≠ 0 := fun h => by
    rw [hM, lintegral_eq_zero_iff (hA.pow_const _)] at h
    have h4 : ∀ᵐ g ∂D, False := by
      filter_upwards [h, (show ∀ᵐ g ∂D, qArea γ g univ ≠ 0 from by rw [ae_iff]; simpa using h3 0)] with g h5 h6
      exact h6 ((ENNReal.rpow_eq_zero_iff_of_pos (half_pos hp0)).1 h5)
    rw [ae_iff] at h4
    simp only [not_false_eq_true, ofPred_true, measure_univ, one_ne_zero] at h4
  refine ⟨cStable (pIdx γ) / pIdx γ * M.toReal, mul_pos (div_pos hc hp0) (ENNReal.toReal_pos hM0 hM1), fun δ hδ => ?_⟩
  have e1 : ∀ l, 0 < l → rootKer hγ l (Prod.mk l ⁻¹' bigArea γ δ) = D {g | ENNReal.ofReal δ < ENNReal.ofReal (l ^ 2) * qArea γ g univ} := by
    intro l hl
    have h4 := congrArg (fun m : Measure ℝ≥0∞ => m (Ioi (ENNReal.ofReal δ))) (h1 l hl)
    simp only [Measure.map_apply hA measurableSet_Ioi, Measure.map_apply (hA.const_mul _) measurableSet_Ioi] at h4
    rw [rootKer_apply hγ hl, rootedAt, Measure.map_apply (RDisk.measurable_mk γ) (measurable_prodMk_left (meas_big γ δ))]
    refine Eq.trans (measure_congr ?_) h4
    filter_upwards [ae_inv hγ' l] with g hg
    refine propext ?_
    show ENNReal.ofReal δ < S29N1.affArea γ (RDisk.mk γ g).rep ↔ ENNReal.ofReal δ < qArea γ g univ
    rw [hg]
  have hpos : ∀ᵐ l ∂PiSt 1 (pIdx γ), 0 < l := (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  have hS : MeasurableSet {q : ℝ × HField | ENNReal.ofReal δ < ENNReal.ofReal (q.1 ^ 2) * qArea γ q.2 univ} :=
    measurableSet_lt measurable_const ((measurable_fst.pow_const 2).ennreal_ofReal.mul (hA.comp measurable_snd))
  calc (levyUp (pIdx γ) ⊗ₘ rootKer hγ) (bigArea γ δ)
      = ∫⁻ l, rootKer hγ l (Prod.mk l ⁻¹' bigArea γ δ) ∂PiSt 1 (pIdx γ) := by rw [Measure.compProd_apply (meas_big γ δ), levyUp_eq]
    _ = ∫⁻ l, D {g | ENNReal.ofReal δ < ENNReal.ofReal (l ^ 2) * qArea γ g univ} ∂PiSt 1 (pIdx γ) := lintegral_congr_ae (hpos.mono e1)
    _ = ((PiSt 1 (pIdx γ)).prod D) {q | ENNReal.ofReal δ < ENNReal.ofReal (q.1 ^ 2) * qArea γ q.2 univ} := (Measure.prod_apply hS).symm
    _ = ∫⁻ g, PiSt 1 (pIdx γ) {l | ENNReal.ofReal δ < ENNReal.ofReal (l ^ 2) * qArea γ g univ} ∂D := Measure.prod_apply_symm hS
    _ = ∫⁻ g, ENNReal.ofReal (cStable (pIdx γ) / pIdx γ * δ ^ (-(pIdx γ / 2))) * qArea γ g univ ^ (pIdx γ / 2) ∂D := by
        refine lintegral_congr_ae ?_
        filter_upwards [(show ∀ᵐ g ∂D, qArea γ g univ ≠ ⊤ from by rw [ae_iff]; simpa using h3 ⊤)] with g hg using size_tail hp hδ hg
    _ = _ := by
        rw [lintegral_const_mul _ (hA.pow_const _), ← hM, ← ENNReal.ofReal_toReal hM1, ← ENNReal.ofReal_mul (by positivity),
          ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        congr 1; ring

/-! ## The list of one side -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

/-- **The disks of one side, by disconnection, are a Poisson process**: from 33.2. -/
theorem list_law (hγ : γ ∈ Ioo (√2) 2) (H : Setting γ P h c) (e : Side) :
    IsPoisson (fun ω => cutList γ (h ω, c ω) e) (leb.prod (levyUp (pIdx γ) ⊗ₘ rootKer hγ)) P := by
  have := H.prob
  obtain ⟨a1, a2, a3, -, -, -, a7, -⟩ := MoT.Sk33.n33_2 hγ H
  have hm : AEMeasurable (fun ω => cutList γ (h ω, c ω) e) P := by
    cases e
    · exact measurable_fst.comp_aemeasurable a7
    · exact measurable_snd.comp_aemeasurable a7
  have he := a2.mono fun ω h => h e
  refine POIA.of_identDistrib (S35S1.marked_poisson_down (K := rootKer hγ) (pIdx_eq hγ).2 (a1 e) (D := fun u ω => markAt γ (h ω, c ω) e u) ?_
    (hm.congr he)) (IdentDistrib.of_ae_eq hm he).symm
  intro n V hV hVJ hVi G hG A hA
  rw [a3 e n V hV hVJ hVi G hG A hA]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hVJ] with ω h1
  refine Finset.prod_congr rfl fun i _ => ?_
  show For.rootedAt γ _ _ = rootKer hγ _ _
  rw [rootKer_apply hγ (neg_pos.2 (h1 i))]

/-- **The strong law for the areas of one side.** -/
theorem area_clock (hγ : γ ∈ Ioo (√2) 2) {C : ℝ} (hC : 0 < C) (ht : ∀ δ, 0 < δ →
      (levyUp (pIdx γ) ⊗ₘ rootKer hγ) (bigArea γ δ) = ENNReal.ofReal (C * δ ^ (-(pIdx γ / 2)))) (H : Setting γ P h c) (e : Side) :
    ∀ᵐ ω ∂P, (∀ δ, 0 < δ → ∀ s : ℝ≥0, cutList γ (h ω, c ω) e (Iic s ×ˢ bigArea γ δ) ≠ ⊤) ∧
      TendstoLocallyUniformly (fun (δ : ℝ) (s : ℝ≥0) => C⁻¹ * δ ^ (pIdx γ / 2) * (cutList γ (h ω, c ω) e (Iic s ×ˢ bigArea γ δ)).toReal)
        (fun s => (s : ℝ)) (𝓝[>] 0) := by
  have hp := (pIdx_eq hγ).2
  filter_upwards [S04C0.strongLaw_sets (list_law hγ H e) hC (by linarith [hp.1] : 0 < pIdx γ / 2) (fun δ _ => meas_big γ δ)
    (fun δ δ' _ h y hy => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h) hy) ht] with ω hω
  exact ⟨hω.1, S27F8.locally_of_Iic hω.2⟩

end MoT.S29AR
