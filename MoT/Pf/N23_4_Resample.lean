import MoT.Num.N23_4Pieces
import MoT.Pf.S17_N17_3b
import IGBlueprint.Lib.N21_2FinModA
import IGBlueprint.Lib.N29_7FinCond

/-! # Proposition 23.4 (b): the conditionally independent copy

`E` is coded by which rational boxes each of the two relations meets, a point of a countable product.  The curve is a
function of the field, which lives on a standard Borel space, so the field has a conditional law given the code.  Two
fields drawn independently from it give the pair. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.N23

namespace MoT.Pf.N23_4_Resample

/-- Zero exactly on the tree relation of a continuous function. -/
def gap (z : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  |z p.1 - z p.2| + (z p.1 - sInf ((fun θ => z (p.1 + θ * (p.2 - p.1))) '' Icc (0 : ℝ) 1))

lemma image_param (z : ℝ → ℝ) (s t : ℝ) :
    (fun θ => z (s + θ * (t - s))) '' Icc (0 : ℝ) 1 = z '' uIcc s t := by
  rw [← segment_eq_uIcc, segment_eq_image', image_image]
  rfl

lemma mem_treeRel_iff {z : ℝ → ℝ} (hz : Continuous z) (p : ℝ × ℝ) : p ∈ Sfc.treeRel z ↔ gap z p = 0 := by
  have hbd : BddBelow (z '' uIcc p.1 p.2) := (isCompact_uIcc.image hz).bddBelow
  have hle : sInf (z '' uIcc p.1 p.2) ≤ z p.1 := csInf_le hbd (mem_image_of_mem z left_mem_uIcc)
  have hne : (z '' uIcc p.1 p.2).Nonempty := ⟨z p.1, mem_image_of_mem z left_mem_uIcc⟩
  unfold gap
  rw [image_param, add_eq_zero_iff_of_nonneg (abs_nonneg _) (sub_nonneg.2 hle), abs_eq_zero, sub_eq_zero,
    sub_eq_zero]
  refine and_congr_right fun _ => ⟨fun h => le_antisymm ?_ hle, fun h u hu => ?_⟩
  · exact le_csInf hne (by rintro _ ⟨u, hu, rfl⟩; exact h u hu)
  · rw [h]
    exact csInf_le hbd (mem_image_of_mem z hu)

lemma continuous_gap {z : ℝ → ℝ} (hz : Continuous z) : Continuous (gap z) := by
  have h : Continuous fun p : ℝ × ℝ => sInf ((fun θ => z (p.1 + θ * (p.2 - p.1))) '' Icc (0 : ℝ) 1) := by
    refine isCompact_Icc.continuous_sInf (f := fun (p : ℝ × ℝ) (θ : ℝ) => z (p.1 + θ * (p.2 - p.1))) ?_
    exact hz.comp ((continuous_fst.comp continuous_fst).add (continuous_snd.mul
      ((continuous_snd.comp continuous_fst).sub (continuous_fst.comp continuous_fst))))
  unfold gap
  exact ((hz.comp continuous_fst).sub (hz.comp continuous_snd)).abs.add ((hz.comp continuous_fst).sub h)

/-- A rational of a closed interval with rational ends near a given point of it. -/
lemma rat_near {a b : ℚ} {x : ℝ} (hx : x ∈ Icc (a : ℝ) b) {U : Set ℝ} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ q : ℚ, (q : ℝ) ∈ U ∧ (q : ℝ) ∈ Icc (a : ℝ) b := by
  rcases (hx.1.trans hx.2).eq_or_lt with h | h
  · have hxa : x = (a : ℝ) := le_antisymm (h ▸ hx.2) hx.1
    exact ⟨a, hxa ▸ hxU, le_rfl, hx.1.trans hx.2⟩
  · have hcl : x ∈ closure (Ioo (a : ℝ) b) := by rw [closure_Ioo h.ne]; exact hx
    have hne : (U ∩ Ioo (a : ℝ) b).Nonempty := mem_closure_iff.1 hcl U hU hxU
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open (hU.inter isOpen_Ioo) hne
    exact ⟨q, hq.1, Ioo_subset_Icc_self hq.2⟩

lemma exists_box_iff {z : ℝ → ℝ} (hz : Continuous z) (a b c d : ℚ) :
    (∃ p ∈ Sfc.treeRel z, p.1 ∈ Icc (a : ℝ) b ∧ p.2 ∈ Icc (c : ℝ) d) ↔
      ∀ n : ℕ, ∃ q : ℚ × ℚ, ((q.1 : ℝ) ∈ Icc (a : ℝ) b ∧ (q.2 : ℝ) ∈ Icc (c : ℝ) d) ∧
        gap z ((q.1 : ℝ), (q.2 : ℝ)) < 1 / ((n : ℝ) + 1) := by
  constructor
  · rintro ⟨p, hp, h1, h2⟩ n
    have hU : IsOpen {x : ℝ × ℝ | gap z x < 1 / ((n : ℝ) + 1)} := isOpen_lt (continuous_gap hz) continuous_const
    have hpU : p ∈ {x : ℝ × ℝ | gap z x < 1 / ((n : ℝ) + 1)} := by
      show gap z p < 1 / ((n : ℝ) + 1)
      rw [(mem_treeRel_iff hz p).1 hp]
      positivity
    obtain ⟨U, V, hU', hV', hpU', hpV', hUV⟩ := isOpen_prod_iff.1 hU p.1 p.2 hpU
    obtain ⟨q1, hq1, hq1'⟩ := rat_near h1 hU' hpU'
    obtain ⟨q2, hq2, hq2'⟩ := rat_near h2 hV' hpV'
    exact ⟨(q1, q2), ⟨hq1', hq2'⟩, hUV (Set.mk_mem_prod hq1 hq2)⟩
  · intro h
    choose q hq hg using h
    have hne : (Icc (a : ℝ) b ×ˢ Icc (c : ℝ) d).Nonempty := ⟨((q 0).1, (q 0).2), (hq 0).1, (hq 0).2⟩
    obtain ⟨p, hp, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hne (continuous_gap hz).continuousOn
    have hp0 : 0 ≤ gap z p := by
      have hbd : BddBelow (z '' uIcc p.1 p.2) := (isCompact_uIcc.image hz).bddBelow
      have hle : sInf (z '' uIcc p.1 p.2) ≤ z p.1 := csInf_le hbd (mem_image_of_mem z left_mem_uIcc)
      unfold gap
      rw [image_param]
      exact add_nonneg (abs_nonneg _) (sub_nonneg.2 hle)
    have hp1 : gap z p ≤ 0 := by
      by_contra hc
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (not_le.1 hc)
      have h1 : gap z p ≤ gap z (((q n).1 : ℝ), ((q n).2 : ℝ)) := hmin (Set.mk_mem_prod (hq n).1 (hq n).2)
      exact lt_irrefl _ (h1.trans_lt ((hg n).trans hn))
    exact ⟨p, (mem_treeRel_iff hz p).2 (le_antisymm hp1 hp0), hp.1, hp.2⟩

section
variable {A : Contour → ℝ → ℝ × ℝ} (hAm : Measurable A) (hAc : ∀ c, Continuous (A c))
include hAm hAc

lemma measurable_gap (i : Side) (s t : ℝ) : Measurable fun c => gap (fun u => Sfc.coord i (A c u)) (s, t) := by
  have hz : ∀ u, Measurable fun c => Sfc.coord i (A c u) := fun u => by
    cases i
    · exact measurable_fst.comp ((measurable_pi_apply u).comp hAm)
    · exact measurable_snd.comp ((measurable_pi_apply u).comp hAm)
  have hzc : ∀ c, Continuous fun u => Sfc.coord i (A c u) := fun c => by
    cases i
    · exact continuous_fst.comp (hAc c)
    · exact continuous_snd.comp (hAc c)
  have hm : Measurable fun c => sInf ((fun θ => Sfc.coord i (A c (s + θ * (t - s)))) '' Icc (0 : ℝ) 1) := by
    refine measurable_of_Iio fun x => ?_
    have e : (fun c => sInf ((fun θ => Sfc.coord i (A c (s + θ * (t - s)))) '' Icc (0 : ℝ) 1)) ⁻¹' Iio x =
        ⋃ r : ℚ, ⋃ (_ : (r : ℝ) ∈ Icc (0 : ℝ) 1), {c | Sfc.coord i (A c (s + r * (t - s))) < x} := by
      ext c
      have hc : Continuous fun θ : ℝ => Sfc.coord i (A c (s + θ * (t - s))) :=
        (hzc c).comp (continuous_const.add (continuous_id.mul continuous_const))
      simp only [mem_preimage, mem_Iio, mem_iUnion, mem_ofPred_eq, exists_prop]
      constructor
      · intro h
        obtain ⟨_, ⟨θ, hθ, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt ((nonempty_Icc.2 zero_le_one).image _) h
        have hθ' : θ ∈ Icc ((0 : ℚ) : ℝ) ((1 : ℚ) : ℝ) := by simpa using hθ
        obtain ⟨r, hr, hr'⟩ := rat_near hθ' (isOpen_lt hc continuous_const) hlt
        exact ⟨r, by simpa using hr', hr⟩
      · rintro ⟨r, hr, hlt⟩
        exact (csInf_le (isCompact_Icc.image hc).bddBelow (mem_image_of_mem _ hr)).trans_lt hlt
    rw [e]
    exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => measurableSet_lt (hz _) measurable_const
  exact (measurable_norm.comp ((hz s).sub (hz t))).add ((hz s).sub hm)

lemma measurable_code : Measurable (code A) := by
  refine Measurable.of_eval fun k => measurableSet_setOf.1 ?_
  have e : {c | code A c k} = ⋂ n : ℕ, ⋃ q : ℚ × ℚ,
      {c | ((q.1 : ℝ) ∈ Icc (k.2.1.1 : ℝ) k.2.1.2 ∧ (q.2 : ℝ) ∈ Icc (k.2.2.1 : ℝ) k.2.2.2) ∧
        gap (fun u => Sfc.coord k.1 (A c u)) ((q.1 : ℝ), (q.2 : ℝ)) < 1 / ((n : ℝ) + 1)} := by
    ext c
    have hzc : Continuous fun u => Sfc.coord k.1 (A c u) := by
      cases k.1
      · exact continuous_fst.comp (hAc c)
      · exact continuous_snd.comp (hAc c)
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    exact exists_box_iff hzc _ _ _ _
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => ?_
  exact (MeasurableSet.const _).inter (measurableSet_lt (measurable_gap hAm hAc k.1 _ _) measurable_const)

end

instance : StandardBorelSpace (Fld (⊤ : Window)) := LQGMetric.standardBorelSpace_distOn ⊤

/-- (b) The resampled pair exists. -/
theorem exists_resample (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (A : Contour → ℝ → ℝ × ℝ) (hAm : Measurable A)
    (hAc : ∀ c, Continuous (A c)) : ∃ Q, IsResample γ A Q := by
  have hμ : IsProbabilityMeasure (Sfc.curveLaw γ) := MoT.Pf.S17_N17_3b.curve_prob hγ
  set r := period (γ ^ 2) with hrdef
  have hr : 0 < r := by
    have h1 : 0 < 2 / γ - γ / 2 := by
      rw [sub_pos, div_lt_div_iff₀ two_pos hγ.1]
      nlinarith [hγ.1, hγ.2]
    have h2 : chi (γ ^ 2) = 2 / γ - γ / 2 := by
      show QuantumZipper.chiC (γ ^ 2) = _
      unfold QuantumZipper.chiC
      rw [Real.sqrt_sq hγ.1.le]
    rw [hrdef]
    unfold period
    rw [h2]
    exact mul_pos (mul_pos two_pos Real.pi_pos) h1
  have hf : Measurable (planeContour (γ ^ 2)) := (IGBlueprint.n32_2 _ (MoT.Sfc.flowing_sq hγ)).1.1
  have hmap : (wpField r).map (planeContour (γ ^ 2)) = Sfc.curveLaw γ := rfl
  have hwp : IsProbabilityMeasure (wpField r) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).1 (hmap ▸ hμ)
  haveI : Fact (points (⊤ : Window)).Nonempty := ⟨⟨0, trivial⟩⟩
  have hrep : Measurable fun x : ModField (⊤ : Window) r => x.rep := IGBlueprint.Lib.N21_2Fin.measurable_rep hr
  have hred : Measurable (reduceField (U := (⊤ : Window)) r) := fun _ hs => hs
  set ν : Measure (Fld (⊤ : Window)) := (wpField r).map (fun x => x.rep) with hν
  have hνp : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hrep.aemeasurable).2 hwp
  set W : Fld (⊤ : Window) → Contour := fun g => planeContour (γ ^ 2) (reduceField r g) with hWdef
  have hW : Measurable W := hf.comp hred
  have hνW : ν.map W = Sfc.curveLaw γ := by
    have e : (W ∘ fun x : ModField (⊤ : Window) r => x.rep) = planeContour (γ ^ 2) := funext fun x => by
      show planeContour (γ ^ 2) (reduceField r x.rep) = _
      rw [IGBlueprint.Lib.N21_2.reduce_rep hr]
    rw [hν, Measure.map_map hW hrep, e, hmap]
  have hc : Measurable (code A) := measurable_code hAm hAc
  set X := fun g => code A (W g) with hXdef
  have hX : Measurable X := hc.comp hW
  set κ := condDistrib (fun g : Fld (⊤ : Window) => g) X ν with hκ
  set ρ := ν.map X with hρ
  have hρp : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 hνp
  have hμρ : (Sfc.curveLaw γ).map (code A) = ρ := by
    rw [← hνW, Measure.map_map hc hW]
    rfl
  set Q := (((κ ×ₖ κ) ∘ₘ ρ).map (Prod.map W W)) with hQ
  have hgm : ∀ S : Set Contour, MeasurableSet S → Measurable fun e => (κ e).real (W ⁻¹' S) := fun S hS =>
    (κ.measurable_coe (hW hS)).ennreal_toReal
  have hce : ∀ S : Set Contour, MeasurableSet S →
      (Sfc.curveLaw γ)[S.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap (code A) inferInstance]
        =ᵐ[Sfc.curveLaw γ] fun c => (κ (code A c)).real (W ⁻¹' S) := by
    intro S hS
    have hle : MeasurableSpace.comap (code A) inferInstance ≤ (inferInstance : MeasurableSpace Contour) :=
      hc.comap_le
    have hint : Integrable (fun c => (κ (code A c)).real (W ⁻¹' S)) (Sfc.curveLaw γ) := by
      refine Integrable.of_bound ((hgm S hS).comp hc).aestronglyMeasurable 1 (ae_of_all _ fun c => ?_)
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    refine (ae_eq_condExp_of_forall_setIntegral_eq hle ((integrable_const 1).indicator hS)
      (fun _ _ _ => hint.integrableOn) (fun s hs _ => ?_)
      ((hgm S hS).comp (comap_measurable (code A))).aestronglyMeasurable).symm
    obtain ⟨B, hB, rfl⟩ := hs
    have h1 : ∫ c in code A ⁻¹' B, (κ (code A c)).real (W ⁻¹' S) ∂Sfc.curveLaw γ =
        ∫ e in B, (κ e).real (W ⁻¹' S) ∂ρ := by
      rw [← hμρ, setIntegral_map hB (hgm S hS).aestronglyMeasurable hc.aemeasurable]
    have h2 : ∫⁻ e in B, κ e (W ⁻¹' S) ∂ρ = Sfc.curveLaw γ (code A ⁻¹' B ∩ S) := by
      have h3 := compProd_map_condDistrib (X := X) (Y := fun g : Fld (⊤ : Window) => g) (μ := ν)
        hX.aemeasurable measurable_id.aemeasurable
      have h4 := congrArg (fun m : Measure _ => m (B ×ˢ (W ⁻¹' S))) h3
      have hXi : Measurable fun g : Fld (⊤ : Window) => (X g, g) := hX.prodMk measurable_id
      rw [Measure.compProd_apply_prod hB (hW hS), ← hρ, ← hκ,
        Measure.map_apply hXi (hB.prod (hW hS))] at h4
      rw [h4, ← hνW, Measure.map_apply hW ((hc hB).inter hS)]
      rfl
    rw [h1, setIntegral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
    unfold Measure.real
    rw [integral_toReal (κ.measurable_coe (hW hS)).aemeasurable (ae_of_all _ fun e => measure_lt_top _ _), h2]
  refine ⟨Q, ⟨?_, fun S T hS hT => ?_⟩⟩
  · exact (Measure.isProbabilityMeasure_map_iff (hW.prodMap hW).aemeasurable).2 inferInstance
  have hQv : Q (S ×ˢ T) = ∫⁻ e, κ e (W ⁻¹' S) * κ e (W ⁻¹' T) ∂ρ := by
    rw [hQ, Measure.map_apply (hW.prodMap hW) (hS.prod hT)]
    have e : Prod.map W W ⁻¹' (S ×ˢ T) = (W ⁻¹' S) ×ˢ (W ⁻¹' T) := rfl
    rw [e, Measure.bind_apply ((hW hS).prod (hW hT)) (Kernel.aemeasurable _)]
    exact lintegral_congr fun a => Kernel.prod_apply_prod
  have hR : Q.real (S ×ˢ T) = ∫ e, (κ e).real (W ⁻¹' S) * (κ e).real (W ⁻¹' T) ∂ρ := by
    unfold Measure.real
    have hm : Measurable fun e => κ e (W ⁻¹' S) * κ e (W ⁻¹' T) :=
      (κ.measurable_coe (hW hS)).mul (κ.measurable_coe (hW hT))
    rw [hQv, ← integral_toReal hm.aemeasurable
      (ae_of_all _ fun e => ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _))]
    simp only [ENNReal.toReal_mul]
  have hm2 : Measurable fun e => (κ e).real (W ⁻¹' S) * (κ e).real (W ⁻¹' T) := (hgm S hS).mul (hgm T hT)
  rw [hR, ← hμρ, integral_map hc.aemeasurable hm2.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [hce S hS, hce T hT] with c h1 h2
  rw [h1, h2]

/-- (b) The resampled pair exists. -/
theorem n23_4_resample (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (A : Contour → ℝ → ℝ × ℝ) (hAm : Measurable A)
    (hAc : ∀ c, Continuous (A c))
    (_hA : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour),
      Sfc.Coupled γ P h ξ → ∀ᵐ x ∂P, ∀ i, areaRel γ i (h x) (ξ x) = relOf A i (ξ x)) :
    ∃ Q, IsResample γ A Q :=
  exists_resample γ hγ A hAm hAc

end MoT.Pf.N23_4_Resample
