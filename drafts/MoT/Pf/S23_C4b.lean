/- 23.C4, second part: the curve in quantum time is a Borel function of the space, up to a null set,
and so are the diameters of its pieces. -/
import MoT.Pf.S17_N17_3
import MoT.Pf.S23_T1

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real

namespace MoT.Pf.S23_C4b

local instance : MeasurableSpace C(ℝ, ℂ) := borel _
local instance : BorelSpace C(ℝ, ℂ) := ⟨rfl⟩

theorem measurable_diam_image {a b : ℝ} (hab : a ≤ b) :
    Measurable fun f : C(ℝ, ℂ) => diam (f '' Icc a b) := by
  have : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.2 hab⟩⟩
  set u : ℕ → ℝ := fun i => (TopologicalSpace.denseSeq (Icc a b) i).1 with hu
  have e : ∀ f : C(ℝ, ℂ), ediam (f '' Icc a b) = ⨆ (i : ℕ) (j : ℕ), edist (f (u i)) (f (u j)) := by
    intro f
    have h1 : range (fun i => f (u i)) ⊆ f '' Icc a b := by
      rintro _ ⟨i, rfl⟩
      exact mem_image_of_mem _ (TopologicalSpace.denseSeq (Icc a b) i).2
    have h2 : f '' Icc a b ⊆ closure (range fun i => f (u i)) := by
      rintro _ ⟨s, hs, rfl⟩
      have hc : Continuous fun v : Icc a b => f v.1 := f.continuous.comp continuous_subtype_val
      have := hc.range_subset_closure_image_dense (TopologicalSpace.denseRange_denseSeq (Icc a b))
        (mem_range_self (⟨s, hs⟩ : Icc a b))
      rwa [← range_comp] at this
    have h3 : ediam (f '' Icc a b) = ediam (range fun i => f (u i)) :=
      le_antisymm ((ediam_mono h2).trans_eq (ediam_closure _)) (ediam_mono h1)
    rw [h3]
    refine le_antisymm (ediam_le ?_) (iSup₂_le fun i j =>
      edist_le_ediam_of_mem (mem_range_self i) (mem_range_self j))
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact le_iSup₂ (f := fun i j : ℕ => edist (f (u i)) (f (u j))) i j
  have h : Measurable fun f : C(ℝ, ℂ) => ediam (f '' Icc a b) := by
    simp only [e]
    exact Measurable.iSup fun i => Measurable.iSup fun j =>
      (continuous_eval_const (u i)).measurable.edist (continuous_eval_const (u j)).measurable
  exact h.ennreal_toReal

theorem measurable_eta (u : ℝ) : Measurable fun c : Contour => c.η u :=
  (measurable_pi_apply u).comp (measurable_fst.comp (comap_measurable _))

theorem Icc_subset_closure_rat {a b : ℚ} (hab : a ≤ b) :
    Icc (a : ℝ) b ⊆ closure (Icc (a : ℝ) b ∩ range ((↑) : ℚ → ℝ)) := by
  rcases hab.eq_or_lt with rfl | h
  · rw [Icc_self]
    exact (subset_inter Subset.rfl (singleton_subset_iff.2 (mem_range_self _))).trans subset_closure
  · have h' : (a : ℝ) < b := by exact_mod_cast h
    have h1 : closure (Ioo (a : ℝ) b) ⊆ closure (Ioo (a : ℝ) b ∩ range ((↑) : ℚ → ℝ)) :=
      closure_minimal (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo) isClosed_closure
    rw [closure_Ioo h'.ne] at h1
    exact h1.trans (closure_mono (inter_subset_inter_left _ Ioo_subset_Icc_self))

theorem Hs_eq {c : Contour} (hc : Continuous c.η) {a b : ℚ} (hab : a ≤ b) :
    MoT.Pf.S17_N17_3b.Hs c (Icc (a : ℝ) b) = c.interval a b := by
  refine subset_antisymm (closure_minimal (image_mono inter_subset_left)
    (isCompact_Icc.image hc).isClosed) ?_
  exact (image_mono (Icc_subset_closure_rat hab)).trans (image_closure_subset_closure_image hc)

/-- **The curve in quantum time, as a measurable family of paths.** -/
theorem aemeas_curve {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {P : Measure Ω}
    {h : Ω → PlaneField} {ξ : Ω → Contour} (hC : Coupled γ P h ξ) :
    ∃ F : Ω → C(ℝ, ℂ), Measurable F ∧ ∀ᵐ x ∂P, ⇑(F x) = (quantumCurve γ (h x) (ξ x)).η := by
  have hm := (MoT.Pf.S17_N17_3c.inputs hγ).meas
  obtain ⟨κ, hκ, he⟩ := MoT.Pf.S17_N17_3b.sfinite hm
  have hA : ∀ Y, planeArea γ Y = κ Y := fun Y => (he Y).symm
  set κ' : Kernel (PlaneField × Contour) ℂ := κ.comap Prod.fst measurable_fst with hκ'
  have hH : ∀ I : Set ℝ, Measurable fun y : PlaneField × Contour => κ y.1 (MoT.Pf.S17_N17_3b.Hs y.2 I) := by
    intro I
    have hS : MeasurableSet {p : (PlaneField × Contour) × ℂ | p.2 ∈ MoT.Pf.S17_N17_3b.Hs p.1.2 I} :=
      (MoT.Pf.S17_N17_3b.meas_Hs I).preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact Kernel.measurable_kernel_prodMk_left (κ := κ') hS
  -- the clock at rational times, its inverse, and the point of the curve
  set ck : PlaneField × Contour → ℚ → ℝ := fun y r =>
    if (0 : ℝ) ≤ r then (κ y.1 (MoT.Pf.S17_N17_3b.Hs y.2 (Icc ((0 : ℚ) : ℝ) r))).toReal
    else -(κ y.1 (MoT.Pf.S17_N17_3b.Hs y.2 (Icc (r : ℝ) ((0 : ℚ) : ℝ)))).toReal with hck
  have hckm : ∀ r, Measurable fun y => ck y r := by
    intro r
    simp only [hck]
    by_cases h0 : (0 : ℝ) ≤ r
    · simp only [if_pos h0]
      exact (hH _).ennreal_toReal
    · simp only [if_neg h0]
      exact (hH _).ennreal_toReal.neg
  set inv : PlaneField × Contour → ℚ → ℝ := fun y q =>
    (⨅ r : ℚ, if (q : ℝ) ≤ ck y r then (((r : ℝ)) : EReal) else ⊤).toReal with hinv
  have hinvm : ∀ q, Measurable fun y => inv y q := by
    intro q
    refine (Measurable.iInf fun r => ?_).ereal_toReal
    exact Measurable.ite (measurableSet_le measurable_const (hckm r)) measurable_const measurable_const
  set E : ℚ → ℕ → PlaneField × Contour → ℂ := fun q n y =>
    y.2.η ((⌊inv y q * (n + 1)⌋ : ℝ) / (n + 1)) with hE
  have hEm : ∀ q n, Measurable (E q n) := by
    intro q n
    have h1 : Measurable fun p : ℤ × (PlaneField × Contour) => p.2.2.η ((p.1 : ℝ) / (n + 1)) :=
      measurable_from_prod_countable_right fun k => by
        show Measurable fun y : PlaneField × Contour => y.2.η ((k : ℝ) / (n + 1))
        exact (measurable_eta _).comp measurable_snd
    exact h1.comp ((Int.measurable_floor.comp ((hinvm q).mul_const _)).prodMk measurable_id)
  have hX : AEMeasurable (fun x => (h x, ξ x)) P := hC.field.1.prodMk hC.curve.1
  set η : Ω → ℝ → ℂ := fun x => (quantumCurve γ (h x) (ξ x)).η with hη
  have hgood : ∀ᵐ x ∂P, Continuous (η x) ∧ ∀ q : ℚ, Tendsto (fun n => E q n (h x, ξ x)) atTop (𝓝 (η x q)) := by
    filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC,
      MoT.Pf.S17_N17_3.ae_coupled hγ hC] with x hx hx'
    obtain ⟨-, hp, -, -, -, τ, hτ, -, hξ⟩ := hx
    have hc : Continuous (ξ x).η := hx'.2.1.1.1
    refine ⟨hp.1, fun q => ?_⟩
    have hck' : ∀ r : ℚ, ck (h x, ξ x) r = τ r := by
      intro r
      rw [hτ]
      simp only [hck, clock, hA]
      split_ifs with h0
      · rw [Hs_eq hc (by exact_mod_cast h0 : (0 : ℚ) ≤ r), Rat.cast_zero]
      · have h1 : r ≤ (0 : ℚ) := by exact_mod_cast (not_le.1 h0).le
        rw [Hs_eq hc h1, Rat.cast_zero]
    have hinv' : inv (h x, ξ x) q = τ.symm q := by
      have e : (⨅ r : ℚ, if (q : ℝ) ≤ ck (h x, ξ x) r then (((r : ℝ)) : EReal) else ⊤)
          = ((τ.symm q : ℝ) : EReal) := by
        refine le_antisymm (le_of_not_gt fun hlt => ?_) (le_iInf fun r => ?_)
        · obtain ⟨r, h1, h2⟩ := EReal.exists_rat_btwn_of_lt hlt
          have h3 : (q : ℝ) ≤ τ r := τ.symm_apply_le.1 (EReal.coe_lt_coe_iff.1 h1).le
          refine (h2.trans_le (iInf_le _ r)).ne ?_
          rw [hck', if_pos h3]
        · split_ifs with h3
          · rw [hck'] at h3
            exact EReal.coe_le_coe_iff.2 (τ.symm_apply_le.2 h3)
          · exact le_top
      simp only [hinv, e, EReal.toReal_coe]
    have hval : η x q = (ξ x).η (τ.symm q) := by
      have := congrArg (fun c : Contour => c.η (τ.symm q)) hξ
      simp only [retime, Function.comp_apply, OrderIso.apply_symm_apply] at this
      exact this.symm
    have hlim : Tendsto (fun n : ℕ => (⌊τ.symm q * (n + 1)⌋ : ℝ) / (n + 1)) atTop (𝓝 (τ.symm q)) := by
      have h0 : Tendsto (fun n : ℕ => τ.symm q - 1 / ((n : ℝ) + 1)) atTop (𝓝 (τ.symm q)) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (τ.symm q)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds (fun n => ?_) fun n => ?_
      · have hn : (0 : ℝ) < n + 1 := by positivity
        have := (Int.sub_one_lt_floor (τ.symm q * (n + 1))).le
        show τ.symm q - 1 / ((n : ℝ) + 1) ≤ (⌊τ.symm q * (n + 1)⌋ : ℝ) / (n + 1)
        rw [le_div_iff₀ hn, sub_mul, one_div_mul_cancel hn.ne']
        exact this
      · have hn : (0 : ℝ) < n + 1 := by positivity
        show (⌊τ.symm q * (n + 1)⌋ : ℝ) / (n + 1) ≤ τ.symm q
        rw [div_le_iff₀ hn]
        exact Int.floor_le _
    rw [hval]
    simp only [hE, hinv']
    exact (hc.tendsto _).comp hlim
  have hqm : ∀ q : ℚ, AEMeasurable (fun x => η x q) P := fun q =>
    aemeasurable_of_tendsto_metrizable_ae atTop (f := fun n x => E q n (h x, ξ x))
      (fun n => (hEm q n).comp_aemeasurable hX) (hgood.mono fun x hx => hx.2 q)
  have hW : ∀ᵐ x ∂P, Continuous (η x) ∧ ∀ q : ℚ, η x q = (hqm q).mk _ x :=
    (hgood.mono fun x hx => hx.1).and (ae_all_iff.2 fun q => (hqm q).ae_eq_mk)
  set B := toMeasurable P {x | ¬(Continuous (η x) ∧ ∀ q : ℚ, η x q = (hqm q).mk _ x)} with hB
  have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
  have hB0 : P B = 0 := by
    rw [hB, measure_toMeasurable]
    exact ae_iff.1 hW
  have hout : ∀ x ∉ B, Continuous (η x) ∧ ∀ q : ℚ, η x q = (hqm q).mk _ x := fun x hx =>
    by_contra fun h' => hx (subset_toMeasurable _ _ h')
  classical
  set η' : Ω → ℝ → ℂ := fun x t => if x ∈ B then 0 else η x t with hη'
  have hc' : ∀ x, Continuous (η' x) := by
    intro x
    by_cases hx : x ∈ B
    · simp only [hη', if_pos hx]
      exact continuous_const
    · simp only [hη', if_neg hx]
      exact (hout x hx).1
  have hmq : ∀ q : ℚ, Measurable fun x => η' x q := by
    intro q
    have e : (fun x => η' x q) = fun x => if x ∈ B then 0 else (hqm q).mk _ x := by
      funext x
      by_cases hx : x ∈ B
      · simp only [hη', if_pos hx]
      · simp only [hη', if_neg hx]
        exact (hout x hx).2 q
    rw [e]
    exact Measurable.ite hBm measurable_const (hqm q).measurable_mk
  have hmt : ∀ t : ℝ, Measurable fun x => η' x t := by
    intro t
    obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 (Rat.denseRange_cast (𝕜 := ℝ) t)
    choose q hq using hu
    refine measurable_of_tendsto_metrizable (f := fun n x => η' x (q n)) (fun n => hmq _) ?_
    refine tendsto_pi_nhds.2 fun x => ?_
    simp only [hq]
    exact ((hc' x).tendsto t).comp hut
  refine ⟨fun x => ⟨η' x, hc' x⟩, MoT.Pf.S23_T1.measurable_path η' hmt hc', ?_⟩
  have : ∀ᵐ x ∂P, x ∉ B := measure_eq_zero_iff_ae_notMem.1 hB0
  filter_upwards [this] with x hx
  funext t
  show η' x t = η x t
  simp only [hη', if_neg hx]

end MoT.Pf.S23_C4b
