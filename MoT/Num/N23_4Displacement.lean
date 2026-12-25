import MoT.Num.N23_4Moments
import MoT.Num.N23_4Orth
import MoT.Pf.S17_N17_3a
import MoT.Pf.S17_N17_3b

/-! # Proposition 23.4: the displacement of a point under the map between the two curves is integrable

`‖φ b‖` is at most the sum of the diameters of the unit cells of the second curve whose first cell meets `[0, b]`.
Average over the position of the cells, move the time of a cell to zero by invariance, and integrate the time out with the
area clock. What is left is a moment of the diameter of one cell. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
open IGBlueprint

namespace MoT.N23.Disp

/-- The rational times of the unit interval. -/
abbrev R := {r : ℚ // (r : ℝ) ∈ Icc (0 : ℝ) 1}

instance : Nonempty R := ⟨⟨0, by simp⟩⟩

lemma dense_R {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : s ∈ closure (range fun r : R => ((r : ℚ) : ℝ)) := by
  have h1 : Ioo (0 : ℝ) 1 ⊆ closure (range fun r : R => ((r : ℚ) : ℝ)) := by
    refine (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo).trans (closure_mono ?_)
    rintro x ⟨hx, q, rfl⟩
    exact ⟨⟨q, Ioo_subset_Icc_self hx⟩, rfl⟩
  have h2 := closure_minimal h1 isClosed_closure
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at h2
  exact h2 hs

lemma iSup_eq_ediam (g : ℝ → ℂ) (hg : Continuous g) :
    (⨆ (r : R) (r' : R), edist (g (r : ℚ)) (g (r' : ℚ))) = Metric.ediam (g '' Icc 0 1) := by
  refine le_antisymm (iSup₂_le fun r r' => Metric.edist_le_ediam_of_mem
    (mem_image_of_mem _ r.2) (mem_image_of_mem _ r'.2)) ?_
  have h1 : g '' Icc 0 1 ⊆ closure (g '' range fun r : R => ((r : ℚ) : ℝ)) :=
    (image_mono fun s hs => dense_R hs).trans (image_closure_subset_closure_image hg)
  refine (Metric.ediam_mono h1).trans ?_
  rw [Metric.ediam_closure]
  refine Metric.ediam_le ?_
  rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩ _ ⟨_, ⟨r', rfl⟩, rfl⟩
  exact le_iSup₂ (f := fun (r : R) (r' : R) => edist (g (r : ℚ)) (g (r' : ℚ))) r r'

lemma iInf_eq_zero_iff (g : ℝ → ℂ) (hg : Continuous g) {S : Set ℂ} (hS : IsClosed S) :
    (⨅ r : R, Metric.infEDist (g (r : ℚ)) S) = 0 ↔ ∃ s ∈ Icc (0 : ℝ) 1, g s ∈ S := by
  have hh : Continuous fun s => Metric.infEDist (g s) S := Metric.continuous_infEDist.comp hg
  constructor
  · intro h
    obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hh.continuousOn
    refine ⟨s, hs, (Metric.mem_iff_infEDist_zero_of_closed hS).2 (le_antisymm ?_ zero_le)⟩
    exact (le_iInf fun r : R => hmin r.2).trans h.le
  · rintro ⟨s, hs, hsS⟩
    have hc : IsClosed {x : ℝ | (⨅ r : R, Metric.infEDist (g (r : ℚ)) S) ≤ Metric.infEDist (g x) S} :=
      isClosed_le continuous_const hh
    have h1 : range (fun r : R => ((r : ℚ) : ℝ)) ⊆
        {x : ℝ | (⨅ r : R, Metric.infEDist (g (r : ℚ)) S) ≤ Metric.infEDist (g x) S} := by
      rintro _ ⟨r, rfl⟩
      exact iInf_le (fun r : R => Metric.infEDist (g (r : ℚ)) S) r
    have h2 := closure_minimal h1 hc (dense_R hs)
    exact le_antisymm (h2.trans (Metric.infEDist_zero_of_mem hsS).le) zero_le

/-- The point of the curve at time `t`, set to `0` for a discontinuous curve so that it is jointly measurable. -/
def zeta (t : ℝ) (c : Contour) : ℂ := if Continuous c.η then c.η t else 0

lemma zeta_eq {c : Contour} (h : Continuous c.η) (t : ℝ) : zeta t c = c.η t := if_pos h

lemma measurable_zeta : Measurable fun p : ℝ × Contour => zeta p.1 p.2 := by
  have hc : MeasurableSet {c : Contour | Continuous c.η} := by
    have h : Measurable fun c : Contour => decide (Continuous c.η) := measurable_snd.comp (comap_measurable _)
    simpa [preimage] using h (measurableSet_singleton true)
  refine (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := zeta) (fun c => ?_)
    fun t => ?_).measurable
  · by_cases h : Continuous c.η
    · simpa only [zeta, if_pos h] using h
    · simpa only [zeta, if_neg h] using continuous_const
  · exact (Measurable.ite hc (Iso.measurable_eta t) measurable_const).stronglyMeasurable

/-- The diameter of the cell `[0, 1]`, as a measurable function. -/
def cell (c : Contour) : ℝ≥0∞ := ⨆ (r : R) (r' : R), edist (zeta (r : ℚ) c) (zeta (r' : ℚ) c)

lemma measurable_zeta_at {α : Type*} [MeasurableSpace α] {f : α → ℝ} {g : α → Contour} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun a => zeta (f a) (g a) :=
  measurable_zeta.comp (hf.prodMk hg)

lemma measurable_cell : Measurable cell :=
  Measurable.iSup fun r => Measurable.iSup fun r' =>
    (measurable_zeta_at measurable_const measurable_id).edist (measurable_zeta_at measurable_const measurable_id)

lemma cell_eq {c : Contour} (h : Continuous c.η) : cell c = ENNReal.ofReal (Metric.diam (c.interval 0 1)) := by
  have e : cell c = Metric.ediam (c.η '' Icc 0 1) := by
    rw [← iSup_eq_ediam c.η h]
    simp only [cell, zeta_eq h]
  rw [e]
  exact (ENNReal.ofReal_toReal (isCompact_Icc.image h).isBounded.ediam_ne_top).symm

/-- What is used of a curve. -/
def Good (c : Contour) : Prop :=
  Continuous c.η ∧ c.η 0 = 0 ∧ Function.Surjective c.η ∧ volume.map c.η = volume

lemma ae_good {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : ∀ᵐ c ∂Sfc.curveLaw γ, Good c := by
  filter_upwards [MoT.Pf.S17_N1.n17_1 γ hγ] with c hc
  obtain ⟨ha, hcen, hf⟩ := hc
  exact ⟨ha.1.1, Iso.eta_zero ha hcen, ha.2.1,
    (MoT.Pf.S17_N17_3a.eq_map (μ := volume) ha.1 ha.2.1 (fun z => measure_singleton z) hf.multiple_null ha.2.2).symm⟩

/-- A line cut into unit cells: the integral is the average over the position of the cells of the sum. -/
lemma lintegral_cells (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ t, G t = ∫⁻ u in Ico (0 : ℝ) 1, ∑' k : ℤ, G (k + u) := by
  have hsum := lintegral_tsum (μ := volume.restrict (Ico (0 : ℝ) 1)) (f := fun (k : ℤ) (u : ℝ) => G (k + u))
    (fun k => (hG.comp (measurable_const_add (k : ℝ))).aemeasurable)
  rw [hsum]
  have hU : (⋃ k : ℤ, Ico (k : ℝ) (k + 1)) = univ := iUnion_Ico_intCast ℝ
  have hd : Pairwise (Function.onFun Disjoint fun k : ℤ => Ico (k : ℝ) (k + 1)) := pairwise_disjoint_Ico_intCast ℝ
  rw [← setLIntegral_univ, ← hU, lintegral_iUnion (fun _ => measurableSet_Ico) hd]
  refine tsum_congr fun k => ?_
  have h := (measurePreserving_add_left (volume : Measure ℝ) (k : ℝ)).setLIntegral_comp_preimage
    (measurableSet_Ico (a := (k : ℝ)) (b := k + 1)) hG
  rw [← h]
  congr 2
  ext u
  simp

/-- The displacement is at most the sum of the second cells whose first cell meets `[0, b]`. -/
lemma le_tsum (ξ ξ' : ℝ → ℂ) (φ : ℂ ≃ₜ ℂ) (hs : Function.Surjective ξ) (hφ : ∀ t, φ (ξ t) = ξ' t) (h0 : φ 0 = 0)
    (b : ℂ) (u : ℝ) :
    ‖φ b‖ₑ ≤ ∑' k : ℤ, if (∃ s ∈ Icc ((k : ℝ) + u) (k + u + 1), ξ s ∈ segment ℝ 0 b)
      then Metric.ediam (ξ' '' Icc ((k : ℝ) + u) (k + u + 1)) else 0 := by
  set w := φ b with hw
  by_cases hw0 : w = 0
  · simp [hw0]
  have hn : (0 : ℝ) < ‖w‖ := norm_pos_iff.2 hw0
  set pr : ℂ → ℝ := fun z => ⟪‖w‖⁻¹ • w, z⟫ with hpr
  have hlip : LipschitzWith 1 pr := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    simp only [hpr, ← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne', one_mul]
  have hprw : pr w = ‖w‖ := by
    simp only [hpr, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have hpr0 : pr 0 = 0 := by simp [hpr]
  have hcon : IsPreconnected (pr '' (φ '' segment ℝ 0 b)) :=
    ((convex_segment (0 : ℂ) b).isPreconnected.image _ φ.continuous.continuousOn).image _ hlip.continuous.continuousOn
  have hI : Icc (0 : ℝ) ‖w‖ ⊆ pr '' (φ '' segment ℝ 0 b) := by
    refine hcon.Icc_subset ?_ ?_
    · exact ⟨0, ⟨0, left_mem_segment ℝ _ _, h0⟩, hpr0⟩
    · exact ⟨w, ⟨b, right_mem_segment ℝ _ _, hw.symm⟩, hprw⟩
  set C : ℤ → Set ℝ := fun k => if (∃ s ∈ Icc ((k : ℝ) + u) (k + u + 1), ξ s ∈ segment ℝ 0 b)
    then pr '' (ξ' '' Icc ((k : ℝ) + u) (k + u + 1)) else ∅ with hC
  have hcov : Icc (0 : ℝ) ‖w‖ ⊆ ⋃ k, C k := by
    intro y hy
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hI hy
    obtain ⟨s, rfl⟩ := hs x
    have h1 := Int.floor_le (s - u)
    have h2 := Int.lt_floor_add_one (s - u)
    have hs' : s ∈ Icc ((⌊s - u⌋ : ℝ) + u) (⌊s - u⌋ + u + 1) := ⟨by linarith, by linarith⟩
    refine mem_iUnion.2 ⟨⌊s - u⌋, ?_⟩
    simp only [hC]
    rw [if_pos ⟨s, hs', hx⟩]
    exact ⟨ξ' s, mem_image_of_mem _ hs', by rw [hφ]⟩
  calc ‖w‖ₑ = volume (Icc (0 : ℝ) ‖w‖) := by rw [Real.volume_Icc, sub_zero, ofReal_norm_eq_enorm]
    _ ≤ volume (⋃ k, C k) := measure_mono hcov
    _ ≤ ∑' k, volume (C k) := measure_iUnion_le _
    _ ≤ _ := by
      refine ENNReal.tsum_le_tsum fun k => ?_
      simp only [hC]
      split_ifs
      · refine (Real.volume_le_diam _).trans ((hlip.ediam_image_le _).trans ?_)
        rw [ENNReal.coe_one, one_mul]
      · simp

lemma mul_sq_le (x y : ℝ≥0∞) : x * y ^ 2 ≤ x ^ 2 + y ^ 4 := by
  rcases le_total x (y ^ 2) with h | h
  · refine le_trans ?_ le_add_self
    calc x * y ^ 2 ≤ y ^ 2 * y ^ 2 := mul_le_mul' h le_rfl
      _ = y ^ 4 := by ring
  · refine le_trans ?_ le_self_add
    calc x * y ^ 2 ≤ x * x := mul_le_mul' le_rfl h
      _ = x ^ 2 := by ring

lemma add_pow_four_le (x y : ℝ≥0∞) : (x + y) ^ 4 ≤ 16 * (x ^ 4 + y ^ 4) := by
  have key : ∀ x y : ℝ≥0∞, x ≤ y → (x + y) ^ 4 ≤ 16 * (x ^ 4 + y ^ 4) := fun x y h =>
    calc (x + y) ^ 4 ≤ (2 * y) ^ 4 := by
          gcongr
          rw [two_mul]; gcongr
      _ = 16 * y ^ 4 := by ring
      _ ≤ 16 * (x ^ 4 + y ^ 4) := by gcongr; exact le_add_self
  rcases le_total x y with h | h
  · exact key x y h
  · rw [add_comm x, add_comm (x ^ 4)]
    exact key y x h

end MoT.N23.Disp

namespace MoT.N23

open Disp

/-- **The displacement of a point is integrable**, given the map between the two curves. -/
theorem displacement_of_map (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (A : Contour → ℝ → ℝ × ℝ) (Q : Measure (Contour × Contour))
    (hQ : IsResample γ A Q) (hI : PairInvariant Q)
    (hmap : ∀ᵐ p ∂Q, ∃ φ : ℂ ≃ₜ ℂ, (∀ t, φ (p.1.η t) = p.2.η t) ∧ (∀ x, φ x = p.2.η (hit p.1 x)) ∧ φ 0 = 0 ∧
      volume.map φ = volume) (b : ℂ) :
    ∫⁻ p, ‖p.2.η (hit p.1 b)‖ₑ ∂Q < ⊤ := by
  have hQp := hQ.prob
  have hP : IsProbabilityMeasure (Sfc.curveLaw γ) := MoT.Pf.S17_N17_3b.curve_prob hγ
  obtain ⟨hm1, hm2⟩ := Orth.marginals_of (MeasurableSpace.comap (code A) inferInstance) (Sfc.curveLaw γ) Q hQ.indep
  have hg1 : ∀ᵐ p ∂Q, Good p.1 :=
    ae_of_ae_map (μ := Q) measurable_fst.aemeasurable (hm1.symm ▸ ae_good hγ)
  have hg2 : ∀ᵐ p ∂Q, Good p.2 :=
    ae_of_ae_map (μ := Q) measurable_snd.aemeasurable (hm2.symm ▸ ae_good hγ)
  set S : Set ℂ := segment ℝ 0 b with hS
  have hScomp : IsCompact S := by
    rw [hS, segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  -- the cell at time `t`, the same cell after the shift, and the measurable pieces
  set H : ℝ × (Contour × Contour) → ℝ≥0∞ := fun x =>
    if (⨅ r : R, Metric.infEDist (zeta (x.1 + (r : ℚ)) x.2.1) S) = 0 then
      ⨆ (r : R) (r' : R), edist (zeta (x.1 + (r : ℚ)) x.2.2) (zeta (x.1 + (r' : ℚ)) x.2.2) else 0 with hH
  set F : ℝ × (Contour × Contour) → ℝ≥0∞ := fun x =>
    if (⨅ r : R, Metric.infEDist (zeta ((r : ℚ) : ℝ) x.2.1 - zeta (-x.1) x.2.1) S) = 0 then cell x.2.2 else 0 with hF
  have hz1 : ∀ {f : ℝ × (Contour × Contour) → ℝ}, Measurable f → Measurable fun x => zeta (f x) x.2.1 :=
    fun hf => measurable_zeta_at hf measurable_snd.fst
  have hz2 : ∀ {f : ℝ × (Contour × Contour) → ℝ}, Measurable f → Measurable fun x => zeta (f x) x.2.2 :=
    fun hf => measurable_zeta_at hf measurable_snd.snd
  have hHm : Measurable H := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (Measurable.iInf fun r : R =>
        Metric.continuous_infEDist.measurable.comp (hz1 (measurable_fst.add_const _)))
        (measurableSet_singleton 0)
    · exact Measurable.iSup fun r => Measurable.iSup fun r' =>
        (hz2 (measurable_fst.add_const _)).edist (hz2 (measurable_fst.add_const _))
  have hFm : Measurable F := by
    refine Measurable.ite ?_ (measurable_cell.comp measurable_snd.snd) measurable_const
    exact (Measurable.iInf fun r : R => Metric.continuous_infEDist.measurable.comp
      ((hz1 measurable_const).sub (hz1 measurable_fst.neg))) (measurableSet_singleton 0)
  -- on good pairs `H` is the cell at time `t`, and it is `F` of the shifted pair
  have hHG : ∀ p : Contour × Contour, Good p.1 → Good p.2 → ∀ t : ℝ,
      H (t, p) = if (∃ s ∈ Icc t (t + 1), p.1.η s ∈ S) then Metric.ediam (p.2.η '' Icc t (t + 1)) else 0 := by
    intro p h1 h2 t
    have c1 : Continuous fun s => p.1.η (t + s) := h1.1.comp (continuous_const_add t)
    have c2 : Continuous fun s => p.2.η (t + s) := h2.1.comp (continuous_const_add t)
    have e1 : (⨅ r : R, Metric.infEDist (zeta (t + (r : ℚ)) p.1) S) = 0 ↔ ∃ s ∈ Icc t (t + 1), p.1.η s ∈ S := by
      simp only [zeta_eq h1.1]
      rw [iInf_eq_zero_iff (fun s => p.1.η (t + s)) c1 hScomp.isClosed]
      constructor
      · rintro ⟨s, hs, h⟩
        exact ⟨t + s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, h⟩
      · rintro ⟨s, hs, h⟩
        refine ⟨s - t, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
        rwa [add_sub_cancel]
    have e2 : (⨆ (r : R) (r' : R), edist (zeta (t + (r : ℚ)) p.2) (zeta (t + (r' : ℚ)) p.2))
        = Metric.ediam (p.2.η '' Icc t (t + 1)) := by
      simp only [zeta_eq h2.1]
      rw [iSup_eq_ediam (fun s => p.2.η (t + s)) c2]
      congr 1
      rw [show (fun s => p.2.η (t + s)) = p.2.η ∘ (fun s => t + s) from rfl, image_comp, image_const_add_Icc,
        add_zero]
    simp only [hH, e1, e2]
  have hHF : ∀ p : Contour × Contour, Good p.1 → Good p.2 → ∀ t : ℝ,
      H (t, p) = F (t, (Sfc.reroot p.1 t, Sfc.reroot p.2 t)) := by
    intro p h1 h2 t
    have c1 : Continuous (Sfc.reroot p.1 t).η := (h1.1.comp (continuous_const_add t)).sub continuous_const
    have c2 : Continuous (Sfc.reroot p.2 t).η := (h2.1.comp (continuous_const_add t)).sub continuous_const
    have e1 : ∀ r : R, zeta ((r : ℚ) : ℝ) (Sfc.reroot p.1 t) - zeta (-t) (Sfc.reroot p.1 t)
        = zeta (t + (r : ℚ)) p.1 := by
      intro r
      rw [zeta_eq c1, zeta_eq c1, zeta_eq h1.1]
      show (p.1.η (t + (r : ℚ)) - p.1.η t) - (p.1.η (t + -t) - p.1.η t) = _
      rw [add_neg_cancel, h1.2.1]
      ring
    have e2 : cell (Sfc.reroot p.2 t)
        = ⨆ (r : R) (r' : R), edist (zeta (t + (r : ℚ)) p.2) (zeta (t + (r' : ℚ)) p.2) := by
      refine iSup_congr fun r => iSup_congr fun r' => ?_
      rw [zeta_eq c2, zeta_eq c2, zeta_eq h2.1, zeta_eq h2.1]
      exact edist_sub_right _ _ _
    simp only [hH, hF, e1, e2]
  -- the bound by cells
  have hbound : ∀ᵐ p ∂Q, ‖p.2.η (hit p.1 b)‖ₑ ≤ ∫⁻ t, H (t, p) := by
    filter_upwards [hg1, hg2, hmap] with p h1 h2 hφ
    obtain ⟨φ, hφ1, hφ2, hφ0, -⟩ := hφ
    have hHp : Measurable fun t => H (t, p) := hHm.comp measurable_prodMk_right
    rw [lintegral_cells _ hHp, ← hφ2 b]
    have hle : ∀ u : ℝ, ‖φ b‖ₑ ≤ ∑' k : ℤ, H (k + u, p) := by
      intro u
      refine (le_tsum p.1.η p.2.η φ h1.2.2.1 hφ1 hφ0 b u).trans (ENNReal.tsum_le_tsum fun k => ?_)
      rw [hHG p h1 h2]
    calc ‖φ b‖ₑ = ∫⁻ _ in Ico (0 : ℝ) 1, ‖φ b‖ₑ := by simp
      _ ≤ _ := lintegral_mono fun u => hle u
  -- invariance moves every cell to time zero
  have hshift : ∀ t : ℝ, ∫⁻ p, H (t, p) ∂Q = ∫⁻ p, F (t, p) ∂Q := by
    intro t
    set θ : Contour × Contour → Contour × Contour := fun p => (Sfc.reroot p.1 t, Sfc.reroot p.2 t) with hθ
    have hθm : AEMeasurable θ Q := by
      set θ' : Contour → Contour := fun c => if Continuous c.η then Sfc.reroot c t else c with hθ'
      have hm : Measurable θ' := by
        refine Iso.measurable_contour θ' (fun s => ?_) (fun c => ?_)
        · have e : (fun c => (θ' c).η s)
              = fun c => if Continuous c.η then zeta (t + s) c - zeta t c else c.η s := by
            funext c
            by_cases h : Continuous c.η
            · simp only [hθ', if_pos h, zeta_eq h]; rfl
            · simp only [hθ', if_neg h]
          rw [e]
          have hc : MeasurableSet {c : Contour | Continuous c.η} := by
            have h : Measurable fun c : Contour => decide (Continuous c.η) := measurable_snd.comp (comap_measurable _)
            simpa [preimage] using h (measurableSet_singleton true)
          exact Measurable.ite hc ((measurable_zeta_at measurable_const measurable_id).sub
            (measurable_zeta_at measurable_const measurable_id)) (Iso.measurable_eta s)
        · by_cases h : Continuous c.η
          · simp only [hθ', if_pos h, iff_true_intro h, iff_true]
            exact (h.comp (continuous_const_add t)).sub continuous_const
          · simp only [hθ', if_neg h]
      refine ⟨fun p => (θ' p.1, θ' p.2), (hm.comp measurable_fst).prodMk (hm.comp measurable_snd), ?_⟩
      filter_upwards [hg1, hg2] with p h1 h2
      simp only [hθ, hθ', if_pos h1.1, if_pos h2.1]
    have hFt : Measurable fun p => F (t, p) := hFm.comp measurable_prodMk_left
    calc ∫⁻ p, H (t, p) ∂Q = ∫⁻ p, F (t, θ p) ∂Q := by
          refine lintegral_congr_ae ?_
          filter_upwards [hg1, hg2] with p h1 h2 using hHF p h1 h2 t
      _ = ∫⁻ p, F (t, p) ∂(Q.map θ) := (lintegral_map' hFt.aemeasurable hθm).symm
      _ = ∫⁻ p, F (t, p) ∂Q := by rw [hθ, hI.shift t]
  -- the area clock integrates the time out
  have htime : ∀ᵐ p ∂Q, ∫⁻ t, F (t, p) ≤
      NNReal.pi * (cell p.2 ^ 2 + 16 * (cell p.1 ^ 4 + ‖b‖ₑ ^ 4)) := by
    filter_upwards [hg1] with p h1
    set K : Set ℂ := image2 (fun a x => a - x) (p.1.η '' Icc 0 1) S with hK
    have hKc : IsCompact K := by
      rw [hK, ← image_prod]
      exact ((isCompact_Icc.image h1.1).prod hScomp).image continuous_sub
    have hcond : ∀ t : ℝ, (⨅ r : R, Metric.infEDist (zeta ((r : ℚ) : ℝ) p.1 - zeta (-t) p.1) S) = 0 ↔
        p.1.η (-t) ∈ K := by
      intro t
      simp only [zeta_eq h1.1]
      rw [iInf_eq_zero_iff (fun s => p.1.η s - p.1.η (-t)) (h1.1.sub continuous_const) hScomp.isClosed]
      constructor
      · rintro ⟨s, hs, h⟩
        exact ⟨p.1.η s, mem_image_of_mem _ hs, _, h, sub_sub_cancel _ _⟩
      · rintro ⟨a, ⟨s, hs, rfl⟩, x, hx, h⟩
        refine ⟨s, hs, ?_⟩
        have h' : p.1.η s - x = p.1.η (-t) := h
        rwa [← h', sub_sub_cancel]
    set T : Set ℝ := Neg.neg ⁻¹' (p.1.η ⁻¹' K) with hT
    have hTm : MeasurableSet T := (hKc.measurableSet.preimage h1.1.measurable).preimage measurable_neg
    have e : (fun t => F (t, p)) = T.indicator (fun _ => cell p.2) := by
      funext t
      have : t ∈ T ↔ p.1.η (-t) ∈ K := Iff.rfl
      simp only [hF, hcond t, Set.indicator_apply, this]
    have hvol : volume T = volume K := by
      rw [hT, show Neg.neg ⁻¹' (p.1.η ⁻¹' K) = -(p.1.η ⁻¹' K) from rfl, Measure.measure_neg,
        ← Measure.map_apply h1.1.measurable hKc.measurableSet, h1.2.2.2]
    have hKb : K ⊆ Metric.closedBall 0 (Metric.diam (p.1.η '' Icc 0 1) + ‖b‖) := by
      rintro _ ⟨a, ⟨s, hs, rfl⟩, x, hx, rfl⟩
      rw [mem_closedBall_zero_iff]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · have := Metric.dist_le_diam_of_mem (isCompact_Icc.image h1.1).isBounded
          (mem_image_of_mem p.1.η hs) (mem_image_of_mem p.1.η (left_mem_Icc.2 zero_le_one))
        rwa [h1.2.1, dist_zero_right] at this
      · have h0 : S ⊆ Metric.closedBall 0 ‖b‖ :=
          (convex_closedBall (0 : ℂ) ‖b‖).segment_subset (by simp) (by simp)
        simpa using h0 hx
    have hvK : volume K ≤ (cell p.1 + ‖b‖ₑ) ^ 2 * NNReal.pi := by
      refine (measure_mono hKb).trans ?_
      rw [Complex.volume_closedBall, ENNReal.ofReal_add Metric.diam_nonneg (norm_nonneg _), ofReal_norm_eq_enorm,
        cell_eq h1.1]
      exact le_rfl
    rw [e, lintegral_indicator_const hTm, hvol]
    calc cell p.2 * volume K ≤ cell p.2 * ((cell p.1 + ‖b‖ₑ) ^ 2 * NNReal.pi) := mul_le_mul' le_rfl hvK
      _ = NNReal.pi * (cell p.2 * (cell p.1 + ‖b‖ₑ) ^ 2) := by ring
      _ ≤ NNReal.pi * (cell p.2 ^ 2 + (cell p.1 + ‖b‖ₑ) ^ 4) := mul_le_mul' le_rfl (mul_sq_le _ _)
      _ ≤ _ := mul_le_mul' le_rfl (add_le_add le_rfl (add_pow_four_le _ _))
  -- the moments
  have hmom : ∀ n : ℕ, ∫⁻ c, cell c ^ n ∂Sfc.curveLaw γ < ⊤ := by
    intro n
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) (n23_4_moments γ hγ n)
    filter_upwards [ae_good hγ] with c hc
    rw [cell_eq hc.1, ← ENNReal.ofReal_pow Metric.diam_nonneg]
  have m2 : ∫⁻ p, cell p.2 ^ 2 ∂Q < ⊤ := by
    have h := lintegral_map (μ := Q) (measurable_cell.pow_const 2) measurable_snd
    rw [hm2] at h
    exact h ▸ hmom 2
  have m4 : ∫⁻ p, cell p.1 ^ 4 ∂Q < ⊤ := by
    have h := lintegral_map (μ := Q) (measurable_cell.pow_const 4) measurable_fst
    rw [hm1] at h
    exact h ▸ hmom 4
  calc ∫⁻ p, ‖p.2.η (hit p.1 b)‖ₑ ∂Q ≤ ∫⁻ p, (∫⁻ t, H (t, p)) ∂Q := lintegral_mono_ae hbound
    _ = ∫⁻ t, (∫⁻ p, H (t, p) ∂Q) := (lintegral_lintegral_swap (f := fun t p => H (t, p)) hHm.aemeasurable).symm
    _ = ∫⁻ t, (∫⁻ p, F (t, p) ∂Q) := lintegral_congr hshift
    _ = ∫⁻ p, (∫⁻ t, F (t, p)) ∂Q := lintegral_lintegral_swap (f := fun t p => F (t, p)) hFm.aemeasurable
    _ ≤ ∫⁻ p, NNReal.pi * (cell p.2 ^ 2 + 16 * (cell p.1 ^ 4 + ‖b‖ₑ ^ 4)) ∂Q := lintegral_mono_ae htime
    _ < ⊤ := by
      have c2 : Measurable fun p : Contour × Contour => cell p.2 ^ 2 := (measurable_cell.comp measurable_snd).pow_const 2
      have c4 : Measurable fun p : Contour × Contour => cell p.1 ^ 4 := (measurable_cell.comp measurable_fst).pow_const 4
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left c2, lintegral_const_mul' _ _ (by simp),
        lintegral_add_left c4, lintegral_const]
      refine ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2 ⟨m2,
        ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2 ⟨m4, ?_⟩)⟩)
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top enorm_lt_top) (measure_lt_top _ _)

end MoT.N23
