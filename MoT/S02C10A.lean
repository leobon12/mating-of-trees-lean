import MoT.S02C10AA
import MoT.S02C10AB
import MoT.S02C9K
import MoT.S02C9M

/-!
# 2.C10a and 2.C11 (proofs)

`S02C10A.n2_C10a`: `n` in polar form; `S02C10A.n2_C11`: the index is `1` for `θ ≤ π/2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec2 MoT.S02C9 MoT.Pf.S02_C0 MoT.Pf.S27_F1 MoT.Sk02x
open scoped NNReal ENNReal

namespace MoT.S02C10A

/-- **2.C11.** -/
theorem n2_C11 : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ ≤ 0) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ} (hβ : 0 < β ∧ β ≤ 1)
    {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P), β = 1 := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β hβ ℓ hℓ
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨hρ.1, by linarith [hρ.2]⟩
  by_contra hne
  have h1 : β < 1 := lt_of_le_of_ne hβ.2 hne
  obtain ⟨n, _, -, -, -, hn⟩ := MoT.Pf.S02_B7m.lemma_2_2 (Pf.S02_C5.lemma_2_3 hσ hρ' hZ h𝓕) hZ.cont hβ.1 h1 hℓ
  have e := (gapMeasure hσ hρ' hZ h𝓕 hβ.1 h1 hℓ hn).1
  have ha : angle ρ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 (by linarith [hρ.2])
  have h2 : 2 ≤ expo ρ := by
    rw [expo, le_div_iff₀ (angle_mem hρ').1]
    linarith
  linarith

variable {σ ρ c : ℝ} {n : Measure Mk}

theorem isShape [SigmaFinite n] (h : IsGapMeasure σ ρ n) (hax : ∀ᵐ q ∂n, endp q ∈ axes) (hp : 1 < expo ρ ∧ expo ρ < 2) (hc : 0 < c)
    (he : ∀ b, (n.restrict (Ax b)).map (fun q => cr b (endp q)) = PiSt c (expo ρ)) : IsShape ρ c n (shp n) := by
  have hp0 : 0 < expo ρ := one_pos.trans hp.1
  have hK : 0 < c * cStable (expo ρ) := mul_pos hc (cStable_pos hp)
  have hS : ∀ b, MeasurableSet {q | 1 < sz b q} := fun b => measurableSet_lt measurable_const (measurable_sz b)
  have hm0 : ENNReal.ofReal (c * cStable (expo ρ) / expo ρ) ≠ 0 := (ENNReal.ofReal_pos.2 (div_pos hK hp0)).ne'
  refine ⟨fun b => ⟨?_⟩, fun b => ?_, fun f hf => ?_⟩
  · rw [shp, Measure.smul_apply, Measure.map_apply (measurable_nrm b) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, Measure.restrict_apply (hS b), inter_comm _ (Ax b), smul_eq_mul,
      mass hc hp b (he b)]
    exact ENNReal.inv_mul_cancel hm0 ENNReal.ofReal_ne_top
  · refine Measure.ae_smul_measure ?_ _
    refine (ae_map_iff (measurable_nrm b).aemeasurable (measurable_endp (measurableSet_singleton (axPt b 1)))).2 ?_
    filter_upwards [ae_restrict_of_ae (ae_restrict_mem (measurableSet_Ax b))] with q hq
    have hq0 : 0 < sz b q := hq.1
    rw [nrm, endp_T (inv_pos.2 hq0), eq_axPt b hq.2, smul_axPt]
    congr 1
    exact inv_mul_cancel₀ hq0.ne'
  · have hsplit : ∫⁻ q, f q ∂n = ∑ b, ∫⁻ q in Ax b, f q ∂n := by
      have hd : Disjoint (Ax true) (Ax false) := disjoint_left.2 fun x h1 h2 => h1.1.ne' h2.2
      rw [Fintype.sum_bool, ← lintegral_union (measurableSet_Ax false) hd]
      rw [Measure.restrict_eq_self_of_ae_mem]
      refine hax.mono fun q hq => ?_
      rcases hq with hq | hq
      · exact Or.inl hq
      · exact Or.inr ⟨hq.2, hq.1⟩
    rw [hsplit]
    refine Finset.sum_congr rfl fun b _ => ?_
    have key := polar (ν := n.restrict (Ax b)) (r := sz b) measurable_T T_T (measurable_sz b)
      (fun l hl q => by rw [sz, endp_T hl, map_smul, smul_eq_mul, sz])
      ((ae_restrict_mem (measurableSet_Ax b)).mono fun q hq => hq.1) (fun l hl => scale_Ax h b hl) hp0 hK hf
    have e1 : ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (c * cStable (expo ρ) * l ^ (-1 - expo ρ)) * ∫⁻ q, f q ∂shapeLaw (shp n) (axPt b l) =
        (ENNReal.ofReal (c * cStable (expo ρ) / expo ρ))⁻¹ *
          ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (c * cStable (expo ρ) * l ^ (-1 - expo ρ)) *
            ∫⁻ q in {q | 1 < sz b q}, f (T l (T (sz b q)⁻¹ q)) ∂n.restrict (Ax b) := by
      rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hm0)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
      rw [shapeLaw_axPt _ b hl, lintegral_map hf (measurable_scaleMark _), shp, lintegral_smul_measure,
        lintegral_map (f := fun q => f (scaleMark l.toNNReal q)) (hf.comp (measurable_scaleMark _)) (measurable_nrm b), mass hc hp b (he b), smul_eq_mul, mul_left_comm]
      rfl
    rw [e1, key, ← mul_assoc, ENNReal.inv_mul_cancel hm0 ENNReal.ofReal_ne_top, one_mul]

/-- **2.C10a.** -/
theorem n2_C10a : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ} (hβ : 0 < β ∧ β ≤ 1)
    {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) {n : Measure Mk} [SigmaFinite n]
    (hn : IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path Z ω))) (leb.prod n) P) {c : ℝ} (hc : 0 < c)
    (hs : IsPosStablePair (expo ρ) c (fun v ω => Z (invR (path ℓ ω) v) ω) P),
    ∃ μ : Bool → Measure Mk, IsShape ρ c n μ := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β hβ ℓ hℓ n _ hn c hc hs
  have h := (sett_of hσ hρ hZ h𝓕 hβ hℓ hn).2
  obtain ⟨c', hc0, hc'⟩ := exists_exit h.hG hσ h.hρ' h.hp
  obtain rfl : c = c' := const_unique hs.fst (pair h hc0 hc').fst
  exact ⟨shp n, isShape h.hG ((ae_good_n h).mono fun q hq => hq.2.2) h.hp hc hc'⟩

end MoT.S02C10A
