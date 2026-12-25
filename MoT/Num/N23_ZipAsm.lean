import MoT.Num.N23_ZipC
import MoT.Num.N23_ZipE
import MoT.Num.N23_ZipL

/-! # `n23_zip` from its pieces

The invariance of the law of the whole field under unzipping by quantum length gives that the data of the
unzipped pair and the data of the pair have the same law. Both pairs are read from their data by one
measurable map, up to a dilation; for the unzipped pair this uses Lemma A. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT.Anc MoT.Sk11 MoT.Zip
open QuantumZipper (FieldSample scaleParam TestFun lawData IsQuantumWedge pairRaw)
open scoped NNReal ENNReal Real

namespace MoT.N23.Zip

/-! ## The assembly -/

theorem zip_asm_at {γ s : ℝ} {Y : HField → FieldSample} {b : HField → ℝ} {V : Curve → ℝ≥0 → ℝ}
    {Φ : (ℝ≥0 → ℝ) → Curve} (hγ : γ ∈ Ioo 0 2) (hs : 0 < s) (hD : Dictionary γ Y b) (hC : CurveSide γ V Φ)
    (R : (ℕ → ℝ) × (TestFun QuantumZipper.H → ℝ) → HField) (hRm : Measurable R)
    (hR : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → FieldSample),
      IsQuantumWedge γ (γ - 2 / γ) Z P → ∀ φ : Test hWin, (∀ z, 0 ≤ φ z) →
        ∀ᵐ ω ∂P, R (lawData Z ω) φ = pairRaw (Z ω) φ) :
    (∀ᵐ x ∂cutLaw γ 2 2, AtLength γ s x (zTime γ s Y b V x)) ∧
      HasLawOn (cutLaw γ 2 2) (fun x => deco γ (cutAt γ x (zTime γ s Y b V x)))
        ((cutLaw γ 2 2).map (deco γ)) := by
  refine ⟨zip_lengths hγ hs hD hC, ?_⟩
  have hsnd : MeasurePreserving Prod.snd (cutLaw γ 2 2) (adjLaw (γ ^ 2) 0 0) := by
    have := hD.prob
    have := prob_chord hγ
    rw [cutLaw_eq]
    exact measurePreserving_snd
  obtain ⟨hfb, hfa⟩ := zip_fields hγ hs hD hC R hR
  obtain ⟨hdm', hEq⟩ := zip_data_law hγ hs hD hC
  have hdm := measurable_zData hD hC
  have hdrv : ∀ᵐ x ∂cutLaw γ 2 2, Drives (capOf x.2) x.2 ∧ (capOf x.2).W = V x.2 :=
    hsnd.quasiMeasurePreserving.ae hC.drives
  have hfut : ∀ᵐ x ∂cutLaw γ 2 2, ∀ t : ℝ≥0, ∀ r : ℝ, 0 < r →
      Φ (fun u => (V x.2 (t + (r ^ 2).toNNReal * u) - V x.2 t) / r) =
        ((capOf x.2).liftedFuture t).map (atInfinity (mulChart (r : ℂ)⁻¹)) :=
    hsnd.quasiMeasurePreserving.ae hC.future
  have claim1 : ∀ᵐ x ∂cutLaw γ 2 2, deco γ (R (zData Y b V x).1, Φ (zData Y b V x).2) = deco γ x := by
    filter_upwards [hfb, hdrv, hfut] with x hfield h3 h4
    have hb := hD.pos x.1
    have hcurve : Φ (zData Y b V x).2 = x.2.map (atInfinity (mulChart (b x.1 : ℂ)⁻¹)) := by
      have h0 : V x.2 0 = 0 := by rw [← h3.2]; exact h3.1.zero
      have := h4 0 (b x.1) hb
      rw [liftedFuture_zero h3.1, h0] at this
      rw [← this]
      congr 1
      funext u
      simp [zData, zW]
    rw [hfield, hcurve]
    have : DBead.mk γ (x.1, fun _ : Fin 1 => x.2) =
        DBead.mk γ (mulDec γ (b x.1 : ℂ) (x.1, fun _ : Fin 1 => x.2)) := Quot.sound ⟨b x.1, hb, rfl⟩
    exact this.symm
  have claim2 : ∀ᵐ x ∂cutLaw γ 2 2, deco γ (R (zData' γ s Y b V x).1, Φ (zData' γ s Y b V x).2) =
      deco γ (cutAt γ x (zTime γ s Y b V x)) := by
    filter_upwards [hfa, hdrv, hfut, zip_scale_pos hγ hs hD hC] with x h1 h3 h4 ha
    have hb := hD.pos x.1
    have hτ : 0 ≤ ztau γ s Y b V x := Real.sInf_nonneg fun _ h => h.1
    have hT : (zTime γ s Y b V x : ℝ) = b x.1 ^ 2 * ztau γ s Y b V x :=
      Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) hτ)
    have hcurve : Φ (zData' γ s Y b V x).2 = ((capOf x.2).liftedFuture (zTime γ s Y b V x)).map
        (atInfinity (mulChart ((b x.1 * scaleParam γ (zU γ s Y b V x) : ℝ) : ℂ)⁻¹)) := by
      rw [← h4 (zTime γ s Y b V x) _ (mul_pos hb ha)]
      congr 1
      funext u
      simp only [zData']
      have e1 : (b x.1 ^ 2).toNNReal *
            (ztau γ s Y b V x + scaleParam γ (zU γ s Y b V x) ^ 2 * (u : ℝ)).toNNReal =
          zTime γ s Y b V x + ((b x.1 * scaleParam γ (zU γ s Y b V x)) ^ 2).toNNReal * u := by
        apply NNReal.eq
        rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _),
          Real.coe_toNNReal _ (sq_nonneg _),
          Real.coe_toNNReal _ (add_nonneg hτ (mul_nonneg (sq_nonneg _) u.coe_nonneg)), hT]
        ring
      have e2 : (b x.1 ^ 2).toNNReal * (ztau γ s Y b V x).toNNReal = zTime γ s Y b V x := by
        unfold zTime
        rw [Real.toNNReal_mul (sq_nonneg _)]
      simp only [zW]
      rw [max_eq_left u.coe_nonneg, e1, e2]
      field_simp
    rw [h1, hcurve]
    unfold zH
    have : DBead.mk γ ((cutAt γ x (zTime γ s Y b V x)).1,
          fun _ : Fin 1 => (cutAt γ x (zTime γ s Y b V x)).2) =
        DBead.mk γ (mulDec γ ((b x.1 * scaleParam γ (zU γ s Y b V x) : ℝ) : ℂ)
          ((cutAt γ x (zTime γ s Y b V x)).1,
            fun _ : Fin 1 => (cutAt γ x (zTime γ s Y b V x)).2)) :=
      Quot.sound ⟨_, mul_pos hb ha, rfl⟩
    exact this.symm
  have hG : Measurable fun p : ((ℕ → ℝ) × (TestFun QuantumZipper.H → ℝ)) × (ℝ≥0 → ℝ) => deco γ (R p.1, Φ p.2) :=
    (measurable_deco γ).comp ((hRm.comp measurable_fst).prodMk (hC.measPhi.comp measurable_snd))
  refine ⟨(hG.comp_aemeasurable hdm').congr claim2, ?_⟩
  calc (cutLaw γ 2 2).map (fun x => deco γ (cutAt γ x (zTime γ s Y b V x)))
      = (cutLaw γ 2 2).map ((fun p => deco γ (R p.1, Φ p.2)) ∘ zData' γ s Y b V) :=
        Measure.map_congr (claim2.mono fun x h => h.symm)
    _ = ((cutLaw γ 2 2).map (zData' γ s Y b V)).map (fun p => deco γ (R p.1, Φ p.2)) :=
        (AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hdm').symm
    _ = ((cutLaw γ 2 2).map (zData Y b V)).map (fun p => deco γ (R p.1, Φ p.2)) := by rw [hEq]
    _ = (cutLaw γ 2 2).map ((fun p => deco γ (R p.1, Φ p.2)) ∘ zData Y b V) := Measure.map_map hG hdm
    _ = (cutLaw γ 2 2).map (deco γ) := Measure.map_congr claim1

theorem n23_zip_asm (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (s : ℝ) (hs : 0 < s) :
    ∃ T : HField × Curve → ℝ≥0,
      (∀ᵐ x ∂cutLaw γ 2 2, AtLength γ s x (T x)) ∧
      HasLawOn (cutLaw γ 2 2) (fun x => deco γ (cutAt γ x (T x))) ((cutLaw γ 2 2).map (deco γ)) := by
  obtain ⟨Y, b, hD⟩ := zip_dictionary γ hγ
  obtain ⟨V, Φ, hC⟩ := zip_curve γ hγ
  obtain ⟨R, hRm, hR⟩ := zip_recon γ hγ
  exact ⟨zTime γ s Y b V, zip_asm_at hγ hs hD hC R hRm hR⟩


end MoT.N23.Zip
