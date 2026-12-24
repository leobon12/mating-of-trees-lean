import MoT.S26TR7A
import MoT.S26TR7D
import MoT.S26TR7H
import MoT.S26J3
import MoT.S26TRA

/-!
# 26.Tr7: the rooted disk is a function of the gap

The curve: its candidates form a Borel relation between marks and curves (`meas_cand`), and for the mark
of a gap the true curve is the only candidate (`True7.unique`); so it is a Borel function of the mark (`exists_solution`). The field: the occupation of the
curve is the area, and the area gives the field (`exists_rec`). The map is built on the canonical coupling and serves every coupling, because the law of (field,
curve) is the same (`transfer`). The mirror: the mirrored sample is a sample with the mirrored timed disks (`S26J3`), and there is only one timed disk (26.D2).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR7

open MoT.Sfc MoT.Lev MoT.Sk26
open MoT.S02C9 (Mk)

variable {γ : ℝ}

/-- The occupation is Borel in the curve and its lifetime. -/
theorem measurable_occ : Measurable fun x : ℝ≥0 × C(ℝ≥0, Sph) => occ x.1 x.2 := by
  have hv := Lib.N34_4.OfChordMeas.measurable_value
  have hs : SFinite leb := by unfold leb; infer_instance
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have h1 : MeasurableSet {p : (ℝ≥0 × C(ℝ≥0, Sph)) × ℝ≥0 | value (p.1.2 p.2) ∈ B ∧ p.2 ≤ p.1.1} := by
    have h2 : Continuous fun p : (ℝ≥0 × C(ℝ≥0, Sph)) × ℝ≥0 => p.1.2 p.2 := by fun_prop
    exact ((hv.comp h2.measurable) hB).inter (measurableSet_le (by fun_prop) (by fun_prop))
  have h3 : (fun x : ℝ≥0 × C(ℝ≥0, Sph) => occ x.1 x.2 B) =
      fun x => leb (Prod.mk x ⁻¹' {p : (ℝ≥0 × C(ℝ≥0, Sph)) × ℝ≥0 | value (p.1.2 p.2) ∈ B ∧ p.2 ≤ p.1.1}) := by
    funext x
    rw [occ, Measure.map_apply (measurable_val x.2) hB, Measure.restrict_apply (measurable_val x.2 hB)]
    rfl
  rw [h3]; exact measurable_measure_prodMk_left h1

/-- **From one coupling to all**: what holds for almost every sample of the canonical coupling, as a property of field and curve, holds in every coupling. -/
theorem transfer {P₁ : Measure (PlaneField × Contour)} (h₁ : Coupled γ P₁ Prod.fst Prod.snd) {A : PlaneField × Contour → Prop} (hA : ∀ᵐ p ∂P₁, A p)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hC : Coupled γ P h ξ) : ∀ᵐ x ∂P, A (h x, ξ x) := by
  have := hC.prob
  have := h₁.prob
  have hm := hC.field.1.prodMk hC.curve.1
  have e1 := (indepFun_iff_map_prod_eq_prod_map_map hC.field.1 hC.curve.1).1 hC.indep
  have e2 := (indepFun_iff_map_prod_eq_prod_map_map h₁.field.1 h₁.curve.1).1 h₁.indep
  have e3 : P₁.map (fun p : PlaneField × Contour => (p.1, p.2)) = P₁ := Measure.map_id
  rw [hC.field.2, hC.curve.2, ← h₁.field.2, ← h₁.curve.2, ← e2, e3] at e1
  exact ae_of_ae_map hm (e1.symm ▸ hA)

/-- The two parts of the timed disk of a gap are found by one Borel map from the mark. -/
theorem exists_map (hγ : γ ∈ Ioo (√2) 2) : ∃ Ψ : Mk → TDisk, Measurable Ψ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ a b : ℝ≥0, IsGap (ancFree (futPath γ (h x) η)) a b → IsTimedDisk γ (h x) η a b (Ψ (gapExc (futPath γ (h x) η) a b)) := by
  obtain ⟨M, Rec, hRec, H⟩ := ae_true hγ
  obtain ⟨Φ, hΦ, hT⟩ := S26TRA.n26_Tr1 γ hγ
  obtain ⟨σ, ρ, hσ, hρ, hB⟩ := exists_bm hγ
  obtain ⟨P₁, h₁⟩ := exists_coupled (range_pos hγ)
  have := h₁.prob
  obtain ⟨-, hZ⟩ := hB P₁ _ _ h₁
  set Z : ℝ≥0 → PlaneField × Contour → ℝ × ℝ := fun t x => futPath γ x.1 (quantumCurve γ x.1 x.2) t with hZd
  have hG : ∀ᵐ p ∂P₁.prod volume, ∀ d : ℚ, 0 < d → ∀ Y : C(ℝ, ℝ × ℝ), (∀ t, Y t = lengthPair γ p.1.1 (quantumCurve γ p.1.1 p.1.2) t) →
      SkB.recAt p.2 d (quantumCurve γ p.1.1 p.1.2).η = Φ d (SkB.incAt p.2 d Y) := by
    filter_upwards [hT P₁ _ _ h₁ .right 1 one_pos] with p hp d hd Y hY
    have := hp d hd Y (by rw [S26F.turnZ_one]; exact hY)
    rwa [S26F.turnC_one] at this
  obtain ⟨Δ, hΔ⟩ := exists_offset (T := fun n x => ((op Z n x : ℝ≥0) : ℝ))
    (fun n => measurable_coe_nnreal_real.comp_aemeasurable (mark_meas hσ hρ hZ n).1) hG
  have : PolishSpace C(ℝ≥0, Sph) := LQGMetric.polishSpace_continuousMap _ _
  have : PolishSpace C(ℝ≥0, ℝ × ℝ) := LQGMetric.polishSpace_continuousMap _ _
  -- the curve
  obtain ⟨f, hf, hfs⟩ := exists_solution (P := P₁) (X := fun n x => gapExc (path Z x) (op Z n x) (cl Z n x)) (fun n => (mark_meas hσ hρ hZ n).2)
    (meas_cand M Δ hΦ) (Q := fun n x => IsGap (ancFree (path Z x)) (op Z n x) (cl Z n x)) (fun n => by
      filter_upwards [H P₁ _ _ h₁, hΔ] with x hx hr hg
      obtain ⟨Y, hY, hall⟩ := hx
      obtain ⟨q, -, -, hT7⟩ := hall _ _ hg
      have T7 := hT7 Δ Φ fun i d hd W hW => hr n i d hd W hW
      have e : gapExc (path Z x) (op Z n x) (cl Z n x) = mk7 Y (op Z n x) (cl Z n x) := by
        have : path Z x = fun t : ℝ≥0 => Y t := funext fun t => (hY t).symm
        rw [this]
      rw [e]
      exact ⟨q.2, T7.cand, fun β hβ => T7.unique hβ⟩)
  refine ⟨fun m => (Rec (occ m.2 (f m)), f m), (hRec.comp (measurable_occ.comp (measurable_snd.prodMk hf))).prodMk hf, fun P h ξ hC => ?_⟩
  refine transfer h₁ (A := fun p => ∀ a b : ℝ≥0, IsGap (ancFree (futPath γ p.1 (quantumCurve γ p.1 p.2))) a b →
    IsTimedDisk γ p.1 (quantumCurve γ p.1 p.2) a b (Rec (occ (gapExc (futPath γ p.1 (quantumCurve γ p.1 p.2)) a b).2
      (f (gapExc (futPath γ p.1 (quantumCurve γ p.1 p.2)) a b))), f (gapExc (futPath γ p.1 (quantumCurve γ p.1 p.2)) a b))) ?_ hC
  filter_upwards [H P₁ _ _ h₁, hΔ, ae_all_iff.2 hfs, all_gaps hσ hZ] with x hx hr hs hg a b hab
  obtain ⟨Y, hY, hall⟩ := hx
  obtain ⟨n, rfl, rfl⟩ := hg a b hab
  obtain ⟨q, hq1, hq, hT7⟩ := hall _ _ hab
  have T7 := hT7 Δ Φ fun i d hd W hW => hr n i d hd W hW
  have e0 : path Z x = fun t : ℝ≥0 => Y t := funext fun t => (hY t).symm
  have e : f (gapExc (path Z x) (op Z n x) (cl Z n x)) = q.2 := by
    have h1 := hs n hab
    refine T7.unique ?_
    have e1 : gapExc (path Z x) (op Z n x) (cl Z n x) = mk7 Y (op Z n x) (cl Z n x) := by rw [e0]
    rw [e1] at h1 ⊢
    exact h1
  have e2 : (Rec (occ (gapExc (path Z x) (op Z n x) (cl Z n x)).2 (f (gapExc (path Z x) (op Z n x) (cl Z n x)))),
      f (gapExc (path Z x) (op Z n x) (cl Z n x))) = q := by
    rw [e]
    show (Rec (occ (cl Z n x - op Z n x) q.2), q.2) = q
    rw [T7.occ, hq1]
  exact e2.symm ▸ hq

theorem gapExc_swap {z : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) (a b : ℝ≥0) :
    gapExc (fun t => (z t).swap) a b = Sk02x.swapMark (gapExc z a b) := by
  have h1 : Continuous (piece z a b) := by unfold piece; fun_prop
  refine Prod.ext ?_ rfl
  show toC (piece (fun t => (z t).swap) a b) = toC fun u => ((toC (piece z a b)) u).swap
  congr 1
  funext u
  rw [toC, dite_eq_left h1]; rfl

/-- **26.Tr7, the rooted disk is a function of the gap** (`39-transfer` 26, 270-304). One Borel map gives, almost surely for all gaps of either colour, the timed
disk; for the mark with exchanged colours it gives the mirror image. -/
theorem n26_Tr7 : ∀ (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2),
    ∃ Ψ : MoT.S02C9.Mk → TDisk, Measurable Ψ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
          let z := futPath γ (h x) η
          ∀ a b : ℝ≥0, IsGap (ancFree z) a b → IsTimedDisk γ (h x) η a b (Ψ (gapExc z a b)) ∧
            Ψ (Sk02x.swapMark (gapExc z a b)) = (Ψ (gapExc z a b)).flip := by
  intro γ hγ
  obtain ⟨Ψ, hΨ, H⟩ := exists_map hγ
  refine ⟨Ψ, hΨ, fun P h ξ hC => ?_⟩
  obtain ⟨σ, ρ, -, -, hB⟩ := exists_bm hγ
  filter_upwards [H P h ξ hC, H P _ _ (S26J3.coupled_mir (range_pos hγ) hC), S26J3.pair_mir (range_pos hγ) hC, (hB P h ξ hC).2.cont]
    with x h1 h2 h3 h4
  intro η z a b hab
  refine ⟨h1 a b hab, ?_⟩
  rw [S26J3.quantumCurve_mir] at h2
  have e : futPath γ (S26J3.pm (h x)) (S26J3.mc (quantumCurve γ (h x) (ξ x))) = fun t => (z t).swap := funext fun t => h3 t
  simp only [e] at h2
  rw [S26J3.ancFree_swap] at h2
  have h5 := h2 a b hab
  rw [gapExc_swap (z := z) h4] at h5
  exact S26DU.n26_D2 γ _ _ _ _ _ _ h5 (S26J3.disk_mir (h1 a b hab))

end MoT.S26TR7
