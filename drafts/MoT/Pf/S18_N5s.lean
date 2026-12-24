/-
The contact clauses of 18.N18.5 and the tail clause of 18.N18.6: at the marks, at fixed times and at almost every tuple of
times, the contacts of two directed walks carry no quantum length.
-/
import MoT.Pf.S18_N5sc
import MoT.Pf.S18_N5sj
import MoT.Pf.S18_N5at

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_N5s

open MoT.Pf.S18_N5

/-- The walks from points are thin, and two of them of one side merge. -/
theorem points_ae (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) : ∀ᵐ x ∂P, Points γ (quantumCurve γ (h x) (ξ x)) :=
  MoT.Pf.S18_N5p.points_ae γ hγ P h ξ hC

/-- A change of clock keeps the property of the time of a mark. -/
lemma good_retime {γ : ℝ} {g : PlaneField} {c : Contour} (hc : c ∈ MoT.Pf.S17_N17_2.Md) (τ : ℝ ≃o ℝ) (w : ℂ)
    (hg : GoodAt γ g c (c.through w)) : GoodAt γ g (retime c τ) ((retime c τ).through w) := by
  have hw : ∀ (z : ℂ) (i : Side), walk (γ ^ 2) (retime c τ) ((retime c τ).through z) i =
      walk (γ ^ 2) c (c.through z) i := fun z i => walk_through_retime hc τ z i
  have ht := through_retime (atArea_of_md hc) τ w
  obtain ⟨hnull, hdense, hthin, hcut, hsingle⟩ := hg
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold NullAt pwalk at hnull ⊢
    simpa only [hw] using hnull
  · unfold DenseAt pwalk at hdense ⊢
    simpa only [hw] using hdense
  · unfold ThinAt at hthin ⊢
    simpa only [hw] using hthin
  · intro i
    have e : MoT.Sfc.cut (retime c τ) ((retime c τ).through w) = MoT.Sfc.cut c (c.through w) := by
      have h1 : τ ((retime c τ).through w) = c.through w := by rw [ht, τ.apply_symm_apply]
      show (c.η ∘ τ) '' Iic _ ∩ (c.η ∘ τ) '' Ici _ = c.η '' Iic _ ∩ c.η '' Ici _
      rw [image_comp, image_comp, τ.image_Iic, τ.image_Ici, h1]
    rw [hw, e]
    exact hcut i
  · unfold SingleAt at hsingle ⊢
    have h1 : τ ((retime c τ).through w) = c.through w := by rw [ht, τ.apply_symm_apply]
    ext s
    show c.η (τ s) = c.η (τ ((retime c τ).through w)) ↔ s = (retime c τ).through w
    rw [h1]
    refine ⟨fun h => τ.injective ?_, fun h => by rw [h, h1]⟩
    rw [h1]
    exact (Set.ext_iff.1 hsingle (τ s)).1 h

/-- The property of one time holds at the marks, at the fixed times and at almost every time. -/
theorem good_ae (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hR : GateNullChart γ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) :
    ∀ᵐ x ∂P, let c := quantumCurve γ (h x) (ξ x)
      (∀ t ∈ markTimes c z ∪ range T, GoodAt γ (h x) c t) ∧ ∀ᵐ t : ℝ, GoodAt γ (h x) c t := by
  have := hC.prob
  have := MoT.Pf.S18_N8.isProb_curve hγ
  have : IsProbabilityMeasure (coneField γ (4 - γ ^ 2)) := by
    rw [← hC.field.2]
    exact (Measure.isProbabilityMeasure_map_iff hC.field.1).2 inferInstance
  have hpair : P.map (fun x => (h x, ξ x)) = (coneField γ (4 - γ ^ 2)).prod (curveLaw γ) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hC.field.1 hC.curve.1).1 hC.indep, hC.field.2, hC.curve.2]
  have hmarks : ∀ᵐ x ∂P, ∀ n, GoodAt γ (h x) (ξ x) ((ξ x).through (z n)) := by
    refine ae_all_iff.2 fun n => ae_of_ae_map (f := fun x => (h x, ξ x))
      (p := fun p => GoodAt γ p.1 p.2 (p.2.through (z n))) (hC.field.1.prodMk hC.curve.1) ?_
    rw [hpair]
    exact good_point γ hγ hR (z n)
  obtain ⟨hfix, hae⟩ := MoT.Pf.S18_N5at.goodAt_all γ hγ (good_zero γ hγ hR) P h ξ hC
  have hswap : ∀ᵐ x ∂P, ∀ᵐ t : ℝ, GoodAt γ (h x) (quantumCurve γ (h x) (ξ x)) t :=
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := P)
      (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hae)
  filter_upwards [hmarks, ae_clock γ hγ P h ξ hC, ae_all_iff.2 fun n => hfix (T n), hswap] with x hm hclock hT ht
  intro c
  refine ⟨fun t ht' => ?_, ht⟩
  rcases ht' with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · obtain ⟨hmd, τ, hτ⟩ := hclock
    show GoodAt γ (h x) c (c.through (z n))
    rw [show c = retime (ξ x) τ from hτ]
    exact good_retime hmd τ (z n) (hm n)
  · exact hT n

/-- **18.N18.5, the last two clauses**: contacts of walks of opposite colours, and of walks of one colour before their
merger, have no length. -/
theorem contactNull (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hR : GateNullChart γ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (n : ℕ) :
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ,
      let c := quantumCurve γ (h x) (ξ x)
      let S := markTimes c z ∪ range s
      (∀ u ∈ S, ∀ t ∈ S, ∀ i, let A := walk (γ ^ 2) c u i; let B := walk (γ ^ 2) c t i.opp
        wallLen γ (h x) A {a ∈ Ioo 0 1 | A.run a ∈ B.trace} = 0) ∧
      (∀ u ∈ S, ∀ t ∈ S, u ≠ t → ∀ i, let A := walk (γ ^ 2) c u i; let B := walk (γ ^ 2) c t i
        wallLen γ (h x) A {a ∈ Ioo 0 (A.merger B).1 | A.run a ∈ B.trace} = 0) := by
  filter_upwards [contacts_of γ hγ P h ξ hC z (fun _ => 0) n (points_ae γ hγ P h ξ hC)
    (good_ae γ hγ hR P h ξ hC z fun _ => 0)] with x hx
  filter_upwards [hx] with s hs
  intro c S
  have hS : ∀ u ∈ S, u ∈ markTimes c z ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range s := fun u hu =>
    hu.imp Or.inl id
  exact ⟨fun u hu t ht => (hs u (hS u hu) t (hS t ht)).1,
    fun u hu t ht hut i => ((hs u (hS u hu) t (hS t ht)).2 hut i).2.1⟩

/-- **18.N18.6, the contacts of a common tail**: after the merger, the meetings of one walk with the part of the other
before the merger have no length. -/
theorem tailNull (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hR : GateNullChart γ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) (n : ℕ) :
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ,
      let c := quantumCurve γ (h x) (ξ x)
      let S := markTimes c z ∪ range T ∪ range s
      ∀ u ∈ S, ∀ t ∈ S, u ≠ t → ∀ i, let A := walk (γ ^ 2) c u i; let B := walk (γ ^ 2) c t i
        SideNull γ (h x) A {a ∈ Ioo (A.merger B).1 1 | A.run a ∈ B.run '' Ico 0 (A.merger B).2} := by
  filter_upwards [contacts_of γ hγ P h ξ hC z T n (points_ae γ hγ P h ξ hC)
    (good_ae γ hγ hR P h ξ hC z T)] with x hx
  filter_upwards [hx] with s hs
  intro c S u hu t ht hut i
  exact ((hs u hu t ht).2 hut i).2.2

/-- Two walks of one side from two of the times have a first common tail. -/
theorem merges (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hR : GateNullChart γ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) (n : ℕ) :
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ,
      let c := quantumCurve γ (h x) (ξ x)
      let S := markTimes c z ∪ range T ∪ range s
      ∀ u ∈ S, ∀ t ∈ S, u ≠ t → ∀ i, let A := walk (γ ^ 2) c u i; let B := walk (γ ^ 2) c t i
        IsLeast (A.tailPairs B) (A.merger B) := by
  filter_upwards [contacts_of γ hγ P h ξ hC z T n (points_ae γ hγ P h ξ hC)
    (good_ae γ hγ hR P h ξ hC z T)] with x hx
  filter_upwards [hx] with s hs
  intro c S u hu t ht hut i
  exact ((hs u hu t ht).2 hut i).1

end MoT.Pf.S18_N5s
