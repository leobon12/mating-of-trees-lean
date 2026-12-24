import MoT.S27UBG
import MoT.Pf.S02_C5
import MoT.S26TR6A

/-!
# 27.U2, part H: the data in a standard Borel space

* `bm_iff`: a planar Brownian motion and its law on the path space.
* `W_ext`: finite measures on a standard Borel space are determined by countably many values.
* `Rd`: the retained paths at countably many labels and the weighted fillings on countably many sets, a Borel function of (forests, fillings).
* `measurable_Th`: the same data as a Borel function of the path, for versions which are good everywhere.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UB

open MoT.Sfc MoT.Sk26 MoT.Lev MoT.Sk27 MoT.For
open MoT.S02C9 (Mk)

/-! ### Brownian motion under a map which preserves the measure -/

section Bm

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} {f : Ω' → Ω} {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ}

theorem bm_iff (hf : MeasurePreserving f Q P) (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous (path Z ω)) :
    IsPlanarBM σ ρ (fun t q => Z t (f q)) Q ↔ IsPlanarBM σ ρ Z P := by
  have hr : ∀ I : Finset ℝ≥0, Measurable fun ω => I.restrict fun t => Z t ω := fun I => measurable_pi_iff.2 fun i => hm i
  have hI : ∀ I : Finset ℝ≥0, Q.map (fun q => I.restrict fun t => Z t (f q)) = P.map (fun ω => I.restrict fun t => Z t ω) := fun I => by
    rw [← hf.map_eq, Measure.map_map (hr I) hf.measurable]; rfl
  have hint : ∀ g : Ω → ℝ, Measurable g → ∫ q, g (f q) ∂Q = ∫ ω, g ω ∂P := fun g hg => by
    rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable]
  have hcov : ∀ g g' : Ω → ℝ, Measurable g → Measurable g' → cov[fun q => g (f q), fun q => g' (f q); Q] = cov[g, g'; P] := fun g g' hg hg' => by
    unfold covariance
    rw [hint g hg, hint g' hg']
    exact hint (fun ω => (g ω - P[g]) * (g' ω - P[g'])) ((hg.sub_const _).mul (hg'.sub_const _))
  have h1 : ∀ t, Measurable fun ω => (Z t ω).1 := fun t => (hm t).fst
  have h2 : ∀ t, Measurable fun ω => (Z t ω).2 := fun t => (hm t).snd
  constructor
  · intro H
    refine ⟨⟨fun I => ⟨(hr I).aemeasurable, by rw [← hI I]; exact (H.gauss.hasGaussianLaw I).isGaussian_map⟩⟩, fun t => (hint _ (h1 t)).symm.trans (H.mean₁ t),
      fun t => (hint _ (h2 t)).symm.trans (H.mean₂ t), fun s t => (hcov _ _ (h1 s) (h1 t)).symm.trans (H.cov₁₁ s t),
      fun s t => (hcov _ _ (h2 s) (h2 t)).symm.trans (H.cov₂₂ s t), fun s t => (hcov _ _ (h1 s) (h2 t)).symm.trans (H.cov₁₂ s t), .of_forall hc⟩
  · intro H
    exact ⟨⟨fun I => ⟨((hr I).comp hf.measurable).aemeasurable, by rw [hI I]; exact (H.gauss.hasGaussianLaw I).isGaussian_map⟩⟩, fun t => (hint _ (h1 t)).trans (H.mean₁ t),
      fun t => (hint _ (h2 t)).trans (H.mean₂ t), fun s t => (hcov _ _ (h1 s) (h1 t)).trans (H.cov₁₁ s t),
      fun s t => (hcov _ _ (h2 s) (h2 t)).trans (H.cov₂₂ s t), fun s t => (hcov _ _ (h1 s) (h2 t)).trans (H.cov₁₂ s t), .of_forall fun q => hc (f q)⟩

end Bm

/-- Two planar Brownian motions on two spaces have the same law on the path space. -/
theorem path_law {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {σ ρ : ℝ} {X : ℝ≥0 → Ω → ℝ × ℝ} {X' : ℝ≥0 → Ω' → ℝ × ℝ} (hX : IsPlanarBM σ ρ X P) (hX' : IsPlanarBM σ ρ X' P')
    (hm : ∀ t, Measurable (X t)) (hm' : ∀ t, Measurable (X' t)) (hc : ∀ ω, Continuous fun t => X t ω) (hc' : ∀ ω, Continuous fun t => X' t ω) :
    P.map (Pf.S02_C5.pathC X hc) = P'.map (Pf.S02_C5.pathC X' hc') := by
  have h1 := (bm_iff (f := Prod.fst) (Q := P.prod P') measurePreserving_fst hm hc).2 hX
  have h2 := (bm_iff (f := Prod.snd) (Q := P.prod P') measurePreserving_snd hm' hc').2 hX'
  have h3 := (Pf.S02_C5.identDistrib_pathC h1 h2 (fun t => (hm t).comp measurable_fst) (fun t => (hm' t).comp measurable_snd)
    (fun q => hc q.1) fun q => hc' q.2).map_eq
  have e1 : (P.prod P').map (Pf.S02_C5.pathC (fun t (q : Ω × Ω') => X t q.1) fun q => hc q.1) = P.map (Pf.S02_C5.pathC X hc) := by
    conv_rhs => rw [← (measurePreserving_fst (μ := P) (ν := P')).map_eq]
    rw [Measure.map_map (Pf.S02_C5.measurable_pathC hc hm) measurable_fst]; rfl
  have e2 : (P.prod P').map (Pf.S02_C5.pathC (fun t (q : Ω × Ω') => X' t q.2) fun q => hc' q.2) = P'.map (Pf.S02_C5.pathC X' hc') := by
    conv_rhs => rw [← (measurePreserving_snd (μ := P) (ν := P')).map_eq]
    rw [Measure.map_map (Pf.S02_C5.measurable_pathC hc' hm') measurable_snd]; rfl
  rw [← e1, ← e2, h3]

/-! ### Countably many values -/

/-- The sets on which measures are read. -/
def Cs (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (q : ℚ) : Set S := embeddingReal S ⁻¹' Iic (q : ℝ)

theorem meas_Cs (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (q : ℚ) : MeasurableSet (Cs S q) := measurable_embeddingReal S measurableSet_Iic

theorem W_ext {S : Type} [MeasurableSpace S] [StandardBorelSpace S] {μ ν : Measure S} (hμ : μ univ < ⊤) (h : ∀ q, μ (Cs S q) = ν (Cs S q)) : μ = ν := by
  have he := measurableEmbedding_embeddingReal S
  have : IsFiniteMeasure μ := ⟨hμ⟩
  have h1 : μ.map (embeddingReal S) = ν.map (embeddingReal S) := by
    refine Measure.ext_of_generateFrom_of_iUnion _ (fun n : ℕ => Iic (((n : ℚ) : ℝ))) Real.borel_eq_generateFrom_Iic_rat Real.isPiSystem_Iic_rat ?_ ?_ ?_ ?_
    · refine eq_univ_of_forall fun x => ?_
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact mem_iUnion.2 ⟨n, by simpa using hn⟩
    · exact fun n => mem_iUnion.2 ⟨n, rfl⟩
    · exact fun n => measure_ne_top _ _
    · intro s hs
      obtain ⟨q, rfl⟩ := mem_iUnion.1 hs
      rw [Measure.map_apply he.measurable measurableSet_Iic, Measure.map_apply he.measurable measurableSet_Iic]
      exact h q
  rw [← he.comap_map μ, h1, he.comap_map]

instance : StandardBorelSpace TDisk := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : PolishSpace C(ℝ≥0, Sph) := LQGMetric.polishSpace_continuousMap _ _
  infer_instance

/-- The data: values at countably many labels, and countably many values of measures. -/
abbrev Dat : Type := (ℕ → ℝ × ℝ) × (ℕ × ℚ → ℝ≥0∞)

/-- The weighted fillings on the sets `Cs`. -/
def Rm (γ : ℝ) (M : Measure (ℝ≥0 × TDisk)) (i : ℕ × ℚ) : ℝ≥0∞ := W γ i.1 M (Cs _ i.2)

/-- **The data of two forests and a measure of fillings.** -/
def Rd (γ : ℝ) (w : (Forest γ .left × Forest γ .right) × Measure (ℝ≥0 × TDisk)) : Dat :=
  (fun n => (w.1.1.path (TopologicalSpace.denseSeq ℝ≥0 n), w.1.2.path (TopologicalSpace.denseSeq ℝ≥0 n)), Rm γ w.2)

theorem measurable_Rm (γ : ℝ) : Measurable (Rm γ) := by
  refine measurable_pi_iff.2 fun i => ?_
  have e : (fun M => Rm γ M i) = fun M : Measure (ℝ≥0 × TDisk) => ∫⁻ p, (Cs _ i.2 ∩ {p : ℝ≥0 × TDisk | p.1 ≤ (i.1 : ℝ≥0)}).indicator (wt γ) p ∂M := by
    funext M
    rw [Rm, W, withDensity_apply _ (meas_Cs _ _), Measure.restrict_restrict (meas_Cs _ _), lintegral_indicator ((meas_Cs _ _).inter (meas_le _))]
  rw [e]
  exact Measure.measurable_lintegral ((measurable_wt γ).indicator ((meas_Cs _ _).inter (meas_le _)))

theorem measurable_path (γ : ℝ) (s : Side) : Measurable fun F : Forest γ s => F.path :=
  measurable_fst.comp (measurable_fst.comp (comap_measurable _))

theorem measurable_Rd (γ : ℝ) : Measurable (Rd γ) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun n => ?_) ((measurable_Rm γ).comp measurable_snd)
  exact ((measurable_pi_apply _).comp ((measurable_path γ _).comp (measurable_fst.comp measurable_fst))).prodMk
    ((measurable_pi_apply _).comp ((measurable_path γ _).comp (measurable_snd.comp measurable_fst)))

/-! ### The data as a function of the path -/

section Path

variable {Ω : Type} [MeasurableSpace Ω] {F : Ω → Set ℝ≥0} {Z : ℝ≥0 → Ω → ℝ × ℝ} {m : ℝ≥0 → Ω → ℝ≥0} {Ψ : Mk → TDisk}

theorem measurable_points {S : Type} [MeasurableSpace S] {E : ℕ → Set Ω} {x : ℕ → Ω → S} (hE : ∀ i, MeasurableSet (E i)) (hx : ∀ i, Measurable (x i)) :
    Measurable fun ω => Measure.sum fun i => (E i).indicator (fun ω => Measure.dirac (x i ω)) ω := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have e : (fun ω => (Measure.sum fun i => (E i).indicator (fun ω => Measure.dirac (x i ω)) ω) A) =
      fun ω => ∑' i, ((E i).indicator (fun ω => Measure.dirac (x i ω)) ω) A := funext fun ω => Measure.sum_apply _ hA
  rw [e]
  exact Measurable.tsum fun i => (Measure.measurable_coe hA).comp ((Measure.measurable_dirac.comp (hx i)).indicator (hE i))

/-- The data of a path `Z` with the clock `m`; the disks are read by `Ψ` from the marks of the gaps. -/
def Th (γ : ℝ) (Ψ : Mk → TDisk) (z : ℝ≥0 → ℝ × ℝ) (m : ℝ≥0 → ℝ≥0) : Dat :=
  (fun n => z (invR m (TopologicalSpace.denseSeq ℝ≥0 n)), Rm γ (markMeasure (gapLabels m) fun v => Ψ (gapMark m z v)))

theorem measurable_Th (γ : ℝ) (hΨ : Measurable Ψ) (H : S26TR6.Good F Z m) : Measurable fun ω => Th γ Ψ (path Z ω) (path m ω) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun n => ?_) ((measurable_Rm γ).comp ?_)
  · exact (H.meas_at H.meas_R).comp (measurable_id.prodMk measurable_const)
  · have e : (fun ω => markMeasure (gapLabels (path m ω)) fun v => Ψ (gapMark (path m ω) (path Z ω) v)) = fun ω =>
        Measure.sum fun i => (S32LM.Ev m i).indicator (fun ω => Measure.dirac (S32LM.lab m i ω, Ψ (gapMark (path m ω) (path Z ω) (S32LM.lab m i ω)))) ω :=
      funext fun ω => (S32LM.sum_enum (S32LM.bij_lab H.clock ω) (r := fun v => Ψ (gapMark (path m ω) (path Z ω) v))
        (g := fun i ω => (S32LM.lab m i ω, Ψ (gapMark (path m ω) (path Z ω) (S32LM.lab m i ω)))) fun i _ => rfl).symm
    rw [e]
    have h1 : ∀ i, Measurable fun ω => S32LM.lab m i ω := fun i => H.measL _
    have h0 : ∀ (G : Ω × ℝ≥0 → TDisk), Measurable G → ∀ i, Measurable fun ω => G (ω, S32LM.lab m i ω) := fun G hG i => hG.comp (H.meas_lab i)
    have h2 := h0 (fun q => Ψ (gapMark (path m q.1) (path Z q.1) q.2)) (hΨ.comp H.meas_mark)
    have h3 : ∀ i, Measurable fun ω => (S32LM.lab m i ω, Ψ (gapMark (path m ω) (path Z ω) (S32LM.lab m i ω))) := fun i =>
      (h1 i).prodMk (h2 i)
    exact measurable_points (S32LM.measurableSet_Ev H.measL H.clock) h3

end Path

end MoT.S27UB
