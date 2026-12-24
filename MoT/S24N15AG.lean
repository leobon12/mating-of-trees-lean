import MoT.S24N15AF

/-!
# 24.N15a, part G: the laws on the sample space
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical unitInterval

namespace MoT.S24N15A

open MoT.Anc MoT.For MoT.Sk24t
open MoT.S04L4 (dil)

variable {γ : ℝ} {D : HField → ℝ} {B : HField → HalfPath} {Y : HField → Fld halfUnit} {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀}
  {G₁ Y₁ : Ω₀ → HField} {δ₀ : Ω₀ → ℂ → ℝ} {g : Measure ℝ} [IsProbabilityMeasure g]

instance stdF (U : Window) : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U

/-- The unbiased law. -/
def base (P : Measure Ω₀) (g : Measure ℝ) : Measure (Om Ω₀) := (P.prod (auxLaw g)).prod twoSided

/-- The function which draws the free field again. -/
structure Draws (γ : ℝ) (D : HField → ℝ) (B : HField → HalfPath) (Y : HField → Fld halfUnit) (f : (Dat × HalfPath) × I → HField) : Prop where
  meas : Measurable f
  law : ((freeH.map fun G => (datX γ D Y G, B (kk γ G 0))).prod (volume : Measure I)).map (fun q => (q.1, f q)) =
    freeH.map fun G => ((datX γ D Y G, B (kk γ G 0)), G)

theorem Src.joint (H : Src γ D B Y P G₁ Y₁ δ₀) :
    freeH.map (fun G => (datX γ D Y G, B (kk γ G 0))) = (freeH.map (datX γ D Y)).prod wiener := by
  have m1 := measurable_datX (γ := γ) H.mD H.mY
  have m2 : Measurable fun G => B (kk γ G 0) := H.mB.comp (measurable_kk γ)
  have h := (indepFun_iff_map_prod_eq_prod_map_map m1.aemeasurable m2.aemeasurable).1 H.ind.symm
  rw [h, H.lawB]

theorem Src.draws (H : Src γ D B Y P G₁ Y₁ δ₀) : ∃ f, Draws γ D B Y f := by
  have m1 := measurable_datX (γ := γ) H.mD H.mY
  have m2 : Measurable fun G => B (kk γ G 0) := H.mB.comp (measurable_kk γ)
  have : Nonempty HField := ⟨0⟩
  obtain ⟨f, mf, hf⟩ := redraw (R := freeH) (L := fun G => (datX γ D Y G, B (kk γ G 0))) (m1.prodMk m2).aemeasurable
  exact ⟨f, mf, hf⟩

section Law

variable {f : (Dat × HalfPath) × I → HField} {p : ℝ × TwoSided → HalfPath} {e : Measure ℝ} [IsProbabilityMeasure e]

/-- The new sample with its data has the law of the old one. -/
theorem Src.theta (H : Src γ D B Y P G₁ Y₁ δ₀) (F : Draws γ D B Y f) (mp : Measurable p)
    (hp : (e.prod twoSided).map (fun q => unlin (dDr γ) (p q)) = wiener) :
    MeasurePreserving (thetaF (fun ω => datX γ D Y (G₁ ω)) (fun q => unlin (dDr γ) (p q)) f) ((base P g).prod e)
      ((freeH.map fun G => ((datX γ D Y G, B (kk γ G 0)), G)).prod g) := by
  have := H.prob
  have m1 := measurable_datX (γ := γ) H.mD H.mY
  have : IsProbabilityMeasure (freeH.map (datX γ D Y)) := inferInstance
  have h1 : MeasurePreserving (fun ω => datX γ D Y (G₁ ω)) P (freeH.map (datX γ D Y)) := (MeasurePreserving.mk m1 rfl).comp H.mG
  have h2 : MeasurePreserving (fun q => unlin (dDr γ) (p q)) (e.prod twoSided) wiener := ⟨(measurable_unlin _).comp mp, hp⟩
  have h3 := S24N15A.theta (g := g) h1 h2 F.meas
  rw [← H.joint, F.law] at h3
  exact h3

theorem measurable_newT (H : Src γ D B Y P G₁ Y₁ δ₀) (F : Draws γ D B Y f) (mp : Measurable p)
    (hp : (e.prod twoSided).map (fun q => unlin (dDr γ) (p q)) = wiener) : Measurable (newT γ D Y G₁ p f) :=
  have h := (H.theta (g := Measure.dirac 0) F mp hp).measurable
  (measurable_snd.comp (measurable_fst.comp h)).prodMk (measurable_snd.comp h)

theorem Src.newT_law (H : Src γ D B Y P G₁ Y₁ δ₀) (F : Draws γ D B Y f) (mp : Measurable p)
    (hp : (e.prod twoSided).map (fun q => unlin (dDr γ) (p q)) = wiener) : ((base P g).prod e).map (newT γ D Y G₁ p f) = freeH.prod g := by
  have m1 := measurable_datX (γ := γ) H.mD H.mY
  have m2 : Measurable fun G => B (kk γ G 0) := H.mB.comp (measurable_kk γ)
  have m3 : Measurable fun G => ((datX γ D Y G, B (kk γ G 0)), G) := (m1.prodMk m2).prodMk measurable_id
  have h1 : MeasurePreserving Prod.snd (freeH.map fun G => ((datX γ D Y G, B (kk γ G 0)), G)) freeH := by
    refine ⟨measurable_snd, ?_⟩
    rw [Measure.map_map measurable_snd m3]
    exact Measure.map_id
  have : IsProbabilityMeasure (freeH.map fun G => ((datX γ D Y G, B (kk γ G 0)), G)) := inferInstance
  exact ((h1.prod (MeasurePreserving.id g)).comp (H.theta F mp hp)).map_eq

/-- The new sample is good, and has the same data and the new path. -/
theorem Src.newT_ae (H : Src γ D B Y P G₁ Y₁ δ₀) (F : Draws γ D B Y f) (mp : Measurable p)
    (hp : (e.prod twoSided).map (fun q => unlin (dDr γ) (p q)) = wiener) : ∀ᵐ q ∂(base P g).prod e,
      Fine γ D B Y (newT γ D Y G₁ p f q).1 ∧ datX γ D Y (newT γ D Y G₁ p f q).1 = datX γ D Y (G₁ q.1.1.1) ∧
        B (kk γ (newT γ D Y G₁ p f q).1 0) = unlin (dDr γ) (p (q.2, q.1.2)) := by
  have m1 := measurable_datX (γ := γ) H.mD H.mY
  have m2 : Measurable fun G => B (kk γ G 0) := H.mB.comp (measurable_kk γ)
  have mL : Measurable fun G => (datX γ D Y G, B (kk γ G 0)) := m1.prodMk m2
  have m3 : Measurable fun G => ((datX γ D Y G, B (kk γ G 0)), G) := mL.prodMk measurable_id
  obtain ⟨S, hS, mS, h0⟩ := ae_iff_exists_measurableSet_conull H.fine
  have mE : MeasurableSet {z : (Dat × HalfPath) × HField | z.2 ∈ S ∧ (datX γ D Y z.2, B (kk γ z.2 0)) = z.1} :=
    (measurable_snd mS).inter (measurableSet_eq_fun (mL.comp measurable_snd) measurable_fst)
  have h1 : ∀ᵐ z ∂freeH.map (fun G => ((datX γ D Y G, B (kk γ G 0)), G)), z.2 ∈ S ∧ (datX γ D Y z.2, B (kk γ z.2 0)) = z.1 :=
    (ae_map_iff m3.aemeasurable mE).2 (h0.mono fun G h => ⟨h, rfl⟩)
  filter_upwards [(H.theta (g := g) F mp hp).quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae h1)] with q hq
  exact ⟨hS _ hq.1, congrArg Prod.fst hq.2, congrArg Prod.snd hq.2⟩

end Law

/-! ## The lateral field of the sample, continued to the half-plane -/

theorem exists_ext : ∃ k : Fld halfUnit × I → HField, Measurable k ∧
    ((latL.map (restrictField halfUnit)).prod (volume : Measure I)).map (fun q => (q.1, k q)) = latL.map fun y => (restrictField halfUnit y, y) := by
  have : Nonempty HField := ⟨0⟩
  exact redraw (R := latL) (Lib.N2_3R.measurable_restrictField (S11ZG.ballWin_le hWin 1)).aemeasurable

/-- The lateral field of the sample about the tag, continued. -/
def extY (γ : ℝ) (Y : HField → Fld halfUnit) (G₁ : Ω₀ → HField) (k : Fld halfUnit × I → HField) (ω : Ω₀ × Aux) : HField :=
  k (Y (kk γ (G₁ ω.1) 0), ω.2.2.1)

theorem Src.ext (H : Src γ D B Y P G₁ Y₁ δ₀) {k : Fld halfUnit × I → HField} (mk : Measurable k)
    (hk : ((latL.map (restrictField halfUnit)).prod (volume : Measure I)).map (fun q => (q.1, k q)) = latL.map fun y => (restrictField halfUnit y, y)) :
    MeasurePreserving (extY γ Y G₁ k) (P.prod (auxLaw g)) latL ∧
      ∀ᵐ ω ∂P.prod (auxLaw g), Y (kk γ (G₁ ω.1) 0) = restrictField halfUnit (extY γ Y G₁ k ω) := by
  have := H.prob
  have mr : Measurable (restrictField halfUnit : HField → Fld halfUnit) := Lib.N2_3R.measurable_restrictField (S11ZG.ballWin_le hWin 1)
  have : IsProbabilityMeasure (latL.map (restrictField halfUnit)) := inferInstance
  have h1 : MeasurePreserving (fun ω => Y (kk γ (G₁ ω) 0)) P (latL.map (restrictField halfUnit)) :=
    (MeasurePreserving.mk (H.mY.comp (measurable_kk γ)) H.lawY).comp H.mG
  have h2 : MeasurePreserving (fun a : Aux => a.2.1) (auxLaw g) (volume : Measure I) := measurePreserving_fst.comp measurePreserving_snd
  have h3 := h1.prod h2
  have m4 : Measurable fun q : Fld halfUnit × I => (q.1, k q) := measurable_fst.prodMk mk
  have h4 := (MeasurePreserving.mk m4 hk).comp h3
  have m5 : Measurable fun y : HField => (restrictField halfUnit y, y) := mr.prodMk measurable_id
  have h5 : MeasurePreserving Prod.snd (latL.map fun y => (restrictField halfUnit y, y)) latL := by
    refine ⟨measurable_snd, ?_⟩
    rw [Measure.map_map measurable_snd m5]
    exact Measure.map_id
  refine ⟨h5.comp h4, ?_⟩
  have h6 : ∀ᵐ z ∂latL.map (fun y => (restrictField halfUnit y, y)), z.1 = restrictField halfUnit z.2 :=
    (ae_map_iff m5.aemeasurable (measurableSet_eq_fun measurable_fst (mr.comp measurable_snd))).2 (ae_of_all _ fun _ => rfl)
  exact h4.quasiMeasurePreserving.ae h6

end MoT.S24N15A
