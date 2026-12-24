import MoT.S24N15AG

/-!
# 24.N15a, part H: the bias; `D + u` and the stationary field under the bias; the field of the sample without the bias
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

/-- The bias as a function of the outer data. -/
def jx (γ : ℝ) (Z : ℝ≥0∞) (x : ℝ≥0∞) : ℝ≥0∞ := x ^ (-lamS γ) * Z⁻¹

theorem measurable_jx (γ : ℝ) (Z : ℝ≥0∞) : Measurable (jx γ Z) := (measurable_id.pow_const _).mul_const _

/-- The bias. -/
def bJ (γ : ℝ) (Z : ℝ≥0∞) (G₁ : Ω₀ → HField) (ω : Om Ω₀) : ℝ≥0∞ := jx γ Z (x0 γ (G₁ ω.1.1))

/-- `D + u`. -/
def bD (γ : ℝ) (D : HField → ℝ) (G₁ : Ω₀ → HField) (ω : Om Ω₀) : ℝ := D (kk γ (G₁ ω.1.1) 0) + uu γ (x0 γ (G₁ ω.1.1)) ω.1.2.2.2

theorem measurable_uu (γ : ℝ) : Measurable fun q : ℝ≥0∞ × ℝ => uu γ q.1 q.2 := by
  unfold uu
  exact (measurable_snd.div measurable_fst.ennreal_toReal).log.const_mul _

theorem Src.mp_pair (H : Src γ D B Y P G₁ Y₁ δ₀) : MeasurePreserving (fun ω : Om Ω₀ => (G₁ ω.1.1, ω.1.2.2.2)) (base P g) (freeH.prod g) := by
  have := H.prob
  have h1 : MeasurePreserving (fun a : Aux => a.2.2) (auxLaw g) g := measurePreserving_snd.comp measurePreserving_snd
  exact (H.mG.prod h1).comp measurePreserving_fst

theorem Src.mp_free (H : Src γ D B Y P G₁ Y₁ δ₀) : MeasurePreserving (fun ω : Om Ω₀ => G₁ ω.1.1) (base P g) freeH := by
  have := H.prob
  exact H.mG.comp (measurePreserving_fst.comp measurePreserving_fst)

/-- Under the bias `D + u` is independent of the stationary field and of the path. -/
theorem Src.fresh (H : Src γ D B Y P G₁ Y₁ δ₀) (Z : ℝ≥0∞) {p : ℝ × TwoSided → HalfPath} (mp : Measurable p)
    (hQ : IsProbabilityMeasure ((base P g).withDensity (bJ γ Z G₁))) (M : ℝ) :
    HasLawOn ((base P g).withDensity (bJ γ Z G₁)) (fun ω => (bD γ D G₁ ω, seen p (fun ω => Y₁ ω.1) (ω, M)))
      ((((base P g).withDensity (bJ γ Z G₁)).map (bD γ D G₁)).prod (fieldSample hWin latH)) := by
  have := H.prob
  have mO := measurable_outX (γ := γ) H.mD
  have mZ : Measurable fun ω : Ω₀ × Aux => Y₁ ω.1 := H.mpY.measurable.comp measurable_fst
  have mOG : Measurable fun ω => outX γ D (G₁ ω) := mO.comp H.mG.measurable
  have h0 : P.map (fun ω => (outX γ D (G₁ ω), Y₁ ω)) = (P.map fun ω => outX γ D (G₁ ω)).prod latL := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map mOG.aemeasurable H.mpY.measurable.aemeasurable).1 H.indY, H.mpY.map_eq]
  have hw : MeasurePreserving (fun a : Aux => a.2.2) (auxLaw g) g := measurePreserving_snd.comp measurePreserving_snd
  have h1 := add_aux hw mOG H.mpY.measurable h0
  have ma : Measurable fun q : Ω₀ × Aux => (outX γ D (G₁ q.1), q.2.2.2) := (mOG.comp measurable_fst).prodMk (hw.measurable.comp measurable_snd)
  have mj : Measurable fun o : Out × ℝ => jx γ Z o.1.2.1 := (measurable_jx γ Z).comp measurable_fst.snd.fst
  have h2 := bias_law ma mZ h1 mj
  set ρ := ((P.map fun ω => outX γ D (G₁ ω)).prod g).withDensity fun o => jx γ Z o.1.2.1
  have md : Measurable fun o : Out × ℝ => o.1.1 + uu γ o.1.2.1 o.2 :=
    measurable_fst.fst.add ((measurable_uu γ).comp (measurable_fst.snd.fst.prodMk measurable_snd))
  have h3 : (((P.prod (auxLaw g)).withDensity fun ω => jx γ Z (outX γ D (G₁ ω.1)).2.1).map fun ω =>
      ((outX γ D (G₁ ω.1)).1 + uu γ (outX γ D (G₁ ω.1)).2.1 ω.2.2.2, Y₁ ω.1)) = (ρ.map fun o => o.1.1 + uu γ o.1.2.1 o.2).prod latL := by
    have h4 := ((MeasurePreserving.mk md rfl).prod (MeasurePreserving.id latL) (μa := ρ)).map_eq
    rw [← h2, Measure.map_map (md.prodMap measurable_id) (ma.prodMk mZ)] at h4
    exact h4
  have ma' : Measurable fun ω : Ω₀ × Aux => (outX γ D (G₁ ω.1)).1 + uu γ (outX γ D (G₁ ω.1)).2.1 ω.2.2.2 := md.comp ma
  have h5 := seen_law mp ma' mZ h3 M
  have mJ' : Measurable fun ω : Ω₀ × Aux => jx γ Z (outX γ D (G₁ ω.1)).2.1 := mj.comp ma
  have eQ : (base P g).withDensity (bJ γ Z G₁) = ((P.prod (auxLaw g)).withDensity fun ω => jx γ Z (outX γ D (G₁ ω.1)).2.1).prod twoSided := by
    rw [prod_withDensity_left mJ']; rfl
  have mD' : Measurable (bD γ D G₁) := ma'.comp measurable_fst
  have mS : Measurable fun ω : Om Ω₀ => seen p (fun ω => Y₁ ω.1) (ω, M) := (measurable_seen mp mZ).comp (measurable_id.prodMk measurable_const)
  have h6 : ((base P g).withDensity (bJ γ Z G₁)).map (fun ω => (bD γ D G₁ ω, seen p (fun ω => Y₁ ω.1) (ω, M))) =
      (ρ.map fun o => o.1.1 + uu γ o.1.2.1 o.2).prod (fieldSample hWin latH) := by rw [eQ]; exact h5
  refine ⟨(mD'.prodMk mS).aemeasurable, ?_⟩
  have h7 := congrArg (Measure.map Prod.fst) h6
  rw [Measure.map_map measurable_fst (mD'.prodMk mS), Measure.map_fst_prod, measure_univ, one_smul] at h7
  have h8 : ((base P g).withDensity (bJ γ Z G₁)).map (bD γ D G₁) = ρ.map fun o => o.1.1 + uu γ o.1.2.1 o.2 := h7
  rw [h6, h8]

/-- Without the bias the lateral field of the sample, seen from the maximum, is stationary. -/
theorem stat {Z : Ω₀ × Aux → HField} [IsProbabilityMeasure P] (hZ : MeasurePreserving Z (P.prod (auxLaw g)) latL) {p : ℝ × TwoSided → HalfPath}
    (mp : Measurable p) (M : ℝ) : HasLawOn (base P g) (fun ω => seen p Z (ω, M)) (fieldSample hWin latH) := by
  have mu : Measurable fun _ : Ω₀ × Aux => () := measurable_const
  have h0 : (P.prod (auxLaw g)).map (fun ω => ((), Z ω)) = (Measure.dirac ()).prod latL := by
    rw [Measure.dirac_prod, ← hZ.map_eq, Measure.map_map measurable_prodMk_left hZ.measurable]; rfl
  have h1 := seen_law mp mu hZ.measurable h0 M
  have mS : Measurable fun ω : Om Ω₀ => seen p Z (ω, M) := (measurable_seen mp hZ.measurable).comp (measurable_id.prodMk measurable_const)
  refine ⟨mS.aemeasurable, ?_⟩
  have h2 := congrArg (Measure.map Prod.snd) h1
  have mu' : Measurable fun ω : Om Ω₀ => ((), seen p Z (ω, M)) := measurable_const.prodMk mS
  rw [Measure.map_map measurable_snd mu', Measure.map_snd_prod, measure_univ, one_smul] at h2
  exact h2

end MoT.S24N15A
