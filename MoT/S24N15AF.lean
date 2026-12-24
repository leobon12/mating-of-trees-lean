import MoT.S24BRBK

/-!
# 24.N15a, part F: the assembly

`Src`: the supplies of 24.N12 and 24.N14, for one choice of the functions `D`, `B`, `𝒴`. The sample space is that of part D.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical unitInterval

namespace MoT.S24N15A

open MoT.Anc MoT.For MoT.Sk24t
open MoT.S04L4 (dil)

/-- The outer data. -/
abbrev Out : Type := ℝ × ℝ≥0∞ × Fld farW × ℝ≥0∞

/-- The outer data and the lateral field about the tag. -/
abbrev Dat : Type := Fld halfUnit × Out

variable {γ : ℝ}

def outX (γ : ℝ) (D : HField → ℝ) (G : HField) : Out := (D (kk γ G 0), x0 γ G, restrictField farW G, qLen γ (kk γ G 0) nearTagᶜ)

def datX (γ : ℝ) (D : HField → ℝ) (Y : HField → Fld halfUnit) (G : HField) : Dat := (Y (kk γ G 0), outX γ D G)

/-- The law of the lateral field. -/
abbrev latL : Measure HField := gaussField hWin latH

theorem measurable_kk (γ : ℝ) : Measurable fun G : HField => kk γ G 0 :=
  (S11P.meas_addF _).comp (S11P.meas_addF _)

theorem measurable_x0 (γ : ℝ) : Measurable (x0 γ) := (S04C1.measurable_bank γ .left).comp (measurable_kk γ)

theorem measurable_outX {D : HField → ℝ} (mD : Measurable D) : Measurable (outX γ D) :=
  (mD.comp (measurable_kk γ)).prodMk ((measurable_x0 γ).prodMk ((Lib.N2_3R.measurable_restrictField far_le).prodMk
    ((Measure.measurable_coe measurableSet_Ioo.compl).comp ((S33P1.measurable_qLen γ).comp (measurable_kk γ)))))

theorem measurable_datX {D : HField → ℝ} (mD : Measurable D) {Y : HField → Fld halfUnit} (mY : Measurable Y) : Measurable (datX γ D Y) :=
  (mY.comp (measurable_kk γ)).prodMk (measurable_outX mD)

instance : IsProbabilityMeasure freeH := by unfold freeH; infer_instance

/-- The supplies: 24.N14 (a) for the free field and on the space `Ω₀`, with Borel variables. -/
structure Src (γ : ℝ) (D : HField → ℝ) (B : HField → HalfPath) (Y : HField → Fld halfUnit) {Ω₀ : Type} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    (G₁ Y₁ : Ω₀ → HField) (δ₀ : Ω₀ → ℂ → ℝ) : Prop where
  mD : Measurable D
  mB : Measurable B
  mY : Measurable Y
  prob : IsProbabilityMeasure P
  fine : ∀ᵐ G ∂freeH, Fine γ D B Y G
  lawB : freeH.map (fun G => B (kk γ G 0)) = wiener
  lawY : freeH.map (fun G => Y (kk γ G 0)) = latL.map (restrictField halfUnit)
  ind : IndepFun (fun G => B (kk γ G 0)) (datX γ D Y) freeH
  mom : ∀ s : ℝ, ∫⁻ G, ENNReal.ofReal (Real.exp (s * D (kk γ G 0))) ∂freeH < ⊤
  mG : MeasurePreserving G₁ P freeH
  mpY : MeasurePreserving Y₁ P latL
  indY : IndepFun (fun ω => outX γ D (G₁ ω)) Y₁ P
  del : ∀ᵐ ω ∂P, ContinuousOn (δ₀ ω) {z | 0 ≤ z.im ∧ z ≠ 0 ∧ ‖z‖ < 1} ∧ Tendsto (δ₀ ω) (𝓝[{z | 0 ≤ z.im ∧ z ≠ 0}] 0) (𝓝 0) ∧
    Y (kk γ (G₁ ω) 0) = restrictField halfUnit (Y₁ ω) + regular halfUnit (δ₀ ω)

/-- The supplies from 24.N14 (a). -/
theorem exists_src (hγ : Zip.Range γ) : ∃ (D : HField → ℝ) (B : HField → HalfPath) (Y : HField → Fld halfUnit) (Ω₀ : Type) (_ : MeasurableSpace Ω₀)
    (P : Measure Ω₀) (G₁ Y₁ : Ω₀ → HField) (δ₀ : Ω₀ → ℂ → ℝ), Src γ D B Y P G₁ Y₁ δ₀ := by
  obtain ⟨D, B, Y, mD, mB, mY, hinv, hB, hY, hind, hmom, hnear, Ω₀, _, P, G, Y', δ, hP, hG, hY', hindY, hδ⟩ := MoT.S24BRB.n14a hγ
  have mr : Measurable fun r : ℝ × ℝ≥0∞ × Fld farW × Measure ℝ => ((r.1, r.2.1, r.2.2.1, r.2.2.2 univ) : Out) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk
      ((Measure.measurable_coe MeasurableSet.univ).comp measurable_snd.snd.snd)))
  have er : ∀ G : HField, (fun r : ℝ × ℝ≥0∞ × Fld farW × Measure ℝ => ((r.1, r.2.1, r.2.2.1, r.2.2.2 univ) : Out))
      (D (kk γ G 0), x0 γ G, restrictField farW G, (qLen γ (kk γ G 0)).restrict nearTagᶜ) = outX γ D G := fun G => by
    simp only [outX, Measure.restrict_apply_univ]
  have mr2 : Measurable fun r : Fld halfUnit × ℝ × ℝ≥0∞ × Fld farW × Measure ℝ =>
      ((r.1, ((r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2 univ) : Out)) : Dat) := measurable_fst.prodMk (mr.comp measurable_snd)
  refine ⟨D, B, Y, Ω₀, _, P, hG.1.mk _, hY'.1.mk _, δ, mD, mB, mY, hP, ?_, hB.2, hY.2, ?_, hmom, ⟨hG.1.measurable_mk, ?_⟩, ⟨hY'.1.measurable_mk, ?_⟩,
    ?_, ?_⟩
  · filter_upwards [hinv, hnear, far_area (S24N15B.range_mem hγ)] with G a b c
    exact ⟨fun u => (a u).2.1, b, c⟩
  · refine (hind.comp measurable_id mr2).congr (ae_of_all _ fun _ => rfl) (ae_of_all _ fun G => ?_)
    exact Prod.ext rfl (er G)
  · rw [← Measure.map_congr hG.1.ae_eq_mk]; exact hG.2
  · rw [← Measure.map_congr hY'.1.ae_eq_mk]; exact hY'.2
  · refine ((hindY.comp measurable_id (mr.comp measurable_snd)).symm).congr ?_ hY'.1.ae_eq_mk
    filter_upwards [hG.1.ae_eq_mk] with ω h
    rw [← h]; exact er (G ω)
  · filter_upwards [hδ, hG.1.ae_eq_mk, hY'.1.ae_eq_mk] with ω a b c
    rw [← b, ← c]; exact a

theorem dil_unc : Measurable (Function.uncurry (dil hWin)) := S04L4.measurable_dil (v := 2) (G := latH) .strip

theorem dil_comp {S : Type} [MeasurableSpace S] {t : S → ℝ} {Z : S → HField} (ht : Measurable t) (hZ : Measurable Z) :
    Measurable (Function.uncurry (dil hWin) ∘ fun s => (t s, Z s)) := dil_unc.comp (ht.prodMk hZ)

theorem meas_dil {S : Type} [MeasurableSpace S] {t : S → ℝ} {Z : S → HField} (ht : Measurable t) (hZ : Measurable Z) :
    Measurable fun s => dil hWin (t s) (Z s) := dil_comp ht hZ

section Build

variable {D : HField → ℝ} {B : HField → HalfPath} {Y : HField → Fld halfUnit} {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀}
  {G₁ Y₁ : Ω₀ → HField} {δ₀ : Ω₀ → ℂ → ℝ}

/-- The sample space. -/
abbrev Om (Ω₀ : Type) : Type := (Ω₀ × Aux) × TwoSided

/-- The time of the maximum, as a Borel function. -/
def ell (p : ℝ × TwoSided → HalfPath) (q : ℝ × TwoSided) : ℝ := argF (p q)

/-- The new sample. -/
def newT (γ : ℝ) (D : HField → ℝ) (Y : HField → Fld halfUnit) (G₁ : Ω₀ → HField) (p : ℝ × TwoSided → HalfPath) (f : (Dat × HalfPath) × I → HField)
    (q : Om Ω₀ × ℝ) : HField × ℝ :=
  let r := thetaF (fun ω => datX γ D Y (G₁ ω)) (fun q => unlin (dDr γ) (p q)) f q
  (r.1.2, r.2)

/-- A lateral field and the two-sided path, seen from the time of the maximum. -/
def seen (p : ℝ × TwoSided → HalfPath) (Z : Ω₀ × Aux → HField) (q : Om Ω₀ × ℝ) : TwoSided × HField :=
  (q.1.2, dil hWin (-ell p (q.2, q.1.2)) (Z q.1.1))

theorem measurable_ell {p : ℝ × TwoSided → HalfPath} (mp : Measurable p) : Measurable (ell p) := measurable_argF.comp mp

theorem measurable_seen {p : ℝ × TwoSided → HalfPath} (mp : Measurable p) {Z : Ω₀ × Aux → HField} (mZ : Measurable Z) : Measurable (seen p Z) := by
  have m1 : Measurable fun q : Om Ω₀ × ℝ => (q.2, q.1.2) := measurable_snd.prodMk measurable_fst.snd
  have m2 : Measurable fun q : Om Ω₀ × ℝ => -ell p (q.2, q.1.2) := ((measurable_ell mp).comp m1).neg
  have m3 : Measurable fun q : Om Ω₀ × ℝ => Z q.1.1 := mZ.comp measurable_fst.fst
  exact measurable_fst.snd.prodMk (meas_dil m2 m3)

/-- The time of the maximum does not see the field. -/
theorem seen_law {p : ℝ × TwoSided → HalfPath} (mp : Measurable p) {A : Type} [MeasurableSpace A] {μ : Measure (Ω₀ × Aux)} [SFinite μ] {ρ : Measure A} [SFinite ρ]
    {a : Ω₀ × Aux → A} {Z : Ω₀ × Aux → HField} (ma : Measurable a) (mZ : Measurable Z) (h : μ.map (fun ω => (a ω, Z ω)) = ρ.prod latL) (M : ℝ) :
    (μ.prod twoSided).map (fun ω : Om Ω₀ => (a ω.1, seen p Z (ω, M))) = ρ.prod (fieldSample hWin latH) := by
  have m1 : Measurable fun b : TwoSided => (M, b) := measurable_const.prodMk measurable_id
  have m2 : Measurable fun q : TwoSided × HField => -ell p (M, q.1) := (((measurable_ell mp).comp m1).comp measurable_fst).neg
  have mS : Measurable fun q : TwoSided × HField => dil hWin (-ell p (M, q.1)) q.2 := meas_dil m2 measurable_snd
  have hp : ∀ b : TwoSided, latL.map (dil hWin (-ell p (M, b))) = latL := fun b => (S04L4.mp_dil (v := 2) .strip _).map_eq
  exact skew (S := fun b => dil hWin (-ell p (M, b))) ma mZ h mS hp

end Build

end MoT.S24N15A
