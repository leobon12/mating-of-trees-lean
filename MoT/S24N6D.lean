import MoT.S24N6DA
import MoT.S24N6DB
import MoT.S24N6DC
import MoT.S24BRA

/-!
# 24.N6b, second part: a long bank is that of the tagged bead

Text 34-potential 327-340. The tagged bead with its mark is independent of the two remaining chains
(`TagLaw.apart`), its right length `y` is a function of the bead, and the area and the two lengths of the other beads are functions of the two chains (`tag_split`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S24N6D

open MoT.Lev MoT.Sk24
open QuantumZipper.TV (tvDist)

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The piece from the tail of `Y` alone, `R^{p-1} ℙ°(Y > R) → C > 0` (`eq:Ytail`, part of 24.N4b). -/
theorem tagLong_of_tail {γ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    {Z : ℝ≥0 → Ω → ℝ × ℝ} (hZ : IsPlanarBM σ ρ Z P) {𝓕 : Filtration ℝ≥0 mΩ} (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun x => simMin (path Z x)) Z β ℓ P)
    {r : Ω → RawChain (Dec hWin 1)} (hL : ∀ᵐ x ∂P, Lists γ (path ℓ x) (path Z x) (r x)) (hT : TagLaw γ P ℓ Z r) {C : ℝ} (hC : 0 < C)
    (htail : Tendsto (fun R : ℝ => R ^ (expo ρ - 1) * (tagLaw P ℓ Z (longSide Z R)).toReal) atTop (𝓝 C)) :
    TagLong P ℓ Z := by
  have hp := Pf.S24_N1.expo_mem hρ
  have := hT.prob
  have hu : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hμ : IsProbabilityMeasure (tagExp P ℓ Z) := by unfold tagExp; infer_instance
  set μ := tagExp P ℓ Z with hμd
  set Ch := fun q => (chainPre ℓ Z r q, chainPost ℓ Z r q) with hCh
  -- almost every prefix is cut at the tagged bead
  have hfst : ∀ {p : Ω × ℝ≥0 → Prop}, (∀ᵐ q ∂recPot P ℓ, p q) → ∀ᵐ q ∂μ, p q.1 := fun h =>
    Measure.quasiMeasurePreserving_fst.ae (tagLaw_ac.ae_le h)
  have hcut : ∀ᵐ q ∂μ, (0 ≤ tagY ℓ Z q ∧ (bankVal γ .right (tagEntry ℓ Z r q)).toReal = tagY ℓ Z q) ∧
      (q.1.2 : ℝ) - ((tagClose ℓ Z q : ℝ) - tagOpen ℓ Z q) = (rest (areaVal γ) (Ch q)).toReal ∧
      bankX Z q.1 - tagX ℓ Z q = (rest (bankVal γ .left) (Ch q)).toReal ∧
      bankY Z q.1 - tagY ℓ Z q = (rest (bankVal γ .right) (Ch q)).toReal := by
    filter_upwards [hfst (recPot_fst hℓ hℓ.clock), hfst (recPot_fst hℓ hL), hfst (good_time hℓ), hT.inside] with q h1 h2 h3 h4
    exact tag_split h1 h2 h3 ⟨h4.1, h4.2.1⟩
  -- measurability
  have mE : AEMeasurable (fun q => (tagEntry ℓ Z r q, tagPos γ ℓ Z r q)) μ :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd |>.prodMk (measurable_snd.comp measurable_fst)).comp_aemeasurable hT.law.1
  have mCh : AEMeasurable Ch μ := hT.measPre.prodMk hT.measPost
  have mv : Measurable fun e : Dec hWin 1 × ℝ => (bankVal γ .right e.1).toReal := ((measurable_bankVal _).comp measurable_fst).ennreal_toReal
  have ey : (fun q => (bankVal γ .right (tagEntry ℓ Z r q)).toReal) =ᵐ[μ] tagY ℓ Z := hcut.mono fun q h => h.1.2
  have my : AEMeasurable (tagY ℓ Z) μ := (mv.comp_aemeasurable mE).congr ey
  have mY : AEMeasurable (fun q : (Ω × ℝ≥0) × ℝ => bankY Z q.1) μ := by
    have h1 : AEMeasurable (bankY Z) (tagLaw P ℓ Z) := ((aem_end hℓ hZ h𝓕).mono_ac tagLaw_ac).snd.neg
    exact h1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  -- a function of the two remaining chains
  have hrest : ∀ {g : Dec hWin 1 → ℝ≥0∞} {V : (Ω × ℝ≥0) × ℝ → ℝ}, Measurable g → (∀ᵐ q ∂μ, V q = (rest g (Ch q)).toReal) →
      AEMeasurable V μ ∧ IndepFun (tagY ℓ Z) V μ := fun {g V} hg hV => by
    have mg := (measurable_rest hg).ennreal_toReal
    have e : (fun q => (rest g (Ch q)).toReal) =ᵐ[μ] V := hV.mono fun q h => h.symm
    exact ⟨(mg.comp_aemeasurable mCh).congr e, (hT.apart.comp mv mg).congr ey e⟩
  have hA := hrest measurable_areaVal (hcut.mono fun q h => h.2.1)
  have hX := hrest (measurable_bankVal .left) (hcut.mono fun q h => h.2.2.1)
  have hY := hrest (measurable_bankVal .right) (hcut.mono fun q h => h.2.2.2)
  -- the condition
  have hclose : Tendsto (fun R : ℝ => tvDist (cond μ {q | R < tagY ℓ Z q}) (cond μ {q | R < bankY Z q.1})) atTop (𝓝 0) := by
    refine close_abs my mY (hcut.mono fun q h => ?_) hT.mean (a := expo ρ - 1) ⟨by linarith [hp.1], by linarith [hp.2]⟩ hC (htail.congr fun R => ?_)
    · exact sub_nonneg.1 (h.2.2.2 ▸ ENNReal.toReal_nonneg)
    · have e : {q : (Ω × ℝ≥0) × ℝ | R < bankY Z q.1} = longSide Z R ×ˢ univ := by ext q; simp [longSide]
      rw [e, hμd, tagExp, Measure.prod_prod, measure_univ, mul_one]
  -- a small remainder, under both conditions
  have small : ∀ {V : (Ω × ℝ≥0) × ℝ → ℝ} {g : ℝ → ℝ}, AEMeasurable V μ ∧ IndepFun (tagY ℓ Z) V μ → Tendsto g atTop atTop →
      ∀ S ∈ ({fun R => {q | R < tagY ℓ Z q}, fun R => {q | R < bankY Z q.1}} : Set (ℝ → Set ((Ω × ℝ≥0) × ℝ))),
        Tendsto (fun R : ℝ => cond μ (S R) {q | g R < V q}) atTop (𝓝 0) := by
    intro V g hV hg S hS
    have h1 := indep_tendsto my hV.1 hV.2 hg
    rcases hS with rfl | rfl
    · exact h1
    · exact transfer (S := fun R => {q | g R < V q}) (fun R => hV.1.nullMeasurableSet_preimage measurableSet_Ioi) hclose h1
  refine ⟨hclose, fun ε hε S hS => ?_, fun ε hε S hS => ?_⟩
  · exact small hA ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hε) S hS
  · have hg : Tendsto (fun R : ℝ => ε / 2 * R) atTop atTop := tendsto_id.const_mul_atTop (half_pos hε)
    have h := (small hX hg S hS).add (small hY hg S hS)
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) fun R => ?_
    refine (measure_mono fun q hq => ?_).trans (measure_union_le _ _)
    have hq : ε * R < (bankX Z q.1 - tagX ℓ Z q) + (bankY Z q.1 - tagY ℓ Z q) := hq
    by_cases h1 : ε / 2 * R < bankX Z q.1 - tagX ℓ Z q
    · exact .inl h1
    · refine .inr ?_
      show ε / 2 * R < bankY Z q.1 - tagY ℓ Z q
      linarith

/-- **24.N6b, second part**. -/
theorem n24_N6b2 (γ : ℝ) (_hγ : γ ∈ Ioo 0 2) {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1)
    {Z : ℝ≥0 → Ω → ℝ × ℝ} (hZ : IsPlanarBM σ ρ Z P) {𝓕 : Filtration ℝ≥0 mΩ} (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun x => simMin (path Z x)) Z β ℓ P)
    {r : Ω → RawChain (Dec hWin 1)} (hL : ∀ᵐ x ∂P, Lists γ (path ℓ x) (path Z x) (r x)) (hT : TagLaw γ P ℓ Z r) :
    TagLong P ℓ Z := by
  obtain ⟨-, -, -, ⟨C, hC, htail⟩, -⟩ := MoT.S24BRA.n24_N4b hσ hρ hZ h𝓕 hβ hℓ
  exact tagLong_of_tail hρ hZ h𝓕 hℓ hL hT hC htail

/-- The type is that of the statement file. -/
theorem n24_N6b2_type : ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1)
    {Z : ℝ≥0 → Ω → ℝ × ℝ} (hZ : IsPlanarBM σ ρ Z P) {𝓕 : Filtration ℝ≥0 mΩ} (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun x => simMin (path Z x)) Z β ℓ P)
    {r : Ω → RawChain (Dec hWin 1)} (hL : ∀ᵐ x ∂P, Lists γ (path ℓ x) (path Z x) (r x)) (hT : TagLaw γ P ℓ Z r),
    TagLong P ℓ Z := @n24_N6b2

end MoT.S24N6D
