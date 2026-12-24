import MoT.S31B1
import MoT.S31B2A
import MoT.S31B2B
import MoT.S31B3
import MoT.S31B5A
import MoT.S31B5B

/-!
# Sections 31 and 32, the join

The last sentence of Theorem 31.1 (the sides) does not need these pieces: it is `Zip.thm31_1_sides`, from 28.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk31

/-! ## Section 31 -/

section S31
variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

/-- All of Section 31 on one sample: the actual cut at `u` is the welded surface of the shifted lists, up to dilation. -/
theorem cut_eq_welded (hγ : Zip.Range γ) (H : Zip.Setting γ P h c) (u : ℝ≥0) :
    ∃ (h' : Ω → HField) (c' : Ω → Curve), Shifted γ P h c h' c' u ∧ (∀ᵐ ω ∂P, Triple γ (h ω, c ω) (h' ω, c' ω) u) ∧
      ∀ᵐ ω ∂P, Zip.deco γ (Zip.cutNat γ (h ω, c ω) u) = Zip.deco γ (h' ω, c' ω) := by
  obtain ⟨h', c', S⟩ := MoT.S31B2A.shifted_sample hγ H u
  have hT := MoT.S31B2B.triple hγ H u S
  have hM := MoT.S31B1.middle_restarts hγ H S.setting u (hT.mono fun ω hω => hω.forest)
  refine ⟨h', c', S, hT, ?_⟩
  filter_upwards [MoT.S31B3.glue_map hγ H S.setting u hT hM, MoT.S31B4.glue_conformal hγ H S.setting u, MoT.S31B5A.actual_cut hγ H S.setting u] with ω ⟨q, hq⟩ h4 h5
  exact h5 q hq (h4 q hq).1 (h4 q hq).2

/-- **Theorem 31.1** (DMS 1.18, upper surface), exactly `Zip.thm31_1`. -/
theorem thm31_1 : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} (hγ : MoT.Zip.Range γ) (H : MoT.Zip.Setting γ P h c) (u : ℝ≥0),
    IdentDistrib (fun ω => MoT.Zip.deco γ (MoT.Zip.cutNat γ (h ω, c ω) u)) (fun ω => MoT.Zip.deco γ (h ω, c ω)) P P := by
  intro γ Ω _ P h c hγ H u
  obtain ⟨h', c', S, -, hE⟩ := cut_eq_welded hγ H u
  have m := Zip.measurable_deco γ
  have m' := m.comp_aemeasurable S.setting.law.1
  refine ⟨m'.congr (hE.mono fun ω hω => hω.symm), m.comp_aemeasurable H.law.1, ?_⟩
  rw [Measure.map_congr hE]
  have e1 := AEMeasurable.map_map_of_aemeasurable (m.aemeasurable (μ := P.map fun ω => (h' ω, c' ω))) S.setting.law.1
  have e2 := AEMeasurable.map_map_of_aemeasurable (m.aemeasurable (μ := P.map fun ω => (h ω, c ω))) H.law.1
  rw [S.setting.law.2] at e1
  rw [H.law.2] at e2
  exact e1.symm.trans e2

/-- **Lemma 34.1**, exactly `Zip.lemma34_1` (its second part, the arcs at all cuts, is 35.S3). -/
theorem lemma34_1 : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} (hγ : MoT.Zip.Range γ) (H : MoT.Zip.Setting γ P h c) (u : ℝ≥0),
    ∀ᵐ ω ∂P, let x := (h ω, c ω)
      let x' := MoT.Zip.cutNat γ x u
      let g := (MoT.Zip.capOf x.2).unzip (MoT.Zip.qnt γ x u)
      ∀ e, (∀ t, MoT.Zip.netPath γ x' e t = MoT.Zip.netPath γ x e (u + t) - MoT.Zip.netPath γ x e u ∧ MoT.Zip.markAt γ x' e t = MoT.Zip.markAt γ x e (u + t)) ∧
        (∀ U' b', MoT.Zip.IsBubble (MoT.Zip.capOf x'.2) e U' b' → MoT.Zip.closeNat γ x (g '' U') = u + MoT.Zip.closeNat γ x' U' ∧
          MoT.Zip.openLen γ e x'.1 b' = MoT.Zip.realLen (MoT.Zip.netReal γ x e) (MoT.Zip.closeNat γ x (g '' U')) u ∧
          ∃ b, MoT.Zip.IsBubble (MoT.Zip.capOf x.2) e (g '' U') b ∧
            For.RDisk.mk γ (MoT.Zip.bubbleField γ x'.1 b') = For.RDisk.mk γ (MoT.Zip.bubbleField γ x.1 b)) ∧
        ∀ U b, MoT.Zip.IsBubble (MoT.Zip.capOf x.2) e U b → u < MoT.Zip.closeNat γ x U → ∃ U' b', MoT.Zip.IsBubble (MoT.Zip.capOf x'.2) e U' b' ∧ g '' U' = U := by
  intro γ Ω _ P h c hγ H u
  obtain ⟨h', c', S, hT, hE⟩ := cut_eq_welded hγ H u
  filter_upwards [MoT.S31B5B.actual_lists hγ H u S hT hE] with ω hω
  exact hω.2

end S31

/-! ## Section 32 -/

section S32
open MoT.Lev

theorem infSet_regen : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {Y : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (h𝓕 : IsIncrFilt 𝓕 Y P),
    IsRegen 𝓕 (fun ω => infSet (path Y ω)) Y P := by
  intro Ω _ P _ p Y 𝓕 hp hY h𝓕
  exact MoT.S32L1A.n32_L1a hp hY h𝓕

/-- The clock at the end of the excursion `v` is `v`. -/
theorem clock_invR {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} (h : IsClock F ℓ) (v : ℝ≥0) : ℓ (invR ℓ v) = v := by
  have hne : {t | v < ℓ t}.Nonempty := ((h.top.eventually_gt_atTop v).exists)
  have hb : BddBelow {t | v < ℓ t} := OrderBot.bddBelow _
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    have ho : IsOpen {t | v < ℓ t} := isOpen_lt continuous_const h.cont
    have hpos : 0 < invR ℓ v := pos_iff_ne_zero.2 fun h0 => by
      rw [h0, h.zero] at hlt; exact not_lt_bot hlt
    obtain ⟨s, hs, hsub⟩ := exists_Ioc_subset_of_mem_nhds (ho.mem_nhds hlt) ⟨0, hpos⟩
    obtain ⟨m, hm1, hm2⟩ := exists_between hs
    exact absurd (csInf_le hb (hsub ⟨hm1, hm2.le⟩)) (not_le.2 hm2)
  · have hcl : invR ℓ v ∈ closure {t | v < ℓ t} := csInf_mem_closure hne hb
    have hC : IsClosed {t | v ≤ ℓ t} := isClosed_le continuous_const h.cont
    exact closure_minimal (fun t (ht : v < ℓ t) => ht.le) hC hcl

/-- **Lemma 32.1**, exactly `Lev.lemma_32_1`, from 32.L1b, 32.L5, 32.L6a. -/
theorem lemma_32_1 : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {Y : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} {𝓓 : Type*} [MeasurableSpace 𝓓] [StandardBorelSpace 𝓓] (K : Kernel ℝ 𝓓) [IsMarkovKernel K]
    (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (h𝓕 : IsIncrFilt 𝓕 Y P) (D : ℝ≥0 → Ω → 𝓓)
    (hD : CondIndepMarks P (MeasurableSpace.comap (path Y) MeasurableSpace.pi) (fun ω => {t | jump (path Y ω) t < 0}) D
      (fun t ω => K (-jump (path Y ω) t)))
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => infSet (path Y ω)) Y β ℓ P),
    β = 1 - 1 / p ∧
    (∃ M : Measure (ℝ≥0 × Rec 𝓓), SigmaFinite M ∧ (∀ f, Measurable f → ∫⁻ q, f q ∂M = ladderInt p K Y P f) ∧
      IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (excRecord (path ℓ ω) (path Y ω) fun t => D t ω)) M P) ∧
    (∀ᵐ ω ∂P, ∀ v ∈ gapLabels (path ℓ ω), 0 < preHeight (path ℓ ω) (path Y ω) v ∧ 0 < undershoot (path ℓ ω) (path Y ω) v ∧
      (∀ t ∈ Ioo (invL (path ℓ ω) v) (invR (path ℓ ω) v), Y (invL (path ℓ ω) v) ω < Y t ω)) ∧
    (∃ A B : ℝ≥0 → Ω → ℝ, IsStableSub (p - 1) 1 A P ∧ IsStableSub (p - 1) 1 B P ∧
      ∀ᵐ ω ∂P, StrictMono (path A ω) ∧ StrictMono (path B ω) ∧ Tendsto (path A ω) atTop atTop ∧ Tendsto (path B ω) atTop atTop ∧
        ∀ v, HasSum (fun w : {w // w ∈ gapLabels (path ℓ ω) ∧ w ≤ v} => preHeight (path ℓ ω) (path Y ω) w) (A v ω) ∧
          HasSum (fun w : {w // w ∈ gapLabels (path ℓ ω) ∧ w ≤ v} => undershoot (path ℓ ω) (path Y ω) w) (B v ω)) ∧
    ∀ᵐ ω ∂P,
      (∀ v, HasSum (fun w : {w // w ∈ gapLabels (path ℓ ω) ∧ w ≤ v} =>
        ((invR (path ℓ ω) w - invL (path ℓ ω) w : ℝ≥0) : ℝ)) (invR (path ℓ ω) v)) ∧
      ∀ t, HasSum (fun w : {w // w ∈ gapLabels (path ℓ ω) ∧ invR (path ℓ ω) w ≤ t} => undershoot (path ℓ ω) (path Y ω) w)
        (-infOn (path Y ω) 0 t) := by
  intro Ω _ P _ p Y 𝓕 𝓓 _ _ K _ hp hY h𝓕 D hD β hβ ℓ hℓ
  obtain ⟨hi, hL⟩ := MoT.S32L1B.n32_L1b hp hY h𝓕
  obtain ⟨-, h5, h6⟩ := MoT.S32L5.n32_L5 hp hY h𝓕 hβ hℓ
  refine ⟨hi β ℓ hβ.1 hβ.2 hℓ, MoT.S32LM.n32_L6a K hp hY h𝓕 D hD hβ hℓ, ?_, h5, h6⟩
  filter_upwards [hL, hℓ.clock, (MoT.S32L1A.n32_L1a hp hY h𝓕).zero_mem] with ω h1 h2 h3 v hv
  have hc := clock_invR h2 v
  have hg : IsGap (infSet (path Y ω)) (invL (path ℓ ω) v) (invR (path ℓ ω) v) :=
    (MoT.SGAP.isGap_iff h2 h3 _ _).2 ⟨by rw [hc]; exact hv, by rw [hc], by rw [hc]⟩
  obtain ⟨g1, g2, g3, -⟩ := h1.gap _ _ hg
  exact ⟨sub_pos.2 g2, sub_pos.2 g3, g1⟩

end S32

end MoT.Sk31
