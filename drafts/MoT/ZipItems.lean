import MoT.ZipSweep
import MoT.ZipSlide
import MoT.LevOpen
import MoT.ForItems
import MoT.ForTest

/-!
# DMS 1.18 and 1.19, derived from the numbers 28.1, 31.1, 33.2, 34.2, 35.2 of the text

DMS 1.18, source lines 1007 to 1016, and 1.19, lines 1025 to 1028. Range `γ ∈ (√2, 2)`, `κ' = 16/γ² ∈ (4,8)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Zip

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}
  {F : (e : Side) → Ω → For.Forest γ e.opp}

/-! ## The setting is that of Theorem 28.1 with `ρ₁ = ρ₂ = 0` -/

theorem sq_range (hγ : Range γ) : 0 < γ ∧ 2 < γ ^ 2 ∧ γ ^ 2 < 4 := by
  have h0 : 0 < γ := (Real.sqrt_nonneg 2).trans_lt hγ.1
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  exact ⟨h0, by nlinarith [hγ.1, Real.sqrt_nonneg 2], by nlinarith [hγ.2]⟩

theorem ctr_range (hγ : Range γ) : 4 < ctr γ ∧ ctr γ < 8 := by
  obtain ⟨h0, h1, h2⟩ := sq_range hγ
  unfold ctr dual
  exact ⟨by rw [lt_div_iff₀ (by positivity)]; linarith, by rw [div_lt_iff₀ (by positivity)]; linarith⟩

theorem pIdx_eq (hγ : Range γ) : pIdx γ = ctr γ / 4 ∧ 1 < pIdx γ ∧ pIdx γ < 2 := by
  obtain ⟨h0, h1, h2⟩ := sq_range hγ
  have : pIdx γ = ctr γ / 4 := by unfold pIdx ctr dual; field_simp; norm_num
  have h3 := ctr_range hγ
  exact ⟨this, by rw [this]; linarith, by rw [this]; linarith⟩

theorem topW_eq (γ : ℝ) : For.sideW γ 0 + For.midW γ + For.sideW γ 0 = topW γ := by
  unfold For.sideW For.midW topW; ring

theorem measurable_one : Measurable one :=
  measurable_pi_iff.2 fun n => by
    by_cases hn : n = 0
    · subst hn
      have : (fun x : HField × Curve => one x 0) = fun x => some ((0 : ℝ), (x.1, fun _ : Fin 1 => x.2)) := by
        funext x; simp [one, RawChain.single]
      rw [this]
      exact measurable_some.comp (measurable_const.prodMk (measurable_fst.prodMk (measurable_pi_iff.2 fun _ => measurable_snd)))
    · have : (fun x : HField × Curve => one x n) = fun _ => none := by funext x; simp [one, RawChain.single, hn]
      rw [this]; exact measurable_const

theorem isProb_chord {K : ℝ} (hK : 0 < K) : IsProbabilityMeasure (adjLaw K 0 0) := by
  have hw : (Word.adjacent 0 0).legal := Lib.N7_1.legal_adj (by norm_num) (by norm_num)
  obtain ⟨hm, hl⟩ := Lib.N9_4Fin.field_chord hK hw.1
  unfold adjLaw
  rw [← hl]
  have := Lib.N15_8Fin.isProb_field K (.adjacent 0 0)
  infer_instance

theorem measurable_attach {U : Window} {n : ℕ} : Measurable (attach (U := U) (n := n)) := by
  refine measurable_pi_iff.2 fun i => ?_
  let f : Option (ℝ × Fld U) × (Fin n → Curve) → Option (ℝ × Dec U n) := fun q => q.1.map fun r => (r.1, r.2, q.2)
  have hf : Measurable f := by
    intro A hA
    have hs : MeasurableEmbedding (some : ℝ × Fld U → Option (ℝ × Fld U)) :=
      ⟨Option.some_injective _, measurable_some, fun {B} hB => MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨B, hB, rfl⟩)⟩
    have h1 : MeasurableSet ((Prod.map some id : (ℝ × Fld U) × (Fin n → Curve) → _) ''
        ((fun q : (ℝ × Fld U) × (Fin n → Curve) => (some (q.1.1, q.1.2, q.2) : Option (ℝ × Dec U n))) ⁻¹' A)) :=
      (hs.prodMap MeasurableEmbedding.id).measurableSet_image.2
        ((measurable_some.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))) hA)
    have h2 : MeasurableSet ({q : Option (ℝ × Fld U) × (Fin n → Curve) | q.1 ∉ range some ∧ none ∈ A}) := by
      by_cases hn : (none : Option (ℝ × Dec U n)) ∈ A
      · simp only [hn, and_true]; exact measurable_fst hs.measurableSet_range.compl
      · simp [hn]
    convert h1.union h2 using 1
    ext ⟨o, y⟩
    cases o <;> simp [f]
  have h3 : Measurable fun p : RawChain (Fld U) × (ℕ → Fin n → Curve) => (p.1 i, p.2 i) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  exact hf.comp h3

theorem decorate_single (μ : Measure HField) (ν : Measure Curve) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure (oneCurve ν)] :
    ((μ.map RawChain.single).prod (Measure.infinitePi fun _ : ℕ => oneCurve ν)).map attach = (μ.prod ν).map one := by
  have hc : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have h0 : (Measure.infinitePi fun _ : ℕ => oneCurve ν).map (fun k => k 0) = oneCurve ν :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ => oneCurve ν) 0
  have l1 : (μ.map RawChain.single).prod (Measure.infinitePi fun _ : ℕ => oneCurve ν) =
      (μ.prod (Measure.infinitePi fun _ : ℕ => oneCurve ν)).map (Prod.map RawChain.single id) := by
    rw [← Measure.map_prod_map _ _ RawChain.measurable_single measurable_id, Measure.map_id]
  have l2 : (μ.prod (Measure.infinitePi fun _ : ℕ => oneCurve ν)).map (Prod.map id fun k => k 0) = μ.prod (oneCurve ν) := by
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply 0), Measure.map_id, h0]
  have l3 : (μ.prod ν).map (Prod.map id fun (c : Curve) (_ : Fin 1) => c) = μ.prod (oneCurve ν) := by
    rw [← Measure.map_prod_map _ _ measurable_id hc, Measure.map_id]; rfl
  have hat : attach ∘ Prod.map (RawChain.single : HField → _) (id : (ℕ → Fin 1 → Curve) → _) =
      (RawChain.single : Dec hWin 1 → _) ∘ Prod.map id fun k => k 0 := by
    funext ⟨g, k⟩; funext n
    by_cases hn : n = 0 <;> simp [attach, RawChain.single, hn]
  have e1 : (μ.prod ν).map one = (μ.prod (oneCurve ν)).map (RawChain.single : Dec hWin 1 → _) := by
    rw [← l3, Measure.map_map RawChain.measurable_single (measurable_id.prodMap hc)]; rfl
  rw [l1, Measure.map_map measurable_attach (RawChain.measurable_single.prodMap measurable_id), hat,
    e1, ← l2]
  exact (Measure.map_map RawChain.measurable_single (measurable_id.prodMap (measurable_pi_apply 0))).symm

/-- **Test.** The wedge with its chord, as a chain with one bead, is the decorated wedge of Theorem 28.1 and DMS 1.16 with
`ρ₁ = ρ₂ = 0`. So every statement on `counterWedge γ 0 0` is one on the setting. -/
theorem one_law (hγ : Range γ) (H : Setting γ P h c) : HasLawOn P (fun ω => one (h ω, c ω)) (For.counterWedge γ 0 0) := by
  obtain ⟨h0, h1, h2⟩ := sq_range hγ
  have := isProb_chord (show 0 < ctr γ by linarith [(ctr_range hγ).1])
  have hQ : IsProbabilityMeasure (oneCurve (adjLaw (ctr γ) 0 0)) := by unfold oneCurve; infer_instance
  refine ⟨measurable_one.comp_aemeasurable H.law.1, ?_⟩
  have e1 : P.map (fun ω => one (h ω, c ω)) = ((thickField γ (topW γ)).prod (adjLaw (ctr γ) 0 0)).map one := by
    rw [← H.law.2]; exact (AEMeasurable.map_map_of_aemeasurable measurable_one.aemeasurable H.law.1).symm
  have e2 : rawWedge γ (topW γ) = (thickField γ (topW γ)).map RawChain.single :=
    ite_eq_left (show γ ^ 2 / 2 ≤ topW γ by unfold topW; linarith)
  have e3 : asProb (oneCurve (adjLaw (ctr γ) 0 0)) = oneCurve (adjLaw (ctr γ) 0 0) := ite_eq_left hQ
  rw [e1, ← decorate_single]
  show _ = rawDecorated γ (For.sideW γ 0 + For.midW γ + For.sideW γ 0) (oneCurve (adjLaw (ctr γ) 0 0))
  rw [topW_eq]
  unfold rawDecorated
  rw [e2, e3]

theorem HasLawOn.trans' {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f : Ω → X} {μ : Measure X} {g : X → Y} {ν : Measure Y}
    (hf : HasLawOn P f μ) (hg : HasLawOn μ g ν) : HasLawOn P (fun ω => g (f ω)) ν := by
  have h1 : AEMeasurable g (P.map f) := hf.2 ▸ hg.1
  exact ⟨h1.comp_aemeasurable hf.1, by rw [← hg.2, ← hf.2]; exact (AEMeasurable.map_map_of_aemeasurable h1 hf.1).symm⟩

theorem HasLawOn.ae {X : Type} [MeasurableSpace X] {f : Ω → X} {μ : Measure X} (hf : HasLawOn P f μ) {p : X → Prop}
    (hp : ∀ᵐ x ∂μ, p x) : ∀ᵐ ω ∂P, p (f ω) := ae_of_ae_map hf.1 (hf.2.symm ▸ hp)

/-! ## DMS 1.18 -/

/-- **Theorem 31.1, last sentence; DMS 1.18, first assertion**: the full sides are independent singly forested wedges of weight `k - 2`,
as records (exterior, forest) and as surfaces. Derived from Theorem 28.1. -/
theorem thm31_1_sides (hγ : Range γ) (H : Setting γ P h c) :
    HasLawOn P (fun ω => ((For.exterior γ .left (one (h ω, c ω)), forestOf γ (h ω, c ω) .left),
        (For.exterior γ .right (one (h ω, c ω)), forestOf γ (h ω, c ω) .right)))
      (((wedge γ (γ ^ 2 - 2)).prod (For.forestLaw γ .left)).prod ((wedge γ (γ ^ 2 - 2)).prod (For.forestLaw γ .right))) ∧
    HasLawOn P (fun ω => (For.fullSide γ (one (h ω, c ω)) .left, For.fullSide γ (one (h ω, c ω)) .right))
      ((For.forestedWedge γ (γ ^ 2 - 2) .left).prod (For.forestedWedge γ (γ ^ 2 - 2) .right)) := by
  obtain ⟨h0, h1, h2⟩ := sq_range hγ
  have hc : crit (dual (γ ^ 2)) ≤ 0 := by
    have := (ctr_range hγ).2; unfold ctr at this; unfold crit; linarith
  have hW : For.sideW γ 0 = γ ^ 2 - 2 := by unfold For.sideW; ring
  have hw : For.wedge₀ γ (γ ^ 2 - 2) = wedge γ (γ ^ 2 - 2) := ite_eq_right (by linarith : ¬ γ ^ 2 - 2 = 0)
  have h3 := HasLawOn.trans' (one_law hγ H) (For.thm28_1_forest γ 0 0 hγ hc hc).2.2.1
  rw [hW, hw] at h3
  refine ⟨h3, ?_⟩
  have h4 : HasLawOn (((wedge γ (γ ^ 2 - 2)).prod (For.forestLaw γ .left)).prod ((wedge γ (γ ^ 2 - 2)).prod (For.forestLaw γ .right)))
      (Prod.map (For.forested (γ := γ) (s := .left)) (For.forested (γ := γ) (s := .right)))
      ((For.forestedWedge γ (γ ^ 2 - 2) .left).prod (For.forestedWedge γ (γ ^ 2 - 2) .right)) := by
    refine ⟨(For.measurable_forested.prodMap For.measurable_forested).aemeasurable, ?_⟩
    rw [← Measure.map_prod_map _ _ For.measurable_forested For.measurable_forested]
    unfold For.forestedWedge
    rw [hw]
  exact HasLawOn.trans' h3 h4

/-- **DMS 1.18.** `γ ∈ (√2, 2)`; `h` the wedge of weight `3γ²/2 - 2`, `c` an independent `SLE_{κ'}`, `F` the two forests of Figure 1.10
below the real line.
1. `c` divides the wedge into two independent forested wedges of weight `γ² - 2`.
2. **[each fixed `u ≥ 0`]** As path-decorated surfaces `(h, c)` and `(h ∘ f^{-1} + Q log |(f^{-1})'|, f(c))`, `f = f_{𝔮_u}`, have one law.
3. "The entire image is invariant": **[each fixed `u ∈ ℝ`]** the law of the figure does not change under the shift by `u`; for `u ≥ 0` the
   shift is the actual cut; for `u = -w ≤ 0` it is a figure of the same law whose cut at `w` is the given one. -/
theorem item1_18 (hγ : Range γ) (H : Full γ P h c F) :
    HasLawOn P (fun ω => (For.fullSide γ (one (h ω, c ω)) .left, For.fullSide γ (one (h ω, c ω)) .right))
      ((For.forestedWedge γ (γ ^ 2 - 2) .left).prod (For.forestedWedge γ (γ ^ 2 - 2) .right)) ∧
    (∀ u : ℝ≥0, IdentDistrib (fun ω => deco γ (cutNat γ (h ω, c ω) u)) (fun ω => deco γ (h ω, c ω)) P P) ∧
    (∀ u : ℝ, IdentDistrib (fun ω => (codeOf γ (h ω, c ω) (fun e => F e ω)).shift u) (fun ω => codeOf γ (h ω, c ω) (fun e => F e ω)) P P) ∧
    (Recovers P (fun ω => codeOf γ (h ω, c ω) (fun e => F e ω)) (fun ω => (deco γ (h ω, c ω), F .left ω, F .right ω)) ∧
      Recovers P (fun ω => (deco γ (h ω, c ω), F .left ω, F .right ω)) (fun ω => codeOf γ (h ω, c ω) (fun e => F e ω))) ∧
    (∀ u : ℝ≥0, ∀ᵐ ω ∂P, let s := (codeOf γ (h ω, c ω) (fun e => F e ω)).shift u
      codeOf γ (cutNat γ (h ω, c ω) u) (lower s) = s) ∧
    ∀ w : ℝ≥0, ∃ (h' : Ω → HField) (c' : Ω → Curve) (F' : (e : Side) → Ω → For.Forest γ e.opp), Full γ P h' c' F' ∧
      ∀ᵐ ω ∂P, codeOf γ (h' ω, c' ω) (fun e => F' e ω) = (codeOf γ (h ω, c ω) (fun e => F e ω)).shift (-w) ∧
        deco γ (cutNat γ (h' ω, c' ω) w) = deco γ (h ω, c ω) ∧
        ∀ e, lower ((codeOf γ (h' ω, c' ω) (fun e => F' e ω)).shift w) e = F e ω := by
  refine ⟨(thm31_1_sides hγ H.setting).2, thm31_1 hγ H.setting, (thm35_2_law hγ H).1, (thm35_2_law hγ H).2, fun u => ?_, fun w => ?_⟩
  · filter_upwards [thm35_2_unzip hγ H u] with ω hω using hω.1
  · obtain ⟨h', c', F', h1, -, h2⟩ := thm35_2_zip hγ H w
    exact ⟨h', c', F', h1, by filter_upwards [h2] with ω hω using ⟨hω.1, hω.2.1, hω.2.2.1⟩⟩

/-! ## DMS 1.19 -/

/-- **DMS 1.19.** `Y^e` is the path of the code of the figure.
1. Unzipping: the net changes of the lengths of `ℝ₋` and `ℝ₊` are independent totally asymmetric `κ'/4`-stable processes with downward
   jumps (`-Y^e` has upward jumps); **[all `u` at once]** they are the actual changes.
2. Zipping: independent totally asymmetric `κ'/4`-stable processes with upward jumps, right-continuous convention `v ↦ Y_{(-v)-} - Y_0`;
   **[each fixed `v`]** almost surely equal to `Y_{-v} - Y_0`, which for every fixed `w` is **[all `v ≤ w` at once]** the actual change of
   length in one figure of the same law which has been zipped up by `w`. -/
theorem item1_19 (hγ : Range γ) (H : Full γ P h c F) :
    let Y := fun ω e => (codeOf γ (h ω, c ω) (fun e => F e ω) e).path
    let Xm := fun ω e (v : ℝ≥0) => Function.leftLim (Y ω e) (-(v : ℝ)) - Y ω e 0
    ((∀ e, Lev.IsAsymStable (ctr γ / 4) (fun u ω => -Y ω e u) P) ∧
      IndepFun (Lev.path fun (u : ℝ≥0) ω => -Y ω .left u) (Lev.path fun (u : ℝ≥0) ω => -Y ω .right u) P ∧
      ∀ᵐ ω ∂P, ∀ e, ∀ u : ℝ≥0, netChange γ (h ω, c ω) e u = Y ω e u) ∧
    (∀ e, Lev.IsAsymStable (ctr γ / 4) (fun v ω => Xm ω e v) P) ∧
      IndepFun (Lev.path fun v ω => Xm ω .left v) (Lev.path fun v ω => Xm ω .right v) P ∧
      (∀ v : ℝ≥0, ∀ᵐ ω ∂P, ∀ e, Y ω e (-(v : ℝ)) - Y ω e 0 = Xm ω e v) ∧
      ∀ w : ℝ≥0, ∃ (h' : Ω → HField) (c' : Ω → Curve) (F' : (e : Side) → Ω → For.Forest γ e.opp), Full γ P h' c' F' ∧
        ∀ᵐ ω ∂P, deco γ (cutNat γ (h' ω, c' ω) w) = deco γ (h ω, c ω) ∧ ∀ e, ∀ v ≤ w,
          netChange γ (h' ω, c' ω) e (w - v) - netChange γ (h' ω, c' ω) e w = Y ω e (-(v : ℝ)) - Y ω e 0 := by
  have := H.prob
  obtain ⟨h1, h2, h3, h4, -⟩ := thm35_2_lengths hγ H
  obtain ⟨hp, hp1, hp2⟩ := pIdx_eq hγ
  have key : ∀ {X : ℝ≥0 → Ω → ℝ}, Lev.IsPosStable (pIdx γ) 1 X P → Lev.IsAsymStable (ctr γ / 4) X P := fun hX =>
    hp ▸ (Lev.isAsymStable_iff ⟨hp1, hp2⟩).2 ⟨1, one_pos, hX⟩
  refine ⟨⟨fun e => ?_, h1.indep, ?_⟩, fun e => ?_, h3.indep, h4, fun w => ?_⟩
  · cases e
    · exact key h1.fst
    · exact key h1.snd
  · filter_upwards [h2] with ω hω e u using (hω e).2 u
  · cases e
    · exact key h3.fst
    · exact key h3.snd
  · obtain ⟨h', c', F', g1, -, g2⟩ := thm35_2_zip hγ H w
    exact ⟨h', c', F', g1, by filter_upwards [g2] with ω hω using ⟨hω.2.1, hω.2.2.2⟩⟩

end MoT.Zip
