import MoT.S35Z2AA
import MoT.S35Z2AB
import MoT.S35Z2AD
import MoT.S35Z2AF

/-!
# 35.Z2a: the upper surface is a function of the code

For the figure of the zipper (a wedge field cut by its chord, with the lower forests), the figure itself, normalized as in the text, is a Borel
function of its code (two paths with their marked jumps), and path-decorated surface and code determine each other almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35Z2A

open MoT.Zip MoT.Sk35

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}
  {F : (e : Side) → Ω → For.Forest γ e.opp}

/-- The law of the figure. -/
def figLaw (γ : ℝ) : Measure (Fig γ) :=
  ((thickField γ (topW γ)).prod (adjLaw (ctr γ) 0 0)).prod ((For.forestLaw γ Side.left.opp).prod (For.forestLaw γ Side.right.opp))

/-- What holds for almost every figure holds almost surely for every sample. -/
theorem ae_fig (H : Full γ P h c F) {p : Fig γ → Prop} (hp : ∀ᵐ q ∂figLaw γ, p q) : ∀ᵐ ω ∂P, p (figOf h c F ω) :=
  HasLawOn.ae H.law hp

omit [MeasurableSpace Ω] in
theorem figOf_code (h : Ω → HField) (c : Ω → Curve) (F : (e : Side) → Ω → For.Forest γ e.opp) (ω : Ω) :
    (figOf h c F ω).code = codeOf γ (h ω, c ω) (fun e => F e ω) := by
  have e : (figOf h c F ω).low = fun e => F e ω := by funext e; cases e <;> rfl
  unfold Fig.code; rw [e]; rfl

theorem prob_chord (hγ : Range γ) : IsProbabilityMeasure (adjLaw (ctr γ) 0 0) :=
  isProb_chord (show 0 < ctr γ by linarith [(ctr_range hγ).1])

/-- The figure is itself a sample. -/
theorem full_id (hγ : Range γ) : Full γ (figLaw γ) (fun q => q.1.1) (fun q => q.1.2) (fun e q => q.low e) := by
  have := prob_chord hγ
  exact ⟨by unfold figLaw; infer_instance, measurable_id.aemeasurable, Measure.map_id⟩

/-- **35.Z2a.** There is one Borel map which reads the whole figure from its code, almost surely, and surface and code recover each other. -/
theorem reads_figure : ∀ {γ : ℝ} (hγ : Zip.Range γ), (∃ R, IsReader γ R) ∧
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (h : Ω → HField) (c : Ω → Curve) (F : (e : Side) → Ω → For.Forest γ e.opp),
      Zip.Full γ P h c F → Recovers P (fun ω => (figOf h c F ω).surf) (fun ω => (figOf h c F ω).code) := by
  intro γ hγ
  have h0 := (sq_range hγ).1
  have := prob_chord hγ
  obtain ⟨A, mA, hA, hone⟩ := slice (γ := γ) (W := topW γ) h0 (by unfold topW; nlinarith [(sq_range hγ).2.1])
  obtain ⟨Z, mZ, hZ⟩ := exists_section mA hone
  choose L mL hL using fun e => exists_low hγ e
  obtain ⟨U, mU, hU⟩ := exists_upper hγ
  have a1 : ∀ᵐ q ∂figLaw γ, q.1.1 ∈ A := by
    unfold figLaw
    exact Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hA)
  have a2 : ∀ᵐ q ∂figLaw γ, ∀ z, L .left (sideCode γ z .left q.2.1) = q.2.1 := by
    unfold figLaw
    exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae (hL .left))
  have a3 : ∀ᵐ q ∂figLaw γ, ∀ z, L .right (sideCode γ z .right q.2.2) = q.2.2 := by
    unfold figLaw
    exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae (hL .right))
  have hp : ∀ e : Side, Measurable fun s : Code γ => s e := fun e => measurable_pi_apply e
  have mR : Measurable fun s : Code γ => ((Z (U s), L .left (s .left), L .right (s .right)) : Fig γ) :=
    (mZ.comp mU).prodMk (((mL .left).comp (hp .left)).prodMk ((mL .right).comp (hp .right)))
  refine ⟨⟨_, mR, fun Ω _ P h c F H => ?_⟩, fun Ω _ P h c F H => ?_⟩
  · filter_upwards [hU H, ae_fig H a1, ae_fig H a2, ae_fig H a3] with ω g1 g2 g3 g4
    have e1 : Z (U (figOf h c F ω).code) = (h ω, c ω) := by
      rw [figOf_code, g1]; exact hZ _ g2 _
    exact Prod.ext e1 (Prod.ext (g3 _) (g4 _))
  · have hc : AEMeasurable (Fig.code (γ := γ)) (figLaw γ) := (MoT.S35J1.code_law hγ (full_id hγ)).1
    have ms : Measurable (Fig.surf (γ := γ)) := ((measurable_deco γ).comp measurable_fst).prodMk measurable_snd
    refine ⟨ms.comp_aemeasurable H.law.1, fun s => hc.mk _ (Z s.1, s.2),
      hc.measurable_mk.comp ((mZ.comp measurable_fst).prodMk measurable_snd), ?_⟩
    filter_upwards [ae_fig H a1, ae_fig H hc.ae_eq_mk] with ω g1 g2
    rw [g2]
    exact congrArg (hc.mk _) (Prod.ext (hZ _ g1 _) rfl)

end MoT.S35Z2A
