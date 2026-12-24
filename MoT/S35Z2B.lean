import MoT.S35Z2BE
import MoT.S31B1
import MoT.S31B2A
import MoT.S31B2B
import MoT.S31B3
import MoT.S31B5A
import MoT.S31B5B
import MoT.S35J3

/-!
# Piece 35.Z2b: the shifted code is the code of a figure, and for `u ≥ 0` of the actual cut

`shifted_code : type_of% @Sk35.n35_Z2b`. Text `49-slide.tex` lines 291 to 345.

Clause 2 (`code_read`). It holds for `u = 0` by the definition of a reader. The law of the code is invariant (35.J1), so every Borel function `φ` with
values in a space with a measurable diagonal takes the same value at the code of the figure read from the shifted code and at the shifted code
(`transfer`). Countably many such `φ` are enough (part C), since almost surely all marks are read by the Borel normal form of part A (part B).
Clause 1. The figure `q` read from the shifted code has, by clause 2, the process and the marks of the shifted code for `t ≥ 0`. The welded surface `x'` of
31.B5 has the same ones (31.B5b, 35.J3). Two samples of the setting with the same processes and marks are equal: hang the same two
independent forests on them and apply the reader (`upper_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35Z2B

open MoT.For MoT.Zip MoT.Sk35

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}
  {F : (e : Side) → Ω → For.Forest γ e.opp}

/-! ## Clause 1 -/

/-- **Two samples of the setting with the same processes and marks are equal.** -/
theorem upper_eq {R : Code γ → Fig γ} (hR : IsReader γ R) {h' : Ω → HField} {c' : Ω → Curve} (H : Setting γ P h c)
    (H' : Setting γ P h' c')
    (he : ∀ᵐ ω ∂P, ∀ e, netPath γ (h ω, c ω) e = netPath γ (h' ω, c' ω) e ∧ markAt γ (h ω, c ω) e = markAt γ (h' ω, c' ω) e) :
    ∀ᵐ ω ∂P, (h ω, c ω) = (h' ω, c' ω) := by
  have := H.prob
  set ν := (forestLaw γ Side.left.opp).prod (forestLaw γ Side.right.opp) with hν
  have key : ∀ {h : Ω → HField} {c : Ω → Curve}, Setting γ P h c →
      Full γ (P.prod ν) (fun p => h p.1) (fun p => c p.1) (fun e p => Fig.low (γ := γ) (((0 : HField), (default : Curve)), p.2) e) := by
    intro h c H
    refine ⟨inferInstance, ?_, ?_⟩
    · exact (H.law.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk measurable_snd.aemeasurable
    · have m := H.law.1
      have e1 : (fun p : Ω × _ => ((h p.1, c p.1), p.2)) =ᵐ[P.prod ν] Prod.map (m.mk _) id := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae m.ae_eq_mk] with p hp
        exact Prod.ext hp rfl
      refine (Measure.map_congr e1).trans ?_
      rw [← Measure.map_prod_map _ _ m.measurable_mk measurable_id, Measure.map_id, ← Measure.map_congr m.ae_eq_mk, H.law.2]
  have r1 := Measure.ae_ae_of_ae_prod (hR.reads _ _ _ _ _ _ (key H))
  have r2 := Measure.ae_ae_of_ae_prod (hR.reads _ _ _ _ _ _ (key H'))
  filter_upwards [r1, r2, he] with ω k1 k2 k3
  obtain ⟨f, e1, e2⟩ := (k1.and k2).exists
  have e3 : (figOf (fun p : Ω × _ => h p.1) (fun p => c p.1) (fun e p => Fig.low (γ := γ) (((0 : HField), (default : Curve)), p.2) e) (ω, f)).code =
      (figOf (fun p : Ω × _ => h' p.1) (fun p => c' p.1) (fun e p => Fig.low (γ := γ) (((0 : HField), (default : Curve)), p.2) e) (ω, f)).code := by
    funext e
    rw [code_eq, code_eq]
    unfold sideCode
    rw [(k3 e).1, (k3 e).2]
  rw [e3, e2] at e1
  exact (congrArg Prod.fst e1).symm

theorem cut_welded (hγ : Range γ) (H : Setting γ P h c) (u : ℝ≥0) :
    ∃ (h' : Ω → HField) (c' : Ω → Curve), Setting γ P h' c' ∧ ∀ᵐ ω ∂P, deco γ (cutNat γ (h ω, c ω) u) = deco γ (h' ω, c' ω) ∧
      ∀ e t, netPath γ (h' ω, c' ω) e t = netPath γ (h ω, c ω) e (u + t) - netPath γ (h ω, c ω) e u ∧
        markAt γ (h' ω, c' ω) e t = markAt γ (h ω, c ω) e (u + t) := by
  obtain ⟨h', c', S⟩ := MoT.S31B2A.shifted_sample hγ H u
  have hT := MoT.S31B2B.triple hγ H u S
  have hM := MoT.S31B1.middle_restarts hγ H S.setting u (hT.mono fun ω hω => hω.forest)
  have hE : ∀ᵐ ω ∂P, deco γ (cutNat γ (h ω, c ω) u) = deco γ (h' ω, c' ω) := by
    filter_upwards [MoT.S31B3.glue_map hγ H S.setting u hT hM, MoT.S31B4.glue_conformal hγ H S.setting u, MoT.S31B5A.actual_cut hγ H S.setting u] with ω ⟨q, hq⟩ h4 h5
    exact h5 q hq (h4 q hq).1 (h4 q hq).2
  refine ⟨h', c', S.setting, ?_⟩
  filter_upwards [hE, MoT.S31B5B.actual_lists hγ H u S hT hE, MoT.S35J3.same_words hγ S.setting] with ω k1 k2 k3
  refine ⟨k1, fun e t => ?_⟩
  obtain ⟨-, g2, g3, -⟩ := (k3 _ k1).1 e
  have := (k2.2 e).1 t
  rw [g2, g3] at this
  exact this

/-- **35.Z2b.** 1. For fixed `u ≥ 0` the upper surface read from the shifted code is the actual cut at natural time `u`. 2. For fixed `u ∈ ℝ` the
figure read from the shifted code has the shifted code. -/
theorem shifted_code : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} {F : (e : Side) → Ω → For.Forest γ e.opp} (hγ : Zip.Range γ) {R : Zip.Code γ → Fig γ} (hR : IsReader γ R) (H : Zip.Full γ P h c F),
    (∀ u : ℝ≥0, ∀ᵐ ω ∂P, Zip.deco γ (R ((figOf h c F ω).code.shift u)).1 = Zip.deco γ (Zip.cutNat γ (h ω, c ω) u)) ∧
    ∀ u : ℝ, ∀ᵐ ω ∂P, (R ((figOf h c F ω).code.shift u)).code = (figOf h c F ω).code.shift u := by
  intro γ Ω _ P h c F hγ R hR H
  refine ⟨fun u => ?_, code_read hγ hR H⟩
  obtain ⟨h', c', S', hE⟩ := cut_welded hγ H.setting u
  have H' := read_full hγ hR H u
  have he := upper_eq hR H'.setting S' (by
    filter_upwards [code_read hγ hR H u, hE] with ω k1 k2 e
    have p : ∀ t : ℝ≥0, ((u : ℝ) + t) = ((u + t : ℝ≥0) : ℝ) := fun t => (NNReal.coe_add u t).symm
    constructor <;> funext t
    · have e1 := congrArg (fun s : Code γ => (s e).path (t : ℝ)) k1
      have e2 : ((figOf h c F ω).code.shift u e).path (t : ℝ) = netPath γ (h ω, c ω) e (u + t) - netPath γ (h ω, c ω) e u := by
        show ((figOf h c F ω).code e).path ((u : ℝ) + t) - ((figOf h c F ω).code e).path u = _
        rw [p, path_pos, path_pos]
      rw [((k2.2 e t).1), ← e2, ← e1]
      exact (path_pos (h := fun ω => (R ((figOf h c F ω).code.shift u)).1.1) (c := fun ω => (R ((figOf h c F ω).code.shift u)).1.2)
        (F := fun e ω => (R ((figOf h c F ω).code.shift u)).low e) ω e t).symm
    · have e1 := congrArg (fun s : Code γ => (s e).mark (t : ℝ)) k1
      have e2 : ((figOf h c F ω).code.shift u e).mark (t : ℝ) = markAt γ (h ω, c ω) e (u + t) := by
        show ((figOf h c F ω).code e).mark ((u : ℝ) + t) = _
        rw [p, mark_pos]
      rw [((k2.2 e t).2), ← e2, ← e1]
      exact (mark_pos (h := fun ω => (R ((figOf h c F ω).code.shift u)).1.1) (c := fun ω => (R ((figOf h c F ω).code.shift u)).1.2)
        (F := fun e ω => (R ((figOf h c F ω).code.shift u)).low e) ω e t).symm)
  filter_upwards [he, hE] with ω k1 k2
  rw [k2.1, ← k1]

end MoT.S35Z2B
