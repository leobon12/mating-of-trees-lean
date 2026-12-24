import MoT.S34Z1A
import MoT.S34ZAGDef

/-!
# Piece 34.Z1: Proposition 34.2 at a fixed time (`48-bank.tex` 153 to 190)

`net_fixed` is `S34Z1.net_fixed`, literally. For a fixed `u` the actual cut is a dilation of a second sample `x'` of the setting (31.B5a). The clock, the
process and the lengths follow the dilation (`S35J3.Fine`), so 33.P4 for `x'` is 33.P4 for the cut surface; its process is `Y_{u+t} - Y_u` (31.B5b) and its
clock is the old one counted from `u` (34.J1). The rest is `Fixed.net` (part A).

From the files of 34.Z1'a, 34.Z1'c only parts which do not use 34.Z1 are taken (`ae_goodClock`, `ae_rule`, `rule_dl`, `outer_dl`, `qnt_cut`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S34Z1

open MoT.S29N0 MoT.S34ZA MoT.S35J3

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

/-- 33.P4 for a dilated surface. -/
theorem removed_dl {x' : HField × Curve} {s : ℝ≥0} (hF : Fine γ x') (hs : 0 < s) (hR : LenRule γ x'.1)
    (h4 : ∀ e u, bankLen γ x'.1 e (Ioc 0 (Zip.outer (Zip.capOf x'.2) e (Zip.qnt γ x' u))) = ENNReal.ofReal (-Lev.infOn (Zip.netPath γ x' e) 0 u))
    (e : Side) (u : ℝ≥0) :
    bankLen γ (dl γ s x').1 e (Ioc 0 (Zip.outer (Zip.capOf (dl γ s x').2) e (Zip.qnt γ (dl γ s x') u))) =
      ENNReal.ofReal (-Lev.infOn (Zip.netPath γ (dl γ s x') e) 0 u) := by
  have ha := Zip.capOf_spec hF.drv
  have hb := Zip.capOf_spec (drives_dl hs ha)
  have h1 := outer_dl ha hb hs (scaled hs ha hb).1 e (Zip.qnt γ x' u)
  rw [hF.qnt_dl hs, (rule_dl hR hs).2, hF.path_dl hs, ← h4]
  show bankLen γ x'.1 e (Ioc 0 ((s : ℝ)⁻¹ * Zip.outer (Zip.capOf (x'.2.map (dilation s))) e (s ^ 2 * Zip.qnt γ x' u))) = _
  rw [h1, inv_mul_cancel_left₀ (NNReal.coe_pos.2 hs).ne']

/-- One sample: the cut surface is a dilation of `x'`. -/
theorem cut_one {x x' : HField × Curve} {u : ℝ≥0} (hE : Zip.deco γ (Zip.cutNat γ x u) = Zip.deco γ x') (hF : Fine γ x') (hR : LenRule γ x'.1)
    (h4 : ∀ e u, bankLen γ x'.1 e (Ioc 0 (Zip.outer (Zip.capOf x'.2) e (Zip.qnt γ x' u))) = ENNReal.ofReal (-Lev.infOn (Zip.netPath γ x' e) 0 u))
    (hm : Monotone (Zip.qnt γ x))
    (hc : ∀ t, Zip.natClock γ x (Zip.qnt γ x u + t) = u + Zip.natClock γ (Zip.cutNat γ x u) t)
    (hY : ∀ e t, Zip.netPath γ (Zip.cutNat γ x u) e t = Zip.netPath γ x e (u + t) - Zip.netPath γ x e u) :
    LenRule γ (Zip.cutNat γ x u).1 ∧
      ∀ e w, bankLen γ (Zip.cutNat γ x u).1 e (Ioc 0 (Zip.outer (Zip.capOf (Zip.cutNat γ x u).2) e (Zip.qnt γ x (u + w) - Zip.qnt γ x u))) =
          ENNReal.ofReal (-Lev.infOn (fun t => Zip.netPath γ x e (u + t) - Zip.netPath γ x e u) 0 w) := by
  obtain ⟨s, hs, h8⟩ := exists_dl hE
  refine ⟨by rw [h8]; exact (rule_dl hR hs).1, fun e w => ?_⟩
  have h9 := removed_dl hF hs hR h4 e w
  rw [← h8, qnt_cut hm hc, show Zip.netPath γ (Zip.cutNat γ x u) e = _ from funext (hY e)] at h9
  exact h9

/-- **At a fixed time**: the rule of the length and 33.P4 for the actual cut. -/
theorem ae_cut (hγ : Zip.Range γ) (H : Zip.Setting γ P h c) (u : ℝ≥0) :
    ∀ᵐ ω ∂P, LenRule γ (Zip.cutNat γ (h ω, c ω) u).1 ∧
      ∀ e w, bankLen γ (Zip.cutNat γ (h ω, c ω) u).1 e (Ioc 0 (Zip.outer (Zip.capOf (Zip.cutNat γ (h ω, c ω) u).2) e
        (Zip.qnt γ (h ω, c ω) (u + w) - Zip.qnt γ (h ω, c ω) u))) =
          ENNReal.ofReal (-Lev.infOn (fun t => Zip.netPath γ (h ω, c ω) e (u + t) - Zip.netPath γ (h ω, c ω) e u) 0 w) := by
  obtain ⟨h', c', S⟩ := MoT.S31B2A.shifted_sample hγ H u
  have hT := MoT.S31B2B.triple hγ H u S
  have hM := MoT.S31B1.middle_restarts hγ H S.setting u (hT.mono fun ω hω => hω.forest)
  have hE : ∀ᵐ ω ∂P, Zip.deco γ (Zip.cutNat γ (h ω, c ω) u) = Zip.deco γ (h' ω, c' ω) := by
    filter_upwards [MoT.S31B3.glue_map hγ H S.setting u hT hM, S31B4.glue_conformal hγ H S.setting u, S31B5A.actual_cut hγ H S.setting u]
      with ω ⟨q, hq⟩ h4 h5
    exact h5 q hq (h4 q hq).1 (h4 q hq).2
  filter_upwards [hE, MoT.S31B5B.actual_lists hγ H u S hT hE, ae_goodClock hγ H, S34J1.cut_clock hγ H, ae_rule hγ S.setting, S33P4.removed hγ S.setting,
    ae_fine hγ S.setting (S34J1.chord_nice hγ S.setting)] with ω h1 h2 h3 h4 h5 h6 h7
  exact cut_one h1 h7 h5 h6 h3.mono.monotone ((h4 u).1).1 fun e t => ((h2.2 e).1 t).1

/-- The process starts from zero and is unbounded below. -/
theorem ae_path (hγ : Zip.Range γ) (H : Zip.Setting γ P h c) :
    ∀ᵐ ω ∂P, ∀ e, Zip.netPath γ (h ω, c ω) e 0 = 0 ∧ ¬ BddBelow (range (Zip.netPath γ (h ω, c ω) e)) := by
  have := H.prob
  refine ae_all_iff.2 fun e => ?_
  have hS := (MoT.Sk33.n33_2 hγ H).1 e
  filter_upwards [hS.zero, MoT.Pf.S27_F3.f3_unbounded (Zip.pIdx_eq hγ).2 hS] with ω h1 h2
  refine ⟨neg_eq_zero.1 h1, fun ⟨m, hm⟩ => h2.1 ⟨-m, ?_⟩⟩
  rintro _ ⟨t, rfl⟩
  exact neg_le_neg (hm ⟨t, rfl⟩)

open scoped Real Classical in
/-- **34.Z1 [fixed time].** For each fixed `u`, almost surely for both sides and every real point `y` beyond the outermost hit through `u`: both
lengths are finite and the net change is `Y_u`. -/
theorem net_fixed : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} (hγ : Zip.Range γ) (H : Zip.Setting γ P h c) (u : ℝ≥0),
    ∀ᵐ ω ∂P, let x := (h ω, c ω)
      ∀ e y, Zip.outer (Zip.capOf x.2) e (Zip.qnt γ x u) < y → bankLen γ x.1 e (Ioc 0 y) < ⊤ ∧
        bankLen γ (Zip.cutNat γ x u).1 e (Ioc 0 (Zip.imgPos (Zip.capOf x.2) e (Zip.qnt γ x u) y)) < ⊤ ∧
        Zip.bankDiff γ x e (Zip.qnt γ x u) y = Zip.netPath γ x e u := by
  intro γ Ω _ P h c hγ H u
  filter_upwards [ae_goodClock hγ H, ae_net hγ H, ae_path hγ H, ae_rule hγ H, S33P4.removed hγ H, ae_cut hγ H u] with ω h1 h2 h3 h4 h5 h6
  intro x e y hy
  have F : Fixed γ x e (Zip.qnt γ x) (Zip.netPath γ x e) u :=
    ⟨h1.chord, h1.mono, h2 e, (h3 e).1, (h3 e).2, h4, h6.1, h5 e, h6.2 e⟩
  exact F.net hy

end MoT.S34Z1
