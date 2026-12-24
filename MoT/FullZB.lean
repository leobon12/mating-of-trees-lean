import MoT.S34ZAG
import MoT.S35Z2AF

/-!
# DMS 1.18 and 1.19 for surfaces, part B: nothing depends on the embedding

Two embeddings of one path-decorated surface differ by a dilation `z ↦ s z`. The half-plane capacity clock is multiplied by `s²`; the quantum
natural clock, the exterior and the forests of the two sides, the code of the figure and the net changes of the boundary lengths are the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.Zip MoT.S29N0 MoT.S34ZA MoT.S35J3
open Lib.N8_1Fin (Scaled)

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}
  {x x' : HField × Curve} {e : Side} {s : ℝ≥0}

/-- The exterior of a side is the same in the dilated chart, if it does not depend on the list of its beads. -/
theorem exterior_dl (hs : 0 < s) (hw : Walled x.2) (h1 : ∃ d, IsExtList γ x e d)
    (h2 : ∀ d, IsExtList γ x e d → plainBeads γ d.out = For.exterior γ e (one x)) :
    For.exterior γ e (one (dl γ s x)) = For.exterior γ e (one x) := by
  obtain ⟨d, hd⟩ := h1
  obtain ⟨φ, hφ⟩ := of_dl hs (moves_ext (γ := γ) hs hw e)
  have H : ∃ d : CutData, d.Of γ half (For.extWalls e) (one (dl γ s x)) := ⟨_, hφ d hd⟩
  obtain ⟨d', hd', he⟩ := isExt_dl hs hw H.choose_spec
  rw [← h2 d' hd', he]
  unfold For.exterior cut
  rw [dite_eq_left H]

/-- The place of a real point after the cut, in the dilated chart. -/
theorem img_dl {a b : Stage} (hs : 0 < s) (hab : Scaled s a b) (e : Side) (t : ℝ≥0) (y : ℝ) :
    img b e (s ^ 2 * t) (s * y) = s * img a e t y := by
  have hs' : (0 : ℝ) < s := hs
  have e1 : (fun r => b.toDrive.realDriver ((s : ℝ) ^ 2 * r) / s) = a.toDrive.realDriver := funext fun r => by
    have h1 : b.toDrive.realDriver ((s : ℝ) ^ 2 * r) = s * a.toDrive.realDriver r := by
      show b.W ((s : ℝ) ^ 2 * r).toNNReal = s * a.W r.toNNReal
      rw [Real.toNNReal_mul (by positivity), ← hab.W]
      congr 2
      exact NNReal.eq (by simp)
    rw [h1, mul_div_cancel_left₀ _ hs'.ne']
  have h2 := QuantumZipper.B3d.fwdMap_scale_of b.toDrive.realDriver hs' t.2 ((e.sign * y : ℝ) : ℂ)
  rw [e1, eq_div_iff (Complex.ofReal_ne_zero.2 hs'.ne')] at h2
  have h3 : b.centered (s ^ 2 * t) ((e.sign * (s * y) : ℝ) : ℂ) = a.centered t ((e.sign * y : ℝ) : ℂ) * ((s : ℝ) : ℂ) := by
    refine Eq.trans ?_ h2.symm
    show QuantumZipper.fwdMap b.toDrive.realDriver ((s ^ 2 * t : ℝ≥0) : ℝ) _ = _
    congr 1
    push_cast; ring
  unfold img
  rw [h3, Complex.re_mul_ofReal]; ring

/-- What is known of the lengths at all times (`RatData`) holds in the dilated chart. -/
theorem ratData_dl {τ : ℝ≥0 → ℝ≥0} {Y : ℝ≥0 → ℝ} {D : Set ℝ≥0} (H : RatData γ x e τ Y D) (hR : LenRule γ x.1) (hs : 0 < s) :
    RatData γ (dl γ s x) e (fun u => s ^ 2 * τ u) Y D := by
  have hs' : (0 : ℝ) < s := hs
  have ha := capOf_spec H.chord
  have hb : Drives (capOf (dl γ s x).2) (dl γ s x).2 := capOf_spec (drives_dl hs ha)
  have hab := (scaled hs ha hb).1
  have hc : ∀ t, cutAt γ (dl γ s x) (s ^ 2 * t) = dl γ s (cutAt γ x t) := S35J3.cut_dl γ hs H.chord
  have hsq : 0 < s ^ 2 := pow_pos hs 2
  refine ⟨⟨_, hb⟩, continuous_const.mul H.cont, H.mono.const_mul hsq, H.dense, H.right, fun v hv => ?_, fun v hv y hy => ?_,
    fun v hv T hT hvT m hm => ?_⟩
  · show LenRule γ (cutAt γ (dl γ s x) (s ^ 2 * τ v)).1
    rw [hc]; exact (rule_dl (H.rule v hv) hs).1
  · have hy1 : y = s * ((s : ℝ)⁻¹ * y) := (mul_inv_cancel_left₀ hs'.ne' y).symm
    rw [outer_dl ha hb hs hab] at hy
    have h1 := H.net v hv ((s : ℝ)⁻¹ * y) (by rwa [lt_inv_mul_iff₀ hs'])
    have h2 : img (capOf (dl γ s x).2) e (s ^ 2 * τ v) y = s * img (capOf x.2) e (τ v) ((s : ℝ)⁻¹ * y) := by
      rw [← img_dl hs hab, mul_inv_cancel_left₀ hs'.ne']
    show bankLen γ (dl γ s x).1 e (Ioc 0 y) < ⊤ ∧ bankLen γ (cutAt γ (dl γ s x) (s ^ 2 * τ v)).1 e (Ioc 0 (img _ e (s ^ 2 * τ v) y)) = _ ∧ _
    rw [h2, hc, (rule_dl hR hs).2, (rule_dl (H.rule v hv) hs).2, inv_mul_cancel_left₀ hs'.ne']
    exact h1
  · have hx := (cut_cut_all γ H.chord (τ v) 0).1
    have ha' := capOf_spec hx
    have hb' := capOf_spec (drives_dl hs ha')
    show bankLen γ (cutAt γ (dl γ s x) (s ^ 2 * τ v)).1 e (Ioc 0 (Zip.outer (capOf (cutAt γ (dl γ s x) (s ^ 2 * τ v)).2) e (s ^ 2 * τ T - s ^ 2 * τ v))) ≤ _
    rw [hc, ← mul_tsub, (rule_dl (H.rule v hv) hs).2]
    have h1 : Zip.outer (capOf (dl γ s (cutAt γ x (τ v))).2) e (s ^ 2 * (τ T - τ v)) = s * Zip.outer (capOf (cutAt γ x (τ v)).2) e (τ T - τ v) :=
      outer_dl ha' hb' hs (scaled hs ha' hb').1 e _
    rw [h1, inv_mul_cancel_left₀ hs'.ne']
    exact H.used v hv T hT hvT m hm

/-- **Proposition 34.2 in the words of `RatData`**, for all times and all real points beyond the outermost hit. -/
theorem net_all {τ : ℝ≥0 → ℝ≥0} {Y : ℝ≥0 → ℝ} {D : Set ℝ≥0} (H : RatData γ x e τ Y D) (u : ℝ≥0) {y : ℝ}
    (hy : Zip.outer (capOf x.2) e (τ u) < y) :
    bankLen γ x.1 e (Ioc 0 y) < ⊤ ∧ bankLen γ (cutAt γ x (τ u)).1 e (Ioc 0 (imgPos (capOf x.2) e (τ u) y)) < ⊤ ∧ bankDiff γ x e (τ u) y = Y u := by
  have h1 := H.upper (s := u) hy
  have h2 := H.lower (s := u) hy
  have h3 : bankLen γ (cutAt γ x (τ u)).1 e (Ioc 0 (img (capOf x.2) e (τ u) y)) = ENNReal.ofReal ((bankLen γ x.1 e (Ioc 0 y)).toReal + Y u) :=
    le_antisymm h1 h2
  refine ⟨H.finite (s := u) hy, h1.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  show (bankLen γ (cutAt γ x (τ u)).1 e (Ioc 0 (img (capOf x.2) e (τ u) y))).toReal - _ = _
  rw [h3, ENNReal.toReal_ofReal (H.nonneg (s := u) hy), add_sub_cancel_left]

/-- What the embeddings `x` and `x'` of one surface have in common, and what is true for `x'` at all times. -/
structure Same (γ : ℝ) (x x' : HField × Curve) : Prop where
  /-- the exterior beads and the forests of the two sides of the chord -/
  exterior : ∀ e, For.exterior γ e (one x') = For.exterior γ e (one x)
  forest : ∀ e, forestOf γ x' e = forestOf γ x e
  /-- the process and the disks of the disconnections, in quantum natural time -/
  net : ∀ e, netPath γ x' e = netPath γ x e
  mark : ∀ e, markAt γ x' e = markAt γ x e
  /-- the surface after the cut at each quantum natural time -/
  cut : ∀ u, deco γ (cutNat γ x' u) = deco γ (cutNat γ x u)
  /-- the capacity time is a strictly increasing function of the quantum natural time -/
  clock : StrictMono (qnt γ x')
  /-- the net change of the boundary length, for all times and all real points beyond the outermost hit -/
  change : ∀ e u y, Zip.outer (capOf x'.2) e (qnt γ x' u) < y → bankLen γ x'.1 e (Ioc 0 y) < ⊤ ∧
    bankLen γ (cutNat γ x' u).1 e (Ioc 0 (imgPos (capOf x'.2) e (qnt γ x' u) y)) < ⊤ ∧ bankDiff γ x' e (qnt γ x' u) y = netPath γ x' e u

/-- **Independence of the embedding.** Almost surely, for every embedding `x'` of the surface of `(h, c)` at once. -/
theorem ae_same (hγ : Range γ) (H : Zip.Setting γ P h c) :
    ∀ᵐ ω ∂P, ∀ x' : HField × Curve, deco γ x' = deco γ (h ω, c ω) → Same γ (h ω, c ω) x' := by
  filter_upwards [ae_fine hγ H (S34J1.chord_nice hγ H), S35Z2A.ae_ext hγ H, ae_goodClock hγ H, ae_ratData hγ H, ae_rule hγ H]
    with ω h1 h2 h3 h4 h5 x' hx
  obtain ⟨h6, h7⟩ := h1.words x' hx
  obtain ⟨s, hs, rfl⟩ := exists_dl hx
  have hq : qnt γ (dl γ s (h ω, c ω)) = fun u => s ^ 2 * qnt γ (h ω, c ω) u := funext (h1.qnt_dl hs)
  refine ⟨fun e => exterior_dl hs h1.walled (h2 e).1 (h2 e).2, fun e => (h6 e).1, fun e => (h6 e).2.1, fun e => (h6 e).2.2.1, h7, ?_,
    fun e u y hy => ?_⟩
  · rw [hq]; exact h3.mono.const_mul (pow_pos hs 2)
  · have h8 := net_all (ratData_dl (h4 e) h5 hs) u (y := y) (by rw [hq] at hy; exact hy)
    rw [(h6 e).2.1]
    unfold cutNat
    rw [hq]; exact h8

/-- The net change of the length, for the word `netChange`. -/
theorem Same.netChange (h : Same γ x x') (e : Side) (u : ℝ≥0) : netChange γ x' e u = netPath γ x' e u :=
  (h.change e u _ (lt_add_one _)).2.2

/-- The full side as a surface. -/
theorem Same.fullSide (h : Same γ x x') (e : Side) : For.fullSide γ (one x') e = For.fullSide γ (one x) e := by
  unfold For.fullSide
  rw [h.exterior e, show For.sideForests γ (one x') e = _ from h.forest e]; rfl

/-- The code of the figure. -/
theorem Same.code (h : Same γ x x') (F : (e : Side) → For.Forest γ e.opp) : codeOf γ x' F = codeOf γ x F := by
  funext e
  show sideCode γ x' e _ = sideCode γ x e _
  unfold sideCode; rw [h.net, h.mark]

end MoT.Full
