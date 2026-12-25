import MoT.Num.N23_5e_MoveChart
import MoT.S11TA
import MoT.S08JH
import MoT.Pf.S24_N8Aux

/-! # 23.5, step e: the length under a move and under a constant added to the field

`length_move`: after a cut at the length `s`, followed by a dilation, the lengths on the new chord are those on the old chord minus `s`.
`length_shift`: a constant `a` added to the field multiplies the lengths by `e^{γa/2}`, and `Fine.shift`: the pair stays fine. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib MoT.N23.Piece MoT.Sk11 MoT.Anc

namespace MoT.N23.ChordChaos

/-- The length of the first chord between the times of the move, read in one chart of the second chord. -/
theorem moved_len {γ : ℝ} {x x' : HField × Curve} {ψ : ℂ → ℂ} {t lam : ℝ≥0} {S S' : ℝ≥0 → ℝ} (hM : Move γ x x' ψ t lam)
    (hn : S13K.Nice x.2) (hn' : S13K.Nice x'.2) (hS : CurveTime x.2 S) (hS' : CurveTime x'.2 S') {ν : Measure ℝ} (H : HalfLength γ x.1 x.2 ν)
    {q' : Side → Piece} (hq' : PiecesOf x'.2 q') (hm' : PieceMatch γ x'.1 q') (e : Side) {r : ℝ} (hr : 0 < r) {u : ℝ≥0}
    (hu : (q' e).u e.opp r = S' u) :
    bankLen γ (pieceField γ x'.1 (q' e)) e.opp (Ioc 0 r) = ν (Ioc (S t) (S (t + lam * u))) := by
  have hB := bank_of_piece hn' (hq' e)
  have hI : ∀ y > 0, (q' e).u e.opp y ∈ Ioo (0 : ℝ) 1 := fun y hy => hB.image ▸ mem_image_of_mem _ hy
  have hex : ∀ y : ℝ, ∃ v, 0 < y → S' v = (q' e).u e.opp y := fun y => by
    by_cases hy : 0 < y
    · obtain ⟨v, hv⟩ := hS'.onto _ ⟨(hI y hy).1.le, (hI y hy).2⟩
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose w hw using hex
  obtain ⟨F, hF, hfield⟩ := moved_chart hM hn hn' hS hS' hq' e (w := w) fun y hy => hw y hy
  have hd := diffuse_bank hm' e
  rw [← hfield] at hd ⊢
  refine (bank_half H hF hd r).trans (congrArg ν ?_)
  simp only [sign_mul_sign]
  ext s
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h0 : 0 < w y := pos_iff_ne_zero.2 fun h => by
      have h1 := (hI y hy.1).1
      rw [← hw y hy.1, h, hS'.zero] at h1
      exact lt_irrefl _ h1
    have h1 : w y ≤ u := hS'.mono.le_iff_le.1 (by rw [hw y hy.1, ← hu]; exact hB.mono.monotoneOn hy.1 hr hy.2)
    exact ⟨hS.mono (lt_add_of_pos_right t (mul_pos hM.pos h0)), hS.mono.monotone (by gcongr)⟩
  · intro hs
    obtain ⟨v, rfl⟩ := hS.onto s ⟨(hS.mem t).1.trans hs.1.le, hs.2.trans_lt (hS.mem _).2⟩
    have htv : t < v := hS.mono.lt_iff_lt.1 hs.1
    obtain ⟨k, hk, rfl⟩ : ∃ k, 0 < k ∧ v = t + lam * k := by
      refine ⟨lam⁻¹ * (v - t), mul_pos (inv_pos.2 hM.pos) (tsub_pos_of_lt htv), ?_⟩
      rw [mul_inv_cancel_left₀ hM.pos.ne', add_tsub_cancel_of_le htv.le]
    have hku : k ≤ u := le_of_mul_le_mul_left ((add_le_add_iff_left t).1 (hS.mono.le_iff_le.1 hs.2)) hM.pos
    obtain ⟨y, hy, hyk⟩ : S' k ∈ (q' e).u e.opp '' Ioi 0 := hB.image ▸ hS'.pos hk
    have hwy : w y = k := hS'.mono.injective ((hw y hy).trans hyk)
    refine ⟨y, ⟨hy, (hB.mono.le_iff_le hy hr).1 ?_⟩, by simp only [hwy]⟩
    rw [hyk, hu]; exact hS'.mono.monotone hku

/-- **The length moves with the chart**: the point at the length `a` of the new chord is at the length `s + a` of the old one, if the cut
was at the length `s`. -/
theorem length_move {γ : ℝ} {x x' : HField × Curve} (hx : Fine γ x) (hx' : Fine γ x') {ψ : ℂ → ℂ} {t lam : ℝ≥0} (hM : Move γ x x' ψ t lam)
    {s a : ℝ} (ha : 0 < a) (hst : t = 0 ∧ s = 0 ∨ 0 < s ∧ AtLength γ s x t) {u : ℝ≥0} (hu : AtLength γ a x' u) :
    AtLength γ (s + a) x (t + lam * u) := by
  obtain ⟨S, hS⟩ := exists_time hx.drives hx.nice
  obtain ⟨S', hS'⟩ := exists_time hx'.drives hx'.nice
  -- the pieces of `x` with the length up to the time `t`
  obtain ⟨q, hq, hsν⟩ : ∃ q, PiecesOf x.2 q ∧ ∀ ν, HalfLength γ x.1 x.2 ν → ν (Ioc 0 (S t)) = ENNReal.ofReal s ∧ 0 ≤ s := by
    rcases hst with ⟨rfl, rfl⟩ | ⟨hs, q, hq, hm, hr⟩
    · obtain ⟨q, hq⟩ := exists_pieces hx.nice
      exact ⟨q, hq, fun ν _ => by rw [hS.zero]; simp⟩
    · refine ⟨q, hq, fun ν H => ⟨?_, hs.le⟩⟩
      obtain ⟨r, hr0, hl, hrun⟩ := hr .left
      rw [bank_piece hx.nice H hq hm .left hr0] at hl
      have hB := bank_of_piece hx.nice (hq .left)
      have h1 : (q .left).u (Side.left).opp r ∈ Ioo (0 : ℝ) 1 := hB.image ▸ mem_image_of_mem _ hr0
      rwa [hS.eq_of_run hx.nice (Ioo_subset_Icc_self h1) hrun] at hl
  have hm := hx.mat q hq
  obtain ⟨ν, H⟩ := half_length_of_pieces hx.nice hq hm (hx.edge q hq)
  obtain ⟨hs1, hs0⟩ := hsν ν H
  -- the length after the time `t`
  obtain ⟨q', hq', hm', hr'⟩ := hu
  obtain ⟨r, hr0, hl, hrun⟩ := hr' .left
  have hB' := bank_of_piece hx'.nice (hq' .left)
  have h1 : (q' .left).u (Side.left).opp r ∈ Ioo (0 : ℝ) 1 := hB'.image ▸ mem_image_of_mem _ hr0
  have hru := hS'.eq_of_run hx'.nice (Ioo_subset_Icc_self h1) hrun
  rw [moved_len hM hx.nice hx'.nice hS hS' H hq' hm' .left hr0 hru] at hl
  have hu0 : 0 < u := pos_iff_ne_zero.2 fun h => by
    rw [hru, h, hS'.zero] at h1
    exact lt_irrefl _ h1.1
  have hsum : ν (Ioc 0 (S (t + lam * u))) = ENNReal.ofReal (s + a) := by
    rw [← Ioc_union_Ioc_eq_Ioc (hS.mem t).1 (hS.mono.monotone (le_add_of_nonneg_right zero_le)),
      measure_union (Set.disjoint_left.2 fun y hy hy' => absurd hy.2 (not_le.2 hy'.1)) measurableSet_Ioc, hs1, hl,
      ENNReal.ofReal_add hs0 ha.le]
  refine ⟨q, hq, hm, fun e => ?_⟩
  have hB := bank_of_piece hx.nice (hq e)
  obtain ⟨y, hy, hyt⟩ : S (t + lam * u) ∈ (q e).u e.opp '' Ioi 0 :=
    hB.image ▸ hS.pos (add_pos_of_nonneg_of_pos zero_le (mul_pos hM.pos hu0))
  refine ⟨y, hy, ?_, ?_⟩
  · rw [bank_piece hx.nice H hq hm e hy, hyt, hsum]
  · rw [hyt]; exact hS.run _

/-! ## A constant added to the field -/

/-- The factor `e^{γa/2}`. -/
abbrev fac (γ a : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ / 2 * a))

theorem fac_ne (γ a : ℝ) : fac γ a ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

theorem fac_top (γ a : ℝ) : fac γ a ≠ ⊤ := ENNReal.ofReal_ne_top

theorem bank_shift (γ : ℝ) (g : HField) (a : ℝ) (s : Side) (B : Set ℝ) :
    bankLen γ (shift g a) s B = fac γ a * bankLen γ g s B := by
  unfold bankLen qLen
  rw [S11T.qLenOn_shift isOpen_compl_singleton, Measure.map_smul, Measure.restrict_smul, Measure.smul_apply, smul_eq_mul]
  exact (measurable_const_mul _).aemeasurable

theorem piece_shift {γ : ℝ} {h : HField} {c : Curve} {q : Side → Piece} (hq : PiecesOf c q) (a : ℝ) (e : Side) :
    pieceField γ (shift h a) (q e) = shift (pieceField γ h (q e)) a := S08J.chg_shift (S13P2.conf_piece (hq e)) h a

theorem diffuse_smul {I : Set ℝ} {μ μ' : Measure ℝ} {k : ℝ≥0∞} (hk : k ≠ 0) (e : ∀ B, μ' B = k * μ B) (h : diffuseSupport I μ) :
    diffuseSupport I μ' :=
  ⟨fun z => by rw [e, h.1 z, mul_zero], fun B h1 h2 h3 => by rw [e]; exact ENNReal.mul_pos hk (h.2 B h1 h2 h3).ne'⟩

theorem match_shift {γ : ℝ} {h : HField} {c : Curve} {q : Side → Piece} (hq : PiecesOf c q) (hm : PieceMatch γ h q) (a : ℝ) :
    PieceMatch γ (shift h a) q := by
  refine ⟨fun y hy y' hy' => ?_, fun y => ?_, fun y => ?_, ?_, ?_⟩
  · rw [piece_shift hq, piece_shift hq, bank_shift, bank_shift, ENNReal.mul_right_inj (fac_ne γ a) (fac_top γ a)]
    exact hm.seam y hy y' hy'
  · rw [piece_shift hq, bank_shift]; exact ENNReal.mul_lt_top (fac_top γ a).lt_top (hm.finL y)
  · rw [piece_shift hq, bank_shift]; exact ENNReal.mul_lt_top (fac_top γ a).lt_top (hm.finR y)
  · rw [piece_shift hq]; exact diffuse_smul (fac_ne γ a) (bank_shift γ _ a _) hm.diffuseL
  · rw [piece_shift hq]; exact diffuse_smul (fac_ne γ a) (bank_shift γ _ a _) hm.diffuseR

theorem good_shift {γ : ℝ} {g : HField} (hg : Pf.S18_N4g.Good γ g) (a : ℝ) : Pf.S18_N4g.Good γ (shift g a) := by
  intro J hJ hJ0 u hu V φ I k hk
  have hu' : ContinuousOn u (points hWin) := hu.mono subset_union_left
  have e1 : shift g a + regular hWin u = g + regular hWin (fun z => a + u z) := by
    rw [Pf.S24_N8.regular_add continuousOn_const hu', ← add_assoc]; rfl
  obtain ⟨h1, h2, h3⟩ := hg J hJ hJ0 (fun z => a + u z) (continuousOn_const.add hu) V φ I k hk
  rw [e1]
  refine ⟨h1, h2, fun B hB hBm => ?_⟩
  rw [h3 B hB hBm, edgeLen_half, edgeLen_half, S11T.qLenOn_shift hJ, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul' _ _ (fac_top γ a)]
  refine lintegral_congr fun y => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_add]

theorem Fine.shift {γ : ℝ} {x : HField × Curve} (hx : Fine γ x) (a : ℝ) : Fine γ (IGBlueprint.shift x.1 a, x.2) := by
  refine ⟨hx.nice, hx.drives, fun q hq => match_shift hq (hx.mat q hq) a, fun q hq t => ?_⟩
  show Pf.S18_N4g.Good γ (pieceField γ (IGBlueprint.shift x.1 a) (q t))
  rw [piece_shift hq]; exact good_shift (hx.edge q hq t) a

/-- **A constant added to the field** multiplies the length by `e^{γa/2}`. -/
theorem length_shift {γ : ℝ} {x : HField × Curve} (a : ℝ) {s : ℝ} {t : ℝ≥0} (H : AtLength γ s x t) :
    AtLength γ (Real.exp (γ / 2 * a) * s) (shift x.1 a, x.2) t := by
  obtain ⟨q, hq, hm, hr⟩ := H
  refine ⟨q, hq, match_shift hq hm a, fun e => ?_⟩
  obtain ⟨r, hr0, hl, hrun⟩ := hr e
  refine ⟨r, hr0, ?_, hrun⟩
  show bankLen γ (pieceField γ (shift x.1 a) (q e)) e.opp (Ioc 0 r) = _
  rw [piece_shift hq, bank_shift, hl, ENNReal.ofReal_mul (Real.exp_pos _).le]

end MoT.N23.ChordChaos
