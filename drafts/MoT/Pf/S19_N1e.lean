import MoT.Pf.S19_N1b
import MoT.Pf.S19_N1d
import MoT.Pf.S19_N19_2d
import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.N29_1C
import IGBlueprint.Lib.N29_1V
import IGBlueprint.Lib.N34_4Traces

/-!
# 19.N19.1, part e: the disks of the right half are pieces of the plane cut along the two walks

For almost every field the two walks from the origin are the plane branches of two sampled rays, and
the disks of the right half carry charts of the lens whose walls are lifts of these rays.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N1

open MoT MoT.Sfc IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N34_3
open IGBlueprint.Lib.N34_5Fin (wls Geo)
open IGBlueprint.Lib.N32_3Fin (ctr)

variable {k : ℝ}

/-- What is used of the ray behind a sampled wall. -/
structure WallRay (L : Ray) (e : PlaneRay) : Prop where
  gen : e.generated
  lim : Tendsto e.η atTop (Bornology.cobounded ℂ)
  log : N29_1.LogProps e
  turn : ∃ i : ℤ, L = (e.addIndex i).sequence

lemma ae_wallRay (hk : flowing k) (θ : ℝ) (L : PlaneField → Ray)
    (hl : ordinarySample (plaw (sd k)) (.plane (period k)) k 0 θ id L) :
    ∀ᵐ g ∂plaw (sd k), ∃ e : PlaneRay, WallRay (L g) e := by
  obtain ⟨hflow, -, hper⟩ := IGBlueprint.Lib.N34_4.band_parameters k hk.1 hk.2
  set p := Seed.flow k 0 0 with hpd
  have hgood : p.good := PlaneTurn.flow_good hflow
  have hpq : p.q = k := rfl
  have hq : p.q < 4 := by rw [hpq]; exact hk.2
  have hsl : RaySample (.plane p.r) p (plaw (sd k)) 0 θ id L := by rw [hper]; exact hl.2.2
  have hQ : ∀ᵐ e ∂p.rayLaw, e.generated ∧ Tendsto e.η atTop (Bornology.cobounded ℂ) ∧
      N29_1.LogProps e := by
    obtain ⟨F, hF⟩ := N24_5.exists_F hgood
    filter_upwards [hF, N29_1.ae_logProps hgood hq] with e he hlog
    exact ⟨he.1, he.2.2.2.1, hlog⟩
  filter_upwards [ae_sample hgood hsl hQ] with g ⟨e, hqe, i, hL⟩
  exact ⟨e, hqe.1, hqe.2.1, hqe.2.2, i, hL⟩

/-- The lifted line of a turn of a sampled ray is proper and lies over the ray. -/
lemma line_of {a : Passage} {e : PlaneRay} {L : Ray} (hw : WallRay L e) (m : ℤ)
    (h : ∀ t, a.pos t = IGBlueprint.deck m (e.tipLog t)) :
    ProperLine a ∧ ∀ t, Complex.exp (a.pos t) = e.η t := by
  have hexp : ∀ t, Complex.exp (a.pos t) = e.η t := fun t => by
    rw [h, N29_1.exp_deck, N29_1.exp_tipLog (hw.log.tip t) (hw.log.ne t)]
  have hc : Continuous e.tipLog := N29_1.continuous_tipLog hw.gen hw.log.ne
  have hre : ∀ t, (a.pos t).re = Real.log ‖e.η t‖ := fun t => by
    rw [← hexp t, Complex.norm_exp, Real.log_exp]
  have e1 : a.pos = fun t => IGBlueprint.deck m (e.tipLog t) := funext h
  refine ⟨⟨?_, fun s t hst => ?_, ?_, ?_⟩, hexp⟩
  · rw [e1]
    exact hc.add continuous_const
  · rw [h, h] at hst
    unfold IGBlueprint.deck at hst
    exact N29_1.injective_tipLog hw.log hc (add_right_cancel hst)
  · have h0 : Tendsto (fun t => ‖e.η t‖) atBot (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_zero_iff_norm_tendsto_zero.1 hw.log.zero,
        Eventually.of_forall fun t => norm_pos_iff.2 (hw.log.ne t)⟩
    exact (Real.tendsto_log_nhdsGT_zero.comp h0).congr fun t => (hre t).symm
  · exact (Real.tendsto_log_atTop.comp (tendsto_norm_cobounded_atTop.comp hw.lim)).congr
      fun t => (hre t).symm

/-- A bank of a lens at a turn of a sampled ray runs along the branch of the ray. -/
lemma wall_runs {L γ : Ray} {e : PlaneRay} (hw : WallRay L e) {m : ℤ}
    (hγ : γ = (e.addIndex m).sequence) {p : Seed} {θ : ℝ} {l : Lens} (hv : l.valid) (s : Side)
    (hprec : (sheets p θ γ 0).packedLine.precedes l.entry l.exit)
    (hbank : ((sheets p θ γ 0).packedLine.between l.entry l.exit).openTrace = bank l.chart s) :
    ∃ (x y : ℝ) (u : ℝ → ℝ), RunsAlong (expPacked ∘ l.chart) s (planeBranch 0 L) x y u ∧
      (planeBranch 0 L).run x = expPacked l.entry ∧ (planeBranch 0 L).run y = expPacked l.exit := by
  set a := sheets p θ γ 0 with ha
  have hpos : ∀ t, a.pos t = Ray.logPath ⊤ γ t := fun t => by
    show IGBlueprint.deck 0 (Ray.logPath ⊤ γ t) = _
    simp [IGBlueprint.deck]
  obtain ⟨hline, hexp⟩ := line_of (a := a) hw m fun t => by
    rw [hpos, hγ, N29_1.logPath_sequence hw.log.toTipProps]
  have hbr : planeBranch 0 L = planeBranch 0 e.sequence := by
    obtain ⟨i, hi⟩ := hw.turn
    rw [hi, ← PlaneTurn.sequence_addIndex, PlaneTurn.planeBranch_addIndex]
  rw [hbr]
  exact bank_runs hline hw.gen hw.lim hexp hv s hprec hbank

/-- **A disk whose chart is the chart of a lens at the walls is a piece of the cut plane.** -/
lemma disk_piece {L R : Ray} {eL eR : PlaneRay} (hL : WallRay L eL) (hR : WallRay R eR)
    {l : Lens} (hat : l.atWalls k (wls L R) .right) {U : Region}
    (hch : ChordChart (expPacked ∘ l.chart) U (expPacked l.entry) (expPacked l.exit))
    (A : Side → Curve) (hAl : A .left = planeBranch 0 L) (hAr : A .right = planeBranch 0 R)
    (hU : IsComp (planeRegion \ ((A .left).trace ∪ (A .right).trace)) U) :
    ∃ p : Piece, IsPiece planeRegion A p ∧ p.U = U := by
  have hinc := hat.1
  have hv : l.valid := hinc.1
  have hwalls := hinc.2.2
  have side : ∀ s : Side, ∃ (x y : ℝ) (u : ℝ → ℝ),
      RunsAlong (expPacked ∘ l.chart) s (A s) x y u ∧
        (A s).run x = expPacked l.entry ∧ (A s).run y = expPacked l.exit := by
    intro s
    obtain ⟨iL, hiL⟩ := hL.turn
    obtain ⟨iR, hiR⟩ := hR.turn
    cases s
    · rw [hAl]
      refine wall_runs hL (m := iL + L.groundIndex) (γ := L.ground) ?_ hv .left
        hwalls.2.1 hwalls.2.2.2
      show Ray.addIndex L L.groundIndex = _
      conv_lhs => arg 1; rw [hiL]
      rw [PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]
    · rw [hAr]
      refine wall_runs hR (m := iR + L.groundIndex) (γ := L.companion R) ?_ hv .right
        hwalls.1 hwalls.2.2.1
      show Ray.addIndex R L.groundIndex = _
      conv_lhs => arg 1; rw [hiR]
      rw [PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]
  choose x y u hrun hx hy using side
  refine ⟨⟨U, expPacked ∘ l.chart, x, y, u⟩, ⟨hU, fun s => ⟨⟨hch.1, ?_, ?_⟩, hrun s⟩⟩, rfl⟩
  · rw [hx s]; exact hch.2.1
  · rw [hy s]; exact hch.2.2

lemma translate_zero' : IGBlueprint.translate 0 = id := by
  ext z
  induction z using OnePoint.rec <;> simp [IGBlueprint.translate, atInfinity]

/-- The disks of the right half at the origin carry charts of lenses at the walls. -/
lemma disks_right {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} (hg : Geo k q L R c) {j : ℕ}
    (hj : q j = 0) {W : Region} (hW : IsComp (onSphere (c.openSide 0 .right)) W) :
    ∃ l : Lens, l.atWalls k (wls (L j) (R j)) .right ∧
      ChordChart (expPacked ∘ l.chart) W (expPacked l.entry) (expPacked l.exit) := by
  have hchart : ∀ l : Lens, l.chartAt 0 = expPacked ∘ l.chart := fun l => by
    unfold Lens.chartAt
    rw [translate_zero']
    rfl
  by_cases hk2 : k ≤ 2
  · have h1 := hg.one hk2 j
    rw [hj] at h1
    obtain ⟨⟨l, hl, -⟩, h2⟩ := h1
    have h3 := (h2 l hl).2.1.1
    rw [hchart] at h3
    have hc : IsPreconnected (onSphere (c.openSide 0 .right)) := h3.1.1.2.1.2.isPreconnected
    have hWe : W = onSphere (c.openSide 0 .right) := by
      obtain ⟨z, hz, rfl⟩ := hW
      exact hc.connectedComponentIn hz
    exact ⟨l, hl, hWe ▸ h3.1, rfl, rfl⟩
  · have h1 := hg.many (not_le.1 hk2) j .right
    rw [hj] at h1
    obtain ⟨-, hex, hall⟩ := h1
    have hsub : W ⊆ range pt := by
      obtain ⟨z, -, rfl⟩ := hW
      exact (connectedComponentIn_subset _ _).trans (image_subset_range _ _)
    have himg : pt '' (pt ⁻¹' W) = W := image_preimage_eq_of_subset hsub
    have hW' : IsComp (points (c.openSide 0 .right)) (pt ⁻¹' W) := by
      refine isComp_image_pt.1 ?_
      rw [himg]
      exact hW
    obtain ⟨l, hl, -, hwin⟩ := hex _ hW'
    have h3 := (hall l hl).2.1
    rw [hchart] at h3
    have e : onSphere (l.window 0) = W := by
      show pt '' points (l.window 0) = W
      rw [hwin, himg]
    exact ⟨l, hl, e ▸ h3.1, rfl, rfl⟩

end MoT.Pf.S19_N1
