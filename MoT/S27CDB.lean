import MoT.Sk27Def
import MoT.SGAP
import MoT.S26DU
import MoT.S26TR6B

/-!
# 27.C4, part B: the list of one forest of the half, for one sample

`pts z ℓ` is the point measure of (label, mark of the gap). `toPt γ κ Ψ b` takes a point (label `u`, mark `q`) to (label `u/κ`, coordinate `b` of the
end of `q`, disk decoded from `q`). For a good sample the list of the marked jumps of the forest of side `s`, in the clock `ℓ/κ`, is the image under
`toPt` of the points whose end is on the axis of `s` (`list_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27CD

open MoT.For MoT.Lev MoT.Sfc MoT.Sk26 MoT.Sk27
open MoT.Sk33 (encList)
open MoT.S02C9 (Mk endp Ax measurable_crJ measurableSet_Ax)
open MoT.Pf.S02_C0 (cr)
open MoT.S26TR6 (ax)
open MoT.Sec27G1 (recPath)

variable {γ : ℝ}

/-- The point (time, size, disk) of the point (label, mark). -/
def toPt (γ : ℝ) (κ : ℝ≥0) (Ψ : Mk → TDisk) (b : Bool) (x : ℝ≥0 × Mk) : ℝ≥0 × ℝ × RDisk γ := (x.1 / κ, cr b (endp x.2), (Ψ x.2).disk γ)

theorem measurable_disk (γ : ℝ) : Measurable (TDisk.disk γ) := (RDisk.measurable_mk γ).comp measurable_fst

theorem measurable_toPt (γ : ℝ) (κ : ℝ≥0) {Ψ : Mk → TDisk} (hΨ : Measurable Ψ) (b : Bool) : Measurable (toPt γ κ Ψ b) :=
  (measurable_fst.div_const κ).prodMk (((measurable_crJ b).comp measurable_snd).prodMk ((measurable_disk γ).comp (hΨ.comp measurable_snd)))

/-- Jumps of a continuous function at the retained times. -/
theorem jump_rec {F : Set ℝ≥0} {l : ℝ≥0 → ℝ≥0} {w : ℝ≥0 → ℝ} (h : IsClock F l) (hw : Continuous w) (h0 : invR l 0 = 0) (v : ℝ≥0) :
    Lev.jump (fun u => w (invR l u)) v = w (invR l v) - w (invL l v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · have hL : invL l 0 = 0 := le_antisymm ((Pf.S02_B6b.invL_le_iff h _ _).2 zero_le) zero_le
    rw [Lev.jump, leftLim_eq_of_eq_bot, hL, h0]
    rw [show Iio (0 : ℝ≥0) = ∅ from Iio_bot, nhdsWithin_empty]
  · have : (𝓝[<] v).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hv⟩
    have hl : Function.leftLim (fun u => w (invR l u)) v = w (invL l v) :=
      leftLim_eq_of_tendsto ((hw.tendsto _).comp (S02C9.tendsto_invR_left h v))
    rw [Lev.jump, hl]

/-- One good sample: the path of the half is continuous, `ℓ` is a clock, the displacement over each gap is on an open axis, and `Ψ` reads the disks. -/
structure GoodOne (γ : ℝ) (h : PlaneField) (η : Contour) (ℓ : ℝ≥0 → ℝ≥0) (Ψ : Mk → TDisk) : Prop where
  cont : Continuous (futPath γ h η)
  clock : IsClock (ancFree (futPath γ h η)) ℓ
  zero : invR ℓ 0 = 0
  axis : ∀ v ∈ gapLabels ℓ, sampledJump ℓ (futPath γ h η) v ∈ axes
  reads : ∀ a b : ℝ≥0, IsGap (ancFree (futPath γ h η)) a b → IsTimedDisk γ h η a b (Ψ (gapExc (futPath γ h η) a b))

variable {h : PlaneField} {η : Contour} {ℓ : ℝ≥0 → ℝ≥0} {Ψ : Mk → TDisk}

theorem GoodOne.disk_eq (H : GoodOne γ h η ℓ Ψ) {κ : ℝ≥0} (hκ : 0 < κ) {v : ℝ≥0} (hv : κ * v ∈ gapLabels ℓ) :
    gapDisk γ h η (slow κ ℓ) v = Ψ (gapMark ℓ (futPath γ h η) (κ * v)) := by
  have h0 : (0 : ℝ≥0) ∈ ancFree (futPath γ h η) := fun s hs h => absurd (hs.trans h.1) (lt_irrefl _)
  have hg : IsGap (ancFree (futPath γ h η)) (invL ℓ (κ * v)) (invR ℓ (κ * v)) := by
    rw [SGAP.isGap_iff H.clock h0, Pf.S27_G1.clock_invR H.clock]
    exact ⟨hv, rfl, rfl⟩
  have h1 := H.reads _ _ hg
  rw [← gapExc_eq_gapMark] at h1
  have h2 : IsTimedDisk γ h η (invL (slow κ ℓ) v) (invR (slow κ ℓ) v) (Ψ (gapMark ℓ (futPath γ h η) (κ * v))) := by
    rw [invL_slow hκ, invR_slow hκ]; exact h1
  exact S26DU.n26_D2 _ _ _ _ _ _ _ (Classical.epsilon_spec ⟨_, h2⟩) h2

/-- The jump of the path of side `s` at the label `v` of the clock `ℓ/κ`. -/
theorem GoodOne.jump_eq (H : GoodOne γ h η ℓ Ψ) {κ : ℝ≥0} (hκ : 0 < κ) (s : Side) (v : ℝ≥0) :
    Lev.jump (halfForest γ h η (slow κ ℓ) s).path v = cr (ax s) (sampledJump ℓ (futPath γ h η) (κ * v)) := by
  have hc : Continuous (sidePath (futPath γ h η) s) := by
    have : sidePath (futPath γ h η) s = fun u => cr (ax s) (futPath γ h η u) := funext fun u => S26TR6.coord_eq s _
    rw [this]; exact (cr (ax s)).continuous.comp H.cont
  have h0 : invR (slow κ ℓ) 0 = 0 := by rw [invR_slow hκ, mul_zero, H.zero]
  refine (jump_rec (slow_isClock hκ H.clock) hc h0 v).trans ?_
  rw [invL_slow hκ, invR_slow hκ, sampledJump, map_sub, ← S26TR6.coord_eq, ← S26TR6.coord_eq]
  rfl

/-- The jumps of side `s` are the gaps which end on the axis of `s`. -/
theorem GoodOne.mem_jumps (H : GoodOne γ h η ℓ Ψ) {κ : ℝ≥0} (hκ : 0 < κ) (s : Side) (v : ℝ≥0) :
    v ∈ jumps (halfForest γ h η (slow κ ℓ) s).path ↔ κ * v ∈ gapLabels ℓ ∧ gapMark ℓ (futPath γ h η) (κ * v) ∈ Ax (ax s) := by
  show 0 < Lev.jump (halfForest γ h η (slow κ ℓ) s).path v ↔ _
  rw [H.jump_eq hκ, Ax, mem_ofPred_eq, S02C9.mark_endp H.cont H.clock]
  constructor
  · intro h1
    have h2 : κ * v ∈ gapLabels ℓ := by
      by_contra h3
      have : invR ℓ (κ * v) = invL ℓ (κ * v) := le_antisymm (not_lt.1 h3) (Pf.S02_B6b.invL_le_invR H.clock _)
      rw [sampledJump, this, sub_self, map_zero] at h1
      exact lt_irrefl _ h1
    exact ⟨h2, h1, (S02C9.cr_axes (H.axis _ h2) _).2 h1⟩
  · exact fun h1 => h1.2.1

/-- **The list of the forest of side `s`.** -/
theorem GoodOne.list_eq (H : GoodOne γ h η ℓ Ψ) (hΨ : Measurable Ψ) {κ : ℝ≥0} (hκ : 0 < κ) (s : Side) :
    encList (halfForest γ h η (slow κ ℓ) s) =
      ((S02C9.pts (futPath γ h η) ℓ).restrict (univ ×ˢ Ax (ax s))).map (toPt γ κ Ψ (ax s)) := by
  have hT := measurable_toPt γ κ hΨ (ax s)
  have hA : MeasurableSet ((univ : Set ℝ≥0) ×ˢ Ax (ax s)) := MeasurableSet.univ.prod (measurableSet_Ax _)
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg hT, ← lintegral_indicator hA, encList, S32L5.lintegral_markMeasure _ _ hg, S02C9.pts,
    S32L5.lintegral_markMeasure _ _ (f := ((univ : Set ℝ≥0) ×ˢ Ax (ax s)).indicator fun a => g (toPt γ κ Ψ (ax s) a)) ((hg.comp hT).indicator hA),
    tsum_subtype (jumps (halfForest γ h η (slow κ ℓ) s).path) fun v => g (v, Lev.jump (halfForest γ h η (slow κ ℓ) s).path v,
      (halfForest γ h η (slow κ ℓ) s).disk v),
    tsum_subtype (gapLabels ℓ) fun u => ((univ : Set ℝ≥0) ×ˢ Ax (ax s)).indicator (fun a => g (toPt γ κ Ψ (ax s) a)) (u, gapMark ℓ (futPath γ h η) u)]
  refine Eq.trans (tsum_congr fun v => ?_) ((Equiv.mulLeft₀ κ hκ.ne').tsum_eq _)
  rw [show (Equiv.mulLeft₀ κ hκ.ne') v = κ * v from rfl]
  by_cases hv : v ∈ jumps (halfForest γ h η (slow κ ℓ) s).path
  · have h1 := (H.mem_jumps hκ s v).1 hv
    have hx : (κ * v, gapMark ℓ (futPath γ h η) (κ * v)) ∈ (univ : Set ℝ≥0) ×ˢ Ax (ax s) := ⟨mem_univ _, h1.2⟩
    rw [indicator_of_mem hv, indicator_of_mem h1.1, indicator_of_mem hx, toPt, H.jump_eq hκ,
      S02C9.mark_endp H.cont H.clock, mul_div_cancel_left₀ _ hκ.ne', ← H.disk_eq hκ h1.1]
    congr 3
    exact ite_eq_left hv
  · rw [indicator_of_notMem hv]
    by_cases h2 : κ * v ∈ gapLabels ℓ
    · have hx : (κ * v, gapMark ℓ (futPath γ h η) (κ * v)) ∉ (univ : Set ℝ≥0) ×ˢ Ax (ax s) :=
        fun hx => hv ((H.mem_jumps hκ s v).2 ⟨h2, hx.2⟩)
      rw [indicator_of_mem h2, indicator_of_notMem hx]
    · rw [indicator_of_notMem h2]

end MoT.S27CD
